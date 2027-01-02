/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Homology

/-!
# Ordinary consumers of weight homology

This file exercises the homology API on zero maps and on the canonical stable-submodule
sequence.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : VertexOperatorAlgebraAxioms K V}

/-- The zero morphism between two weak modules. -/
@[expose] def zeroHom (B : A.WeakModule M) (C : A.WeakModule N) : Hom B C where
  toLinearMap := 0
  map_ncoeff_field_apply' _ _ _ := by simp

@[simp]
theorem zeroHom_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M) :
    zeroHom B C x = 0 := rfl

/-- Two consecutive zero maps are composable. -/
theorem zeroHom_comp (B : A.WeakModule M) : ∀ x, zeroHom B B (zeroHom B B x) = 0 := by
  simp

/-- On a nonzero weight space, the pair of zero maps is not exact. -/
theorem zeroHom_zeroHom_not_exact_weight {B : A.WeakModule M} (α : K)
    [Nontrivial (B.weightSpace α)] :
    ¬Function.Exact ((zeroHom B B).weightSpaceMap α) ((zeroHom B B).weightSpaceMap α) := by
  intro hexact
  obtain ⟨y, hy⟩ := exists_ne (0 : B.weightSpace α)
  obtain ⟨x, hx⟩ := (hexact y).mp (by apply Subtype.ext; simp)
  apply hy
  apply Subtype.ext
  simpa using congrArg Subtype.val hx.symm

/-- Consequently the zero-zero complex has nonzero homology at every nonzero weight space. -/
theorem finrank_zeroHom_weightHomology_ne_zero {B : A.WeakModule M} (hB : B.IsOrdinary)
    (α : K) [Nontrivial (B.weightSpace α)] :
    Module.finrank K
      (WeightHomology (zeroHom B B) (zeroHom B B) (zeroHom_comp B) α) ≠ 0 := by
  intro hzero
  exact zeroHom_zeroHom_not_exact_weight α
    ((finrank_weightHomology_eq_zero_iff_exact hB _ _ _ α).mp hzero)

/-- Inclusion of a stable submodule as a weak-module morphism. -/
@[expose] def restrictSubtypeHom (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P) :
    Hom (B.restrict P hP) B where
  toLinearMap := P.subtype
  map_ncoeff_field_apply' a n x := B.coe_ncoeff_restrict_apply P hP a n x

@[simp]
theorem restrictSubtypeHom_apply (B : A.WeakModule M) (P : Submodule K M)
    (hP : B.IsStable P) (x : P) : restrictSubtypeHom B P hP x = x := rfl

/-- The stable-submodule inclusion followed by the quotient projection is zero. -/
theorem restrictSubtypeHom_quotientProjection_comp (B : A.WeakModule M)
    (P : Submodule K M) (hP : B.IsStable P) :
    ∀ x, B.quotientProjection P hP (restrictSubtypeHom B P hP x) = 0 := by
  intro x
  rw [B.quotientProjection_apply, restrictSubtypeHom_apply, ← LinearMap.mem_ker, P.ker_mkQ]
  exact x.property

/-- The canonical stable-submodule sequence is exact on the underlying modules. -/
theorem exact_restrictSubtypeHom_quotientProjection (B : A.WeakModule M)
    (P : Submodule K M) (hP : B.IsStable P) :
    Function.Exact (restrictSubtypeHom B P hP) (B.quotientProjection P hP) := by
  simpa only [← Hom.coe_toLinearMap, show (restrictSubtypeHom B P hP).toLinearMap = P.subtype
      from rfl, B.toLinearMap_quotientProjection P hP] using
    LinearMap.exact_subtype_mkQ P

/-- Exactness of the stable-submodule sequence makes every weight homology vanish. -/
theorem finrank_stableSequence_weightHomology_eq_zero {B : A.WeakModule M}
    (hB : B.IsOrdinary) (P : Submodule K M) (hP : B.IsStable P) (α : K) :
    Module.finrank K (WeightHomology (restrictSubtypeHom B P hP)
      (B.quotientProjection P hP) (restrictSubtypeHom_quotientProjection_comp B P hP) α) = 0 :=
  (finrank_weightHomology_eq_zero_iff_exact hB _ _ _ α).mpr
    ((hB.restrict hP).exact_weightSpaceMap
      (exact_restrictSubtypeHom_quotientProjection B P hP) α)

/-- Conversely, weightwise vanishing reconstructs exactness of the stable-submodule sequence. -/
theorem exact_stableSequence_of_forall_finrank_weightHomology_eq_zero
    {B : A.WeakModule M} (hB : B.IsOrdinary) (P : Submodule K M) (hP : B.IsStable P)
    (hzero : ∀ α, Module.finrank K (WeightHomology (restrictSubtypeHom B P hP)
      (B.quotientProjection P hP) (restrictSubtypeHom_quotientProjection_comp B P hP) α) = 0) :
    Function.Exact (restrictSubtypeHom B P hP) (B.quotientProjection P hP) :=
  (exact_iff_forall_finrank_weightHomology_eq_zero (hB.restrict hP) hB _ _ _).mpr hzero

end TauCeti.FormalVertexAxioms.WeakModule
