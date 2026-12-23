/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# The standard lattice of a scalar extension

Let `A → B` be a map of commutative rings, both algebras over a ring `L`, and let `D` be an
`L`-module. The *standard lattice* of `B ⊗[L] D` is the `A`-span of the vectors `1 ⊗ d`, that is,
the image of `A ⊗[L] D`. When `D` is a finite `L`-module and `B` is the fraction ring of `A`, it is
a full lattice. When `A` embeds in `B`, a basis of `D` stays linearly independent in the reduction
of the standard lattice modulo an ideal `J` of `A`. If moreover `L` is a field and `J` is proper,
then subspaces of `D` keep their dimension in this reduction.

## Main definitions

* `TauCeti.standardLattice`: the lattice `A ⊗ D` in `B ⊗[L] D`.
* `TauCeti.toStandardLattice`: the map `d ↦ 1 ⊗ d` from `D` to the standard lattice.

## Main results

* `TauCeti.standardLattice_eq_span_image`: the standard lattice is spanned by the vectors `1 ⊗ d`
  for `d` in any set spanning `D`.
* `TauCeti.standardLattice_eq_span_baseChange`: the standard lattice is spanned by the base change
  of any basis of `D`.
* `TauCeti.isFullLattice_standardLattice`: over the fraction ring of `A`, it is a full lattice if
  `D` is a finite `L`-module.
* `TauCeti.tmul_mem_standardLattice_iff`: if `L` is a field and `d ≠ 0`, the tensor `x ⊗ d` lies
  in the standard lattice exactly when `x` comes from `A`.
* `TauCeti.linearIndependent_mk_toStandardLattice`: a basis of `D` is linearly independent in the
  reduction of the standard lattice modulo an ideal, if `A` embeds in `B`.
* `TauCeti.finrank_span_mk_toStandardLattice`: if moreover `L` is a field and the ideal is proper, a
  subspace of `D` spans a submodule of the same rank in this reduction.
* `TauCeti.toStandardLattice_mem_smul_top_iff`: under the same assumptions, the map from `D` to this
  reduction is injective.
-/

public section

open Module TensorProduct

namespace TauCeti

section StandardLattice

variable (L A B D : Type*) [CommRing L] [CommRing A] [CommRing B] [Algebra L B]
  [Algebra A B] [AddCommGroup D] [Module L D]

/-- The standard lattice of `B ⊗[L] D`: the `A`-span of the vectors `1 ⊗ d`, that is, the image of
`A ⊗[L] D`. -/
def standardLattice : Submodule A (B ⊗[L] D) :=
  Submodule.span A (Set.range fun d : D ↦ (1 : B) ⊗ₜ[L] d)

/-- The standard lattice is the `A`-span of the vectors `1 ⊗ d`. -/
theorem standardLattice_eq_span :
    standardLattice L A B D = Submodule.span A (Set.range fun d : D ↦ (1 : B) ⊗ₜ[L] d) :=
  (rfl)

variable {D}

/-- The vectors `1 ⊗ d` lie in the standard lattice. -/
theorem one_tmul_mem_standardLattice (d : D) : (1 : B) ⊗ₜ[L] d ∈ standardLattice L A B D :=
  Submodule.subset_span ⟨d, rfl⟩

variable [Algebra L A] [IsScalarTower L A B]

/-- The `L`-linear map `d ↦ 1 ⊗ d` from `D` to the standard lattice of `B ⊗[L] D`. -/
def toStandardLattice : D →ₗ[L] standardLattice L A B D :=
  (TensorProduct.mk L B D 1).codRestrict ((standardLattice L A B D).restrictScalars L)
    (one_tmul_mem_standardLattice L A B)

/-- The vector of `B ⊗[L] D` underlying `toStandardLattice L A B d` is `1 ⊗ d`. -/
@[simp]
theorem coe_toStandardLattice (d : D) :
    ((toStandardLattice L A B d : standardLattice L A B D) : B ⊗[L] D) = 1 ⊗ₜ[L] d :=
  (rfl)

variable {L}

/-- If a set `s` spans `D` over `L`, then the vectors `1 ⊗ d` with `d ∈ s` span the standard lattice
over `A`. -/
theorem standardLattice_eq_span_image {s : Set D} (hs : Submodule.span L s = ⊤) :
    standardLattice L A B D = Submodule.span A (TensorProduct.mk L B D 1 '' s) := by
  rw [← Submodule.span_span_of_tower L A, ← Submodule.map_span, hs, Submodule.map_top,
    LinearMap.coe_range, standardLattice_eq_span]
  congr! 2

/-- The standard lattice is the `A`-span of the base change of any basis of `D`. -/
theorem standardLattice_eq_span_baseChange {ι : Type*} (b : Basis ι L D) :
    standardLattice L A B D = Submodule.span A (Set.range (b.baseChange B)) := by
  rw [standardLattice_eq_span_image A B b.span_eq, ← Set.range_comp]
  congr 2
  ext i
  simp

/-- The standard lattice of `B ⊗[L] D` is a full lattice when `D` is a finite `L`-module. -/
instance isFullLattice_standardLattice [IsFractionRing A B] [Module.Finite L D] :
    (standardLattice L A B D).IsFullLattice B := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := L) (M := D)
  rw [standardLattice_eq_span_image A B hs]
  exact Submodule.isFullLattice_span (s.finite_toSet.image _)
    (by rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top])

variable {A B} [FaithfulSMul A B] (J : Ideal A)

/-- The classes of `1 ⊗ b k`, for a basis `b` of `D`, are linearly independent in the reduction of
the standard lattice modulo an ideal. -/
theorem linearIndependent_mk_toStandardLattice {κ : Type*} (b : Basis κ L D) :
    LinearIndependent (A ⧸ J) fun k ↦ Submodule.Quotient.mk
      (p := J • (⊤ : Submodule A (standardLattice L A B D))) (toStandardLattice L A B (b k)) := by
  -- The vectors `1 ⊗ b k` form a basis of the standard lattice.
  let bA : Basis κ A (standardLattice L A B D) :=
    (Basis.span ((b.baseChange B).linearIndependent.restrict_scalars' A)).map
      (LinearEquiv.ofEq _ _ (standardLattice_eq_span_baseChange A B b).symm)
  have hbA (k : κ) : bA k = toStandardLattice L A B (b k) :=
    Subtype.ext (by simp [bA, Basis.span_apply])
  simpa only [hbA] using Basis.linearIndependent_mk_smul_top (M := standardLattice L A B D) bA J

end StandardLattice

section Field

variable {L A B D : Type*} [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
  [Algebra A B] [IsScalarTower L A B] [AddCommGroup D] [Module L D]

/-- For `d ≠ 0`, the pure tensor `x ⊗ d` lies in the standard lattice exactly when `x` lies in the
image of `A`. -/
theorem tmul_mem_standardLattice_iff {x : B} {d : D} (hd : d ≠ 0) :
    x ⊗ₜ[L] d ∈ standardLattice L A B D ↔ x ∈ Set.range (algebraMap A B) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The extension of a linear form with value `1` at `d` sends the standard lattice into `A`.
    obtain ⟨μ, hμ⟩ := Projective.exists_dual_eq_one L hd
    have hle : standardLattice L A B D ≤
        (1 : Submodule A B).comap ((μ.baseChange B).restrictScalars A) := by
      rw [standardLattice, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact Submodule.mem_one.mpr
        ⟨algebraMap L A (μ e), by simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]⟩
    simpa [hμ, Submodule.mem_one] using hle h
  · rintro ⟨a, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul']
    exact Submodule.smul_mem _ _ (one_tmul_mem_standardLattice L A B d)

section Reduction

variable [FaithfulSMul A B] (J : Ideal A) [Nontrivial (A ⧸ J)]

/-- An `L`-subspace `S` of `D` spans, in the reduction of the standard lattice modulo a proper
ideal `J`, an `A ⧸ J`-submodule whose rank is the dimension of `S`. -/
theorem finrank_span_mk_toStandardLattice (S : Submodule L D) :
    finrank (A ⧸ J) (Submodule.span (A ⧸ J)
      ((fun d ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule A (standardLattice L A B D)))
        (toStandardLattice L A B d)) '' (S : Set D))) = finrank L S := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  -- A basis of `D` whose first part is a basis of `S`.
  let e := Basis.ofVectorSpace L S
  let b := (e.prod (Basis.ofVectorSpace L C)).map (S.prodEquivOfIsCompl C hC)
  have hb (k) : b (Sum.inl k) = e k := by simp [b]
  have hli := (linearIndependent_mk_toStandardLattice (B := B) J b).comp _ Sum.inl_injective
  simp only [Function.comp_def, hb] at hli
  let φ := (Submodule.mkQ (R := A) (M := standardLattice L A B D) (J • ⊤)).restrictScalars L ∘ₗ
    toStandardLattice L A B (D := D)
  have hφ : (fun d ↦ Submodule.Quotient.mk (toStandardLattice L A B d)) = φ := by
    ext d
    simp [φ]
  have hS : Submodule.span L (Set.range (S.subtype ∘ e)) = S := by
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, S.map_subtype_top]
  have hspan : Submodule.span (A ⧸ J) (φ '' S) =
      Submodule.span (A ⧸ J) (Set.range fun k ↦ φ (e k)) := by
    conv_lhs => rw [← hS]
    rw [← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower,
      ← Set.range_comp]
    simp only [Function.comp_def, Submodule.subtype_apply]
  have hli' : LinearIndependent (A ⧸ J) fun k ↦ φ (e k) := by simpa only [← hφ] using hli
  rw [hφ, hspan, finrank_eq_nat_card_basis (Basis.span hli'), finrank_eq_nat_card_basis e]

variable {J} in
/-- For a proper ideal `J`, the vector `1 ⊗ d` lies in `J` times the standard lattice only if
`d = 0`: reduction modulo `J` is injective on these vectors. -/
@[simp]
theorem toStandardLattice_mem_smul_top_iff {d : D} :
    toStandardLattice L A B d ∈ J • (⊤ : Submodule A (standardLattice L A B D)) ↔ d = 0 := by
  refine ⟨fun h ↦ by_contra fun hd ↦ ?_, fun h ↦ by simp [h]⟩
  -- Otherwise the line `L d` would span the zero subspace of the reduction.
  have h1 := finrank_span_mk_toStandardLattice (B := B) J (L ∙ d)
  rw [finrank_span_singleton hd, Submodule.span_eq_bot.mpr, finrank_bot] at h1
  · exact zero_ne_one h1
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he
    dsimp only
    rw [map_smul, ← algebraMap_smul A c (toStandardLattice L A B d), Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).mpr h, smul_zero]

end Reduction

end Field

end TauCeti
