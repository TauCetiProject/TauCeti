/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The standard lattice of a scalar extension

Let `A → B` be a map of commutative algebras over a commutative ring `L`, and let `D` be an
`L`-module. The *standard lattice* of `B ⊗[L] D` is the `A`-span of the vectors `1 ⊗ d`, that is,
the image of `A ⊗[L] D`. When `D` is a finite `L`-module and `B` is the fraction ring of `A`, it is
a full lattice. When `A` embeds in `B` and `D` is flat, the standard lattice is the scalar extension
of `D` to `A`, and its reduction modulo an ideal `J` of `A` is the scalar extension of `D` to
`A ⧸ J`. If moreover `L` is a field and `J` is proper, then subspaces of `D` keep their dimension in
this reduction.

## Main definitions

* `TauCeti.standardLattice`: the `A`-span of the vectors `1 ⊗ d` in `B ⊗[L] D`.
* `TauCeti.toStandardLattice`: the map `d ↦ 1 ⊗ d` from `D` to the standard lattice.

## Main results

* `TauCeti.standardLattice_eq_range`: the standard lattice is the image of `A ⊗[L] D`.
* `TauCeti.span_standardLattice`: the standard lattice spans `B ⊗[L] D` over `B`.
* `TauCeti.standardLattice_eq_span_image`: the standard lattice is spanned by the vectors `1 ⊗ d`
  for `d` in any set spanning `D`.
* `TauCeti.standardLattice_eq_span_baseChange`: the standard lattice is spanned by the base change
  of any basis of `D`.
* `TauCeti.smul_mem_standardLattice`: it is stable under a monoid acting compatibly on `A` and `B`
  and trivially on the image of `L`.
* `TauCeti.isFullLattice_standardLattice`: over the fraction ring of `A`, it is a full lattice if
  `D` is a finite `L`-module.
* `TauCeti.tmul_mem_standardLattice_iff`: if `L` is a field and `d ≠ 0`, the tensor `x ⊗ d` lies
  in the standard lattice exactly when `x` comes from `A`.
* `TauCeti.isBaseChange_toStandardLattice`, `TauCeti.isBaseChange_mkQ_comp_toStandardLattice`: if
  `A` embeds in `B` and `D` is flat, the standard lattice and its reduction modulo an ideal `J` are
  the scalar extensions of `D` to `A` and to `A ⧸ J`.
* `TauCeti.linearIndependent_mk_toStandardLattice`: a basis of `D` is linearly independent in the
  reduction of the standard lattice modulo an ideal, if `A` embeds in `B`.
* `TauCeti.finrank_span_mk_toStandardLattice`: if moreover `L` is a field and the ideal is proper, a
  subspace of `D` spans a submodule of the same rank in this reduction.
* `TauCeti.mk_toStandardLattice_mem_span_image_iff`, `TauCeti.toStandardLattice_mem_smul_top_iff`:
  under the same assumptions, a vector of `D` lies in a subspace `S` exactly when its class lies in
  the span of the classes of `S`. In particular, the map from `D` to this reduction is injective.
-/

public section

open Module TensorProduct

namespace TauCeti

section StandardLattice

variable (L A B D : Type*) [CommRing L] [CommRing A] [CommRing B] [Algebra L B]
  [Algebra A B] [AddCommGroup D] [Module L D]

/-- The standard lattice of `B ⊗[L] D`: the `A`-span of the vectors `1 ⊗ d`. If `A` is an
`L`-algebra and `A → B` is a map of `L`-algebras, it is the image of `A ⊗[L] D`
(`TauCeti.standardLattice_eq_range`). If moreover `A → B` is injective and `D` is flat, it is
isomorphic to `A ⊗[L] D` (`TauCeti.isBaseChange_toStandardLattice`). -/
def standardLattice : Submodule A (B ⊗[L] D) :=
  Submodule.span A (Set.range fun d : D ↦ (1 : B) ⊗ₜ[L] d)

/-- The standard lattice is the `A`-span of the vectors `1 ⊗ d`. -/
theorem standardLattice_eq_span :
    standardLattice L A B D = Submodule.span A (Set.range fun d : D ↦ (1 : B) ⊗ₜ[L] d) :=
  (rfl)

variable {D}

/-- The vectors `1 ⊗ d` lie in the standard lattice. -/
@[simp]
theorem one_tmul_mem_standardLattice (d : D) : (1 : B) ⊗ₜ[L] d ∈ standardLattice L A B D :=
  Submodule.subset_span ⟨d, rfl⟩

variable (D) in
/-- The standard lattice spans `B ⊗[L] D` over `B`. -/
@[simp]
theorem span_standardLattice :
    Submodule.span B (standardLattice L A B D : Set (B ⊗[L] D)) = ⊤ := by
  rw [standardLattice_eq_span, Submodule.span_span_of_tower]
  exact span_one_tmul_eq_top (X := id) (by rw [Set.range_id, Submodule.span_univ])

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

variable (D) in
/-- The standard lattice is the image of `A ⊗[L] D` in `B ⊗[L] D`. -/
theorem standardLattice_eq_range : standardLattice L A B D =
    LinearMap.range (AlgebraTensorModule.rTensor L D (Algebra.linearMap A B)) := by
  have h : AlgebraTensorModule.rTensor L D (Algebra.linearMap A B) =
      (TensorProduct.mk L B D 1).liftBaseChange A := by
    ext d
    simp
  rw [h, LinearMap.range_liftBaseChange, LinearMap.coe_range, standardLattice_eq_span]
  congr! 2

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

/-- For flat `D`, the standard lattice is the scalar extension of `D` to `A`. -/
theorem isBaseChange_toStandardLattice [Module.Flat L D] :
    IsBaseChange A (toStandardLattice L A B (D := D)) := by
  refine IsBaseChange.iff_liftBaseChange_bijective.mpr ⟨?_, ?_⟩
  · -- Followed by the inclusion into `B ⊗[L] D`, the map is the extension of `A → B` to `D`.
    have hcomp : (standardLattice L A B D).subtype ∘ₗ (toStandardLattice L A B).liftBaseChange A =
        AlgebraTensorModule.rTensor L D (Algebra.linearMap A B) := by
      ext d
      simp
    refine .of_comp (f := (standardLattice L A B D).subtype) ?_
    rw [← LinearMap.coe_comp, hcomp, AlgebraTensorModule.coe_rTensor]
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      ((Algebra.linearMap A B).restrictScalars L) (FaithfulSMul.algebraMap_injective A B)
  · rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range]
    exact (Submodule.span_range_subtype_eq_top_iff _ (one_tmul_mem_standardLattice L A B)).mpr
      (standardLattice_eq_span L A B D).symm

/-- For flat `D`, the reduction of the standard lattice modulo an ideal `J` is the scalar extension
of `D` to `A ⧸ J`. -/
theorem isBaseChange_mkQ_comp_toStandardLattice [Module.Flat L D] :
    IsBaseChange (A ⧸ J)
      ((Submodule.mkQ (R := A) (M := standardLattice L A B D) (J • ⊤)).restrictScalars L ∘ₗ
        toStandardLattice L A B) :=
  isBaseChange_toStandardLattice.comp (J.isBaseChange_mkQ_smul_top (standardLattice L A B D))

/-- The classes of `1 ⊗ b k`, for a basis `b` of `D`, are linearly independent in the reduction of
the standard lattice modulo an ideal. -/
theorem linearIndependent_mk_toStandardLattice {κ : Type*} (b : Basis κ L D) :
    LinearIndependent (A ⧸ J) fun k ↦ Submodule.Quotient.mk
      (p := J • (⊤ : Submodule A (standardLattice L A B D))) (toStandardLattice L A B (b k)) := by
  have := Module.Free.of_basis b
  convert ((isBaseChange_mkQ_comp_toStandardLattice (B := B) J).basis b).linearIndependent with k
  simp [IsBaseChange.basis_apply]

variable {J} [Module.FaithfullyFlat L (A ⧸ J)] [Module.Flat L D]

/-- Let `A ⧸ J` be faithfully flat over `L`, for example `L` a field and `J` a proper ideal. For a
submodule `S` of `D`, the class of `1 ⊗ d` in the reduction of the standard lattice modulo `J` lies
in the span of the classes of `1 ⊗ s` with `s ∈ S` exactly when `d ∈ S`. -/
@[simp]
theorem mk_toStandardLattice_mem_span_image_iff {S : Submodule L D} {d : D} :
    Submodule.Quotient.mk (toStandardLattice L A B d) ∈ Submodule.span (A ⧸ J)
      ((fun d ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule A (standardLattice L A B D)))
        (toStandardLattice L A B d)) '' (S : Set D)) ↔ d ∈ S := by
  have h := isBaseChange_mkQ_comp_toStandardLattice (L := L) (B := B) (D := D) J
  rw [← S.one_tmul_mem_baseChange_iff (A := A ⧸ J), ← h.equiv_symm_apply,
    ← Submodule.mem_map_equiv, ← h.span_image_eq_map_baseChange]
  congr! 3

/-- If `A ⧸ J` is faithfully flat over `L`, for example if `L` is a field and `J` is a proper ideal,
then the vector `1 ⊗ d` lies in `J` times the standard lattice exactly when `d = 0`: reduction
modulo `J` is injective on these vectors. -/
@[simp]
theorem toStandardLattice_mem_smul_top_iff {d : D} :
    toStandardLattice L A B d ∈ J • (⊤ : Submodule A (standardLattice L A B D)) ↔ d = 0 := by
  simpa using mk_toStandardLattice_mem_span_image_iff (B := B) (J := J) (S := ⊥) (d := d)

end StandardLattice

section Action

variable {L A B D Γ : Type*} [Monoid Γ] [CommRing L] [CommRing A] [CommRing B]
  [Algebra L B] [Algebra A B] [AddCommGroup D] [Module L D] [MulSemiringAction Γ A]
  [MulSemiringAction Γ B] [SMulDistribClass Γ A B] [SMulCommClass L Γ B]

/-- The standard lattice is stable under a monoid `Γ` acting compatibly on `A` and `B` and trivially
on the image of `L`. -/
theorem smul_mem_standardLattice (g : Γ) {v : B ⊗[L] D} (hv : v ∈ standardLattice L A B D) :
    g • v ∈ standardLattice L A B D := by
  rw [standardLattice_eq_span] at hv ⊢
  have := MulSemiringAction.smulDistribClass_of_isScalarTower A B Γ (B ⊗[L] D)
  refine DistribMulAction.smul_mem_span_of_forall_smul_mem (fun v hv ↦ ?_) hv
  obtain ⟨d, rfl⟩ := hv
  rw [smul_tmul', smul_one]
  exact Submodule.subset_span ⟨d, rfl⟩

end Action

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

/-- An `L`-subspace `S` of `D` spans, in the reduction of the standard lattice modulo a proper
ideal `J`, an `A ⧸ J`-submodule whose rank is the dimension of `S`. -/
theorem finrank_span_mk_toStandardLattice [FaithfulSMul A B] (J : Ideal A) [Nontrivial (A ⧸ J)]
    (S : Submodule L D) :
    finrank (A ⧸ J) (Submodule.span (A ⧸ J)
      ((fun d ↦ Submodule.Quotient.mk (p := J • (⊤ : Submodule A (standardLattice L A B D)))
        (toStandardLattice L A B d)) '' (S : Set D))) = finrank L S := by
  have h := isBaseChange_mkQ_comp_toStandardLattice (L := L) (B := B) (D := D) J
  rw [← S.finrank_baseChange_of_isComplemented (A := A ⧸ J) S.exists_isCompl,
    ← h.equiv.finrank_map_eq, ← h.span_image_eq_map_baseChange]
  congr! 3

end Field

end TauCeti
