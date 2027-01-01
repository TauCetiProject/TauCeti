/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Finite matrix-coefficient submodules

This file proves that the matrix-coefficient submodule of a finite projective right comodule
over a commutative semiring is finite. Conversely, over a projective coalgebra, finitely many
elements spanned by matrix coefficients of an arbitrary comodule are already spanned by matrix
coefficients of a single finite subcomodule.

This is a finite-dimensionality step toward the fundamental theorem of comodules.

## Main results

* `TauCeti.Comodule.matrixCoefficientSubmodule_finite`: a finite projective comodule has a
  finite matrix-coefficient submodule.
* `TauCeti.Comodule.exists_fg_matrixCoefficientSubmodule_le`: the matrix coefficients of a finite
  comodule, projective or not, lie in a finitely generated submodule.
* `TauCeti.Comodule.exists_finite_subcomodule_subset_matrixCoefficientSubmodule`: a finite set of
  elements spanned by matrix coefficients is spanned by those of a finite subcomodule.

## References

The coefficient-space construction is standard; see Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

namespace TauCeti

namespace Comodule

universe u v w

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The matrix-coefficient submodule of a finite projective comodule is finite. -/
instance matrixCoefficientSubmodule_finite [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R
      (matrixCoefficientSubmodule (R := R) (C := C) (M := M)) := by
  rw [← range_matrixCoefficientTensor]
  infer_instance

/-- The matrix coefficients of a finite comodule lie in a finitely generated submodule, namely one
which contains the coefficients of the coaction. If the comodule is not projective, the submodule
spanned by the matrix coefficients itself need not be finite. -/
theorem exists_fg_matrixCoefficientSubmodule_le [Module.Finite R M] :
    ∃ P : Submodule R C, P.FG ∧ matrixCoefficientSubmodule (R := R) (C := C) (M := M) ≤ P := by
  obtain ⟨P, hP, h⟩ := (coact (R := R) (C := C) (M := M)).exists_fg_forall_mem_range_lTensor
  refine ⟨P, hP, matrixCoefficientSubmodule_le fun φ m ↦ ?_⟩
  obtain ⟨t, ht⟩ := h m
  rw [matrixCoefficient_def, ← ht, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor,
    LinearMap.id_comp, ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply,
    CoassocSimps.lid_comp_map]
  exact Submodule.coe_mem _

/-- Over a projective coalgebra, finitely many elements spanned by matrix coefficients of a
comodule `M` are spanned by matrix coefficients of a single finite subcomodule of `M`. -/
theorem exists_finite_subcomodule_subset_matrixCoefficientSubmodule [Module.Projective R C]
    {s : Set C} (hs : s.Finite)
    (hsM : s ⊆ matrixCoefficientSubmodule (R := R) (C := C) (M := M)) :
    ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧
      s ⊆ matrixCoefficientSubmodule (R := R) (C := C) (M := N) := by
  -- Each element of `s` is a combination of finitely many coefficients `matrixCoefficient φ m`.
  choose! T hTS hT using fun c (hc : c ∈ s) ↦ Submodule.mem_span_finite_of_mem_span (hsM hc)
  have hTfin : (⋃ c ∈ s, (T c : Set C)).Finite := hs.biUnion fun c _ ↦ (T c).finite_toSet
  have hTset : ∀ u ∈ ⋃ c ∈ s, (T c : Set C),
      ∃ p : Module.Dual R M × M, matrixCoefficient (R := R) (C := C) p.1 p.2 = u := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨c, hc, hu⟩ := hu
    obtain ⟨φ, m, hφm⟩ := (mem_matrixCoefficientSet_iff _).mp (hTS c hc hu)
    exact ⟨(φ, m), hφm⟩
  choose! p hp using hTset
  -- A finite subcomodule containing all the vectors `m` carries all these coefficients.
  obtain ⟨N, hN, hUN⟩ := Subcomodule.exists_finite_subcomodule_of_setFinite (R := R) (C := C)
    (hTfin.image fun u ↦ (p u).2)
  refine ⟨N, hN, fun c hc ↦ Submodule.span_le.mpr (fun u hu ↦ ?_) (hT c hc)⟩
  have huT : u ∈ ⋃ c ∈ s, (T c : Set C) := Set.mem_biUnion hc hu
  have hmem : (p u).2 ∈ N := hUN ⟨u, huT, rfl⟩
  have hsub : matrixCoefficient (R := R) (C := C) (p u).1 (p u).2 =
      matrixCoefficient (R := R) (C := C) ((p u).1 ∘ₗ (Subcomodule.subtype N).toLinearMap)
        ⟨(p u).2, hmem⟩ := by
    rw [← matrixCoefficient_map, Subcomodule.subtype_apply]
  rw [← hp u huT, hsub]
  exact Submodule.subset_span (matrixCoefficient_mem_set _ _)

end Comodule

end TauCeti
