/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic

/-!
# Stabilizers of coordinate subspaces

Let `M` be a representation of an affine group `G = Spec H` over a field `k`, with a finite
basis `b`. The span of the basis vectors indexed by a subset `s` has a stabilizer, the closed
subgroup cut out by `Submodule.stabilizerHopfIdeal`. This file computes it in coordinates: a
closed subgroup stabilizes the coordinate subspace exactly when the entries of the coefficient
matrix of `b` in the rows outside `s` and the columns inside `s` vanish on it.

This is the Hopf-ideal form of the familiar statement that a matrix preserves the span of some
basis vectors when its columns at those vectors have no entries outside them. It identifies
stabilizers of flags of coordinate subspaces, such as the standard parabolic subgroups of the
general linear group, with closed subgroups defined by vanishing matrix entries.

## Main declarations

* `Module.Basis.stabilizerHopfIdeal_span_image_le_iff`: the closed subgroup cut out by a Hopf
  ideal `I` stabilizes a coordinate subspace exactly when the off-block coefficient entries lie
  in `I`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.
-/

public section

open TauCeti

namespace Module.Basis

variable {k : Type*} {H : Type*} {M : Type*} {ι : Type*} [Field k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **The stabilizer of a coordinate subspace.** The closed subgroup cut out by `I` stabilizes
the span of the basis vectors indexed by `s` exactly when every entry of the coefficient matrix
in a row outside `s` and a column inside `s` lies in `I`. -/
theorem stabilizerHopfIdeal_span_image_le_iff [Finite ι] (b : Basis ι k M) (s : Set ι)
    (I : HopfIdeal k H) :
    (Submodule.span k (b '' s)).stabilizerHopfIdeal H ≤ I ↔
      ∀ i ∉ s, ∀ j ∈ s, Comodule.coefficientMatrix (C := H) b i j ∈ I := by
  classical
  cases nonempty_fintype ι
  set W := Submodule.span k (b '' s)
  rw [Submodule.stabilizerHopfIdeal_le_iff]
  constructor
  · intro h i hi j hj
    -- The coordinate functional at `i ∉ s` vanishes on `W`, so it factors through `M ⧸ W`.
    have hW : W ≤ LinearMap.ker (b.coord i) := by
      rw [Submodule.span_le]
      rintro _ ⟨j', hj', rfl⟩
      have hj'i : j' ≠ i := fun h ↦ hi (h ▸ hj')
      simp [hj'i]
    have hmem := h (W.liftQ (b.coord i) hW) (b j) (Submodule.subset_span ⟨j, hj, rfl⟩)
    rwa [Submodule.liftQ_mkQ, ← Comodule.coefficientMatrix_apply] at hmem
  · intro h ψ w hw
    -- It suffices to check the generators `b j` of `W`, whose coaction is the `j`-th column.
    suffices hle : W ≤ (I.toIdeal.restrictScalars k).comap
        (Comodule.matrixCoefficientLinear (R := k) (C := H) (ψ ∘ₗ W.mkQ)) from hle hw
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Comodule.matrixCoefficientLinear_apply,
      Comodule.matrixCoefficient_def, Comodule.coact_basis_eq_sum_coefficientMatrix, map_sum,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · have hbi : W.mkQ (b i) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨i, hi, rfl⟩)
      simp [hbi]
    · exact Submodule.smul_mem _ _ (HopfIdeal.mem_toIdeal.mpr (h i hi j hj))

end Module.Basis
