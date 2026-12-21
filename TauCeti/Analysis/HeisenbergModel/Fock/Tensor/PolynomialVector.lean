/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Polynomial vectors in some of the variables

Let `P` be a polynomial in the variables of a set `S` of coordinates of the Fock space of the signs
`ε`. Along the splitting of the coordinates into `S` and its complement, the Fock vector `v_P` is
the external product of a polynomial vector and a vacuum. So the value at `v_P` of a bounded linear
map is determined by its values at the translates `ϱ(y) e` of the vacuum by the vectors `y`
supported on `S`. If `S` is the set of the coordinates of positive sign, these `y` are fixed by the
matrix of the signs, and the translates are the exponentials
`x ↦ exp (x* y - (|x|² + |y|²) / 2)`.

## Main results

* `TauCeti.Fock.map_polyVector_eq_of_mem_supported`: two bounded linear maps that agree on the
  translates of the vacuum by the vectors supported on `S` agree on `v_P`.
* `TauCeti.Fock.heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq`: the values of `ϱ(y) e` for `y`
  fixed by the matrix of the signs.

## References

The reduction to translates of the vacuum is a step of the proof of `New.slice_polyVector_apply` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean),
where the maps are slices and `S` is the set of the coordinates of positive sign.
-/

public section
noncomputable section

open Complex MvPolynomial Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- Let `P` be a polynomial in the variables of a set `S` of coordinates. Two bounded linear maps
out of the Fock space that agree on the translates `ϱ(y) e` of the vacuum by the vectors `y`
supported on `S` agree on the Fock vector `v_P`. -/
theorem map_polyVector_eq_of_mem_supported {S : Set ι} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {L L' : FockSpace ε →L[ℂ] Y}
    (h : ∀ y : ι → ℂ, (∀ i ∉ S, y i = 0) →
      L (ReproducingModel.heisenbergRep y ReproducingModel.vacuum) =
        L' (ReproducingModel.heisenbergRep y ReproducingModel.vacuum))
    {P : MvPolynomial ι ℂ} (hP : P ∈ supported ℂ S) :
    L (polyVector ε P) = L' (polyVector ε P) := by
  classical
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  -- Split the coordinates into those in `S` and the others. Then `v_P` is `v_Q ⊗ e`.
  let j : {i // i ∈ S} ⊕ {i // i ∉ S} ≃ ι := Equiv.sumCompl (· ∈ S)
  have hj : ε ∘ j = Sum.elim (ε ∘ Subtype.val) (ε ∘ Subtype.val) := by
    ext (i | i) <;> simp [j]
  have h_comp : L ∘L (boxProd hj).flip ReproducingModel.vacuum =
      L' ∘L (boxProd hj).flip ReproducingModel.vacuum := by
    refine ReproducingModel.hom_ext fun y ↦ ?_
    have h_box : boxProd hj (ReproducingModel.heisenbergRep y ReproducingModel.vacuum)
        ReproducingModel.vacuum =
        ReproducingModel.heisenbergRep (coordSumEquiv _ _ j (y, 0)) ReproducingModel.vacuum := by
      ext z
      obtain ⟨x, rfl⟩ := (coordSumEquiv _ _ j).surjective z
      rw [boxProd_apply, ← coordSum_equiv hj,
        HeisenbergDatum.OrthogonalSum.heisenbergRep_equiv_vacuum (μ₁ := measure _)
          (μ₂ := measure _), HeisenbergDatum.OrthogonalSum.tmul_apply,
        ContinuousAddEquiv.symm_apply_apply, HeisenbergDatum.Representation.zero_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, h_box]
    refine h _ fun i hi ↦ ?_
    simpa [j] using coordSumEquiv_apply j (y, 0) (Sum.inr ⟨i, hi⟩)
  have h_vec : boxProd hj (polyVector _ Q) ReproducingModel.vacuum =
      polyVector ε (rename Subtype.val Q) := by
    -- `j ∘ Sum.inl` is the inclusion of `S`, by definition of `Equiv.sumCompl`.
    rw [← polyVector_one, boxProd_polyVector, map_one, mul_one]
    rfl
  simpa [h_vec] using congr($h_comp (polyVector _ Q))

/-- If `ε y = y`, the translate `ϱ(y) e` of the vacuum has the value
`exp (x* y - (|x|² + |y|²) / 2)` at `x`. -/
theorem heisenbergRep_vacuum_apply_of_signMatrix_mulVec_eq {y : ι → ℂ}
    (hy : signMatrix ε *ᵥ y = y) (x : ι → ℂ) :
    (ReproducingModel.heisenbergRep y ReproducingModel.vacuum : FockSpace ε) x =
      cexp (star x ⬝ᵥ y - (star x ⬝ᵥ x + star y ⬝ᵥ y) / 2) := by
  have h : star y ⬝ᵥ signMatrix ε *ᵥ x = star y ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← conjTranspose_signMatrix, ← star_mulVec, hy]
  rw [ReproducingModel.heisenbergRep_apply, ReproducingModel.vacuum_apply,
    gaussian_eq_exp_star_dotProduct, heisenbergDatum_apply, hy, h, ← Complex.exp_add]
  congr 1
  simp only [star_sub, sub_dotProduct, dotProduct_sub]
  ring

/-- A vector supported on the coordinates of positive sign is fixed by the matrix of the signs. -/
theorem signMatrix_mulVec_eq_of_forall_eq_zero {y : ι → ℂ} (hy : ∀ i ∉ {i | ε i = 1}, y i = 0) :
    signMatrix ε *ᵥ y = y := by
  ext i
  rw [signMatrix_eq_diagonal, mulVec_diagonal]
  by_cases hi : ε i = 1
  · simp [hi]
  · simp [hy i hi]

end TauCeti.Fock
