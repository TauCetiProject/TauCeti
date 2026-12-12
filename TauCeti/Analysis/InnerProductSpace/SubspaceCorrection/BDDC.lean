/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Adjoint.LeftInverse
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# BDDC averaging bounds

For balancing domain decomposition by constraints (BDDC), the assembled interface space `H`
embeds isometrically into the partially assembled space `W` in the respective energy inner
products. The averaging map `E : W →L[ℝ] H` returns the original vector on the embedded space,
and `E ∘L E.adjoint` represents the preconditioned interface operator in these inner products.
We bound its quadratic form and real spectrum from a pointwise norm bound on `E`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (7.8.9)–(7.8.11) and the proof of Lemma 7.8.13, pp. 207–208.
* B. J. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC/blob/609a366/NASC/Multilevel.lean),
  `NASC.bddc_averaging_spectral_bounds`, which formalizes the quadratic-form bounds with a
  logarithmic averaging constant.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- If the averaging map `E` between real Hilbert spaces is a left inverse of the linear
isometry `J` and `‖E w‖ ≤ c * ‖w‖` for every `w`, then the quadratic form of `E ∘L E.adjoint`
at `u` lies between `‖u‖²` and `c² * ‖u‖²`. -/
theorem bddc_averaging_spectral_bounds (E : W →L[ℝ] H) (J : H →ₗᵢ[ℝ] W)
    (hJ : Function.LeftInverse E J) {c : ℝ} (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) (u : H) :
    ‖u‖ ^ 2 ≤ ⟪E (E.adjoint u), u⟫_ℝ ∧
      ⟪E (E.adjoint u), u⟫_ℝ ≤ c ^ 2 * ‖u‖ ^ 2 := by
  rw [← E.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖E‖ ≤ |c| :=
    E.opNorm_le_bound (abs_nonneg c) fun w ↦
      (hE w).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg w))
  have hadjoint : ‖E.adjoint‖ ≤ |c| := (adjoint.norm_map E).trans_le hnorm
  have hlower : ‖u‖ ≤ ‖E.adjoint u‖ := calc
    ‖u‖ ≤ ‖J.toContinuousLinearMap‖ * ‖E.adjoint u‖ :=
      J.toContinuousLinearMap.norm_le_mul_norm_adjoint_apply_of_leftInverse hJ u
    _ ≤ 1 * ‖E.adjoint u‖ :=
      mul_le_mul_of_nonneg_right J.norm_toContinuousLinearMap_le (norm_nonneg _)
    _ = ‖E.adjoint u‖ := one_mul _
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hlower 2, ?_⟩
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (E.adjoint.le_of_opNorm_le hadjoint u) 2

/-- If the averaging map `E` between real Hilbert spaces is a left inverse of the linear
isometry `J` and `‖E w‖ ≤ c * ‖w‖` for every `w`, then the real spectrum of `E ∘L E.adjoint`
lies in `[1, c²]`. -/
theorem spectrum_bddc_averaging_subset (E : W →L[ℝ] H) (J : H →ₗᵢ[ℝ] W)
    (hJ : Function.LeftInverse E J) {c : ℝ} (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) :
    spectrum ℝ (E ∘L E.adjoint) ⊆ Set.Icc 1 (c ^ 2) := by
  have h := bddc_averaging_spectral_bounds E J hJ hE
  have hlower := spectrum_subset_Ici_of_forall_mul_norm_sq_le_inner (E ∘L E.adjoint)
    (a := 1) fun u ↦ by simpa only [one_mul, comp_apply] using (h u).1
  have hupper := spectrum_subset_Iic_of_forall_inner_le_mul_norm_sq (E ∘L E.adjoint)
    fun u ↦ by simpa only [comp_apply] using (h u).2
  exact fun _ hz ↦ ⟨hlower hz, hupper hz⟩

end TauCeti
