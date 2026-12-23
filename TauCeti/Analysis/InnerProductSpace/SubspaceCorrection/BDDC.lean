/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Adjoint.LeftInverse
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# BDDC averaging bounds

For balancing domain decomposition by constraints (BDDC), the assembled interface space `H`
embeds isometrically into the partially assembled space `W` in the respective energy inner
products. The averaging map `E : W →L[ℝ] H` returns the original vector on the embedded space,
and `E ∘L E.adjoint` represents the preconditioned interface operator in these inner products.
The bounds use only that the inclusion is a contractive right inverse and hold on real and complex
Hilbert spaces.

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

variable {𝕜 H W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- If the averaging map `E` between Hilbert spaces has a contractive right inverse `J` and
`‖E w‖ ≤ c * ‖w‖` for every `w`, then the real part of the quadratic form of `E ∘L E.adjoint`
at `u` lies between `‖u‖²` and `c² * ‖u‖²`. -/
theorem bddc_averaging_spectral_bounds (E : W →L[𝕜] H) (J : H →L[𝕜] W)
    (hJ : Function.LeftInverse E J) (hJnorm : ‖J‖ ≤ 1) {c : ℝ}
    (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) (u : H) :
    ‖u‖ ^ 2 ≤ RCLike.re ⟪E (E.adjoint u), u⟫_𝕜 ∧
      RCLike.re ⟪E (E.adjoint u), u⟫_𝕜 ≤ c ^ 2 * ‖u‖ ^ 2 := by
  rw [← E.adjoint_inner_right, inner_self_eq_norm_sq]
  have hnorm : ‖E‖ ≤ |c| :=
    E.opNorm_le_bound (abs_nonneg c) fun w ↦
      (hE w).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg w))
  have hadjoint : ‖E.adjoint‖ ≤ |c| := (adjoint.norm_map E).trans_le hnorm
  have hlower : ‖u‖ ≤ ‖E.adjoint u‖ := calc
    ‖u‖ ≤ ‖J‖ * ‖E.adjoint u‖ := J.norm_le_mul_norm_adjoint_apply_of_leftInverse hJ u
    _ ≤ 1 * ‖E.adjoint u‖ := mul_le_mul_of_nonneg_right hJnorm (norm_nonneg _)
    _ = ‖E.adjoint u‖ := one_mul _
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hlower 2, ?_⟩
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (E.adjoint.le_of_opNorm_le hadjoint u) 2

/-- If the averaging map `E` between Hilbert spaces has a contractive right inverse `J` and
`‖E w‖ ≤ c * ‖w‖` for every `w`, then the real spectrum of `E ∘L E.adjoint`
lies in `[1, c²]`. -/
theorem spectrum_bddc_averaging_subset
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (E : W →L[𝕜] H) (J : H →L[𝕜] W)
    (hJ : Function.LeftInverse E J) (hJnorm : ‖J‖ ≤ 1) {c : ℝ}
    (hE : ∀ w, ‖E w‖ ≤ c * ‖w‖) :
    spectrum ℝ (E ∘L E.adjoint) ⊆ Set.Icc 1 (c ^ 2) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  rw [← spectrum_restrictScalars]
  have h := bddc_averaging_spectral_bounds E J hJ hJnorm hE
  have hlower := ((E ∘L E.adjoint).restrictScalars ℝ).spectrum_subset_le_re_of_le_re_inner
    (a := 1) fun u ↦ by
      simpa only [one_mul, RCLike.re_to_real, real_inner_eq_re_inner 𝕜, coe_restrictScalars',
        comp_apply] using (h u).1
  have hupper := ((E ∘L E.adjoint).restrictScalars ℝ).spectrum_subset_re_le_of_re_inner_le
    fun u ↦ by
      simpa only [RCLike.re_to_real, real_inner_eq_re_inner 𝕜, coe_restrictScalars',
        comp_apply] using (h u).2
  exact fun _ hz ↦ by
    simpa only [Set.mem_Icc, Set.mem_ofPred_eq, RCLike.re_to_real] using
      And.intro (hlower hz) (hupper hz)

end TauCeti
