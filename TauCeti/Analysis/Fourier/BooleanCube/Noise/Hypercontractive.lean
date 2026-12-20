/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Sharpness

/-!
# Exact vector-valued cube hypercontractivity

On a Boolean cube with at least one coordinate and a real seminormed target containing a
vector of nonzero norm, noise with nonnegative parameter `ρ` contracts the uniform `Lᵖ`
norm into `L^q` exactly when `ρ ≤ 1` and `ρ ^ 2 * (q - 1) ≤ p - 1`, for `1 ≤ p ≤ q`.
Complex targets are included by restriction of scalars, and completeness is unnecessary.

The bound on `ρ` remains essential when `p = q = 1`, where the quadratic condition alone
places no restriction on the parameter. For `q > 1` it follows from the quadratic condition.
The nonzero-seminorm and nonempty-coordinate assumptions exclude the cases in which every
parameter is contractive.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 6.2.2 and Theorem 6.2.3, pp. 18–21.
-/

public section

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exact hypercontractivity of vector-valued Boolean noise.** For `1 ≤ p ≤ q` and
`0 ≤ ρ`, contractivity from the uniform `Lᵖ` norm to `L^q` is equivalent to the two sharp
parameter conditions. This includes the averaging endpoint `p = 1 < q` and the Markov
endpoint `p = q = 1`. The target need only contain a vector of nonzero seminorm. -/
theorem cubeNorm_norm_cubeNoise_le_iff [Nonempty ι] [NontrivialTopology E]
    {p q ρ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hρ : 0 ≤ ρ) :
    (∀ f : (ι → ZMod 2) → E,
      cubeNorm q (fun ε ↦ ‖cubeNoise ρ f ε‖) ≤ cubeNorm p (fun ε ↦ ‖f ε‖)) ↔
      ρ ≤ 1 ∧ ρ ^ 2 * (q - 1) ≤ p - 1 := by
  refine ⟨le_one_and_sq_mul_sub_le_of_cubeNorm_norm_cubeNoise_le hp hpq hρ, ?_⟩
  rintro ⟨hρ₁, hthreshold⟩ f
  rcases (hp.trans hpq).eq_or_lt with hq | hq
  · have hp₁ : p = 1 := le_antisymm (hpq.trans hq.ge) hp
    rw [← hq, hp₁]
    exact cubeNorm_norm_cubeNoise_le (abs_le.2 ⟨by linarith, hρ₁⟩) le_rfl f
  · exact cubeNorm_norm_cubeNoise_le_of_sq_mul_le hpq hq hthreshold f

end TauCeti
