/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.TwoPointMoment

/-!
# Exact vector-valued cube hypercontractivity

Functions of one coordinate test hypercontractivity on every Boolean cube of positive
dimension. The uniform moment of `x + walsh {i} • y` is exactly `twoPointMoment p x y`
(`cubeNorm_norm_add_walsh_singleton_smul`), and noise
multiplies `y` by its parameter. Consequently, on every real seminormed target containing a
vector of nonzero seminorm,
contractivity from `L^p` to `L^q`, for `1 ≤ p ≤ q` and `0 ≤ ρ`, forces both `ρ ≤ 1` and
`ρ ^ 2 * (q - 1) ≤ p - 1`. The first condition is needed even when `p = q = 1`.
Complex normed spaces are covered by restriction of scalars. Neither completeness nor
measurability assumptions are needed on these finite probability spaces.

The exact criterion `cubeNorm_norm_cubeNoise_le_iff` combines this necessity with vector
hypercontractivity and Markov contraction. It includes the averaging endpoint `p = 1 < q`
and the Markov endpoint `p = q = 1`. For `q > 1` the quadratic condition already implies
`ρ ≤ 1`. The nonzero-seminorm and nonempty-coordinate assumptions exclude the cases in
which every parameter is contractive.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 6.2.2 and Theorem 6.2.3, pp. 18–21.
-/

public section

open Real

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Necessity of the hypercontractive threshold.** If vector-valued noise contracts
`L^p` into `L^q` on a cube with at least one coordinate and a target with a vector of
nonzero norm, then its nonnegative parameter satisfies the sharp two-point conditions.
In particular, at `p = 1 < q` only the averaging parameter can contract. -/
theorem le_one_and_sq_mul_sub_le_of_cubeNorm_norm_cubeNoise_le
    [Nonempty ι] [NontrivialTopology E] {p q ρ : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hρ : 0 ≤ ρ)
    (h : ∀ f : (ι → ZMod 2) → E,
      cubeNorm q (fun ε ↦ ‖cubeNoise ρ f ε‖) ≤ cubeNorm p (fun ε ↦ ‖f ε‖)) :
    ρ ≤ 1 ∧ ρ ^ 2 * (q - 1) ≤ p - 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (twoPointMoment_smul_le_iff (E := E) hp hpq hρ).1
  intro x y
  have hn : cubeNoise ρ (fun ε ↦ x + walsh {i} ε • y) =
      fun ε ↦ x + walsh {i} ε • (ρ • y) := by
    funext ε
    rw [← Pi.add_def, map_add]
    simp
  simpa only [hn, cubeNorm_norm_add_walsh_singleton_smul] using
    h (fun ε ↦ x + walsh {i} ε • y)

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
