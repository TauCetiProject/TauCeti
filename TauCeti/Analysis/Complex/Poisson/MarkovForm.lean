/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Energy
public import TauCeti.Analysis.Complex.Poisson.Generator
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Markov form inequality for the Poisson generator

The positive Poisson generator has Fourier symbol `|n|`. For a nonnegative continuous
function `u` and `q ≥ 1`, `4 * (q - 1)` times its quadratic form at `u ^ (q / 2)`
is at most `q²` times the pairing of the generator of `u` with `u ^ (q - 1)`.
The theorem expresses both pairings by Fourier coefficients. Absolute summability
with one frequency weight for `u` and `u ^ (q / 2)` suffices, so the powers need not
be trigonometric polynomials. This is the energy estimate used to turn a logarithmic
Sobolev inequality into hypercontractivity.

The argument passes the difference-kernel inequality
`mul_integral_rpow_sub_poissonDilation_le` to the generator limit.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
* N. Th. Varopoulos, *Hardy–Littlewood theory for semigroups*, J. Funct. Anal.
  **63** (1985), 240–260.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace ContinuousMap

open TauCeti

/-- **The Markov form inequality for the Poisson generator.** For nonnegative `u`
and `q ≥ 1`, `4 (q - 1)` times the Fourier energy of `u ^ (q / 2)` is at most
`q²` times the Fourier pairing of the generator of `u` with `u ^ (q - 1)`.
One frequency weight of absolute Fourier summability for `u` and `u ^ (q / 2)`
is sufficient; no finite Fourier support is assumed. -/
theorem mul_tsum_fourier_energy_rpow_le
    (u : C(UnitAddCircle, ℝ)) (hu : ∀ x, 0 ≤ u x) {q : ℝ} (hq : 1 ≤ q)
    (huF : Summable (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ (u x : ℂ)) n‖))
    (hvF : Summable (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ ((u x ^ (q / 2) : ℝ) : ℂ)) n‖)) :
    4 * (q - 1) * (∑' n : ℤ, (n.natAbs : ℝ) *
      ‖AddCircle.fourierCoeff (fun x ↦ ((u x ^ (q / 2) : ℝ) : ℂ)) n‖ ^ 2) ≤
      q ^ 2 * (∑' n : ℤ, (n.natAbs : ℂ) *
        AddCircle.fourierCoeff (fun x ↦ (u x : ℂ)) n *
        AddCircle.fourierCoeff (fun x ↦ ((u x ^ (q - 1) : ℝ) : ℂ)) (-n)).re := by
  let v : C(UnitAddCircle, ℝ) :=
    ⟨fun x ↦ u x ^ (q / 2), u.continuous.rpow_const (fun _ ↦ Or.inr (by positivity))⟩
  have hw : Continuous (fun x ↦ u x ^ (q - 1)) :=
    u.continuous.rpow_const (fun _ ↦ Or.inr (by linarith))
  have hright := u.tendsto_integral_sub_poissonDilation_div_mul_real huF
    hw.integrable_of_compactSpace
  let V : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (v x : ℂ), v.continuous.ofReal⟩
  have hleft := V.tendsto_integral_sub_poissonDilation_div_mul_conj hvF
  have hcomm (t : ℝ) (ht : 0 < t) :
      poissonDilation (Real.exp (-t)) V = fun x ↦ ((poissonDilation (Real.exp (-t)) v x : ℝ) : ℂ) :=
    Complex.ofRealCLM.poissonDilation_comp (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) (v.integrable _)
  dsimp only [V, coe_mk] at hcomm
  have hleft' : Tendsto (fun t : ℝ ↦ ∫ x,
      (t⁻¹ * (v x - poissonDilation (Real.exp (-t)) v x)) * v x
      ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff V n‖ ^ 2)) := by
    apply (Complex.continuous_re.tendsto _ |>.comp hleft).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, hcomm t ht, V, coe_mk, RCLike.star_def,
      Complex.conj_ofReal, Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      integral_complex_ofReal, Complex.ofReal_re]
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      4 * (q - 1) * (∫ x, (t⁻¹ * (v x - poissonDilation (Real.exp (-t)) v x)) * v x
        ∂AddCircle.haarAddCircle) ≤
      q ^ 2 * (∫ x, (t⁻¹ * (u x - poissonDilation (Real.exp (-t)) u x)) *
        u x ^ (q - 1) ∂AddCircle.haarAddCircle) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have h := mul_integral_rpow_sub_poissonDilation_le (Real.exp_pos (-t)).le
      (Real.exp_le_one_iff.mpr (by linarith)) u.continuous hu hq
    have hq0 : 0 < q := by linarith
    -- Scale the difference-kernel inequality by the positive factor `q² / t`.
    have h := mul_le_mul_of_nonneg_left h
      (mul_nonneg (sq_nonneg q) (inv_nonneg.mpr ht0.le))
    simp only [mul_assoc, integral_const_mul]
    dsimp only [v, coe_mk]
    convert h using 1 <;> field_simp [ne_of_gt hq0]
    congr 1
    funext x
    exact mul_comm _ _
  exact le_of_tendsto_of_tendsto (hleft'.const_mul _) (hright.const_mul _) hineq

end ContinuousMap
