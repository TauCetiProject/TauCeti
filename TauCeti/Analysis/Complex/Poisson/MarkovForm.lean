/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Energy
public import TauCeti.Analysis.Complex.Poisson.Generator
import TauCeti.Analysis.Fourier.AddCircle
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
theorem mul_tsum_natAbs_mul_sq_fourierCoeff_rpow_le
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
  have hleft := v.tendsto_integral_sub_poissonDilation_div_mul_real hvF (v.integrable _)
  -- For the real function `v`, the coefficient at `-n` is the conjugate of the one at `n`.
  have henergy : (∑' n : ℤ, (n.natAbs : ℂ) *
      AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n *
      AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) (-n)).re =
      ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
    rw [← Complex.ofReal_re (∑' n : ℤ, _), Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hneg := fourierCoeff_star (fun x ↦ (v x : ℂ)) (-n)
    simp only [RCLike.star_def, Complex.conj_ofReal, neg_neg] at hneg
    rw [hneg, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [henergy] at hleft
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      4 * (q - 1) * (∫ x, (t⁻¹ * (v x - poissonDilation (Real.exp (-t)) v x)) * v x
        ∂AddCircle.haarAddCircle) ≤
      q ^ 2 * (∫ x, (t⁻¹ * (u x - poissonDilation (Real.exp (-t)) u x)) *
        u x ^ (q - 1) ∂AddCircle.haarAddCircle) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h := mul_integral_rpow_sub_poissonDilation_le (Real.exp_pos (-t)).le
      (Real.exp_le_one_iff.mpr (by linarith)) u.continuous hu hq
    -- Scale the difference-kernel inequality by the positive factor `q² / t`.
    have h := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q ^ 2 * t⁻¹)
    have hq0 : q ≠ 0 := by positivity
    have hswap (f g : UnitAddCircle → ℝ) : ∫ x, (t⁻¹ * f x) * g x ∂AddCircle.haarAddCircle =
        t⁻¹ * ∫ x, g x * f x ∂AddCircle.haarAddCircle := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    dsimp only [v, coe_mk]
    simp only [hswap]
    refine Eq.trans_le ?_ (h.trans_eq (mul_assoc _ _ _))
    field_simp
  exact le_of_tendsto_of_tendsto (hleft.const_mul _) (hright.const_mul _) hineq

end ContinuousMap
