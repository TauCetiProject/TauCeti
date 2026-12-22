/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.LpSeminorm.AddHaar

/-!
# The trivial family and the decay rate `σ = 0`

The abstract Strichartz theorem (`TauCeti.exists_enorm_integral_adjoint_le_of_dispersive`) concerns
families `U(t) : H → L²(X, μ)` with the energy estimate `‖U(t)‖ ≤ M` and the dispersive estimate
`‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁`, at the `σ`-admissible pairs `(q, r)`:
`2 ≤ q ≤ ∞` and `1 / q + σ / r = σ / 2`. It assumes `σ > 0`. This file records what happens at
`σ = 0` for the trivial family `U(t) = I` on `L²(E, μ)`, with `μ` an additive Haar measure on a
nontrivial finite-dimensional real normed space `E`, for instance Lebesgue measure on `ℝᵈ`,
`d ≥ 1`.

* **Admissibility.** At `σ = 0` the admissibility equation reads `1 / q = 0`, so it holds exactly
  when `q = ∞`, whatever `r` is (`TauCeti.toReal_inv_add_zero_mul_eq_zero_div_two_iff`). Every pair
  `(∞, r)` is admissible in exponent, and the equation does not single out the energy pair
  `(∞, 2)`. For `σ > 0` it does: `q = ∞` forces `r = 2`.
* **The energy pair.** The trivial family has the energy estimate with `M = 1`, and its
  homogeneous estimate at `(∞, 2)` is the identity `‖U(·) f‖_{L^∞_t L²_x} = ‖f‖₂`
  (`MeasureTheory.Lp.eLpNorm_top_eLpNorm_one_apply`).
* **No other pair.** The homogeneous estimate `‖U(·) f‖_{L^∞_t L^r_x} ≤ C ‖f‖₂` holds for some
  constant `C` if and only if `r = 2`
  (`TauCeti.exists_eLpNorm_top_eLpNorm_one_apply_le_iff`). The family is `L²`-valued, so a bound
  into `L^∞_t L^r_x` would be an inequality `‖f‖_r ≤ C ‖f‖₂` on `L²(E, μ)`, and there is none for
  `r ≠ 2`.
* **No dispersive estimate.** The trivial family does not satisfy the dispersive estimate with
  `σ = 0`, `‖g‖_∞ ≤ A ‖g‖₁`, for any `A`
  (`TauCeti.not_exists_eLpNorm_one_apply_adjoint_one_apply_top_le`). So it is not a family to which
  the abstract theorem would apply if `σ = 0` were allowed: its time pairings `U(s) U(t)* = I` are
  bounded on `L²`, with decay rate `0`, but not from `L¹` to `L^∞`.

The last two statements come from the fact that on `(E, μ)` no two `Lᵖ` norms are comparable:
for exponents `p ≠ r` with `r ≠ 0`, no inequality `‖f‖_r ≤ C ‖f‖_p` holds for all `f` in `L²(E, μ)`
(`MeasureTheory.Measure.not_exists_eLpNorm_le_mul_eLpNorm`), as indicators of small or large balls
show.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal NNReal InnerProduct

namespace MeasureTheory.Lp

/-- **The energy pair for the trivial family.** For the constant family `U(t) = I` on
`L²(X, μ)`, the homogeneous Strichartz norm at the energy pair `(∞, 2)` is the identity
`‖U(·) f‖_{L^∞_t L²_x} = ‖f‖₂`. -/
theorem eLpNorm_top_eLpNorm_one_apply {X : Type*} {_ : MeasurableSpace X} {μ : Measure X}
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun _ : ℝ ↦ eLpNorm ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) f) 2 μ) ∞ volume = ‖f‖ₑ := by
  rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne volume)]
  simp [Lp.eNorm_def]

end MeasureTheory.Lp

namespace TauCeti

/-- **Admissibility at the decay rate `σ = 0`.** The `σ`-admissibility equation
`1 / q + σ / r = σ / 2` of `TauCeti.exists_enorm_integral_adjoint_le_of_dispersive` reads
`1 / q = 0` at `σ = 0`: for `q ≠ 0` it holds exactly when `q = ∞`, for every `r`. So every pair
`(∞, r)` is admissible in exponent at `σ = 0`, not only the energy pair `(∞, 2)`. -/
theorem toReal_inv_add_zero_mul_eq_zero_div_two_iff {q r : ℝ≥0∞} (hq : q ≠ 0) :
    (q⁻¹).toReal + 0 * (r⁻¹).toReal = 0 / 2 ↔ q = ∞ := by
  simp [ENNReal.toReal_eq_zero_iff, hq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The trivial family has no Strichartz estimate beyond the energy pair.** Let `μ` be an
additive Haar measure on a nontrivial finite-dimensional real normed space, for instance Lebesgue
measure on `ℝᵈ`, `d ≥ 1`, and let `r ≠ 0`. The constant family `U(t) = I` on `L²(μ)` satisfies the
homogeneous estimate `‖U(·) f‖_{L^∞_t L^r_x} ≤ C ‖f‖₂` for some constant `C` if and only if
`r = 2`; at `r = 2` it holds with `C = 1`, as an equality
(`MeasureTheory.Lp.eLpNorm_top_eLpNorm_one_apply`). -/
theorem exists_eLpNorm_top_eLpNorm_one_apply_le_iff {r : ℝ≥0∞} (hr : r ≠ 0) :
    (∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μ,
      eLpNorm (fun _ : ℝ ↦ eLpNorm ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) f) r μ) ∞ volume ≤
        C * ‖f‖ₑ) ↔ r = 2 := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, ?_⟩
  · by_contra hr₂
    refine Measure.not_exists_eLpNorm_le_mul_eLpNorm (F := ℂ) μ 2 hr (Ne.symm hr₂)
      ⟨C, fun f ↦ ?_⟩
    have h := hC f
    rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne volume)] at h
    simpa [Lp.eNorm_def] using h
  · rintro rfl
    exact ⟨1, fun f ↦ by rw [Lp.eLpNorm_top_eLpNorm_one_apply, ENNReal.coe_one, one_mul]⟩

/-- **The trivial family has no dispersive estimate.** Let `μ` be an additive Haar measure on a
nontrivial finite-dimensional real normed space. The constant family `U(t) = I` on `L²(μ)` does not
satisfy the dispersive estimate `‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` of
`TauCeti.exists_enorm_integral_adjoint_le_of_dispersive` with the decay rate `σ = 0`, for any
constant `A`: its time pairings `U(s) U(t)* = I` are not bounded from `L¹` to `L^∞`. -/
theorem not_exists_eLpNorm_one_apply_adjoint_one_apply_top_le :
    ¬ ∃ A : ℝ≥0, ∀ s t : ℝ, s ≠ t → ∀ g : Lp ℂ 2 μ,
      eLpNorm ((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (((1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)†) g)) ∞ μ ≤
        A * ‖s - t‖ₑ ^ (-(0 : ℝ)) * eLpNorm g 1 μ := by
  rintro ⟨A, hA⟩
  refine Measure.not_exists_eLpNorm_le_mul_eLpNorm (F := ℂ) μ 2 ENNReal.top_ne_zero
    ENNReal.one_ne_top ⟨A, fun g ↦ ?_⟩
  simpa [ContinuousLinearMap.adjoint_one] using hA 0 1 zero_ne_one g

end TauCeti
