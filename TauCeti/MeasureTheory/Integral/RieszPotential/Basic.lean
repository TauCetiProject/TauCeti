/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Integral.NormRpow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Riesz potentials

Let `E` be a real normed space of finite dimension `n ≥ 1` with an additive Haar measure `μ`, and
let `ω = μ(B(0, 1))`. The **Riesz kernel** of order `α ∈ (0, n)` is `‖x - y‖ ^ (α - n)`, and the
Riesz potential of a function is its integral against this kernel. This file proves the two kinds
of `Lᵖ`-`L^q` estimates for Riesz potentials: the non-sharp ones on a set of finite measure, and
the Hardy–Littlewood–Sobolev inequality on the whole space, at the exponent `q` forced by scaling.
The constant there is only shown to exist; its best value is not computed.

## Riesz potentials on sets of finite measure

Let `Ω ⊆ E` be measurable. For `0 < κ ≤ 1` consider the potential

`V f (x) = ∫_Ω ‖x - y‖ ^ (n (κ - 1)) f(y) dy`,

whose kernel is the Riesz kernel of order `n κ`. Its two main estimates are those of
Gilbarg–Trudinger, Lemma 7.12, which drive the Sobolev embeddings in the potential-theoretic
approach:

* the kernel integral `∫_Ω ‖x - y‖ ^ (n (κ - 1)) dy` is at most `κ⁻¹ ω ^ (1 - κ) μ(Ω) ^ κ`,
  uniformly in `x`;
* for `1 ≤ p ≤ q < ∞` with `δ = 1/p - 1/q < κ`, the potential maps `Lᵖ(Ω)` to `L^q(Ω)`:
  `‖V f‖_q ≤ ((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) μ(Ω) ^ (κ - δ) ‖f‖_p`.

The kernel bound follows from a rearrangement inequality, valid in any metric measure space: a
radially nonincreasing function of `dist x y` integrates over `Ω` to at most its integral over a
closed ball about `x` of no smaller measure. The `Lᵖ`-`L^q` bound is then Young's inequality for
integral kernels (`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`), applied to the
kernel raised to the power `r = 1 / (1 - δ)`, which is again a Riesz kernel, of order
`n (κ - δ) / (1 - δ)`.

The case `κ = 1/n`, `p = n`, where the kernel is `‖x - y‖ ^ (1 - n)` and the bound holds for
every finite `q ≥ n` with a constant of order `q ^ (1 - 1/n)`, is the input to the borderline
Sobolev embedding of `W^{1,n}_0(Ω)`.

## The Hardy–Littlewood–Sobolev inequality

On the whole space, the **Riesz potential** of order `α` of a function `f` is

`I_α f (x) = ∫ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)`,

the convolution of `‖f‖` with the locally integrable kernel `‖·‖ ^ (α - n)`
(`TauCeti.rieszPotential`). It is taken in `ℝ≥0∞`, so it is defined for every `f` without any
integrability hypothesis, and it dominates the potential of `f` itself for vector-valued `f`.
No normalising constant is included.

The **Hardy–Littlewood–Sobolev inequality** (`TauCeti.exists_eLpNorm_rieszPotential_le`) says that
`I_α` is bounded from `Lᵖ` to `L^q` whenever `1 < p` and `1 / q = 1 / p - α / n`:

`‖I_α f‖_q ≤ C ‖f‖_p`,

with `C` depending only on `μ`, `α` and `p`. Since `q ∈ ℝ≥0` and `0⁻¹ = 0`, the relation also
admits `q = 0`, the case `α p = n`, and there the bound is degenerate. The exponent-zero seminorm
`eLpNorm g 0` vanishes when `g` is almost everywhere strongly measurable. If `‖f‖_p < ∞`, then `f`
is almost everywhere strongly measurable, hence so is `I_α f`, and the left side vanishes. If
`‖f‖_p = ∞`, the bound is trivial. It has content only for `q ≠ 0`, that is, `α p < n`.

This is the endpoint `δ = κ` excluded on sets of finite measure above, and the exponent `q` is
forced by scaling. It is the fractional integration theorem behind the non-endpoint Strichartz
estimates, where it is applied in the time variable, and behind the Sobolev embedding of the
Bessel-potential spaces.

The proof is Hedberg's. Split the integral defining `I_α f (x)` into dyadic shells
`r ≤ ‖x - y‖ < 2 r` with `r = R 2ᵏ`, `k ∈ ℤ`. On a shell the kernel is at most `r ^ (α - n)`
and the shell lies in the ball `B(x, 2 r)`. For the shells inside `B(x, R)` the integral of `‖f‖`
over that ball is at most `μ (B(x, 2 r)) M f (x)`, where `M` is the Hardy–Littlewood maximal
function. Since `α > 0` these shells sum to at most a multiple of `R ^ α M f (x)`. For the shells
outside `B(x, R)` Hölder's inequality bounds the same integral by
`μ (B(x, 2 r)) ^ (1 - 1 / p) ‖f‖_p`. Since `α < n / p` these shells sum to at most a multiple of
`R ^ (α - n / p) ‖f‖_p`. Choosing the radius `R` that balances the two terms gives **Hedberg's
inequality** (`TauCeti.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow`)

`I_α f (x) ≤ C (M f (x)) ^ (1 - θ) ‖f‖_p ^ θ`, where `θ = α p / n`,

valid for `1 ≤ p < n / α`. Since `(1 - θ) q = p`, the strong-type `(p, p)` maximal inequality
`TauCeti.eLpNorm_maximalFunction_le` turns this pointwise bound into the
Hardy–Littlewood–Sobolev inequality when `p > 1`. The strong-type bound fails at `p = 1`.

## Main declarations

* `TauCeti.setLIntegral_le_setLIntegral_closedBall_of_antitone`: balls maximise the integrals of
  radially nonincreasing kernels among sets of no larger measure.
* `TauCeti.setLIntegral_enorm_sub_rpow_le`: the kernel bound.
* `TauCeti.exists_setLAverage_enorm_sub_rpow_le_ofReal_mul`: for `0 < α < n`, the ball
  means of the Riesz kernel are bounded by a fixed constant times its value at the centre.
* `TauCeti.setLIntegral_enorm_sub_rpow_le_finrank`: the same bound for the kernel of exponent
  `1 - n`, in terms of the dimension `n`.
* `TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le`: the `Lᵖ`-`L^q` bound for the potential on
  a set of finite measure.
* `TauCeti.rieszPotential`: the Riesz potential `I_α f` of order `α` on the whole space.
* `TauCeti.rieszPotential_zero`, `TauCeti.rieszPotential_add_le`,
  `TauCeti.rieszPotential_const_smul`: `I_α` is sublinear.
* `TauCeti.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow`: Hedberg's
  inequality.
* `TauCeti.exists_eLpNorm_rieszPotential_le`: the Hardy–Littlewood–Sobolev inequality.
* `TauCeti.exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le`: its bilinear form,
  `∫∫ a(x) ‖x - y‖ ^ (α - n) b(y) dμ(y) dμ(x) ≤ C ‖a‖_{q'} ‖b‖_p`.
* `TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential`,
  `TauCeti.exists_eLpNorm_integral_norm_sub_rpow_smul_le`: the potential of a vector-valued `f`
  is dominated by `I_α f`, so it satisfies the Hardy–Littlewood–Sobolev inequality too.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.12.
* L. I. Hedberg, *On certain convolution inequalities*, Proc. Amer. Math. Soc. **36** (1972),
  505–510.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §1.2, Theorem 1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Theorem 1.2.3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

section Rearrangement

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Balls maximise integrals of radially nonincreasing kernels.** If `f` is antitone and the
measurable set `Ω` has measure at most that of the closed ball `closedBall x R`, then
`∫_Ω f (dist x y) dy ≤ ∫_{closedBall x R} f (dist x y) dy`. -/
theorem setLIntegral_le_setLIntegral_closedBall_of_antitone {f : ℝ → ℝ≥0∞} (hf : Antitone f)
    {Ω : Set X} (hΩ : MeasurableSet Ω) (x : X) {R : ℝ}
    (hΩR : μ Ω ≤ μ (closedBall x R)) :
    ∫⁻ y in Ω, f (dist x y) ∂μ ≤ ∫⁻ y in closedBall x R, f (dist x y) ∂μ := by
  set B := closedBall x R
  have hB : MeasurableSet B := measurableSet_closedBall
  -- Off `B` the kernel is at most `f R`, and on `B` it is at least `f R`.
  have hout : ∫⁻ y in Ω \ B, f (dist x y) ∂μ ≤ f R * μ (Ω \ B) := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.2)
      (ae_restrict_of_forall_mem hB.compl fun y hy => hf ?_))
    exact (not_le.1 fun h => hy (mem_closedBall'.2 h)).le
  have hin : f R * μ (B \ Ω) ≤ ∫⁻ y in B \ Ω, f (dist x y) ∂μ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset sdiff_subset
      (ae_restrict_of_forall_mem hB fun y hy => hf (mem_closedBall'.1 hy)))
  -- The kernel is at least `f R` on `B`, so if `B` has infinite measure and `f R ≠ 0`, the
  -- integral over `B` is infinite.
  have hB' : f R * μ B ≤ ∫⁻ y in B, f (dist x y) ∂μ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hB fun y hy => hf (mem_closedBall'.1 hy))
  by_cases hR : μ B = ∞
  · by_cases h0 : f R = 0
    · -- Off `B` the kernel vanishes, so the integral over `Ω` is that over `Ω ∩ B ⊆ B`.
      calc ∫⁻ y in Ω, f (dist x y) ∂μ
          = ∫⁻ y in Ω ∩ B, f (dist x y) ∂μ + ∫⁻ y in Ω \ B, f (dist x y) ∂μ :=
            (lintegral_inter_add_sdiff _ Ω hB).symm
        _ ≤ ∫⁻ y in B, f (dist x y) ∂μ + 0 := by
            refine add_le_add (lintegral_mono_set inter_subset_right) ?_
            simpa [h0] using hout
        _ = _ := add_zero _
    · rw [hR, ENNReal.mul_top h0] at hB'
      exact le_top.trans hB'
  -- The part of `Ω` outside `B` is no larger than the part of `B` outside `Ω`.
  have hmeas : μ (Ω \ B) ≤ μ (B \ Ω) := by
    have h₁ := measure_inter_add_sdiff (μ := μ) Ω hB
    have h₂ := measure_inter_add_sdiff (μ := μ) B hΩ
    rw [inter_comm] at h₂
    have hfin : μ (Ω ∩ B) ≠ ∞ := ne_top_of_le_ne_top hR (measure_mono inter_subset_right)
    exact (ENNReal.add_le_add_iff_left hfin).1 (h₁.trans_le (hΩR.trans h₂.ge))
  calc
    ∫⁻ y in Ω, f (dist x y) ∂μ
        = ∫⁻ y in Ω ∩ B, f (dist x y) ∂μ + ∫⁻ y in Ω \ B, f (dist x y) ∂μ :=
      (lintegral_inter_add_sdiff _ Ω hB).symm
    _ ≤ ∫⁻ y in B ∩ Ω, f (dist x y) ∂μ + ∫⁻ y in B \ Ω, f (dist x y) ∂μ := by
      refine add_le_add (le_of_eq (by rw [inter_comm])) ?_
      exact hout.trans ((by gcongr : f R * μ (Ω \ B) ≤ f R * μ (B \ Ω)).trans hin)
    _ = ∫⁻ y in B, f (dist x y) ∂μ := lintegral_inter_add_sdiff _ B hΩ

end Rearrangement

section FiniteMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E}

/-- **The kernel bound for Riesz potentials.** For `0 < κ ≤ 1`, a measurable `Ω` and any pole
`x`, `∫_Ω ‖x - y‖ ^ (n (κ - 1)) dy ≤ κ⁻¹ ω ^ (1 - κ) μ(Ω) ^ κ`, where `n` is the dimension and
`ω = μ(B(0, 1))`. Equality holds when `Ω` is a ball about `x` in positive dimension, and
in dimension zero when `κ = 1`. -/
theorem setLIntegral_enorm_sub_rpow_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hΩ : MeasurableSet Ω) (x : E) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) * (κ - 1)) ∂μ ≤
      ENNReal.ofReal (κ⁻¹ * μ.real (ball 0 1) ^ (1 - κ)) * μ Ω ^ κ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the kernel is `1` and `Ω` is empty or the whole space.
    have hball : ball (0 : E) 1 = univ := eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y 0]; exact mem_ball_self one_pos
    have hω : 0 < μ.real (ball (0 : E) 1) := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
      measure_ball_lt_top.ne
    have huniv : μ univ = ENNReal.ofReal (μ.real (ball (0 : E) 1)) := by
      rw [← hball, ofReal_measureReal measure_ball_lt_top.ne]
    have hreal : μ.real (ball (0 : E) 1) ≤
        κ⁻¹ * μ.real (ball (0 : E) 1) ^ (1 - κ) * μ.real (ball (0 : E) 1) ^ κ := by
      rw [mul_assoc, ← Real.rpow_add hω, sub_add_cancel, Real.rpow_one]
      exact le_mul_of_one_le_left hω.le ((one_le_inv₀ hκ).2 hκ1)
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
    simp_rw [ENNReal.rpow_zero]
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne, setLIntegral_univ, lintegral_const, one_mul, huniv,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hκ.le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos
  set ω := μ.real (ball (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne
  rcases eq_or_ne (μ Ω) ∞ with hΩt | hΩt
  · rw [hΩt, ENNReal.top_rpow_of_pos hκ, ENNReal.mul_top (by positivity)]
    exact le_top
  -- The closed ball about `x` with the same measure as `Ω`.
  set R := (μ.real Ω / ω) ^ (n : ℝ)⁻¹
  have hR : 0 ≤ R := by positivity
  have hRn : R ^ n = μ.real Ω / ω := Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne'
  have hball : μ (closedBall x R) = μ Ω := by
    rw [Measure.addHaar_closedBall μ x hR, hRn, ← ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hω.ne', ofReal_measureReal hΩt]
  -- The kernel is a nonincreasing function of the distance to the pole.
  have hanti : Antitone fun t : ℝ => ENNReal.ofReal t ^ ((n : ℝ) * (κ - 1)) := by
    intro s t hst
    have hexp : (n : ℝ) * (κ - 1) = -((n : ℝ) * (1 - κ)) := by ring
    dsimp only
    rw [hexp, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hst)
      (mul_nonneg hn.le (by linarith)))
  have hkernel : ∀ y, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) =
      ENNReal.ofReal (dist x y) ^ ((n : ℝ) * (κ - 1)) := fun y => by
    rw [dist_eq_norm, ofReal_norm]
  calc
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) ∂μ
        ≤ ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) ∂μ := by
      simp_rw [hkernel]
      exact setLIntegral_le_setLIntegral_closedBall_of_antitone hanti hΩ x hball.ge
    _ = ENNReal.ofReal (n * ω * (R ^ ((n : ℝ) + n * (κ - 1)) / (n + n * (κ - 1)))) :=
      setLIntegral_closedBall_enorm_sub_rpow (by nlinarith) hR x
    _ = ENNReal.ofReal (κ⁻¹ * ω ^ (1 - κ)) * μ Ω ^ κ := by
      have hpow : R ^ ((n : ℝ) + n * (κ - 1)) = (μ.real Ω / ω) ^ κ := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        field_simp
        ring
      have hω' : ω ^ (1 - κ) = ω / ω ^ κ := by rw [Real.rpow_sub hω, Real.rpow_one]
      rw [hpow, Real.div_rpow measureReal_nonneg hω.le, ← ofReal_measureReal hΩt,
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hκ.le,
        ← ENNReal.ofReal_mul (by positivity), hω']
      rw [show (n : ℝ) + n * (κ - 1) = n * κ by ring]
      congr 1
      field_simp

/-- Raising `(κ'⁻¹ ω ^ (1 - κ')) m ^ κ'`, `κ' = (κ - δ) / (1 - δ)`, to the power `1 - δ` gives
`((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) m ^ (κ - δ)`. -/
private theorem ofReal_mul_rpow_rpow_one_sub_eq {κ δ ω : ℝ} {m : ℝ≥0∞} (hω : 0 ≤ ω)
    (hκ : δ ≤ κ) (hδ1 : δ < 1) :
    (ENNReal.ofReal (((κ - δ) / (1 - δ))⁻¹ * ω ^ (1 - (κ - δ) / (1 - δ))) *
        m ^ ((κ - δ) / (1 - δ))) ^ (1 - δ) =
      ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * ω ^ (1 - κ)) * m ^ (κ - δ) := by
  have hexp : (κ - δ) / (1 - δ) * (1 - δ) = κ - δ := by field_simp [(sub_pos.2 hδ1).ne']
  have hexp' : (1 - (κ - δ) / (1 - δ)) * (1 - δ) = 1 - κ := by
    field_simp [(sub_pos.2 hδ1).ne']
    ring
  have hκδ : 0 ≤ κ - δ := sub_nonneg.2 hκ
  have hδ1' : 0 < 1 - δ := sub_pos.2 hδ1
  have hq : 0 ≤ (κ - δ) / (1 - δ) := div_nonneg hκδ hδ1'.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, hexp,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.2 hq) (Real.rpow_nonneg hω _))
      (by linarith),
    Real.mul_rpow (inv_nonneg.2 hq) (Real.rpow_nonneg hω _), ← Real.rpow_mul hω, hexp', inv_div]

/-- **Riesz potentials on sets of finite measure map `Lᵖ` to `L^q`** (Gilbarg–Trudinger,
Lemma 7.12). Let `1 ≤ p ≤ q < ∞`, let `δ = 1/p - 1/q` and let `δ < κ ≤ 1`. For a measurable
`Ω` and `f` almost everywhere measurable on `Ω`, the potential
`V f (x) = ∫_Ω ‖x - y‖ ^ (n (κ - 1)) f(y) dy` satisfies

`‖V f‖_{L^q(Ω)} ≤ ((1 - δ) / (κ - δ)) ^ (1 - δ) ω ^ (1 - κ) μ(Ω) ^ (κ - δ) ‖f‖_{Lᵖ(Ω)}`,

where `n` is the dimension and `ω = μ(B(0, 1))`. -/
theorem eLpNorm_setLIntegral_enorm_sub_rpow_mul_le {p q : ℝ≥0} {κ δ : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hδ : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ = δ) (hκ : δ < κ) (hκ1 : κ ≤ 1)
    (hΩ : MeasurableSet Ω) {f : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict Ω)) :
    eLpNorm (fun x => ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) * (κ - 1)) * f y ∂μ) q
        (μ.restrict Ω) ≤
      ENNReal.ofReal (((1 - δ) / (κ - δ)) ^ (1 - δ) * μ.real (ball 0 1) ^ (1 - κ)) *
        μ Ω ^ (κ - δ) * eLpNorm f p (μ.restrict Ω) := by
  set n := finrank ℝ E
  set ω := μ.real (ball (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := by linarith
  have hδ1 : δ < 1 := hκ.trans_le hκ1
  -- Young's inequality applies with the exponent `r = 1 / (1 - δ)`, and the `r`-th power of the
  -- kernel is the Riesz kernel of order `n κ'`, `κ' = (κ - δ) / (1 - δ)`.
  set r : ℝ := (1 - δ)⁻¹
  set κ' : ℝ := (κ - δ) / (1 - δ)
  have hκ'0 : 0 < κ' := div_pos (sub_pos.2 hκ) (sub_pos.2 hδ1)
  have hκ'1 : κ' ≤ 1 := (div_le_one (sub_pos.2 hδ1)).2 (by linarith)
  have hr : (p : ℝ)⁻¹ + r⁻¹ = 1 + (q : ℝ)⁻¹ := by rw [inv_inv]; linarith
  set A := ENNReal.ofReal (κ'⁻¹ * ω ^ (1 - κ')) * μ Ω ^ κ'
  have hA : ∀ x, ∫⁻ y in Ω, (‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1))) ^ r ∂μ ≤ A := fun x => by
    have hexp : (n : ℝ) * (κ - 1) * r = n * (κ' - 1) := by
      simp only [r, κ']
      field_simp [(sub_pos.2 hδ1).ne']
      ring
    simp_rw [← ENNReal.rpow_mul, hexp]
    exact setLIntegral_enorm_sub_rpow_le hκ'0 hκ'1 hΩ x
  have hk : Measurable (Function.uncurry fun x y : E => ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1))) := by
    fun_prop
  have hyoung := lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq hk.aemeasurable hf hp' hpq' hr
    (ae_of_all _ hA) (ae_of_all _ fun y => by simpa only [eNorm_sub_rev y] using hA y)
  have hV : AEMeasurable
      (fun x => ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((n : ℝ) * (κ - 1)) * f y ∂μ) (μ.restrict Ω) :=
    (hk.aemeasurable.mul hf.comp_snd).lintegral_prod_right'
  rw [eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans_le (hp.trans hpq)).ne'
      hV.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral (zero_lt_one.trans_le hp).ne' hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc
    _ ≤ (A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹)) * A *
          (∫⁻ y in Ω, f y ^ (p : ℝ) ∂μ) ^ ((q : ℝ) / p)) ^ (1 / (q : ℝ)) :=
      ENNReal.rpow_le_rpow hyoung (by positivity)
    _ = A ^ (1 - δ) * (∫⁻ y in Ω, f y ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
      have hb : 0 ≤ (q : ℝ) * (1 - (p : ℝ)⁻¹) :=
        mul_nonneg hq0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hp'))
      have hA1 : A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹)) * A = A ^ ((q : ℝ) * (1 - (p : ℝ)⁻¹) + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ hb zero_le_one, ENNReal.rpow_one]
      rw [hA1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      congr 2
      · rw [← hδ]
        field_simp
        ring
      · field_simp
    _ = _ := by
      rw [ofReal_mul_rpow_rpow_one_sub_eq hω.le hκ.le hδ1, mul_assoc]

/-- The integral of the Riesz kernel `‖y - x‖ ^ (1 - n)` in `x` over a measurable set `A` is at
most `n μ(B(0, 1)) ^ (1 - 1/n) μ(A) ^ (1/n)`, where `n` is the dimension. In dimension zero both
sides vanish. -/
theorem setLIntegral_enorm_sub_rpow_le_finrank {A : Set E} (hA : MeasurableSet A) (y : E) :
    ∫⁻ x in A, ‖y - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * μ.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) *
        μ A ^ (finrank ℝ E : ℝ)⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : (fun x : E => ‖y - x‖ₑ ^ (1 - (finrank ℝ E : ℝ))) = 0 := funext fun x => by
      rw [Subsingleton.elim (y - x) 0, eNorm_zero, ENNReal.zero_rpow_of_pos
        (by simp [finrank_zero_of_subsingleton]), Pi.zero_apply]
    rw [h0, lintegral_zero_fun]
    exact bot_le
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have h := setLIntegral_enorm_sub_rpow_le (μ := μ) (inv_pos.2 hn)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 finrank_pos)) hA y
  rwa [inv_inv, mul_sub, mul_inv_cancel₀ hn.ne', mul_one] at h

/-- For `α < n`, where `n = finrank ℝ E`, and `2 * r ≤ ‖x - z‖`, the mean of the Riesz kernel
`y ↦ ‖y - z‖ₑ ^ (α - n)` over `ball x r` is at most `2 ^ (n - α)` times its value at `x`. -/
private lemma setLAverage_enorm_sub_rpow_le_of_two_mul_le_norm {α : ℝ}
    (hαn : α < Module.finrank ℝ E) {x z : E} {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ ‖x - z‖) :
    (⨍⁻ y in ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
      ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
        ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have hs : α - (Module.finrank ℝ E : ℝ) < 0 := sub_neg.2 hαn
  have hpt : ∀ y ∈ ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ≤
      ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
        ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
    intro y hy
    have hxy : ‖x - y‖ < r := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have htri := norm_sub_le_norm_sub_add_norm_sub x y z
    have hb : ‖x - z‖ₑ ≤ 2 * ‖y - z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa only [neg_sub, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_rpow_of_pos two_pos] using
      ENNReal.rpow_le_rpow_neg_mul_of_le_mul two_ne_zero ENNReal.ofNat_ne_top hb hs.le
  calc
    (⨍⁻ y in ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
        ⨍⁻ _y in ball x r, ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - α)) *
          ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ :=
      laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpt)
    _ = _ := setLAverage_const (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne _

/-- For `0 < α < n`, the ball mean of the Riesz kernel is at most
`n / α * r ^ (α - n)`, where `n = finrank ℝ E`, uniformly in the pole. -/
private lemma setLAverage_enorm_sub_rpow_le_ofReal_rpow {α : ℝ} (hα : 0 < α)
    (hαn : α < Module.finrank ℝ E) (x z : E) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α * r ^ (α - Module.finrank ℝ E)) := by
  have hn : 0 < (Module.finrank ℝ E : ℝ) := hα.trans hαn
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol : μ (ball x r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos μ x hr, ENNReal.ofReal_mul (by positivity), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have he : (Module.finrank ℝ E : ℝ) * (α / Module.finrank ℝ E - 1) =
      α - Module.finrank ℝ E := by field_simp
  have hi := setLIntegral_enorm_sub_rpow_le (μ := μ) (Ω := ball x r) (div_pos hα hn)
    (le_of_lt ((div_lt_one hn).2 hαn)) measurableSet_ball z
  rw [he] at hi
  simp_rw [eNorm_sub_rev z] at hi
  rw [setLAverage_eq, hvol]
  refine (ENNReal.div_le_div_right hi _).trans_eq ?_
  rw [hvol, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hn.ne', Real.rpow_sub hω,
    Real.rpow_one, Real.rpow_sub hr]
  field_simp

/-- For `0 < α < n` and `‖x - z‖ ≤ 2 * r`, the mean of the Riesz kernel is at most
`n / α * 2 ^ (n - α)` times its value at `x`, where `n = finrank ℝ E`. -/
private lemma setLAverage_enorm_sub_rpow_le_of_norm_le_two_mul {α : ℝ} (hα : 0 < α)
    (hαn : α < Module.finrank ℝ E) {x z : E} {r : ℝ} (hr : 0 < r) (h : ‖x - z‖ ≤ 2 * r) :
    (⨍⁻ y in ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α *
        2 ^ ((Module.finrank ℝ E : ℝ) - α)) * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have hb : ‖x - z‖ₑ ≤ 2 * ENNReal.ofReal r := by
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h
  have hp := ENNReal.rpow_le_rpow_neg_mul_of_le_mul two_ne_zero ENNReal.ofNat_ne_top hb
    (sub_nonpos.2 hαn.le)
  rw [neg_sub, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
    ENNReal.ofReal_rpow_of_pos hr] at hp
  calc
    _ ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / α * r ^ (α - Module.finrank ℝ E)) :=
      setLAverage_enorm_sub_rpow_le_ofReal_rpow hα hαn x z hr
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul_right hp _

omit [FiniteDimensional ℝ E] in
/-- **Uniform mean bound for the Riesz kernel.** For `0 < α < n`, where `n = finrank ℝ E`, there
is a finite constant `C` such that every mean of `y ↦ ‖y - z‖ₑ ^ (α - n)` over a ball of positive
radius centred at `x` is at most `C` times the value at `x`. This is the kernel estimate behind
Frostman's theorem on spatial means of potentials (Landkof, Theorem 1.11 and (1.3.13),
pp. 72–73). -/
theorem exists_setLAverage_enorm_sub_rpow_le_ofReal_mul {α : ℝ} (hα : 0 < α)
    (hαn : α < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : E) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, ‖y - z‖ₑ ^ (α - Module.finrank ℝ E) ∂μ) ≤
        ENNReal.ofReal C * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by exact_mod_cast hα.trans hαn)
  let C₀ : ℝ := 2 ^ ((Module.finrank ℝ E : ℝ) - α)
  let C₁ : ℝ := (Module.finrank ℝ E : ℝ) / α * C₀
  refine ⟨C₀ + C₁, add_nonneg (by positivity) (by positivity), fun x z r hr ↦ ?_⟩
  rcases le_or_gt (2 * r) ‖x - z‖ with h | h
  · calc
      _ ≤ ENNReal.ofReal C₀ * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) :=
        setLAverage_enorm_sub_rpow_le_of_two_mul_le_norm hαn hr h
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (by dsimp [C₁, C₀]; positivity))) _
  · calc
      _ ≤ ENNReal.ofReal C₁ * ‖x - z‖ₑ ^ (α - Module.finrank ℝ E) :=
        setLAverage_enorm_sub_rpow_le_of_norm_le_two_mul hα hαn hr h.le
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (by dsimp [C₁, C₀]; positivity))) _

end FiniteMeasure

section WholeSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

section Definition

variable [ENorm F]

/-- The **Riesz potential** of order `α` of `f` with respect to `μ`, without normalising constant:
`I_α f (x) = ∫⁻ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)`, where `n` is the dimension of `E`.

It is taken in `ℝ≥0∞`, so it is defined for every `f`, taking the value `∞` where the integral
diverges. It is meant for `0 < α < n`, where the kernel `‖·‖ ^ (α - n)` is locally integrable
for a Haar measure. -/
noncomputable def rieszPotential (μ : Measure E) (α : ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ

variable {μ : Measure E} {α : ℝ} {f : E → F} {x : E}

theorem rieszPotential_def (μ : Measure E) (α : ℝ) (f : E → F) (x : E) :
    rieszPotential μ α f x = ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := (rfl)

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere, then `I_α f ≤ I_α g`. -/
theorem rieszPotential_mono_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) : rieszPotential μ α f x ≤ rieszPotential μ α g x :=
  lintegral_mono_ae (h.mono fun _ hy => mul_le_mul_right hy _)

/-- Functions whose norms agree almost everywhere have the same Riesz potential. -/
theorem rieszPotential_congr_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) : rieszPotential μ α f x = rieszPotential μ α g x :=
  le_antisymm (rieszPotential_mono_ae (h.mono fun _ hy => hy.le))
    (rieszPotential_mono_ae (h.mono fun _ hy => hy.ge))

/-- Replacing a function by its extended norm leaves its Riesz potential unchanged. -/
@[simp]
theorem rieszPotential_enorm (μ : Measure E) (α : ℝ) (f : E → F) :
    rieszPotential μ α (fun y => ‖f y‖ₑ) = rieszPotential μ α f :=
  funext fun _ => rieszPotential_congr_ae (.of_forall fun _ => by simp)

/-- The Riesz potential is positively homogeneous: scaling `f` by `c` scales `I_α f` by `‖c‖ₑ`. -/
@[simp]
theorem rieszPotential_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure E) (α : ℝ) (c : 𝕜) (f : E → F) (x : E) :
    rieszPotential μ α (c • f) x = ‖c‖ₑ * rieszPotential μ α f x := by
  rw [rieszPotential_def, rieszPotential_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_congr fun y => by rw [Pi.smul_apply, eNorm_smul, mul_left_comm]

/-- In dimension zero, the Riesz potential of positive order vanishes identically. -/
theorem rieszPotential_eq_zero_of_subsingleton [Subsingleton E] (μ : Measure E) {α : ℝ}
    (hα : 0 < α) (f : E → F) : rieszPotential μ α f = 0 := by
  funext x
  simp [rieszPotential_def, Subsingleton.elim (x - _) 0, finrank_zero_of_subsingleton,
    ENNReal.zero_rpow_of_pos hα]

/-- The Riesz potential of `f` with respect to `μ` is the potential of the constant function `1`
with respect to the measure `‖f‖ₑ μ` with density `‖f‖ₑ`. -/
theorem rieszPotential_eq_rieszPotential_withDensity [OpensMeasurableSpace E] (μ : Measure E)
    (α : ℝ) {f : E → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    rieszPotential μ α f =
      rieszPotential (μ.withDensity fun y ↦ ‖f y‖ₑ) α (fun _ : E ↦ (1 : ℝ)) := by
  funext x
  simp only [rieszPotential_def, eNorm_one, mul_one]
  have hk : Continuous fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) :=
    ENNReal.continuous_rpow_const.comp (continuous_const.sub continuous_id).eNorm
  rw [lintegral_withDensity_eq_lintegral_mul₀ hf hk.measurable.aemeasurable]
  exact lintegral_congr fun y ↦ mul_comm _ _

end Definition

section Sublinear

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {μ : Measure E} {α : ℝ}
  {f g : E → G}

/-- The Riesz potential of the zero function is zero. -/
@[simp]
theorem rieszPotential_zero (μ : Measure E) (α : ℝ) (x : E) :
    rieszPotential μ α (0 : E → G) x = 0 := by
  simp [rieszPotential_def]

/-- The Riesz potential is subadditive. Only the norm of the first summand need be measurable. -/
theorem rieszPotential_add_le [BorelSpace E] (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) (x : E) :
    rieszPotential μ α (f + g) x ≤ rieszPotential μ α f x + rieszPotential μ α g x := by
  have hk : Measurable fun y : E => ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  calc rieszPotential μ α (f + g) x
      ≤ ∫⁻ y, (‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ +
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖g y‖ₑ) ∂μ := by
        rw [rieszPotential_def]
        refine lintegral_mono fun y => ?_
        rw [← mul_add]
        gcongr
        exact eNorm_add_le (f y) (g y)
    _ = rieszPotential μ α f x + rieszPotential μ α g x :=
        lintegral_add_left' (hk.aemeasurable.mul hf) _

end Sublinear

variable [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} {α : ℝ}
  {f : E → F} {x : E}

/-- On the dyadic shell `r ≤ ‖x - y‖ < 2 r` the kernel `‖x - y‖ ^ (α - n)` is at most
`r ^ (α - n)`, and the shell lies in the ball `B(x, 2 r)`. -/
private theorem setLIntegral_shell_le (hα : α ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ := by
  calc ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in ball x (2 * r) \ ball x r,
          ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ‖f y‖ₑ ∂μ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
        have hy' : r ≤ ‖x - y‖ := by
          simpa [mem_ball', dist_eq_norm, norm_sub_rev] using hy.2
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr.trans_le hy')]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hr hy' (sub_nonpos.2 hα))
    _ = ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          ∫⁻ y in ball x (2 * r) \ ball x r, ‖f y‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact sdiff_subset

/-- The Riesz potential of a function whose norm is almost everywhere measurable is almost
everywhere measurable. -/
theorem aemeasurable_rieszPotential [FiniteDimensional ℝ E] [SFinite μ]
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) : AEMeasurable (rieszPotential μ α f) μ := by
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  rw [funext (rieszPotential_def μ α f)]
  exact (hk.aemeasurable.mul hf.comp_snd).lintegral_prod_right'

/-- The Riesz potential of a function with measurable norm with respect to an s-finite measure is
measurable. -/
theorem measurable_rieszPotential [FiniteDimensional ℝ E] [SFinite μ]
    (hf : Measurable fun y => ‖f y‖ₑ) : Measurable (rieszPotential μ α f) := by
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  rw [funext (rieszPotential_def μ α f)]
  exact (hk.mul (hf.comp measurable_snd)).lintegral_prod_right'

/-- **The dyadic shell decomposition** of the Riesz potential: for every radius `R > 0`,
`I_α f (x)` is at most the sum over `k ∈ ℤ` of `(R 2ᵏ) ^ (α - n)` times the integral of `‖f‖`
over the ball `B(x, 2 R 2ᵏ)`. -/
private theorem rieszPotential_le_tsum [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤ ∑' k : ℤ, ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
      ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ := by
  have hnull : ({x}ᶜ : Set E) =ᵐ[μ] univ := by
    simp [ae_eq_univ, measure_singleton]
  calc rieszPotential μ α f x
      = ∫⁻ y in {x}ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := by
        rw [setLIntegral_congr hnull, setLIntegral_univ, rieszPotential_def]
    _ ≤ ∫⁻ y in ⋃ k : ℤ, ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (by
          rw [← closedBall_zero, ← iUnion_ball_diff_ball_mul_zpow x hR one_lt_two]
          exact (iUnion_congr fun k => by
            rw [zpow_add_one₀ two_ne_zero, ← mul_assoc, mul_comm _ (2 : ℝ)]).subset)
    _ ≤ ∑' k : ℤ, ∫⁻ y in ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ _ := tsum_le_tsum fun k => setLIntegral_shell_le hα (by positivity)

/-- If every ball integral of `‖f‖` around `x` vanishes, so does `I_α f (x)`. -/
private theorem rieszPotential_eq_zero_of_forall_setLIntegral_ball [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E)
    (h : ∀ r > 0, ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ = 0) : rieszPotential μ α f x = 0 := by
  refine le_antisymm ((rieszPotential_le_tsum hα one_pos).trans ?_) zero_le
  refine (tsum_eq_zero_iff.2 fun k => ?_).le
  rw [h _ (by positivity), mul_zero]

/-- The shells inside `B(x, R)`: a shell of radius `r` contributes at most a multiple of
`r ^ α M f (x)`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (μ (ball x (2 * r)) * maximalFunction μ f x) := by
        gcongr
        exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
    _ = ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
        rw [Measure.addHaar_ball μ x (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_natCast hr.ne', mul_pow]
        congr 3
        field_simp

/-- The shells outside `B(x, R)`: by Hölder's inequality a shell of radius `r` contributes at most
a multiple of `r ^ (α - n / p) ‖f‖_p`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
        μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
  have hs : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hp) p.coe_nonneg)
  have hHolder : ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ)) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (ball x (2 * r)))
      (p := 1) (q := p) (by exact_mod_cast hp) hf.restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict, Measure.restrict_apply_univ] at this
    simpa using this.trans (mul_le_mul_left (eLpNorm_restrict_le f _ _ _) _)
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
          μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
        rw [Measure.addHaar_ball μ x (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hs,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
        have hreal : r ^ (α - finrank ℝ E) * ((2 * r) ^ finrank ℝ E) ^ (1 - 1 / (p : ℝ)) =
            2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) hr.le, mul_left_comm, ← Real.rpow_add hr]
          congr 2
          field_simp
          ring
        rw [← hreal, ENNReal.ofReal_mul (by positivity)]
        ring

/-- The constant in front of `R ^ α M f (x)` in Hedberg's splitting: the sum of the shells inside
`B(x, R)`, a geometric series of ratio `2 ^ (-α)`. -/
private noncomputable def hedbergNearConst (μ : Measure E) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) *
    (ENNReal.ofReal (2 ^ α)⁻¹ * (1 - ENNReal.ofReal (2 ^ α)⁻¹)⁻¹)

/-- The constant in front of `R ^ (α - n / p) ‖f‖_p` in Hedberg's splitting: the sum of the shells
outside `B(x, R)`, a geometric series of ratio `2 ^ (α - n / p)`. -/
private noncomputable def hedbergFarConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
    (1 - ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)))⁻¹

/-- **Hedberg's splitting**: for every radius `R > 0`, the shells inside `B(x, R)` contribute at
most a multiple of `R ^ α M f (x)` and those outside at most a multiple of
`R ^ (α - n / p) ‖f‖_p`. -/
private theorem rieszPotential_le_add [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤
      hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * maximalFunction μ f x +
        hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ := by
  set g : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
    ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ
  -- Both halves cross into `ℝ≥0∞` here: `c (R 2ᵏ) ^ s = c R ^ s (2 ^ s) ^ k`.
  have hpow (c s : ℝ) (hc : 0 ≤ c) (k : ℤ) : ENNReal.ofReal (c * (R * 2 ^ k) ^ s) =
      ENNReal.ofReal c * ENNReal.ofReal (R ^ s) * ENNReal.ofReal ((2 ^ s) ^ k) := by
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast_mul (by norm_num),
      mul_comm (k : ℝ), Real.rpow_mul_intCast (by norm_num), ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc]
  have hnear (n : ℕ) : g (-(n + 1)) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
        maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_neg, ← inv_zpow, ← Nat.cast_add_one, zpow_natCast,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 ^ α)⁻¹)]
    ring
  have hfar (n : ℕ) : g n ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
        ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ *
          ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm hf hp (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_natCast, ENNReal.ofReal_pow (by positivity)]
    ring
  calc rieszPotential μ α f x ≤ ∑' k : ℤ, g k := rieszPotential_le_tsum hα hR
    _ = ∑' n : ℕ, g n + ∑' n : ℕ, g (-(n + 1)) := by
        rw [← tsum_nat_add_neg_add_one CompleteLattice.summable, tsum_add]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
            μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) *
              eLpNorm f p μ * ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n +
          ∑' n : ℕ, ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
            maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
        gcongr with n n
        exacts [hfar n, hnear n]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_geometric_add_one, hedbergNearConst, hedbergFarConst, add_comm]
        ring

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) : hedbergNearConst μ α ≠ ∞ := by
  have hρ : ENNReal.ofReal (2 ^ α)⁻¹ < 1 := ENNReal.ofReal_lt_one.2
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα))
  rw [hedbergNearConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'))

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_zero [μ.IsAddHaarMeasure] :
    hedbergNearConst μ α ≠ 0 := by
  rw [hedbergNearConst]
  refine mul_ne_zero (mul_ne_zero (by positivity) (measure_ball_pos μ 0 one_pos).ne')
    (mul_ne_zero (by positivity) (ENNReal.inv_ne_zero.2 ?_))
  exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

omit [BorelSpace E] in
private theorem hedbergFarConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {p : ℝ≥0}
    (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergFarConst μ α p ≠ ∞ := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hσ : ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_)
    rw [sub_neg, lt_div_iff₀ hp₀]
    exact hαp
  rw [hedbergFarConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne))
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hσ).ne')

/-- The constant of Hedberg's inequality: the sum of the constants of the two halves of the
splitting. -/
private noncomputable def hedbergConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  hedbergNearConst μ α + hedbergFarConst μ α p

omit [BorelSpace E] in
private theorem hedbergConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : 0 < α)
    {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergConst μ α p ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨hedbergNearConst_ne_top hα, hedbergFarConst_ne_top hp hαp⟩

omit [BorelSpace E] in
private theorem hedbergConst_ne_zero [μ.IsAddHaarMeasure] {p : ℝ≥0} : hedbergConst μ α p ≠ 0 :=
  fun h => hedbergNearConst_ne_zero (add_eq_zero.1 h).1

/-- Hedberg's inequality with the explicit constant of the splitting. -/
private theorem rieszPotential_le_hedbergConst [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) (f : E → F) (x : E) :
    rieszPotential μ α f x ≤
      hedbergConst μ α p * maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) *
        eLpNorm f p μ ^ (α * p / finrank ℝ E) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hd : (0 : ℝ) < finrank ℝ E := (mul_pos hα hp₀).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  have : Nontrivial E := Module.finrank_pos_iff.1 (by exact_mod_cast hd)
  have hαd : α ≤ finrank ℝ E :=
    (le_mul_of_one_le_right hα.le (by exact_mod_cast hp)).trans hαp.le
  set θ := α * p / finrank ℝ E with hθ
  have hC : hedbergConst μ α p ≠ 0 := hedbergConst_ne_zero
  set M := maximalFunction μ f x with hM_def
  set N := eLpNorm f p μ
  -- If `M f (x) = 0`, every ball integral around `x` vanishes.
  rcases eq_or_ne M 0 with hM | hM
  · rw [rieszPotential_eq_zero_of_forall_setLIntegral_ball hαd fun r _ => le_antisymm
      ((setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne).trans_eq
        (by rw [← hM_def, hM, mul_zero])) zero_le]
    exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hM h; linarith]
  rcases eq_or_ne N ∞ with hN | hN
  · rw [hN, ENNReal.top_rpow_of_pos hθ₀, ENNReal.mul_top (mul_ne_zero hC hMθ)]
    exact le_top
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hN
  -- If `‖f‖_p = 0`, then `f = 0` almost everywhere.
  rcases eq_or_ne N 0 with hN₀ | hN₀
  · have hf₀ : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖(0 : E → ℝ≥0∞) y‖ₑ := by
      filter_upwards [(eLpNorm_eq_zero_iff (f := fun y => ‖f y‖ₑ) (p := p) (by positivity)).1
        (by rw [eLpNorm_eNorm _ hf]; exact hN₀)] with y hy
      simpa using hy
    rw [rieszPotential_congr_ae hf₀, rieszPotential_zero]
    exact zero_le
  rcases eq_or_ne M ∞ with hMt | hMt
  · rw [hMt, ENNReal.top_rpow_of_pos hθ₁, ENNReal.mul_top hC,
      ENNReal.top_mul (by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hN₀ h; linarith])]
    exact le_top
  -- The main case: split at the radius `R = (N / M) ^ (p / n)`, which makes `R ^ α M` and
  -- `R ^ (α - n / p) N` both equal to `M ^ (1 - θ) N ^ θ`.
  have ha : 0 < M.toReal := ENNReal.toReal_pos hM hMt
  have hb : 0 < N.toReal := ENNReal.toReal_pos hN₀ hN
  have hval : ENNReal.ofReal ((N.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * N ^ θ := by
    have : (N.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
      rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]
      field_simp
    rw [this, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha.le hθ₁.le,
      ← ENNReal.ofReal_rpow_of_nonneg hb.le hθ₀.le, ENNReal.ofReal_toReal hMt,
      ENNReal.ofReal_toReal hN]
  set R := (N.toReal / M.toReal) ^ ((p : ℝ) / finrank ℝ E) with hR
  have hR₀ : 0 < R := by positivity
  have hnear : ENNReal.ofReal (R ^ α) * M = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ha.le, hR, ← Real.rpow_mul (by positivity)]
    congr 3
    rw [hθ]
    ring
  have hfar : ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hb.le, hR, ← Real.rpow_mul (by positivity)]
    have hexp : (p : ℝ) / finrank ℝ E * (α - finrank ℝ E / p) = θ - 1 := by
      rw [hθ]
      field_simp
    rw [hexp, Real.rpow_sub_one (by positivity)]
    congr 1
    field_simp
  calc rieszPotential μ α f x
      ≤ hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * M +
          hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N :=
        rieszPotential_le_add hαd hf hp hR₀
    _ = hedbergConst μ α p * M ^ (1 - θ) * N ^ θ := by
        rw [mul_assoc (hedbergNearConst μ α), hnear, mul_assoc (hedbergFarConst μ α p), hfar,
          hedbergConst]
        ring

/-- **Hedberg's inequality**: for `0 < α`, `1 ≤ p` and `α p < n`, the Riesz potential is controlled
pointwise by the Hardy–Littlewood maximal function and the `Lᵖ` norm,

`I_α f (x) ≤ C (M f (x)) ^ (1 - θ) ‖f‖_p ^ θ`, where `θ = α p / n`,

with `C` depending only on `μ`, `α` and `p`. -/
theorem exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eLpNorm_rpow
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (hα : 0 < α) {p : ℝ≥0} (hp : 1 ≤ p)
    (hαp : α * p < finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (f : E → F) (x : E), rieszPotential μ α f x ≤
      C * maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) *
        eLpNorm f p μ ^ (α * p / finrank ℝ E) := by
  refine ⟨(hedbergConst μ α p).toNNReal, fun f x => ?_⟩
  rw [ENNReal.coe_toNNReal (hedbergConst_ne_top hα hp hαp)]
  exact rieszPotential_le_hedbergConst hα hp hαp f x

/-- The Hardy–Littlewood–Sobolev inequality at a single function `f`, for `n > 0`, given a
constant `K` for the strong-type `(p, p)` maximal inequality at `f`. -/
private theorem eLpNorm_rieszPotential_le_mul [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p q : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E)
    (hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p) (hq : q ≠ 0) {f : E → F}
    (hf : AEStronglyMeasurable f μ) {K : ℝ≥0∞}
    (hK : eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) :
    eLpNorm (rieszPotential μ α f) q μ ≤
      hedbergConst μ α p * K ^ (1 - α * p / finrank ℝ E) * eLpNorm f p μ := by
  have hd : (0 : ℝ) < finrank ℝ E :=
    (mul_pos hα (by exact_mod_cast zero_lt_one.trans_le hp)).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  set θ := α * p / finrank ℝ E with hθ
  set C₀ := hedbergConst μ α p with hC₀
  set N := eLpNorm f p μ with hN
  have hM : AEStronglyMeasurable (maximalFunction μ f) μ :=
    (measurable_maximalFunction μ f).aestronglyMeasurable
  calc eLpNorm (rieszPotential μ α f) q μ
      ≤ eLpNorm (fun x => C₀ * N ^ θ * ‖maximalFunction μ f x‖ₑ ^ (1 - θ)) q μ := by
        refine eLpNorm_mono_eNorm (aemeasurable_rieszPotential hf.eNorm).aestronglyMeasurable
          fun x => ?_
        simp only [eNorm_eq_self]
        refine (rieszPotential_le_hedbergConst hα hp hαp f x).trans_eq ?_
        rw [← hθ, ← hC₀, ← hN]
        ring
    _ = C₀ * N ^ θ * eLpNorm (maximalFunction μ f) p μ ^ (1 - θ) := by
        rw [eLpNorm_const_mul_ennreal_of_pos (by positivity), eLpNorm_eNorm_rpow _ hM hθ₁, hqp]
    _ ≤ C₀ * N ^ θ * (K * N) ^ (1 - θ) := by gcongr
    _ = C₀ * K ^ (1 - θ) * (N ^ θ * N ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.le]
        ring
    _ = C₀ * K ^ (1 - θ) * N := by
        rw [ENNReal.rpow_mul_rpow_one_sub _ hθ₀.le (by linarith)]

/-- **The Hardy–Littlewood–Sobolev inequality**: for `0 < α`, `1 < p` and
`1 / q = 1 / p - α / n`, the Riesz potential is bounded from `Lᵖ` to `L^q`,

`‖I_α f‖_q ≤ C ‖f‖_p`,

with `C` depending only on `μ`, `α` and `p`.

The bound has content only for `q ≠ 0`, equivalently `α p < n`. The hypothesis also admits
`q = 0` (the case `α p = n`, since `0⁻¹ = 0`), where the bound is degenerate: it is trivial when
`‖f‖_p = ∞`, and otherwise `f`, hence `I_α f`, is almost everywhere strongly measurable, so
`eLpNorm (I_α f) 0 = 0`. -/
theorem exists_eLpNorm_rieszPotential_le [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hα : 0 < α) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → F, eLpNorm (rieszPotential μ α f) q μ ≤ C * eLpNorm f p μ := by
  -- At `q = 0` the left side vanishes once `‖f‖_p < ∞` makes `I_α f` measurable.
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨1, fun f => ?_⟩
    rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
    · simp [hN]
    rw [ENNReal.coe_zero, eLpNorm_exponent_zero (aemeasurable_rieszPotential
      (aestronglyMeasurable_of_eLpNorm_ne_top hN).eNorm).aestronglyMeasurable]
    exact zero_le
  -- In dimension zero the potential vanishes.
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun f => ?_⟩
    simp [rieszPotential_eq_zero_of_subsingleton μ hα f]
  -- The exponents: `α p < n` and `q (1 - α p / n) = p`.
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  have hαp : α * p < finrank ℝ E := by
    have : α / finrank ℝ E < (p : ℝ)⁻¹ := by linarith [inv_pos.2 hq₀]
    calc α * p < (p : ℝ)⁻¹ * finrank ℝ E * p := by
          gcongr
          rwa [div_lt_iff₀ hd] at this
      _ = finrank ℝ E := by field_simp
  have hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p := by
    have h₁ : 1 - α * p / finrank ℝ E = p * (q : ℝ)⁻¹ := by
      rw [hpq]
      field_simp
    have : (q : ℝ) * (1 - α * p / finrank ℝ E) = p := by
      rw [h₁]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), this,
      ENNReal.ofReal_coe_nnreal]
  -- The strong-type maximal inequality, with the constant `K` of
  -- `eLpNorm_maximalFunction_le` inferred by unification.
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  obtain ⟨K, hK, hK_top⟩ : ∃ K : ℝ≥0∞, (∀ f : E → F, AEMeasurable (‖f ·‖ₑ) μ →
      eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) ∧ K ≠ ∞ :=
    ⟨_, fun _ hf => eLpNorm_maximalFunction_le μ hf hp' ENNReal.coe_ne_top, by finiteness⟩
  -- Enlarging `K` to `max K 1` keeps the bound and makes the constant nonzero.
  set K₁ := max K 1
  have hK₁ (f : E → F) (hf : AEMeasurable (‖f ·‖ₑ) μ) :
      eLpNorm (maximalFunction μ f) p μ ≤ K₁ * eLpNorm f p μ :=
    (hK f hf).trans (by gcongr; exact le_max_left _ _)
  have hK₁_top : K₁ ≠ ∞ := max_ne_top hK_top ENNReal.one_ne_top
  have hK₁₀ : K₁ ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  set C₀ := hedbergConst μ α p
  have hC : C₀ * K₁ ^ (1 - α * p / finrank ℝ E) ≠ ∞ :=
    ENNReal.mul_ne_top (hedbergConst_ne_top hα hp.le hαp)
      (ENNReal.rpow_ne_top_of_ne_zero hK₁₀ hK₁_top)
  refine ⟨(C₀ * K₁ ^ (1 - α * p / finrank ℝ E)).toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (mul_ne_zero hedbergConst_ne_zero
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK₁₀) hK₁_top).ne')]
    exact le_top
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top hN
  exact eLpNorm_rieszPotential_le_mul hα hp.le hαp hqp hq hf (hK₁ f hf.eNorm)

/-- **The bilinear Hardy–Littlewood–Sobolev inequality.** For `0 < α`, `1 < p`,
`1 / q = 1 / p - α / n` and `q'` the Hölder conjugate of `q`, there is `C`, depending only on `μ`,
`α` and `p`, such that for almost everywhere measurable `a, b : E → ℝ≥0∞`,

`∫∫ a(x) ‖x - y‖ ^ (α - n) b(y) dμ(y) dμ(x) ≤ C ‖a‖_{q'} ‖b‖_p`.

The integral over `y` is `a(x) I_α b (x)`, so this is Hölder's inequality followed by the
Hardy–Littlewood–Sobolev inequality `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
theorem exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hα : 0 < α) {p q q' : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) (hq : q'.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ a b : E → ℝ≥0∞, AEMeasurable a μ → AEMeasurable b μ →
      ∫⁻ x, ∫⁻ y, a x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y ∂μ ∂μ ≤
        C * eLpNorm a q' μ * eLpNorm b p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) μ hα hp hpq
  refine ⟨C, fun a b ha hb => ?_⟩
  set I := rieszPotential μ α b
  have hI : AEMeasurable I μ := aemeasurable_rieszPotential (by simpa using hb)
  -- For each `x`, the integral over `y` is `a x` times the Riesz potential of `b` at `x`.
  have hinner (x : E) : ∫⁻ y, a x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y ∂μ = a x * I x := by
    have hk : AEMeasurable (fun y ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y) μ :=
      (by fun_prop : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E)).aemeasurable.mul hb
    simp_rw [mul_assoc]
    rw [lintegral_const_mul'' _ hk]
    simp only [I, rieszPotential_def, eNorm_eq_self]
  -- Hölder's inequality, then Hardy–Littlewood–Sobolev.
  simp_rw [hinner]
  calc ∫⁻ x, a x * I x ∂μ ≤ eLpNorm a q' μ * eLpNorm I q μ := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq.coe ha hI
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq.ne_zero)
            ENNReal.coe_ne_top ha.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq.symm.ne_zero)
            ENNReal.coe_ne_top hI.aestronglyMeasurable]
        simpa only [eNorm_eq_self, ENNReal.coe_toReal, Pi.mul_apply] using h
    _ ≤ eLpNorm a q' μ * (C * eLpNorm b p μ) := by
        gcongr
        exact hC b
    _ = _ := by ring

section VectorValued

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [BorelSpace E] in
/-- The Riesz potential of `f` dominates the Bochner integral of `f` against the Riesz kernel,
for `f` with values in a real normed space. -/
theorem enorm_integral_norm_sub_rpow_smul_le_rieszPotential (μ : Measure E) (α : ℝ) (f : E → G)
    (x : E) : ‖∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ‖ₑ ≤ rieszPotential μ α f x := by
  rw [rieszPotential_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_smul]
  gcongr
  -- The real kernel is the extended one, except at `y = x` for a negative exponent, where it is
  -- `0` instead of `∞`.
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (α - finrank ℝ E) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h | h
    · rw [← h, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg h.le,
        ENNReal.ofReal_rpow_of_pos h]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

/-- **The Hardy–Littlewood–Sobolev inequality** for the Bochner integral
`∫ ‖x - y‖ ^ (α - n) • f y dμ(y)` of a function with values in a real normed space: for `0 < α`,
`1 < p` and `1 / q = 1 / p - α / n`, there is `C`, depending only on `μ`, `α` and `p`, with
`‖∫ ‖· - y‖ ^ (α - n) • f y dμ(y)‖_q ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_integral_norm_sub_rpow_smul_le [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hα : 0 < α) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → G,
      eLpNorm (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) q μ ≤ C * eLpNorm f p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := G) μ hα hp hpq
  -- Enlarging `C` to `C + 1` makes it nonzero, for the case `‖f‖_p = ∞`.
  refine ⟨C + 1, fun f => ?_⟩
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simp)]
    exact le_top
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ ^ (α - finrank ℝ E) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) μ :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun z : E × E => ‖z.1 - z.2‖ ^ (α - finrank ℝ E) • f z.2)
      (hk.aestronglyMeasurable.smul hf.comp_snd)
  calc eLpNorm (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) q μ
      ≤ eLpNorm (rieszPotential μ α f) q μ := by
        refine eLpNorm_mono_eNorm hmeas fun x => ?_
        rw [eNorm_eq_self]
        exact enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α f x
    _ ≤ C * eLpNorm f p μ := hC f
    _ ≤ (C + 1 : ℝ≥0) * eLpNorm f p μ := by
        gcongr
        exact le_self_add

end VectorValued

end WholeSpace

end TauCeti
