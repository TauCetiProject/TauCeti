/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Rademacher moments as probability seminorms

The finite-average Rademacher moment agrees with the Lᵖ seminorm on the uniform sign cube.
This identifies moment estimates for signed sums with estimates on a probability space.
The type and cotype inequalities therefore give second-moment seminorm bounds with the
same constants, suitable for integration against a further probability measure.

Logarithmic convexity of the Lᵖ seminorms also passes to Rademacher moments. A single reverse
comparison `rademacherMoment r x ≤ K * rademacherMoment s x` with `s < r` therefore extrapolates
to every pair of exponents `p ≤ q` with `0 < p ≤ s` and `q ≤ r`
(`TauCeti.rademacherMoment_le_rpow_mul_of_rademacherMoment_le_mul`). Together with the sharp
first-to-second comparison `R₂ ≤ √2 R₁` this gives the sharp low-exponent comparison
`R_q ≤ 2 ^ (1 / p - 1 / q) R_p` for `0 < p ≤ 1` and `p ≤ q ≤ 2`.

## References

* R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane inequality*,
  Studia Math. 109 (1994), 101–104.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- The uniform sign-cube Lᵖ seminorm is the finite-average Rademacher moment, at every
positive finite real exponent. -/
theorem eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]
    [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (.ofReal p) (uniformOn Set.univ) =
      ENNReal.ofReal (rademacherMoment p x) := by
  rw [← eLpNorm_norm_of_seminormedAddGroup _ .of_discrete,
    MemLp.eLpNorm_eq_integral_rpow_norm (by positivity) (by finiteness)
      MemLp.of_discrete, ENNReal.toReal_ofReal hp.le]
  simp only [norm_norm, Probability.integral_uniformOn_univ_eq_expect,
    rademacherMoment_def, one_div]

/-- The randomized spatial seminorm equals the spatial seminorm of the pointwise
Rademacher moment, for a positive finite exponent and measurable coordinates. -/
theorem rademacherELpNorm_eq_eLpNorm_rademacherMoment
    {ι Ω E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (d : ι → Ω → E) (hp : p ≠ 0) (hp_top : p ≠ ∞)
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    rademacherELpNorm d p μ =
      eLpNorm (fun ω ↦ rademacherMoment p.toReal (fun i ↦ d i ω)) p μ := by
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  have hpos := ENNReal.toReal_pos hp hp_top
  have hsign (ω : Ω) :
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • d i ω) p (uniformOn Set.univ) =
        ENNReal.ofReal (rademacherMoment p.toReal (fun i ↦ d i ω)) := by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hpos (fun i ↦ d i ω)
  simp_rw [hsign]
  exact eLpNorm_ofReal _ (.of_forall fun _ ↦ rademacherMoment_nonneg _ _)

/-- The uniform sign-cube second-moment seminorm is the finite-average Rademacher
second moment. -/
theorem eLpNorm_sum_units_smul_two_eq_ofReal_rademacherSecondMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]
    [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)] (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) =
      ENNReal.ofReal (rademacherSecondMoment x) := by
  simpa only [ENNReal.ofReal_ofNat, rademacherMoment_two] using
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment two_pos x

/-- Rademacher type bounds the second-moment seminorm on the uniform sign cube
by the extended sequence norm, with the same constant. -/
theorem HasType.eLpNorm_rademacher_le
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0} (h : HasType E p C) (x : ι → E) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) ≤
      C * ‖WithLp.toLp p x‖ₑ := by
  classical
  rw [eLpNorm_sum_units_smul_two_eq_ofReal_rademacherSecondMoment]
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm] using ENNReal.ofReal_le_ofReal (h.rademacherSecondMoment_le x)

/-- Rademacher cotype bounds the extended sequence norm by the second-moment
seminorm on the uniform sign cube, with the same constant. -/
theorem HasCotype.enorm_toLp_le_eLpNorm
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ≥0} (h : HasCotype E q C) (x : ι → E) :
    ‖WithLp.toLp q x‖ₑ ≤
      C * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) := by
  classical
  rw [eLpNorm_sum_units_smul_two_eq_ofReal_rademacherSecondMoment]
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm] using ENNReal.ofReal_le_ofReal (h.norm_toLp_le x)

/-- The Boolean sign-cube seminorm is the Rademacher moment. The bit `true` chooses
the vector and `false` its negative. -/
theorem eLpNorm_sum_ite_eq_ofReal_rademacherMoment
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ε : ι → Bool ↦ ∑ i, if ε i then x i else -x i)
      (.ofReal p) (uniformOn Set.univ) = ENNReal.ofReal (rademacherMoment p x) := by
  let w : (ι → Bool) ≃ (ι → ℤˣ) := Equiv.piCongrRight fun _ ↦ labelUnit
  have he (b : Bool) (z : E) : labelUnit b • z = if b then z else -z := by
    cases b <;> simp
  have h := eLpNorm_comp_measurePreserving
    (.of_discrete : AEStronglyMeasurable
      (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (uniformOn Set.univ))
    (w.measurePreserving_uniformOn_univ .of_discrete) (p := .ofReal p)
  simpa only [Function.comp_def, w, Equiv.piCongrRight_apply, Pi.map_apply, he,
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp] using h

/-- **Extrapolation of a reverse Rademacher moment inequality.** Let `0 < p ≤ s < r` and
`p ≤ q ≤ r`. If `rademacherMoment r x ≤ K * rademacherMoment s x`, then
`rademacherMoment q x ≤ K ^ ((1 / p - 1 / q) / (1 / s - 1 / r)) * rademacherMoment p x`. For
`s = 1` and `r = 2` the exponent of `K` is `2 * (1 / p - 1 / q)`. -/
theorem rademacherMoment_le_rpow_mul_of_rademacherMoment_le_mul
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] {p q s r K : ℝ}
    (hp : 0 < p) (hps : p ≤ s) (hsr : s < r) (hpq : p ≤ q) (hqr : q ≤ r) {x : ι → E}
    (h : rademacherMoment r x ≤ K * rademacherMoment s x) :
    rademacherMoment q x ≤ K ^ ((1 / p - 1 / q) / (1 / s - 1 / r)) * rademacherMoment p x := by
  have hs : 0 < s := hp.trans_le hps
  have hq : 0 < q := hp.trans_le hpq
  have hr : 0 < r := hs.trans hsr
  rcases lt_or_ge K 0 with hK | hK
  · -- A negative multiplier forces every signed sum to have norm zero.
    have hall := (rademacherMoment_eq_zero_iff hr.ne' x).1 <| le_antisymm
      (h.trans (mul_nonpos_of_nonpos_of_nonneg hK.le (rademacherMoment_nonneg s x)))
      (rademacherMoment_nonneg r x)
    rw [(rademacherMoment_eq_zero_iff hq.ne' x).2 hall,
      (rademacherMoment_eq_zero_iff hp.ne' x).2 hall, mul_zero]
  let _ : MeasurableSpace (ι → ℤˣ) := ⊤
  have hmom {t : ℝ} (ht : 0 < t) := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment ht x
  have hinv {t : ℝ} (ht : 0 < t) : (ENNReal.ofReal t)⁻¹.toReal = 1 / t := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, one_div]
  have he : 0 ≤ (1 / p - 1 / q) / (1 / s - 1 / r) :=
    div_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hp hpq))
      (sub_nonneg.2 (one_div_le_one_div_of_le hs hsr.le))
  have key := eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul
    (f := fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) (μ := uniformOn Set.univ) (K := ENNReal.ofReal K)
    (ENNReal.ofReal_pos.2 hp).ne' (ENNReal.ofReal_le_ofReal hps)
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 hsr) (ENNReal.ofReal_le_ofReal hpq)
    (ENNReal.ofReal_le_ofReal hqr) (by rw [hmom hr]; exact ENNReal.ofReal_ne_top)
    (by rw [hmom hr, hmom hs, ← ENNReal.ofReal_mul hK]; exact ENNReal.ofReal_le_ofReal h)
  rw [hmom hq, hmom hp, hinv hp, hinv hq, hinv hs, hinv hr,
    ENNReal.ofReal_rpow_of_nonneg hK he, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hK _)
      (rademacherMoment_nonneg p x))] at key
  exact key

end TauCeti
