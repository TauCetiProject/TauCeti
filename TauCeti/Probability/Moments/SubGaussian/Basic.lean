/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Moments.Basic

/-!
# Basic properties of sub-Gaussian moment-generating functions

A sub-Gaussian moment-generating function bound forces the total mass to be at most `1`, so the
measure is finite; the zero random variable satisfies the bound exactly when the total mass is at
most `1`, and a random variable has variance proxy `0` exactly when, in addition, it vanishes
almost everywhere.

Under a zero or probability measure, the quadratic MGF bound forces a sub-Gaussian random
variable to have mean zero and bounds its second moment by the variance proxy. The bound is
monotone in the proxy and, under any measure, bounds the first absolute moment by `√(2c)`. If
`Y` minus its mean is sub-Gaussian with proxy `c` and `Y ≤ a` with probability more than
`exp (-ε² / (2 c))` for some `ε ≥ 0`, then the mean of `Y` is at most `a + ε`
(`ProbabilityTheory.HasSubgaussianMGF.integral_le_add`). A sub-Gaussian bound whose proxy is the
supremum of a real family, available whenever that family is bounded above, gives a tail bound
with that supremum, read as `0` for an unbounded family
(`ProbabilityTheory.measure_lt_le_of_bddAbove_imp_hasSubgaussianMGF`). By
Fatou's lemma, an almost everywhere limit of sub-Gaussian random variables with a common variance
proxy is sub-Gaussian with the same proxy; in particular a fixed proxy survives uniform
approximation (`ProbabilityTheory.HasSubgaussianMGF.of_forall_exists_abs_sub_le`), so a Lipschitz
function inherits the concentration of its smooth approximations.

Let `S` be almost everywhere strongly measurable for a sub-σ-algebra `m`. An increment `X` whose
conditional exponential moment given `m` at the rate `t` is at most `K` multiplies the
moment-generating function at `t` by at most `K`
(`ProbabilityTheory.mgf_add_le_of_condExp_exp_mul_le`). So if `S` is sub-Gaussian, `X` has
exponential moments at every rate, and the conditional ones are at most `exp (w * t ^ 2 / 2)`, then
`S + X` is sub-Gaussian and `w` adds to the variance proxy
(`ProbabilityTheory.HasSubgaussianMGF.add_of_condExp_exp_mul_le`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace ProbabilityTheory

/-- Let `S` be almost everywhere strongly measurable for a sub-σ-algebra `m`. If the conditional
exponential moment of `X` given `m` at the rate `t` is at most `K`, then the moment-generating
function of `S + X` at `t` is at most `K` times that of `S`. The exponentials of `t S` and `t X` are
assumed integrable. That of `t (S + X)` need not be: otherwise the left side is `0` by convention.
The measure need not be finite. -/
theorem mgf_add_le_of_condExp_exp_mul_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {S X : Ω → ℝ} {t K : ℝ} (hm : m ≤ mΩ) (hSm : AEStronglyMeasurable[m] S μ)
    (hS : Integrable (fun ω ↦ exp (t * S ω)) μ) (hX : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hXm : μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ K) :
    mgf (fun ω ↦ S ω + X ω) μ t ≤ K * mgf S μ t := by
  -- `μ` is σ-finite on `m`, because it integrates the exponential of an `m`-measurable function.
  obtain ⟨S', hS'm, hS'⟩ := hSm
  have hS'int : Integrable (fun ω ↦ exp (t * S' ω)) μ :=
    hS.congr (hS'.mono fun ω h ↦ by simp only [h])
  have : SigmaFinite (μ.trim hm) := @Measure.sigmaFinite_of_integrable_exp _ m _ _ <|
    hS'int.trim hm (Real.continuous_exp.comp_stronglyMeasurable (hS'm.const_mul t))
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hK : 0 ≤ K := by
    obtain ⟨ω, h0, h1⟩ := ((condExp_nonneg (m := m) (μ := μ) (.of_forall fun ω ↦
      (exp_pos (t * X ω)).le)).and hXm).exists
    exact h0.trans h1
  by_cases hSX : Integrable (fun ω ↦ exp (t * (S ω + X ω))) μ
  swap
  · rw [mgf, integral_undef hSX]
    exact mul_nonneg hK mgf_nonneg
  simp only [mgf, mul_add, exp_add] at hSX ⊢
  refine TauCeti.MeasureTheory.integral_mul_le_of_condExp_le hm
    (Real.continuous_exp.comp_aestronglyMeasurable
      (AEStronglyMeasurable.const_mul ⟨S', hS'm, hS'⟩ t)) hS hX hSX ?_
  filter_upwards [hXm] with ω hω
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left hω (exp_pos _).le

end ProbabilityTheory

namespace ProbabilityTheory.HasSubgaussianMGF

/-- Monotonicity of `HasSubgaussianMGF` in the variance proxy. -/
theorem mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) : HasSubgaussianMGF X c₂ μ :=
  ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans <| by gcongr⟩

/-- A sub-Gaussian moment-generating function bound forces the total mass to be at most `1`. -/
theorem measure_univ_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : μ Set.univ ≤ 1 := by
  simpa using (HasSubgaussianMGF_iff_kernel.1 h).measure_univ_le_one

/-- A measure carrying a random variable with a sub-Gaussian moment-generating function bound is
finite. -/
theorem isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : IsFiniteMeasure μ :=
  ⟨h.measure_univ_le_one.trans_lt ENNReal.one_lt_top⟩

/-- A sub-Gaussian moment-generating function bound forces the real-valued total mass to be at
most `1`: it is the moment-generating function at `0`. -/
theorem measureReal_univ_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : μ.real Set.univ ≤ 1 := by
  simpa using h.mgf_le 0

/-- **Adding a conditionally sub-Gaussian variable.** Let `S` be sub-Gaussian and almost everywhere
strongly measurable for a sub-σ-algebra `m`, and let `X` have exponential moments at every rate. If
the conditional exponential moments of `X` given `m` are at most `exp (w * t ^ 2 / 2)`, then `S + X`
is sub-Gaussian and the variance proxies add up. The counterpart for Mathlib's kernel predicate,
which needs a standard Borel space, is
`ProbabilityTheory.HasSubgaussianMGF.add_of_hasCondSubgaussianMGF`. -/
theorem add_of_condExp_exp_mul_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {S X : Ω → ℝ} {v w : ℝ≥0} (hS : HasSubgaussianMGF S v μ) (hm : m ≤ mΩ)
    (hSm : AEStronglyMeasurable[m] S μ) (hX : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hXm : ∀ t, μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp (w * t ^ 2 / 2)) :
    HasSubgaussianMGF (fun ω ↦ S ω + X ω) (v + w) μ := by
  have hint (t : ℝ) : Integrable (fun ω ↦ exp (t * (S ω + X ω))) μ :=
    TauCeti.integrable_exp_mul_add_of_integrable_exp_two_mul (hS.integrable_exp_mul _) (hX _)
  refine ⟨hint, fun t ↦ ?_⟩
  calc mgf (fun ω ↦ S ω + X ω) μ t ≤ exp (w * t ^ 2 / 2) * mgf S μ t :=
        mgf_add_le_of_condExp_exp_mul_le hm hSm (hS.integrable_exp_mul t) (hX t) (hXm t)
    _ ≤ exp (w * t ^ 2 / 2) * exp (v * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le
    _ = exp ((v + w : ℝ≥0) * t ^ 2 / 2) := by rw [← exp_add, NNReal.coe_add]; ring_nf

/-- Under a zero or probability measure, a sub-Gaussian MGF bound forces the expectation to
vanish. -/
theorem integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) : μ[X] = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · simp
  have hset := hX.integrableExpSet_eq_univ
  have hm : 0 ∈ interior (integrableExpSet X μ) := by simp [hset]
  let g : ℝ → ℝ := (fun t ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) - mgf X μ
  have hmin : IsLocalMin g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [g, Pi.sub_apply] using sub_nonneg.mpr (hX.mgf_le t)
  have hd : HasDerivAt g (-μ[X]) 0 := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) 0 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (c : ℝ)).div_const 2 |>.exp
        using 1 <;> simp
    have hx : HasDerivAt (mgf X μ) μ[X] 0 := by
      simpa using hasDerivAt_mgf hm
    simpa only [g, zero_sub] using he.sub hx
  exact neg_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)

/-- Under a zero or probability measure, the second moment of a sub-Gaussian random variable is at
most its variance proxy. -/
theorem integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · simp
  have hm (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
    simp [hX.integrableExpSet_eq_univ]
  let g : ℝ → ℝ := (fun t ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) - mgf X μ
  have hmin : IsLocalMin g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [g, Pi.sub_apply] using sub_nonneg.mpr (hX.mgf_le t)
  have he (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp ((c : ℝ) * t ^ 2 / 2))
      (Real.exp ((c : ℝ) * t ^ 2 / 2) * ((c : ℝ) * t)) t := by
    convert! (((hasDerivAt_id t).pow 2).const_mul (c : ℝ)).div_const 2 |>.exp using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  have hderiv : deriv g = fun t ↦ Real.exp ((c : ℝ) * t ^ 2 / 2) * ((c : ℝ) * t) -
      deriv (mgf X μ) t := by
    funext t
    exact ((he t).sub (differentiableAt_mgf (hm t)).hasDerivAt).deriv
  have hx : HasDerivAt (deriv (mgf X μ)) (∫ ω, X ω ^ 2 ∂μ) 0 := by
    simpa only [iteratedDeriv_one, Nat.reduceAdd, zero_mul, exp_zero, mul_one] using
      hasDerivAt_iteratedDeriv_mgf (hm 0) 1
  have hsecond : HasDerivAt (deriv g) ((c : ℝ) - ∫ ω, X ω ^ 2 ∂μ) 0 := by
    rw [hderiv]
    convert! ((he 0).mul ((hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ))).sub hx using 1
    simp
  have hnonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin
    ((he 0).continuousAt.sub (differentiableAt_mgf (hm 0)).continuousAt) hmin
  rw [hsecond.deriv] at hnonneg
  linarith

/-- The first absolute moment of a sub-Gaussian random variable is at most `√(2c)`. -/
theorem integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : ∫ x, |X x| ∂μ ≤ sqrt (2 * c) := by
  by_cases hc : c = 0
  · subst c
    simpa using (integral_congr_ae <|
      h.ae_eq_zero_of_hasSubgaussianMGF_zero.fun_comp abs).le
  have hc' : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  let t : ℝ := sqrt (2 / c)
  have ht : 0 < t := sqrt_pos.2 (div_pos (by norm_num) hc')
  have ht2 : (c : ℝ) * t ^ 2 / 2 = 1 := by
    dsimp [t]
    rw [sq_sqrt (by positivity)]
    field_simp
  have hts : t * sqrt (2 * c) = 2 := by
    rw [← sqrt_mul (by positivity : 0 ≤ 2 / (c : ℝ))]
    field_simp
    apply (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  -- Normalize the exponential comparison at the scale of the variance proxy.
  have hpoint (x : Ω) :
      t * |X x| ≤ (exp (t * X x) + exp ((-t) * X x)) * exp (-1) := by
    calc t * |X x|
        ≤ exp (t * |X x| - 1) := by simpa using add_one_le_exp (t * |X x| - 1)
      _ = exp |t * X x| * exp (-1) := by rw [abs_mul, abs_of_pos ht, ← exp_add, sub_eq_add_neg]
      _ ≤ (exp (t * X x) + exp ((-t) * X x)) * exp (-1) := by
        simpa only [neg_mul] using mul_le_mul_of_nonneg_right (exp_abs_le (t * X x))
          (exp_pos (-1)).le
  have hbound : t * ∫ x, |X x| ∂μ ≤ 2 := by
    calc t * ∫ x, |X x| ∂μ
        ≤ (mgf X μ t + mgf X μ (-t)) * exp (-1) := by
          simpa only [Pi.add_apply, integral_const_mul, integral_mul_const,
            integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t)), mgf] using
            integral_mono (h.integrable.abs.const_mul t)
              (((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).mul_const
                (exp (-1))) hpoint
      _ ≤ (exp (c * t ^ 2 / 2) + exp (c * (-t) ^ 2 / 2)) * exp (-1) :=
        mul_le_mul_of_nonneg_right (add_le_add (h.mgf_le t) (h.mgf_le (-t)))
          (exp_pos (-1)).le
      _ = 2 := by rw [neg_sq, ht2, ← two_mul, mul_assoc, ← exp_add]; norm_num
  exact (mul_le_mul_iff_right₀ ht).1 (hbound.trans_eq hts.symm)

/-- A random variable is integrable if subtracting a constant makes it sub-Gaussian. -/
theorem integrable_of_sub_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF (fun ω ↦ X ω - a) c μ) :
    Integrable X μ := by
  have := h.isFiniteMeasure
  simpa only [sub_add_cancel] using h.integrable.fun_add (integrable_const a)

/-- The one-sided sub-Gaussian tail bound for a strict inequality, in measure form. -/
theorem measure_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u) :
    μ {ω | u < X ω} ≤ ENNReal.ofReal (exp (-u ^ 2 / (2 * c))) := by
  have := h.isFiniteMeasure
  refine (measure_mono (Set.ofPred_subset_ofPred_of_imp fun ω ↦ le_of_lt)).trans ?_
  rw [← ofReal_measureReal (s := {ω | u ≤ X ω})]
  exact ENNReal.ofReal_le_ofReal (h.measure_ge_le hu)

/-- **From a quantile to the mean.** If `Y` minus its mean is sub-Gaussian with variance proxy
`c` and `Y ≤ a` with probability more than `exp (-ε² / (2 c))` for some `ε ≥ 0`, then the mean of
`Y` is at most `a + ε`. -/
theorem integral_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {c : ℝ≥0} (hY : HasSubgaussianMGF (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) c μ) {a ε : ℝ}
    (hε : 0 ≤ ε) (ha : exp (-ε ^ 2 / (2 * c)) < μ.real {ω | Y ω ≤ a}) :
    ∫ ω, Y ω ∂μ ≤ a + ε := by
  have := hY.isFiniteMeasure
  by_contra! hlt
  -- The lower tail at `ε` has probability at most `exp (-ε² / (2 c))`, but it contains `{Y ≤ a}`.
  refine (ha.trans_le ((measureReal_mono fun ω hω ↦ ?_).trans (hY.neg.measure_ge_le hε))).false
  simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hω ⊢
  linarith

/-- An almost everywhere limit, along a countably generated filter, of random variables that are
frequently sub-Gaussian with variance proxy `c` is sub-Gaussian with variance proxy `c`. -/
theorem of_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → Ω → ℝ} {Y : Ω → ℝ} {c : ℝ≥0}
    (h : ∃ᶠ i in l, HasSubgaussianMGF (X i) c μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Y ω))) : HasSubgaussianMGF Y c μ := by
  obtain ⟨u, hu, hX⟩ := exists_seq_forall_of_frequently h
  -- Apply Fatou's lemma to the exponentials along a sequence of sub-Gaussian terms.
  have hexp (t : ℝ) :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ exp (t * X (u n) ω)) atTop (𝓝 (exp (t * Y ω))) :=
    hlim.mono fun ω hω ↦ ((hω.comp hu).const_mul t).rexp
  have hint (t : ℝ) : ∀ᶠ n in atTop, Integrable (fun ω ↦ exp (t * X (u n) ω)) μ :=
    .of_forall fun n ↦ (hX n).integrable_exp_mul t
  have hpos (t : ℝ) : ∀ᶠ n in atTop, 0 ≤ᵐ[μ] fun ω ↦ exp (t * X (u n) ω) :=
    .of_forall fun _ ↦ .of_forall fun _ ↦ (exp_pos _).le
  have hbound (t : ℝ) :
      ∃ᶠ n in atTop, ∫ ω, exp (t * X (u n) ω) ∂μ ≤ exp (c * t ^ 2 / 2) :=
    .of_forall fun n ↦ by
      rw [← mgf]
      exact (hX n).mgf_le t
  refine ⟨fun t ↦ TauCeti.integrable_of_tendsto_of_integral_le (hint t) (hpos t) (hexp t)
    (hbound t), fun t ↦ ?_⟩
  rw [mgf]
  exact TauCeti.integral_le_of_tendsto_of_integral_le (hint t) (hpos t) (hexp t) (hbound t)

/-- Sub-Gaussianity with a fixed variance proxy is stable under uniform approximation: if for
every `ε > 0` some `c`-sub-Gaussian variable is within `ε` of `X` almost everywhere, then `X` is
`c`-sub-Gaussian. -/
theorem of_forall_exists_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0}
    (h : ∀ ε > 0, ∃ Y : Ω → ℝ, HasSubgaussianMGF Y c μ ∧ ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ ε) :
    HasSubgaussianMGF X c μ := by
  choose Y hY hXY using h
  -- `X` is the almost-everywhere limit of the approximants at `ε = 1 / (n + 1)`.
  refine of_tendsto (l := atTop) (X := fun n : ℕ ↦ Y (1 / (n + 1)) (by positivity))
    (.of_forall fun n ↦ hY _ _) ?_
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hXY (1 / (n + 1)) (by positivity)] with ω hω
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [Real.dist_eq, abs_sub_comm]
  exact hω n

end ProbabilityTheory.HasSubgaussianMGF

namespace ProbabilityTheory

/-- The zero random variable has a sub-Gaussian moment-generating function bound, with any
variance proxy, exactly when the total mass is at most `1`. -/
@[simp]
theorem hasSubgaussianMGF_fun_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : ℝ≥0} : HasSubgaussianMGF (fun _ : Ω ↦ (0 : ℝ)) c μ ↔ μ Set.univ ≤ 1 := by
  refine ⟨HasSubgaussianMGF.measure_univ_le_one, fun hμ ↦ ?_⟩
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  refine ⟨fun t ↦ by simp, fun t ↦ ?_⟩
  have hreal : μ.real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  calc mgf (fun _ ↦ (0 : ℝ)) μ t = μ.real Set.univ := mgf_zero_fun
    _ ≤ 1 := hreal
    _ ≤ exp ((c : ℝ) * t ^ 2 / 2) := Real.one_le_exp (by positivity)

/-- A random variable has a sub-Gaussian moment-generating function bound with variance proxy `0`
exactly when it vanishes almost everywhere and the total mass is at most `1`. -/
@[simp]
theorem hasSubgaussianMGF_zero_proxy_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} : HasSubgaussianMGF X 0 μ ↔ (∀ᵐ ω ∂μ, X ω = 0) ∧ μ Set.univ ≤ 1 :=
  ⟨fun h ↦ ⟨h.ae_eq_zero_of_hasSubgaussianMGF_zero, h.measure_univ_le_one⟩,
    fun ⟨hX, hμ⟩ ↦ (hasSubgaussianMGF_fun_zero_iff.2 hμ).congr (hX.mono fun _ h ↦ h.symm)⟩

/-- **Tail bound with the supremum of a family of variance proxies.** Let `μ` have total mass at
most `1`, and suppose `Y` is sub-Gaussian with variance proxy `(⨆ i, V i).toNNReal` whenever the
real family `V` is bounded above. Then `μ {u < Y} ≤ exp (-u² / (2 ⨆ i, V i))` for every `u ≥ 0`.
When `⨆ i, V i` is nonpositive the right side is at least `1`, so the bound is trivial. The
hypothesis `hY` is vacuous only when `V` is not bounded above; then `⨆ i, V i` is `0` in Lean. -/
theorem measure_lt_le_of_bddAbove_imp_hasSubgaussianMGF {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {V : ι → ℝ} (hμ : μ Set.univ ≤ 1)
    (hY : BddAbove (Set.range V) → HasSubgaussianMGF Y (⨆ i, V i).toNNReal μ) {u : ℝ}
    (hu : 0 ≤ u) :
    μ {ω | u < Y ω} ≤ ENNReal.ofReal (exp (-u ^ 2 / (2 * ⨆ i, V i))) := by
  rcases le_or_gt (⨆ i, V i) 0 with hV | hV
  · refine ((measure_mono (Set.subset_univ _)).trans hμ).trans
      (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
    exact div_nonneg_of_nonpos (neg_nonpos.2 (sq_nonneg u)) (by linarith)
  have hb : BddAbove (Set.range V) := by
    by_contra h
    rw [Real.iSup_of_not_bddAbove h] at hV
    exact hV.false
  simpa only [Real.coe_toNNReal _ hV.le] using (hY hb).measure_gt_le hu

end ProbabilityTheory
