/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SmallTime
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousLimit
import TauCeti.Probability.Process.JumpWindow
import TauCeti.Topology.Order.Cadlag.GridSum
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The joint exponential formula for an increment of a Lévy process and its jumps

Let `X` be a Lévy process whose law at time `1` has the Lévy–Khintchine triplet `T`, with exponent
`ψ` and Lévy measure `ν`. Let `G : ℝ → ℂ` be a Borel function with nonpositive real part which
vanishes on a neighbourhood of `0`. Then, over a window `(a, b]`,

`E exp(i u (X b - X a) + ∑_{a < s ≤ b} G(ΔX_s))
  = exp((b - a) (ψ(u) + ∫ e^{iux} (e^{G(x)} - 1) ν(dx)))`,

where `ΔX_s = X s - X (s-)` (`TauCeti.IsLevyProcess.integral_cexp_add_finsum_mem_jump`). So the
increment and all sums over the jumps bounded away from `0` have an explicit joint law. For `u = 0`
and `G = -g ≤ 0` this is the Laplace functional of a Poisson random measure of intensity
`(b - a) ν`, which is how the jumps of `X` are identified as a Poisson random measure. For
`G(x) = 1_U(x) (i v x - i u x)` it splits as a product of a function of `u` and a function of `v`:
the increments of `X` without its jumps in `U` are independent of these jumps.

For a continuous `G` the exponent on the left is the limit, on almost every path, of its values
along the uniform grids of `[a, b]` (`IsCadlag.tendsto_sum_grid`). On the grid with `n` cells the
expectation is the `n`-th power of the expectation over one cell of length `(b - a) / n`, and the
small-time behaviour of `X` (`TauCeti.IsLevyProcessInLaw.tendsto_integral_div`) gives the limit.
Both sides pass to pointwise limits in `G`, which gives the formula for a Borel function.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9: there
  the joint law is found from exponential martingales instead (Lemma 9.8 and Theorem 9.9).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9.
-/

public section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet} {G : ℝ → ℂ} {ε : ℝ}

/-- `x ↦ e^{iux} (e^{G x} - 1)` is bounded by `2` when `G` has nonpositive real part. -/
private lemma norm_cexp_mul_cexp_sub_one_le (u x : ℝ) (hre : (G x).re ≤ 0) :
    ‖cexp (u * x * I) * (cexp (G x) - 1)‖ ≤ 2 := by
  have h₁ : ‖cexp (u * x * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (u * x)
  have h₂ : ‖cexp (G x)‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [norm_mul, h₁, one_mul]
  calc ‖cexp (G x) - 1‖ ≤ ‖cexp (G x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- `x ↦ e^{iux} (e^{G x} - 1)` is dominated by twice the indicator of `{ε ≤ |x|}` when `G` has
nonpositive real part and vanishes on `{|x| < ε}`. -/
private lemma norm_cexp_mul_cexp_sub_one_le_indicator (u x : ℝ) (hre : (G x).re ≤ 0)
    (h0 : |x| < ε → G x = 0) :
    ‖cexp (u * x * I) * (cexp (G x) - 1)‖ ≤ {x : ℝ | ε ≤ |x|}.indicator (fun _ ↦ 2) x := by
  by_cases hx : ε ≤ |x|
  · simpa [indicator_of_mem (show x ∈ {x : ℝ | ε ≤ |x|} from hx)] using
      norm_cexp_mul_cexp_sub_one_le u x hre
  · simpa [h0 (not_le.1 hx)] using indicator_nonneg (fun _ _ ↦ zero_le_two) x

private lemma integrable_indicator_two (T : LevyTriplet) (hε : 0 < ε) :
    Integrable ({x : ℝ | ε ≤ |x|}.indicator fun _ ↦ (2 : ℝ)) T.levyMeasure :=
  (integrable_indicator_iff (measurableSet_le measurable_const (by fun_prop))).2
    (integrableOn_const (T.measure_abs_ge_lt_top hε).ne)

private lemma integrable_cexp_mul_cexp_sub_one (T : LevyTriplet) (hG : Measurable G)
    (hre : ∀ x, (G x).re ≤ 0) (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) (u : ℝ) :
    Integrable (fun x : ℝ ↦ cexp (u * x * I) * (cexp (G x) - 1)) T.levyMeasure :=
  (integrable_indicator_two T hε).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ norm_cexp_mul_cexp_sub_one_le_indicator u x (hre x) (h0 x))

namespace IsLevyProcessInLaw

/-- The small-time behaviour `TauCeti.IsLevyProcessInLaw.tendsto_integral_div` for the
complex-valued function `x ↦ e^{iux} (e^{G x} - 1)`. -/
private lemma tendsto_integral_cexp_mul_cexp_sub_one_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) (hG : Continuous G) (hre : ∀ x, (G x).re ≤ 0)
    (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cexp (u * X t ω * I) * (cexp (G (X t ω)) - 1) ∂P) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  let h : ℝ → ℂ := fun x ↦ cexp (u * x * I) * (cexp (G x) - 1)
  have hc : Continuous h := by fun_prop
  have hb (x : ℝ) : ‖h x‖ ≤ 2 := norm_cexp_mul_cexp_sub_one_le u x (hre x)
  let hr : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ (h x).re) (by fun_prop) 2
    fun x ↦ (abs_re_le_norm _).trans (hb x)
  let hi : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ (h x).im) (by fun_prop) 2
    fun x ↦ (abs_im_le_norm _).trans (hb x)
  have hz (x : ℝ) (hx : |x| < ε) : h x = 0 := by simp [h, h0 x hx]
  have hlr := hX.tendsto_integral_div hT hr ⟨ε, hε, fun x hx ↦ by simp [hr, hz x hx]⟩
  have hli := hX.tendsto_integral_div hT hi ⟨ε, hε, fun x hx ↦ by simp [hi, hz x hx]⟩
  have hlim := (continuous_ofReal.tendsto _ |>.comp hlr).add
    ((continuous_ofReal.tendsto _ |>.comp hli).mul_const I)
  have hintν : Integrable h T.levyMeasure :=
    integrable_cexp_mul_cexp_sub_one T hG.measurable hre hε h0 u
  have hintP (t : ℝ≥0) : Integrable (fun ω ↦ h (X t ω)) P :=
    .of_bound (hc.measurable.comp (hX.measurable t)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ hb _)
  have hν := integral_re_add_im hintν
  simp only [coe_algebraMap, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex]
    at hν
  rw [← hν]
  refine hlim.congr fun t ↦ ?_
  have hP := integral_re_add_im (hintP t)
  simp only [coe_algebraMap, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex]
    at hP
  rw [show ∫ ω, cexp (u * X t ω * I) * (cexp (G (X t ω)) - 1) ∂P = ∫ ω, h (X t ω) ∂P from rfl,
    ← hP]
  simp only [comp_apply, hr, hi, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  push_cast
  ring

/-- To first order in `t`, `E exp(i u X t + G(X t))` is `1 + t (ψ(u) + ∫ e^{iux} (e^{G x} - 1) dν)`,
for a continuous `G`. -/
private lemma tendsto_integral_cexp_add_sub_one_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) (hG : Continuous G) (hre : ∀ x, (G x).re ≤ 0)
    (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cexp (u * X t ω * I + G (X t ω)) ∂P - 1) / (t : ℝ)) (𝓝[>] 0)
      (𝓝 (T.exponent u + ∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id),
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by simpa using ht.ne'⟩
  have hψ := (tendsto_inv_smul_exp_mul_ofReal_sub_one (T.exponent u)).comp hcoe
  refine (hψ.add
    (hX.tendsto_integral_cexp_mul_cexp_sub_one_div hT u hG hre hε h0)).congr fun t ↦ ?_
  have hm := hX.measurable t
  have := hG.measurable
  have hchar : ∫ ω, cexp (u * X t ω * I) ∂P = cexp (T.exponent u * (t : ℝ)) := by
    rw [mul_comm, ← hX.charFun_map hT, charFun_apply_real, integral_map hm.aemeasurable
      (by fun_prop)]
  have hint₁ : Integrable (fun ω ↦ cexp (u * X t ω * I)) P :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
      exact_mod_cast (norm_exp_ofReal_mul_I (u * X t ω)).le)
  have hint₂ : Integrable (fun ω ↦ cexp (u * X t ω * I) * (cexp (G (X t ω)) - 1)) P :=
    .of_bound (by fun_prop) 2 (ae_of_all _ fun ω ↦ norm_cexp_mul_cexp_sub_one_le u _ (hre _))
  have hsplit : ∫ ω, cexp (u * X t ω * I + G (X t ω)) ∂P =
      cexp (T.exponent u * (t : ℝ)) +
        ∫ ω, cexp (u * X t ω * I) * (cexp (G (X t ω)) - 1) ∂P := by
    rw [← hchar, ← integral_add hint₁ hint₂]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [Complex.exp_add]; ring)
  rw [hsplit, comp_apply, Complex.real_smul]
  push_cast
  ring

/-- Over the uniform grid of `[a, b]` with `n` cells, the expectation of the exponential of the
increment and of the sum of `G` over the increments of the cells is the `n`-th power of the
expectation over one cell. -/
private lemma integral_cexp_sum_grid_eq_pow (hX : IsLevyProcessInLaw X P) (u : ℝ)
    (hG : Measurable G) {a b : ℝ≥0} (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I + ∑ i ∈ Finset.range n,
        G (X (a + (i + 1) * ((b - a) / n)) ω - X (a + i * ((b - a) / n)) ω)) ∂P =
      (∫ ω, cexp (u * X ((b - a) / n) ω * I + G (X ((b - a) / n) ω)) ∂P) ^ n := by
  let φ : ℝ → ℂ := fun x ↦ cexp (u * x * I + G x)
  set c : ℝ≥0 := (b - a) / n with hc
  let t : ℕ → ℝ≥0 := fun i ↦ a + i * c
  have ht (i : ℕ) : a + ((i : ℝ≥0) + 1) * c = t (i + 1) := by simp [t]
  have hb : t n = b := by
    simp only [t, hc, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ≥0).2 hn),
      add_tsub_cancel_of_le hab]
  have hind := (hX.hasIndepIncrements.nat (t := t)
    fun i j hij ↦ by dsimp only [t]; gcongr).precomp (Fin.val_injective (n := n))
  have hcell (i : ℕ) : ∫ ω, φ (X (t (i + 1)) ω - X (t i) ω) ∂P = ∫ ω, φ (X c ω) ∂P := by
    have h := hX.identDistrib_eval_add_sub (t i) c
    rw [show t i + c = t (i + 1) by rw [← ht]; ring] at h
    exact (h.comp (u := φ) (by fun_prop)).integral_eq
  calc _ = ∫ ω, ∏ i : Fin n, φ (X (t (i + 1)) ω - X (t i) ω) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [φ, ← Complex.exp_sum, ht]
        rw [Fin.sum_univ_eq_sum_range
          (fun i ↦ (u * (X (t (i + 1)) ω - X (t i) ω : ℝ) * I + G (X (t (i + 1)) ω - X (t i) ω) :
            ℂ)) n, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← ofReal_sum,
          Finset.sum_range_sub (fun i ↦ X (t i) ω), hb]
        simp [t]
    _ = ∏ i : Fin n, ∫ ω, φ (X (t (i + 1)) ω - X (t i) ω) ∂P :=
        hind.integral_fun_prod_comp (f := fun _ ↦ φ)
          (fun i ↦ ((hX.measurable _).sub (hX.measurable _)).aemeasurable) fun i ↦ by
            fun_prop
    _ = _ := by simp only [hcell, Finset.prod_const, Finset.card_univ, Fintype.card_fin, φ]

/-- Along the uniform grids of `[a, b]`, the expectations of the exponentials of the increment
and of the sums of `G` over the increments of the cells converge. -/
private lemma tendsto_integral_cexp_sum_grid (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) (hG : Continuous G) (hre : ∀ x, (G x).re ≤ 0)
    (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) {a b : ℝ≥0} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I + ∑ i ∈ Finset.range n,
        G (X (a + (i + 1) * ((b - a) / n)) ω - X (a + i * ((b - a) / n)) ω)) ∂P) atTop
      (𝓝 (cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)))) := by
  have hpos : 0 < b - a := tsub_pos_of_lt hab
  let φ : ℝ → ℂ := fun x ↦ cexp (u * x * I + G x)
  -- The expectation over one cell is `1 + (b - a) L / n` to first order.
  have hmesh : Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ≥0)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_ge_atTop 1).mono fun n hn ↦ div_pos hpos (by exact_mod_cast hn)⟩
  have hlim := ((hX.tendsto_integral_cexp_add_sub_one_div hT u hG hre hε h0).comp
    hmesh).const_mul ((b - a : ℝ≥0) : ℂ)
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n : ℕ ↦ ∫ ω, φ (X ((b - a) / n) ω) ∂P - 1) (hlim.congr' ?_)).congr' ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hba : (((b - a : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hdiv (J c m : ℂ) (hc : c ≠ 0) (hm : m ≠ 0) : c * ((J - 1) / (c / m)) = m * (J - 1) := by
      field_simp
    simpa only [comp_apply, φ, NNReal.coe_div, NNReal.coe_natCast, ofReal_div, ofReal_natCast]
      using hdiv _ _ _ hba hn'
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [hX.integral_cexp_sum_grid_eq_pow u hG.measurable hab.le hn, add_sub_cancel]

end IsLevyProcessInLaw

namespace IsLevyProcess

/-- The exponential of an increment and of a sum over the jumps is bounded by `1`. -/
private lemma norm_cexp_add_finsum_le (u y : ℝ) {S : Set ℝ≥0} {f : ℝ≥0 → ℝ}
    (hre : ∀ x, (G x).re ≤ 0) (hfin : (S ∩ support fun s ↦ G (f s)).Finite) :
    ‖cexp (u * y * I + ∑ᶠ s ∈ S, G (f s))‖ ≤ 1 := by
  rw [Complex.exp_add, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp,
    Real.exp_le_one_iff, ← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin,
    re_sum]
  exact Finset.sum_nonpos fun _ _ ↦ hre _

/-- The exponential formula for a continuous function. -/
private lemma integral_cexp_add_finsum_mem_jump_of_continuous (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) (hG : Continuous G) (hre : ∀ x, (G x).re ≤ 0)
    (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) {a b : ℝ≥0} (hab : a < b) :
    ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, G (X s ω - leftLim (X · ω) s)) ∂P =
      cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  have := hG.measurable
  have := hX.measurable
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ by fun_prop) (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_)
    (hX.tendsto_integral_cexp_sum_grid hT u hG hre hε h0 hab)
  · rw [Complex.exp_add, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, norm_exp,
      Real.exp_le_one_iff, re_sum]
    exact Finset.sum_nonpos fun _ _ ↦ hre _
  · filter_upwards [hX.ae_isCadlag] with ω hω
    exact (continuous_exp.tendsto _).comp
      ((hω.tendsto_sum_grid hG hε (fun y hy ↦ h0 y hy) hab.le).const_add _)

/-- The exponential formula passes to pointwise limits of functions vanishing on a common
neighbourhood of `0`. -/
private lemma integral_cexp_add_finsum_mem_jump_of_tendsto (hX : IsLevyProcess X P) (u : ℝ)
    {f : ℕ → ℝ → ℂ} (hf : ∀ n, Measurable (f n)) (hre : ∀ n x, (f n x).re ≤ 0) (hε : 0 < ε)
    (hf0 : ∀ n x, |x| < ε → f n x = 0) (hlim : ∀ x, Tendsto (f · x) atTop (𝓝 (G x)))
    {a b : ℝ≥0} (hab : a ≤ b)
    (h : ∀ n, ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, f n (X s ω - leftLim (X · ω) s)) ∂P =
      cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (f n x) - 1) ∂T.levyMeasure))) :
    ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, G (X s ω - leftLim (X · ω) s)) ∂P =
      cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  have hG0 (x : ℝ) (hx : |x| < ε) : G x = 0 :=
    tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr fun n ↦ (hf0 n x hx).symm)
  have hν : Tendsto (fun n ↦ ∫ x : ℝ, cexp (u * x * I) * (cexp (f n x) - 1) ∂T.levyMeasure) atTop
      (𝓝 (∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (integrable_cexp_mul_cexp_sub_one T (hf n) (hre n) hε (hf0 n) u).1)
      (integrable_indicator_two T hε)
      (fun n ↦ ae_of_all _ fun x ↦
        norm_cexp_mul_cexp_sub_one_le_indicator u x (hre n x) (hf0 n x))
      (ae_of_all _ fun x ↦
        (((continuous_exp.tendsto _).comp (hlim x)).sub_const 1).const_mul _)
  have hP : Tendsto (fun n ↦ ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, f n (X s ω - leftLim (X · ω) s)) ∂P) atTop
      (𝓝 (∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, G (X s ω - leftLim (X · ω) s)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · -- The sums over the jumps are almost surely functions of the window of `X`.
      obtain ⟨Φ, hΦ, hΦeq⟩ := exists_stronglyMeasurable_finsum_mem_jump_eq (E := ℝ)
        (hf n).stronglyMeasurable hε (hf0 n) hab
      have := hΦ.measurable
      have := hX.measurable
      refine AEStronglyMeasurable.congr (f := fun ω ↦ cexp (u * (X b ω - X a ω : ℝ) * I +
        Φ fun s ↦ X s ω - X a ω)) (by fun_prop) ?_
      filter_upwards [hX.ae_isCadlag] with ω hω
      rw [hΦeq _ hω]
    · filter_upwards [hX.ae_isCadlag] with ω hω
      exact norm_cexp_add_finsum_le u _ (hre n)
        (hω.finite_Ioc_inter_support_jump hε (hf0 n) a b)
    · filter_upwards [hX.ae_isCadlag] with ω hω
      exact (continuous_exp.tendsto _).comp
        ((hω.tendsto_finsum_mem_jump hε hf0 hG0 hlim a b).const_add _)
  exact tendsto_nhds_unique hP
    (((continuous_exp.tendsto _).comp ((hν.const_add _).const_mul _)).congr fun n ↦ (h n).symm)

/-- **The joint exponential formula for an increment of a Lévy process and its jumps.** Let `X` be
a Lévy process whose law at time `1` has the triplet `T`, with exponent `ψ` and Lévy measure `ν`.
For a measurable `G : ℝ → ℂ` with nonpositive real part which vanishes on `{|x| < ε}`, `ε > 0`,

`E exp(i u (X b - X a) + ∑_{a < s ≤ b} G(ΔX_s))
  = exp((b - a) (ψ(u) + ∫ e^{iux} (e^{G(x)} - 1) ν(dx)))`,

where `ΔX_s = X s - X (s-)`. The sum over the jumps is a finite sum on every càdlàg path. -/
theorem integral_cexp_add_finsum_mem_jump (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (u : ℝ) (hG : Measurable G) (hre : ∀ x, (G x).re ≤ 0)
    (hε : 0 < ε) (h0 : ∀ x, |x| < ε → G x = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, G (X s ω - leftLim (X · ω) s)) ∂P =
      cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (G x) - 1) ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hab
  · simp
  -- `ρ` retracts the plane onto the half-plane of nonpositive real part.
  let ρ : ℂ → ℂ := fun z ↦ (min z.re 0 : ℝ) + z.im * I
  have hρ : Continuous ρ := by fun_prop
  have hρre (z : ℂ) : (ρ z).re ≤ 0 := by simp [ρ]
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρid (z : ℂ) (hz : z.re ≤ 0) : ρ z = z := by simp [ρ, hz, re_add_im]
  have hvan (f : ℝ → ℂ) (hf : EqOn f 0 (Metric.closedBall 0 (ε / 2))) (x : ℝ) (hx : |x| < ε / 2) :
      ρ (f x) = 0 := by
    rw [hf (mem_closedBall_zero_iff.2 hx.le), Pi.zero_apply, hρ0]
  -- The formula for `ρ ∘ f` passes to pointwise limits in `f`.
  have key := hG.stronglyMeasurable.induction_continuous_tendsto_of_eqOn_zero
    (K := Metric.closedBall 0 (ε / 2)) (U := Metric.ball 0 ε) Metric.isClosed_closedBall
    Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self hε))
    (motive := fun f ↦ ∫ ω, cexp (u * (X b ω - X a ω : ℝ) * I +
        ∑ᶠ s ∈ Ioc a b, ρ (f (X s ω - leftLim (X · ω) s))) ∂P =
      cexp ((b - a : ℝ≥0) * (T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp (ρ (f x)) - 1) ∂T.levyMeasure)))
    (fun f hf hf0 ↦ hX.integral_cexp_add_finsum_mem_jump_of_continuous hT u (G := ρ ∘ f)
      (hρ.comp hf) (fun x ↦ hρre _) (half_pos hε) (hvan f hf0) hab)
    (fun f g hf hf0 hlim ih ↦ hX.integral_cexp_add_finsum_mem_jump_of_tendsto u
      (fun n ↦ hρ.measurable.comp (hf n).measurable) (fun n x ↦ hρre _) (half_pos hε)
      (fun n ↦ hvan _ (hf0 n)) (fun x ↦ (hρ.tendsto _).comp (hlim x)) hab.le ih)
    fun x hx ↦ h0 x (mem_ball_zero_iff.1 hx)
  simpa only [hρid _ (hre _)] using key

end IsLevyProcess

end TauCeti
