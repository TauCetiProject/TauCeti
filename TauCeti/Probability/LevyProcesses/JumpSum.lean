/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SmallTime
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Topology.Order.Cadlag.GridSum

/-!
# The expected sum of a function of the jumps of a Lévy process over a time window

Let `X` be a Lévy process whose law at time `1` has the Lévy–Khintchine triplet `T`, with Lévy
measure `ν`, and let `f` be bounded, continuous and zero on a neighbourhood of `0`. On a càdlàg
path only finitely many jumps `ΔX_s = X s - X (s-)` in a window `(a, b]` lie where `f` is nonzero,
and

`E ∑_{a < s ≤ b} f(ΔX_s) = (b - a) ∫ f dν`.

So `ν` is the intensity per unit time of the jumps of the paths: this is the compensation formula
for the jumps of `X` in one time window, tested against a function of the jump. More generally the
identity holds after multiplying by a bounded random variable `Z` independent of the increments of
`X` after time `a`, such as a bounded function of the path up to time `a`:
`E[Z ∑_{a < s ≤ b} f(ΔX_s)] = E[Z] (b - a) ∫ f dν`.

The proof approximates the sum over the jumps by the sums `S_n = ∑_{i < n} f(X t_{i+1} - X t_i)`
over the uniform grid `t_i = a + i (b - a) / n`, which converge to it on every càdlàg path
(`IsCadlag.tendsto_sum_grid`). The increments are independent with the law of `X ((b - a) / n)`,
so `E S_n = n E f(X ((b - a) / n))`, which tends to `(b - a) ∫ f dν` by the small-time behaviour of
the law of `X t` (`TauCeti.IsLevyProcessInLaw.tendsto_integral_div`). The same computation for
`f²` and independence bound `E S_n²`, so the sums are uniformly integrable and their expectations
converge to the expectation of the limit.

## Main results

* `TauCeti.IsLevyProcess.integral_mul_finsum_jump`: `E[Z ∑_{a < s ≤ b} f(ΔX_s)] =
  E[Z] (b - a) ∫ f dν` for bounded `Z` independent of the increments after time `a`.
* `TauCeti.IsLevyProcess.integrable_finsum_jump`, `TauCeti.IsLevyProcess.integral_finsum_jump`:
  the sum over the jumps in `(a, b]` is integrable, with expectation `(b - a) ∫ f dν`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 4.4 (the compensation formula, derived there from the Poisson random measure of the
  jumps).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9 and Theorem 19.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Function Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace IsLevyProcessInLaw

/-- A bounded continuous function of a random variable is integrable under a Lévy process in
law, whose measure is a probability measure. -/
private lemma integrable_comp (hX : IsLevyProcessInLaw X P) (g : ℝ →ᵇ ℝ) {Y : Ω → ℝ}
    (hY : Measurable Y) : Integrable (fun ω ↦ g (Y ω)) P :=
  have := hX.isProbabilityMeasure
  .of_bound (g.continuous.measurable.comp hY).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)

/-- The increment of `X` over the `i`-th cell of the grid `a + i c` has the law of `X c`. -/
private lemma integral_comp_grid (hX : IsLevyProcessInLaw X P) (g : ℝ →ᵇ ℝ) (a c : ℝ≥0)
    (i : ℕ) :
    ∫ ω, g (X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω) ∂P = ∫ ω, g (X c ω) ∂P := by
  have h : a + ((i + 1 : ℕ) : ℝ≥0) * c = a + i * c + c := by push_cast; ring
  rw [h]
  exact ((hX.identDistrib_eval_add_sub (a + i * c) c).comp g.continuous.measurable).integral_eq

/-- The expected sum of `g` over the increments of `X` along the grid `a + i c`, `i ≤ n`, is
`n E g(X c)`. -/
private lemma integral_sum_grid (hX : IsLevyProcessInLaw X P) (g : ℝ →ᵇ ℝ) (a c : ℝ≥0)
    (n : ℕ) :
    ∫ ω, ∑ i ∈ range n, g (X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω) ∂P =
      n * ∫ ω, g (X c ω) ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ hX.integrable_comp g
    (Y := fun ω ↦ X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω)
    ((hX.measurable _).sub (hX.measurable _))]
  simp only [hX.integral_comp_grid g a c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The second moment of the sum of `g` over the increments of `X` along the grid `a + i c`,
`i ≤ n`, is at most `n E g²(X c) + (n E g(X c))²`: the increments are independent. -/
private lemma integral_sum_grid_sq_le (hX : IsLevyProcessInLaw X P) (g : ℝ →ᵇ ℝ) (a c : ℝ≥0)
    (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, g (X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω)) ^ 2 ∂P ≤
      n * ∫ ω, (g * g) (X c ω) ∂P + (n * ∫ ω, g (X c ω) ∂P) ^ 2 := by
  have := hX.isProbabilityMeasure
  set D : ℕ → Ω → ℝ := fun i ω ↦ X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω with hD
  have hDm (i : ℕ) : Measurable (D i) := (hX.measurable _).sub (hX.measurable _)
  set m := ∫ ω, g (X c ω) ∂P
  set m₂ := ∫ ω, (g * g) (X c ω) ∂P
  have hind := hX.hasIndepIncrements.nat (t := fun i : ℕ ↦ a + i * c)
    fun i j hij ↦ by dsimp only; gcongr
  have hint (i j : ℕ) : Integrable (fun ω ↦ g (D i ω) * g (D j ω)) P := by
    exact (hX.integrable_comp g (hDm j)).bdd_mul (hX.integrable_comp g (hDm i)).aestronglyMeasurable
      (c := ‖g‖) (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  have hterm (i j : ℕ) : ∫ ω, g (D i ω) * g (D j ω) ∂P ≤ (if i = j then m₂ else 0) + m ^ 2 := by
    by_cases hij : i = j
    · subst hij
      have h := hX.integral_comp_grid (g * g) a c i
      simp only [FunLike.coe_mul, Pi.mul_apply] at h
      simp only [hD, h, ↓reduceIte, m₂, FunLike.coe_mul, Pi.mul_apply]
      nlinarith [sq_nonneg m]
    · simp only [hij, ↓reduceIte, zero_add]
      have h := ((hind.indepFun hij).comp g.continuous.measurable
        g.continuous.measurable).integral_fun_mul_eq_mul_integral
        (g.continuous.measurable.comp (hDm i)).aestronglyMeasurable
        (g.continuous.measurable.comp (hDm j)).aestronglyMeasurable
      refine le_of_eq (h.trans ?_)
      simp only [comp_apply, hX.integral_comp_grid g a c, m, sq]
  calc ∫ ω, (∑ i ∈ range n, g (D i ω)) ^ 2 ∂P
      = ∑ i ∈ range n, ∑ j ∈ range n, ∫ ω, g (D i ω) * g (D j ω) ∂P := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, ((if i = j then m₂ else 0) + m ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = n * m₂ + (n * m) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_ite_of_true fun _ hi ↦ hi]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Along the uniform grids of `[a, b]`, `a < b`, with `n` cells, `n E g(X ((b - a) / n))` tends to
`(b - a) ∫ g dν` for `g` bounded, continuous and zero near `0`. -/
private lemma tendsto_mul_integral_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (g : ℝ →ᵇ ℝ) (hg : ∃ ε > 0, ∀ x, |x| < ε → g x = 0)
    {a b : ℝ≥0} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ n * ∫ ω, g (X ((b - a) / n) ω) ∂P) atTop
      (𝓝 (((b - a : ℝ≥0) : ℝ) * ∫ x, g x ∂T.levyMeasure)) := by
  have hpos : (0 : ℝ≥0) < b - a := tsub_pos_of_lt hab
  have hc : Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ≥0)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_ge_atTop 1).mono fun n hn ↦ div_pos hpos (by exact_mod_cast hn)⟩
  refine (((hX.tendsto_integral_div hT g hg).comp hc).const_mul ((b - a : ℝ≥0) : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hba : ((b - a : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [comp_apply, NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-- The sums of a bounded continuous `f`, zero near `0`, over the increments of `X` along the
uniform grids of `[a, b]`, `a < b`, are bounded in `L²`. -/
private lemma exists_eLpNorm_sum_grid_le (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0)
    {a b : ℝ≥0} (hab : a < b) :
    ∃ M : ℝ, ∀ n : ℕ, eLpNorm (fun ω ↦ ∑ i ∈ range n,
      f (X (a + ((i + 1 : ℕ) : ℝ≥0) * ((b - a) / n)) ω - X (a + i * ((b - a) / n)) ω)) 2 P ≤
        ENNReal.ofReal M := by
  have := hX.isProbabilityMeasure
  obtain ⟨ε, hε, hf0⟩ := hf
  -- `n E f²(X ((b - a) / n))` and `n E f(X ((b - a) / n))` converge, hence are bounded.
  obtain ⟨A, hA⟩ := (hX.tendsto_mul_integral_div hT (f * f)
    ⟨ε, hε, fun x hx ↦ by simp [hf0 x hx]⟩ hab).bddAbove_range
  obtain ⟨B, hB⟩ := (continuous_abs.tendsto _ |>.comp
    (hX.tendsto_mul_integral_div hT f ⟨ε, hε, hf0⟩ hab)).bddAbove_range
  refine ⟨√(A + B ^ 2), fun n ↦ ?_⟩
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ range n,
    f (X (a + ((i + 1 : ℕ) : ℝ≥0) * ((b - a) / n)) ω - X (a + i * ((b - a) / n)) ω)
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ ↦
    f.continuous.measurable.comp ((hX.measurable _).sub (hX.measurable _))
  have hle : ∫ ω, S ω ^ 2 ∂P ≤ A + B ^ 2 :=
    (hX.integral_sum_grid_sq_le f a ((b - a) / n) n).trans (add_le_add (hA ⟨n, rfl⟩)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ⟨n, rfl⟩) 2))
  -- `|S| ≤ n ‖f‖`, so `S²` is integrable.
  have hint : Integrable (fun ω ↦ S ω ^ 2) P :=
    .of_bound (hSm.pow_const 2).aestronglyMeasurable ((n * ‖f‖) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
      simpa using Finset.sum_le_card_nsmul (range n) _ ‖f‖ fun i _ ↦
        (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _))
  refine (memLp_two_and_eLpNorm_le_of_lintegral_sq_le hSm.aestronglyMeasurable
    (Real.sqrt_nonneg _) ?_).2
  rw [Real.sq_sqrt ((integral_nonneg fun _ ↦ sq_nonneg _).trans hle)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- For `Z` independent of the increments of `X` after time `a`, the sum `S` of `g` over the
increments along the grid `a + i c`, `i ≤ n`, satisfies `E[Z S] = E[Z] n E g(X c)`. -/
private lemma integral_mul_sum_grid (hX : IsLevyProcessInLaw X P) (g : ℝ →ᵇ ℝ) (a c : ℝ≥0)
    (n : ℕ) {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P)
    (hZ : IndepFun Z (fun ω (u : Ici a) ↦ X u ω - X a ω) P) :
    ∫ ω, Z ω * ∑ i ∈ range n, g (X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω) ∂P =
      (∫ ω, Z ω ∂P) * (n * ∫ ω, g (X c ω) ∂P) := by
  -- The sum is a function of the increments after time `a`.
  let Φ : (Ici a → ℝ) → ℝ := fun y ↦ ∑ i ∈ range n,
    g (y ⟨a + ((i + 1 : ℕ) : ℝ≥0) * c, mem_Ici.2 le_self_add⟩ -
      y ⟨a + i * c, mem_Ici.2 le_self_add⟩)
  have hΦ : Measurable Φ := Finset.measurable_sum _ fun i _ ↦
    g.continuous.measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have h : IndepFun Z (fun ω ↦ ∑ i ∈ range n,
      g (X (a + ((i + 1 : ℕ) : ℝ≥0) * c) ω - X (a + i * c) ω)) P := by
    simpa [Φ, Function.comp_def] using hZ.comp measurable_id hΦ
  rw [h.integral_fun_mul_eq_mul_integral hZm (Finset.measurable_sum _ fun i _ ↦
    g.continuous.measurable.comp ((hX.measurable _).sub (hX.measurable _))).aestronglyMeasurable,
    hX.integral_sum_grid g a c n]

end IsLevyProcessInLaw

namespace IsLevyProcess

/-- The expected sum of `f` over the jumps in `(a, b]`, weighted by `Z`, both as an integrability
statement and as an identity; the public statements are its two halves. -/
private lemma integrable_and_integral_mul_finsum_jump (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0)
    (a b : ℝ≥0) {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z P) {C : ℝ}
    (hZb : ∀ᵐ ω ∂P, |Z ω| ≤ C) (hZ : IndepFun Z (fun ω (u : Ici a) ↦ X u ω - X a ω) P) :
    Integrable (fun ω ↦ Z ω * ∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s)) P ∧
      ∫ ω, Z ω * ∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s) ∂P =
        (∫ ω, Z ω ∂P) * (((b - a : ℝ≥0) : ℝ) * ∫ x, f x ∂T.levyMeasure) := by
  have := hX.isProbabilityMeasure
  rcases le_or_gt b a with hba | hab
  · -- An empty window carries no jumps.
    simp [Ioc_eq_empty (not_lt.2 hba), tsub_eq_zero_of_le hba]
  -- The sums `S n` of `f` over the increments along the uniform grids converge to the sum over
  -- the jumps on every càdlàg path.
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ range n,
    f (X (a + ((i + 1 : ℕ) : ℝ≥0) * ((b - a) / n)) ω - X (a + i * ((b - a) / n)) ω) with hS
  have hSm (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ fun i _ ↦
    f.continuous.measurable.comp ((hX.measurable _).sub (hX.measurable _))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop
      (𝓝 (∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s))) := by
    obtain ⟨ε, hε, hf0⟩ := hf
    filter_upwards [hX.ae_isCadlag] with ω hω
    simpa only [hS, Nat.cast_succ] using hω.tendsto_sum_grid f.continuous hε
      (fun y hy ↦ hf0 y (by rwa [Real.norm_eq_abs] at hy)) hab.le
  -- Weighted by the bounded `Z`, the sums stay bounded in `L²`, so their expectations converge.
  obtain ⟨M, hM⟩ := hX.exists_eLpNorm_sum_grid_le hT f hf hab
  have hZL2 (n : ℕ) : eLpNorm (fun ω ↦ Z ω * S n ω) 2 P ≤
      ENNReal.ofReal C * ENNReal.ofReal M :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hZm.mul (hSm n).aestronglyMeasurable)
      (hZb.mono fun ω hω ↦ by
        rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)) 2).trans (mul_le_mul' le_rfl (hM n))
  obtain ⟨hint, hconv⟩ := integrable_and_tendsto_integral_of_eLpNorm_le ENNReal.one_lt_two
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hZL2
    (hlim.mono fun ω hω ↦ hω.const_mul (Z ω))
  -- `E[Z S_n] = E[Z] n E f(X ((b - a) / n))`, which tends to `E[Z] (b - a) ∫ f dν`.
  exact ⟨hint, tendsto_nhds_unique hconv
    (((hX.tendsto_mul_integral_div hT f hf hab).const_mul (∫ ω, Z ω ∂P)).congr fun n ↦
      (hX.integral_mul_sum_grid f a _ n hZm hZ).symm)⟩

/-- **The compensation formula for the jumps in one window.** Let `X` be a Lévy process whose law
at time `1` has the triplet `T`, and `f` bounded, continuous and zero near `0`. For a bounded
random variable `Z` independent of the increments `X u - X a`, `u ≥ a`, of `X` after time `a`,

`E[Z ∑_{a < s ≤ b} f(ΔX_s)] = E[Z] (b - a) ∫ f dν`,

where `ΔX_s = X s - X (s-)` and `ν` is the Lévy measure of `T`. The sum over the jumps is a finite
sum on every càdlàg path. -/
theorem integral_mul_finsum_jump (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) (a b : ℝ≥0) {Z : Ω → ℝ}
    (hZm : AEStronglyMeasurable Z P) {C : ℝ} (hZb : ∀ᵐ ω ∂P, |Z ω| ≤ C)
    (hZ : IndepFun Z (fun ω (u : Ici a) ↦ X u ω - X a ω) P) :
    ∫ ω, Z ω * ∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s) ∂P =
      (∫ ω, Z ω ∂P) * (((b - a : ℝ≥0) : ℝ) * ∫ x, f x ∂T.levyMeasure) :=
  (hX.integrable_and_integral_mul_finsum_jump hT f hf a b hZm hZb hZ).2

/-- The sum `∑_{a < s ≤ b} f(ΔX_s)` of a bounded continuous `f`, zero near `0`, over the jumps of
a Lévy process in a window is integrable. -/
theorem integrable_finsum_jump (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) (a b : ℝ≥0) :
    Integrable (fun ω ↦ ∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s)) P := by
  have := hX.isProbabilityMeasure
  simpa using (hX.integrable_and_integral_mul_finsum_jump hT f hf a b aestronglyMeasurable_const
    (C := 1) (ae_of_all _ fun _ ↦ by simp) (indepFun_const_left 1 _)).1

/-- **The jumps of a Lévy process have intensity `ν` per unit time.** For `f` bounded, continuous
and zero near `0`, `E ∑_{a < s ≤ b} f(ΔX_s) = (b - a) ∫ f dν`, where `ΔX_s = X s - X (s-)` and `ν`
is the Lévy measure of the triplet of the law of `X 1`. -/
theorem integral_finsum_jump (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) (a b : ℝ≥0) :
    ∫ ω, ∑ᶠ s ∈ Ioc a b, f (X s ω - leftLim (X · ω) s) ∂P =
      ((b - a : ℝ≥0) : ℝ) * ∫ x, f x ∂T.levyMeasure := by
  have := hX.isProbabilityMeasure
  simpa using hX.integral_mul_finsum_jump hT f hf a b aestronglyMeasurable_const (C := 1)
    (ae_of_all _ fun _ ↦ by simp) (indepFun_const_left 1 _)

end IsLevyProcess

end TauCeti
