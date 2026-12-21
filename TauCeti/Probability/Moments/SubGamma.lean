/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.Variance.Bounded

/-!
# Sub-gamma random variables

A real random variable `X` is *sub-gamma on the right* with variance factor `v` and scale
parameter `c` when, for every `t ≥ 0` with `c t < 1`, `exp (t X)` is integrable and
`E exp (t X) ≤ exp (v t² / (2 (1 - c t)))`. With `c = 0` this is the one-sided form of the
sub-Gaussian condition `ProbabilityTheory.HasSubgaussianMGF`; for `c > 0` it allows the
exponential right tails of gamma, chi-squared and Poisson-type variables, and it is the form in
which Bernstein-type inequalities and the bounds of the entropy method are stated. The
definition does not centre `X`: statements about fluctuations apply it to `X - E X`.

## Main definitions

* `TauCeti.HasSubgammaMGF X v c μ`: `X` is sub-gamma on the right with variance factor `v` and
  scale parameter `c` under `μ`.

## Main results

* `TauCeti.hasSubgammaMGF_iff`: the defining moment generating function condition;
* `TauCeti.HasSubgammaMGF.measure_univ_le_one` and `TauCeti.HasSubgammaMGF.measureReal_le_one`:
  a measure carrying a sub-gamma variable is a subprobability measure;
* `TauCeti.HasSubgammaMGF.measureReal_gt_sqrt_add_le`: `P(X > √(2 v t) + c t) ≤ e^{-t}` for
  `t ≥ 0`;
* `TauCeti.HasSubgammaMGF.measureReal_ge_le`: `P(X ≥ ε) ≤ exp (-ε² / (2 (v + c ε)))` for `ε ≥ 0`;
* `TauCeti.HasSubgammaMGF.sum_of_iIndepFun`: a finite sum of independent sub-gamma variables is
  sub-gamma, with the sum of the variance factors and any common bound of the scale parameters;
* `TauCeti.HasSubgammaMGF.sum_pi`: the sum `∑ᵢ X (z i)` of a sub-gamma variable over the `n`
  coordinates of `Measure.pi fun _ ↦ μ` (for a probability measure, `n` independent draws) is
  sub-gamma, with `n` times the variance factor and the same scale;
* `TauCeti.HasSubgammaMGF.integral_sup'_le`: the expected maximum of `N ≥ 1` sub-gamma variables
  with common parameters under a zero or probability measure, without any independence, is at
  most `√(2 v log N) + c log N`;
* `ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF` and
  `MeasureTheory.MemLp.hasSubgammaMGF_of_ae_le`: sub-Gaussian variables, and centred square
  integrable variables bounded above by `b`, are sub-gamma (the latter with scale `b / 3`);
* `MeasureTheory.Measure.hasSubgammaMGF_sub_integral`: for a probability measure `μ` and a.e.
  measurable `g` with `0 ≤ g ≤ b` a.e. and `∫ g dμ ≤ m`, the centred variables
  `± (g - ∫ g dμ)` are sub-gamma with variance factor `b m` and scale `b / 3`;
* `TauCeti.HasSubgammaMGF.const_mul`: scaling by `r ≥ 0` multiplies the variance factor by `r²`
  and the scale by `r`;
* `TauCeti.hasSubgaussianMGF_iff_hasSubgammaMGF`: a variable is sub-Gaussian exactly when it and
  its negative are sub-gamma with scale parameter `0`;
* `TauCeti.hasSubgammaMGF_zero_measure` and `TauCeti.hasSubgammaMGF_zero_iff`: `@[simp]` normal
  forms for the zero measure and the zero variable.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.4 (pp. 27–29) and §2.5, Corollary 2.6 (p. 33).
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {v c : ℝ≥0}

/-- `X` is *sub-gamma on the right* under `μ` with variance factor `v` and scale parameter `c`:
for every `t ≥ 0` with `c t < 1`, `exp (t X)` is integrable and
`E exp (t X) ≤ exp (v t² / (2 (1 - c t)))`. The variable is not centred by the definition.
For `c = 0` it is the one-sided sub-Gaussian condition with variance proxy `v`. -/
structure HasSubgammaMGF (X : Ω → ℝ) (v c : ℝ≥0) (μ : Measure Ω) : Prop where
  integrable_exp_mul ⦃t : ℝ⦄ (ht : 0 ≤ t) (hct : c * t < 1) :
    Integrable (fun ω ↦ exp (t * X ω)) μ
  mgf_le ⦃t : ℝ⦄ (ht : 0 ≤ t) (hct : c * t < 1) :
    mgf X μ t ≤ exp (v * t ^ 2 / (2 * (1 - c * t)))

/-- Characterization of `TauCeti.HasSubgammaMGF` by its defining moment generating function
inequality. -/
theorem hasSubgammaMGF_iff :
    HasSubgammaMGF X v c μ ↔
      ∀ t : ℝ, 0 ≤ t → c * t < 1 →
        Integrable (fun ω ↦ exp (t * X ω)) μ ∧ mgf X μ t ≤ exp (v * t ^ 2 / (2 * (1 - c * t))) :=
  ⟨fun h _ ht hct ↦ ⟨h.integrable_exp_mul ht hct, h.mgf_le ht hct⟩,
    fun h ↦ ⟨fun t ht hct ↦ (h t ht hct).1, fun t ht hct ↦ (h t ht hct).2⟩⟩

namespace HasSubgammaMGF

/-- A measure carrying a sub-gamma variable is finite: `exp (0 * X) = 1` is integrable. -/
lemma isFiniteMeasure (h : HasSubgammaMGF X v c μ) : IsFiniteMeasure μ := by
  simpa [integrable_const_iff] using h.integrable_exp_mul le_rfl (by simp)

/-- A measure carrying a sub-gamma variable has total mass at most `1`: this is the bound on the
moment generating function at `t = 0`. -/
lemma measureReal_univ_le_one (h : HasSubgammaMGF X v c μ) : μ.real Set.univ ≤ 1 := by
  simpa [mgf_zero'] using h.mgf_le le_rfl (by simp)

/-- A measure carrying a sub-gamma variable has total mass at most `1`. -/
lemma measure_univ_le_one (h : HasSubgammaMGF X v c μ) : μ Set.univ ≤ 1 := by
  have := h.isFiniteMeasure
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_one.2 h.measureReal_univ_le_one

/-- Every set has real measure at most `1` under a measure carrying a sub-gamma variable. -/
lemma measureReal_le_one (h : HasSubgammaMGF X v c μ) (s : Set Ω) : μ.real s ≤ 1 := by
  have := h.isFiniteMeasure
  exact (measureReal_mono (Set.subset_univ s)).trans h.measureReal_univ_le_one

/-- A sub-gamma variable is almost everywhere measurable, since `exp (t X)` is integrable for
some `t > 0`. -/
lemma aemeasurable (h : HasSubgammaMGF X v c μ) : AEMeasurable X μ := by
  have ht : (0 : ℝ) < 1 / (c + 1) := by positivity
  have hct : (c : ℝ) * (1 / (c + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact Real.aemeasurable_of_aemeasurable_exp_mul ht.ne'
    (h.integrable_exp_mul ht.le hct).aemeasurable

/-- The sub-gamma condition depends only on the almost everywhere class of the variable. -/
lemma congr (h : HasSubgammaMGF X v c μ) (h' : X =ᵐ[μ] Y) : HasSubgammaMGF Y v c μ where
  integrable_exp_mul t ht hct := (h.integrable_exp_mul ht hct).congr <| by
    filter_upwards [h'] with ω hω
    rw [hω]
  mgf_le t ht hct := (mgf_congr h').symm.trans_le (h.mgf_le ht hct)

/-- The sub-gamma condition depends only on the almost everywhere class of the variable. -/
lemma _root_.TauCeti.hasSubgammaMGF_congr (h' : X =ᵐ[μ] Y) :
    HasSubgammaMGF X v c μ ↔ HasSubgammaMGF Y v c μ :=
  ⟨fun h ↦ h.congr h', fun h ↦ h.congr h'.symm⟩

/-- Multiplication by a nonnegative constant scales the variance factor quadratically and
the scale parameter linearly. -/
lemma const_mul (h : HasSubgammaMGF X v c μ) (r : ℝ≥0) :
    HasSubgammaMGF (fun ω ↦ r * X ω) (r ^ 2 * v) (r * c) μ := by
  refine hasSubgammaMGF_iff.mpr fun t ht hct ↦ ?_
  rw [NNReal.coe_mul, mul_comm (r : ℝ), mul_assoc] at hct
  obtain ⟨hi, hm⟩ := hasSubgammaMGF_iff.mp h _ (mul_nonneg r.coe_nonneg ht) hct
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm (r : ℝ) t, mul_assoc] using hi
  · rw [mgf_const_mul]
    push_cast
    exact hm.trans_eq (by ring_nf)

/-- The sub-gamma condition is monotone in both parameters. -/
lemma mono {v' c' : ℝ≥0} (h : HasSubgammaMGF X v c μ) (hv : v ≤ v') (hc : c ≤ c') :
    HasSubgammaMGF X v' c' μ := by
  have key : ∀ ⦃t : ℝ⦄, 0 ≤ t → c' * t < 1 → c * t < 1 := fun t ht hct ↦
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) ht).trans_lt hct
  refine ⟨fun t ht hct ↦ h.integrable_exp_mul ht (key ht hct), fun t ht hct ↦
    (h.mgf_le ht (key ht hct)).trans (exp_le_exp.2 ?_)⟩
  have hc't : 0 < 2 * (1 - c' * t) := by linarith
  have hcc' : (c : ℝ) * t ≤ c' * t := by gcongr
  exact div_le_div₀ (by positivity) (by gcongr) hc't (by linarith)

/-- **Chernoff's bound** for a sub-gamma variable: for `0 ≤ t` with `c t < 1`,
`P(X ≥ ε) ≤ exp (-t ε + v t² / (2 (1 - c t)))`. -/
lemma measureReal_ge_le_exp_add (h : HasSubgammaMGF X v c μ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hct : c * t < 1) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε + v * t ^ 2 / (2 * (1 - c * t))) := by
  have := h.isFiniteMeasure
  calc μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε) * mgf X μ t :=
        measure_ge_le_exp_mul_mgf ε ht (h.integrable_exp_mul ht hct)
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - c * t))) := by
        gcongr
        exact h.mgf_le ht hct
    _ = exp (-t * ε + v * t ^ 2 / (2 * (1 - c * t))) := (exp_add _ _).symm

/-- The step size `u / (w + c u)` used to optimise Chernoff-type bounds satisfies
`c (u / (w + c u)) = 1 - w / (w + c u)`. -/
private lemma mul_div_add_mul_eq_one_sub (c : ℝ≥0) {w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) :
    c * (u / (w + c * u)) = 1 - w / (w + c * u) := by
  have : 0 < w + c * u := by positivity
  field_simp
  ring

/-- The step size `u / (w + c u)` is admissible: `c (u / (w + c u)) < 1`. -/
private lemma mul_div_add_mul_lt_one (c : ℝ≥0) {w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) :
    c * (u / (w + c * u)) < 1 := by
  have hD : 0 < w + c * u := by positivity
  rw [mul_div_add_mul_eq_one_sub c hw hu]
  linarith [div_pos hw hD]

/-- **Sub-gamma tail bound**: for `ε ≥ 0`, `P(X ≥ ε) ≤ exp (-ε² / (2 (v + c ε)))`. When
`v + c ε = 0` the right-hand side is `1` by the convention `x / 0 = 0`. -/
theorem measureReal_ge_le (h : HasSubgammaMGF X v c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-(ε ^ 2 / (2 * (v + c * ε)))) := by
  -- Optimise Chernoff's bound over `t` as in Bernstein's inequality, with `b = 3 c`.
  convert le_exp_neg_sq_div_of_forall_le_exp_mul_exp (b := 3 * c) v.coe_nonneg hε fun t ht htc ↦
    (h.measureReal_ge_le_exp_add ε ht (by linarith)).trans_eq ?_ using 2
  · ring
  · rw [← exp_add]
    congr 1
    ring

/-- The non-strict form of the first tail bound when the variance factor is positive:
`P(X ≥ √(2 v t) + c t) ≤ e^{-t}`. -/
private lemma measureReal_ge_sqrt_add_le_of_pos (h : HasSubgammaMGF X v c μ) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * v * t) + c * t ≤ X ω} ≤ exp (-t) := by
  -- Chernoff's bound at `s = u / (v + c u)` with `u = √(2 v t)`, so that
  -- `1 - c s = v / (v + c u)`.
  set u := √(2 * v * t)
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hu : u ^ 2 = 2 * v * t := sq_sqrt (by positivity)
  have hv' : (0 : ℝ) < v := hv
  have hs : 0 ≤ u / (v + c * u) := by positivity
  refine (h.measureReal_ge_le_exp_add _ hs (mul_div_add_mul_lt_one c hv' hu0)).trans_eq ?_
  rw [mul_div_add_mul_eq_one_sub c hv' hu0, sub_sub_cancel]
  congr 1
  field_simp
  linear_combination -hu

/-- **Sub-gamma tail bound**, quantile form: `P(X > √(2 v t) + c t) ≤ e^{-t}`. The bound is
trivial for `t ≤ 0`. The exceedance is strict: for `v = c = 0` and `X = 0` the event `{X ≥ 0}`
has probability `1`. -/
theorem measureReal_gt_sqrt_add_le (h : HasSubgammaMGF X v c μ) (t : ℝ) :
    μ.real {ω | √(2 * v * t) + c * t < X ω} ≤ exp (-t) := by
  have := h.isFiniteMeasure
  rcases le_or_gt t 0 with ht | ht
  · exact (measureReal_mono (Set.subset_univ _)).trans
      (h.measureReal_univ_le_one.trans (one_le_exp (by linarith)))
  set s := √(2 * v * t) + c * t
  -- The event is the increasing union of the events `{X ≥ s + 1 / (n + 1)}`. For `δ > 0`, the
  -- level `s + δ` is the quantile of the larger variance factor `w = (√(2 v t) + δ)² / (2 t)`.
  have key : ∀ n : ℕ, μ {ω | s + 1 / (n + 1) ≤ X ω} ≤ ENNReal.ofReal (exp (-t)) := by
    intro n
    set δ : ℝ := 1 / (n + 1)
    have hδ : 0 < δ := Nat.one_div_pos_of_nat
    set w : ℝ := (√(2 * v * t) + δ) ^ 2 / (2 * t)
    have hw0 : 0 < w := by positivity
    have hvw : (v : ℝ) ≤ w := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_sqrt (show 0 ≤ 2 * (v : ℝ) * t by positivity), sqrt_nonneg (2 * (v : ℝ) * t)]
    have hw : √(2 * w * t) = √(2 * v * t) + δ := by
      rw [show 2 * w * t = w * (2 * t) by ring, div_mul_cancel₀ _ (by positivity),
        sqrt_sq (by positivity)]
    have h' : HasSubgammaMGF X w.toNNReal c μ :=
      h.mono (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hw0.le]; exact hvw) le_rfl
    have hbound := h'.measureReal_ge_sqrt_add_le_of_pos (Real.toNNReal_pos.2 hw0) ht.le
    rw [Real.coe_toNNReal _ hw0.le, hw, add_right_comm] at hbound
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hbound
  have hmono : Monotone fun n : ℕ ↦ {ω | s + 1 / ((n : ℝ) + 1) ≤ X ω} := by
    intro m n hmn ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ hω
    gcongr
  have hU : {ω | s < X ω} = ⋃ n : ℕ, {ω | s + 1 / ((n : ℝ) + 1) ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hω ↦ ?_, fun ⟨n, hn⟩ ↦
      lt_of_lt_of_le (lt_add_of_pos_right _ Nat.one_div_pos_of_nat) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
    exact ⟨n, by linarith⟩
  rw [measureReal_def, hU, hmono.measure_iUnion]
  exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (iSup_le key)

/-- The sum of two independent sub-gamma variables with a common scale parameter is sub-gamma,
with the sum of the variance factors. -/
lemma add_of_indepFun {v₁ v₂ : ℝ≥0} (hX : HasSubgammaMGF X v₁ c μ) (hY : HasSubgammaMGF Y v₂ c μ)
    (hXY : IndepFun X Y μ) : HasSubgammaMGF (fun ω ↦ X ω + Y ω) (v₁ + v₂) c μ where
  integrable_exp_mul t ht hct :=
    hXY.integrable_exp_mul_add (hX.integrable_exp_mul ht hct) (hY.integrable_exp_mul ht hct)
  mgf_le t ht hct := by
    calc mgf (fun ω ↦ X ω + Y ω) μ t = mgf X μ t * mgf Y μ t :=
          hXY.mgf_add (hX.integrable_exp_mul ht hct).aestronglyMeasurable
            (hY.integrable_exp_mul ht hct).aestronglyMeasurable
      _ ≤ exp (v₁ * t ^ 2 / (2 * (1 - c * t))) * exp (v₂ * t ^ 2 / (2 * (1 - c * t))) :=
          mul_le_mul (hX.mgf_le ht hct) (hY.mgf_le ht hct) mgf_nonneg (exp_pos _).le
      _ = exp (↑(v₁ + v₂) * t ^ 2 / (2 * (1 - c * t))) := by
          rw [← exp_add, NNReal.coe_add, add_mul, add_div]

private lemma sum_of_iIndepFun_of_forall_aemeasurable {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    {v : ι → ℝ≥0} (h : ∀ i ∈ s, HasSubgammaMGF (X i) (v i) c μ) :
    HasSubgammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) c μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun t _ _ ↦ by simp, fun t _ _ ↦ by simp⟩
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    refine (h i (mem_insert_self _ _)).add_of_indepFun
      (ih fun j hj ↦ h j (mem_insert_of_mem hj)) ?_
    convert (h_indep.indepFun_finsetSum_of_notMem₀ h_meas his).symm using 1
    ext ω
    simp

/-- A finite sum of independent sub-gamma variables is sub-gamma, with the sum of the variance
factors and any common upper bound `c₀` of the scale parameters. -/
theorem sum_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    {v c : ι → ℝ≥0} {c₀ : ℝ≥0} (h : ∀ i ∈ s, HasSubgammaMGF (X i) (v i) (c i) μ)
    (hc : ∀ i ∈ s, c i ≤ c₀) :
    HasSubgammaMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) c₀ μ := by
  have h₀ : ∀ i ∈ s, HasSubgammaMGF (X i) (v i) c₀ μ := fun i hi ↦
    (h i hi).mono le_rfl (hc i hi)
  have : HasSubgammaMGF (fun ω ↦ ∑ i : s, X i ω) (∑ i : s, v i) c₀ μ :=
    sum_of_iIndepFun_of_forall_aemeasurable (h_indep.precomp Subtype.val_injective)
      (fun i ↦ (h₀ i i.property).aemeasurable) (s := univ) fun i _ ↦ h₀ i i.property
  rw [Finset.sum_coe_sort] at this
  exact this.congr (ae_of_all _ fun ω ↦ Finset.sum_coe_sort s fun i ↦ X i ω)

/-- For a variable `X` that is sub-gamma under `μ` with variance factor `v` and scale `c`, the sum
`∑ᵢ X (z i)` over a finite index type `ι` is sub-gamma under the product measure
`Measure.pi fun _ ↦ μ` with variance factor `Fintype.card ι * v` and scale `c`. For a probability
measure `μ` this is the sum over independent draws `z i` from `μ`; no normalization is needed. -/
theorem sum_pi {ι : Type*} [Fintype ι] (h : HasSubgammaMGF X v c μ) :
    HasSubgammaMGF (fun z : ι → Ω ↦ ∑ i, X (z i)) (Fintype.card ι * v) c
      (Measure.pi fun _ ↦ μ) := by
  have := h.isFiniteMeasure
  have hexp (t : ℝ) (z : ι → Ω) : exp (t * ∑ i, X (z i)) = ∏ i, exp (t * X (z i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  refine hasSubgammaMGF_iff.mpr fun t ht hct ↦ ⟨?_, ?_⟩
  · simp only [hexp]
    exact Integrable.fintype_prod fun _ ↦ h.integrable_exp_mul ht hct
  · calc mgf (fun z : ι → Ω ↦ ∑ i, X (z i)) (Measure.pi fun _ ↦ μ) t
        = mgf X μ t ^ Fintype.card ι := by
          simpa using mgf_sum_pi (μ := fun _ : ι ↦ μ) (fun _ ↦ X) t
      _ ≤ exp (v * t ^ 2 / (2 * (1 - c * t))) ^ Fintype.card ι :=
          pow_le_pow_left₀ mgf_nonneg (h.mgf_le ht hct) _
      _ = exp ((Fintype.card ι * v : ℝ≥0) * t ^ 2 / (2 * (1 - c * t))) := by
          rw [← Real.exp_natCast_mul]
          push_cast
          ring_nf

/-- The expected maximum of sub-gamma variables, at a fixed admissible `l`:
`E maxᵢ Zᵢ ≤ (log #s + v l² / (2 (1 - c l))) / l`. -/
private lemma integral_sup'_le_div [IsProbabilityMeasure μ] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} (h : ∀ i ∈ s, HasSubgammaMGF (Z i) v c μ) {l : ℝ}
    (hl : 0 < l) (hcl : c * l < 1) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ (log #s + v * l ^ 2 / (2 * (1 - c * l))) / l := by
  set ψ := v * l ^ 2 / (2 * (1 - c * l))
  have hψ : 0 ≤ ψ := by
    have : 0 < 1 - c * l := by linarith
    positivity
  have hlog : 0 ≤ log #s := log_nonneg (by exact_mod_cast hs.card_pos)
  set M := fun ω ↦ s.sup' hs (fun i ↦ Z i ω)
  by_cases hM : Integrable M μ
  swap
  · rw [integral_undef hM]
    exact div_nonneg (add_nonneg hlog hψ) hl.le
  -- Pointwise, `exp (l M) ≤ ∑ᵢ exp (l Zᵢ)`, since `M` is one of the `Zᵢ`.
  have hpt : ∀ ω, exp (l * M ω) ≤ ∑ i ∈ s, exp (l * Z i ω) := fun ω ↦ by
    obtain ⟨j, hj, hjM⟩ := s.exists_mem_eq_sup' hs fun i ↦ Z i ω
    simp only [M, hjM]
    exact single_le_sum (f := fun i ↦ exp (l * Z i ω)) (fun i _ ↦ (exp_pos _).le) hj
  have hsum : Integrable (fun ω ↦ ∑ i ∈ s, exp (l * Z i ω)) μ :=
    integrable_finsetSum _ fun i hi ↦ (h i hi).integrable_exp_mul hl.le hcl
  have hexp : Integrable (fun ω ↦ exp (l * M ω)) μ :=
    hsum.mono' (hM.aemeasurable.const_mul l).exp.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hpt ω)
  -- Jensen's inequality for `exp`, then the union of the moment generating functions.
  have hJ : exp (l * ∫ ω, M ω ∂μ) ≤ #s * exp ψ := by
    calc exp (l * ∫ ω, M ω ∂μ) ≤ mgf M μ l := exp_mul_integral_le_mgf hM hexp
      _ ≤ ∫ ω, ∑ i ∈ s, exp (l * Z i ω) ∂μ := by
          rw [mgf]
          exact integral_mono hexp hsum hpt
      _ = ∑ i ∈ s, mgf (Z i) μ l :=
          integral_finsetSum _ fun i hi ↦ (h i hi).integrable_exp_mul hl.le hcl
      _ ≤ ∑ _i ∈ s, exp ψ := sum_le_sum fun i hi ↦ (h i hi).mgf_le hl.le hcl
      _ = #s * exp ψ := by rw [sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  rw [le_div_iff₀ hl, mul_comm]
  calc l * ∫ ω, M ω ∂μ ≤ log (#s * exp ψ) := (le_log_iff_exp_le (by positivity)).2 hJ
    _ = log #s + ψ := by rw [log_mul hcard.ne' (exp_pos _).ne', log_exp]

/-- The expected maximum of sub-gamma variables, with the variance factor raised to `w > 0` and
`log #s` raised to `L > 0`: `E maxᵢ Zᵢ ≤ √(2 w L) + c L`. -/
private lemma integral_sup'_le_of_pos [IsProbabilityMeasure μ] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} (h : ∀ i ∈ s, HasSubgammaMGF (Z i) v c μ) {w L : ℝ}
    (hvw : v ≤ w) (hw : 0 < w) (hL : log #s ≤ L) (hL0 : 0 < L) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ √(2 * w * L) + c * L := by
  -- Optimise `integral_sup'_le_div` at `l = u / (w + c u)` with `u = √(2 w L)`, so that
  -- `1 - c l = w / (w + c u)`.
  set u := √(2 * w * L)
  have hu0 : 0 < u := sqrt_pos.2 (by positivity)
  have hu : u ^ 2 = 2 * w * L := sq_sqrt (by positivity)
  have hl : 0 < u / (w + c * u) := by positivity
  refine (integral_sup'_le_div hs h hl (mul_div_add_mul_lt_one c hw hu0.le)).trans ?_
  rw [mul_div_add_mul_eq_one_sub c hw hu0.le, sub_sub_cancel]
  calc (log #s + v * (u / (w + c * u)) ^ 2 / (2 * (w / (w + c * u)))) / (u / (w + c * u))
      ≤ (L + w * (u / (w + c * u)) ^ 2 / (2 * (w / (w + c * u)))) / (u / (w + c * u)) := by
        gcongr
    _ = u + c * L := by
        field_simp
        linear_combination -hu
    _ = √(2 * w * L) + c * L := rfl

/-- **Expected maximum of sub-gamma variables** (Boucheron–Lugosi–Massart, Corollary 2.6): if
`Zᵢ`, `i ∈ s`, are finitely many sub-gamma variables with common parameters `(v, c)` under a zero
or probability measure, then `E maxᵢ Zᵢ ≤ √(2 v log #s) + c log #s`. No independence is assumed.
When the maximum is not integrable, its Bochner integral is `0`, below the nonnegative right-hand
side. -/
theorem integral_sup'_le [IsZeroOrProbabilityMeasure μ] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} (h : ∀ i ∈ s, HasSubgammaMGF (Z i) v c μ) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ √(2 * v * log #s) + c * log #s := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · have : 0 ≤ log #s := log_nonneg (by exact_mod_cast hs.card_pos)
    simp only [integral_zero_measure]
    positivity
  -- Raise `v` and `log #s` by `δ > 0` and let `δ → 0`.
  set g : ℝ → ℝ := fun δ ↦ √(2 * (v + δ) * (log #s + δ)) + c * (log #s + δ)
  have hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    ((by fun_prop : Continuous g).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
    integral_sup'_le_of_pos hs h (by linarith) (by positivity) (by linarith) (by positivity))
  simpa [g] using this

end HasSubgammaMGF

/-- A sub-Gaussian variable with variance proxy `v` is sub-gamma with variance factor `v` and
scale parameter `0`. -/
lemma _root_.ProbabilityTheory.HasSubgaussianMGF.hasSubgammaMGF (h : HasSubgaussianMGF X v μ) :
    HasSubgammaMGF X v 0 μ where
  integrable_exp_mul t _ _ := h.integrable_exp_mul t
  mgf_le t _ _ := (h.mgf_le t).trans_eq (by simp)

/-- A variable is sub-Gaussian with variance proxy `v` exactly when it and its negative are
sub-gamma with variance factor `v` and scale parameter `0`: the sub-gamma condition bounds the
moment generating function at nonnegative arguments only. -/
theorem hasSubgaussianMGF_iff_hasSubgammaMGF :
    HasSubgaussianMGF X v μ ↔ HasSubgammaMGF X v 0 μ ∧ HasSubgammaMGF (-X) v 0 μ := by
  refine ⟨fun h ↦ ⟨h.hasSubgammaMGF, h.neg.hasSubgammaMGF⟩, fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · rcases le_total 0 t with ht | ht
    · exact h.1.integrable_exp_mul ht (by simp)
    · simpa using h.2.integrable_exp_mul (neg_nonneg.2 ht) (by simp)
  · rcases le_total 0 t with ht | ht
    · simpa using h.1.mgf_le ht (by simp)
    · simpa [mgf_neg] using h.2.mgf_le (neg_nonneg.2 ht) (by simp)

/-- **Bernstein's condition for bounded variables**: a centred square integrable variable with
`X ≤ b` almost surely and `E X² ≤ v` is sub-gamma with variance factor `v` and scale parameter
`b / 3`. -/
theorem _root_.MeasureTheory.MemLp.hasSubgammaMGF_of_ae_le [IsProbabilityMeasure μ] {b : ℝ≥0}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ b)
    (hv : ∫ ω, X ω ^ 2 ∂μ ≤ v) : HasSubgammaMGF X v (b / 3) μ := by
  have key : ∀ ⦃t : ℝ⦄, ((b / 3 : ℝ≥0) : ℝ) * t < 1 → t * b < 3 := fun t hct ↦ by
    rw [NNReal.coe_div] at hct
    push_cast at hct
    linarith
  refine ⟨fun t ht _ ↦ integrable_exp_mul_of_le t b ht hX.aestronglyMeasurable.aemeasurable hb,
    fun t ht hct ↦ (hX.mgf_le_exp_of_ae_le hmean hb ht (key hct)).trans (exp_le_exp.2 ?_)⟩
  have : 0 < 1 - t * b / 3 := by linarith [key hct]
  rw [NNReal.coe_div]
  push_cast
  rw [show (b : ℝ) / 3 * t = t * b / 3 by ring]
  gcongr

variable (μ) in
/-- **Bernstein's condition for a bounded function.** If `g` is a.e. strongly measurable,
`0 ≤ g ≤ b` almost everywhere and `∫ g dμ ≤ m` for a probability law `μ`, then the centred variables
`± (g - ∫ g dμ)` are sub-gamma with variance factor `b m` and scale `b / 3`. -/
theorem _root_.MeasureTheory.Measure.hasSubgammaMGF_sub_integral [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {b : ℝ} (hgm : AEStronglyMeasurable g μ) (hg : ∀ᵐ u ∂μ, g u ∈ Set.Icc 0 b)
    {m : ℝ} (hm : ∫ u, g u ∂μ ≤ m) :
    HasSubgammaMGF (fun u ↦ g u - ∫ u, g u ∂μ) (b * m).toNNReal (b.toNNReal / 3) μ ∧
      HasSubgammaMGF (fun u ↦ ∫ u, g u ∂μ - g u) (b * m).toNNReal (b.toNNReal / 3) μ := by
  set μg := ∫ u, g u ∂μ
  have hb : 0 ≤ b := by obtain ⟨u, hu⟩ := hg.exists; exact hu.1.trans hu.2
  have hμ0 : 0 ≤ μg := integral_nonneg_of_ae (hg.mono fun _ hu ↦ hu.1)
  have hL2 : MemLp g 2 μ := memLp_of_bounded hg hgm 2
  have hgint : Integrable g μ := hL2.integrable one_le_two
  have hμb : μg ≤ b := (integral_mono_ae hgint (integrable_const b) (hg.mono fun _ hu ↦ hu.2)).trans
    (by simp)
  have hvar : ∫ u, (g u - μg) ^ 2 ∂μ ≤ (b * m).toNNReal := by
    rw [← variance_eq_integral hgm.aemeasurable]
    exact (variance_le_mul_integral_of_ae_mem_Icc hg hgm.aemeasurable).trans
      ((mul_le_mul_of_nonneg_left hm hb).trans (Real.le_coe_toNNReal _))
  have hX : MemLp (fun u ↦ g u - μg) 2 μ := hL2.sub (memLp_const μg)
  have hX' : MemLp (fun u ↦ μg - g u) 2 μ := (memLp_const μg).sub hL2
  constructor
  · refine hX.hasSubgammaMGF_of_ae_le ?_ (hg.mono fun u hu ↦ ?_) hvar
    · rw [integral_sub hgint (integrable_const _)]
      simp [μg]
    · exact (sub_le_self _ hμ0).trans (hu.2.trans (Real.le_coe_toNNReal _))
  · refine hX'.hasSubgammaMGF_of_ae_le ?_ (hg.mono fun u hu ↦ ?_) ?_
    · rw [integral_sub (integrable_const _) hgint]
      simp [μg]
    · exact (sub_le_self _ hu.1).trans (hμb.trans (Real.le_coe_toNNReal _))
    · simpa only [← neg_sub (g _) μg, neg_sq] using hvar

/-- Any real random variable is sub-gamma on the right under the zero measure. -/
@[simp]
theorem hasSubgammaMGF_zero_measure : HasSubgammaMGF X v c (0 : Measure Ω) where
  integrable_exp_mul _ _ _ := integrable_zero_measure
  mgf_le _ _ _ := by simp [(exp_pos _).le]

/-- The zero function is sub-gamma on the right with any parameters exactly when the total mass
is at most `1`. -/
@[simp]
theorem hasSubgammaMGF_fun_zero_iff :
    HasSubgammaMGF (fun _ : Ω ↦ (0 : ℝ)) v c μ ↔ μ Set.univ ≤ 1 := by
  refine ⟨HasSubgammaMGF.measure_univ_le_one, fun hμ ↦ ?_⟩
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  refine ⟨fun t _ _ ↦ by simp, fun t _ hct ↦ ?_⟩
  have hreal : μ.real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  calc mgf (fun _ ↦ (0 : ℝ)) μ t = μ.real Set.univ := mgf_zero_fun
    _ ≤ 1 := hreal
    _ ≤ exp (v * t ^ 2 / (2 * (1 - c * t))) :=
      one_le_exp (div_nonneg (by positivity) (mul_nonneg two_pos.le (sub_nonneg.2 hct.le)))

/-- The zero random variable is sub-gamma on the right with any parameters exactly when the total
mass is at most `1`. -/
@[simp]
theorem hasSubgammaMGF_zero_iff : HasSubgammaMGF (0 : Ω → ℝ) v c μ ↔ μ Set.univ ≤ 1 :=
  hasSubgammaMGF_fun_zero_iff

end TauCeti
