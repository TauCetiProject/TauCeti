/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.MinCoord
public import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
public import TauCeti.Probability.Moments.Poisson.Chernoff
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.MeasureTheory.Function.BoundedSupportExponential
import TauCeti.MeasureTheory.Function.MinCoord
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Topology.Order.MinCoord

/-!
# Bousquet's inequality

For i.i.d. vectors with a finite nonempty set of components, let `Z` be the maximum
of the component sums. Suppose every component is square integrable, has nonnegative mean
and is bounded above by one almost surely. Bousquet's inequality bounds the exponential
moments of `Z - E Z` at nonnegative rates and its upper tail using the largest component
second moment and the expected maximum. For centred components the second moments are
variances.

* For `β ≥ 0`, `t ≥ 0` and `x ≤ 1`, `TauCeti.phi_neg_mul_le` bounds
  `φ(-t x) (1 + (β - 1) exp(-t))` by `(x + (β x² - x) exp(-t x)) φ(-t)`,
  where `φ(u) = exp u - u - 1`.
* `TauCeti.cgf_le_of_bousquet_entropy_le` converts the entropy estimate to a cumulant bound.
* `TauCeti.bousquet_mgf_le` and `TauCeti.bousquet_measureReal_ge_le` give the moment
  generating function and tail bounds for the maximum over a nonempty finite class.

The elementary estimate uses `TauCeti.monotoneOn_deriv_cgf` for a mixture of a uniform
measure and a point mass. The product argument applies `TauCeti.entropy_exp_le_sum_lintegral`
with one observation omitted at a time. Integrating first in that observation allows us to
fix a maximizer on each section without selecting a measurable maximizer.

## References

* O. Bousquet, *A Bennett concentration inequality and its application to suprema of
  empirical processes*, C. R. Acad. Sci. Paris 334 (2002), 495–500.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University
  Press (2013), Theorem 12.5 and Lemmas 12.6 and 12.8, pp. 347–351.
* P. Massart, *Concentration Inequalities and Model Selection*, Springer (2007), (5.49).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped Topology

namespace TauCeti

open Probability in
/-- **Bousquet's elementary inequality** (BLM Lemma 12.6). For `β ≥ 0`, `t ≥ 0` and `x ≤ 1`,
the exponential remainder `φ(u) = exp u - u - 1` satisfies
`φ(-t x) (1 + (β - 1) exp(-t)) ≤ (x + (β x² - x) exp(-t x)) φ(-t)`.
In this cross-multiplied form both sides vanish when `t = 0` or `x = 0`. -/
theorem phi_neg_mul_le {β t x : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hx : x ≤ 1) :
    (exp (-(t * x)) + t * x - 1) * (1 + (β - 1) * exp (-t)) ≤
      (x + (β * x ^ 2 - x) * exp (-(t * x))) * (exp (-t) + t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  -- Away from zero the ratio in the inequality is the logarithmic derivative of the Laplace
  -- transform of Lebesgue measure on [0,t] with an extra atom of mass β at zero.
  -- The cross-multiplied comparison does not require division by x.
  let μ := ENNReal.ofReal t • uniformMeasure 0 t + ENNReal.ofReal β • Measure.dirac (0 : ℝ)
  have hint (s : ℝ) : Integrable (fun u ↦ exp (s * id u)) μ :=
    (integrable_exp_mul_id_uniformMeasure.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
  have hi (s : ℝ) : s ∈ interior (integrableExpSet id μ) := by
    rw [integrableExpSet, mem_interior_iff_mem_nhds, ← eventually_iff]
    exact Eventually.of_forall hint
  let M := mgf id μ
  have hM (s : ℝ) : M s = t * mgf id (uniformMeasure 0 t) s + β := by
    obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp (hint s)
    have ht' := ENNReal.toReal_ofReal ht.le
    have hβ' := ENNReal.toReal_ofReal hβ
    simp only [M, μ, mgf_add_measure h₁ h₂, mgf_smul_measure, ht', hβ', mgf_dirac', id_eq,
      mul_zero, exp_zero, mul_one]
  have hpos (s : ℝ) : 0 < M s := by
    rw [hM]
    exact add_pos_of_pos_of_nonneg (mul_pos ht (mgf_id_uniformMeasure_pos ht s)) hβ
  have he (s : ℝ) : s * M s = exp (t * s) - 1 + β * s := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rw [hM, mgf_id_uniformMeasure ht.le hs, mul_comm s t]
    simp only [mul_zero, exp_zero, sub_zero]
    field_simp
  have hd (s : ℝ) : M s + s * deriv M s = exp (t * s) * t + β := by
    have h := (hasDerivAt_id' s).fun_mul (differentiableAt_mgf (hi s)).hasDerivAt
    have h' := (((hasDerivAt_id' s).const_mul t).exp.sub_const 1).fun_add
      ((hasDerivAt_id' s).const_mul β)
    simpa only [one_mul, mul_one] using (h.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (he u).symm)).unique h'
  have h := monotoneOn_deriv_cgf (hi x) (hi 1) hx
  rw [deriv_cgf (hi x), deriv_cgf (hi 1), ← deriv_mgf (hi x), ← deriv_mgf (hi 1)] at h
  have key := (div_le_div_iff₀ (hpos x) (hpos 1)).mp h
  have hcancel (s : ℝ) : exp (t * s) * exp (-(t * s)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hφ (s : ℝ) : exp (-(t * s)) + t * s - 1 = exp (-(t * s)) * (s ^ 2 * deriv M s) := by
    linear_combination exp (-(t * s)) * (he s - s * hd s) - (t * s - 1) * hcancel s
  have hg (s : ℝ) : s + (β * s ^ 2 - s) * exp (-(t * s)) = exp (-(t * s)) * (s ^ 2 * M s) := by
    linear_combination -s * exp (-(t * s)) * he s - s * hcancel s
  have h₁ := hφ 1
  have h₂ := hg 1
  simp only [mul_one, one_pow, one_mul] at h₁ h₂
  rw [hφ, hg, h₁, h₂]
  linear_combination exp (-(t * x)) * exp (-t) * x ^ 2 * key

-- A fixed maximizer of the sum with one coordinate omitted gives the lower bound Y.
-- Integrating on that section first avoids any choice of a measurable maximizer.
private theorem bousquet_section {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} {t a σ : ℝ} (ht : 0 ≤ t)
    (hY : MemLp Y 2 μ) (hmean : 0 ≤ ∫ y, Y y ∂μ) (hσ : ∫ y, Y y ^ 2 ∂μ ≤ σ)
    (hlo : ∀ᵐ y ∂μ, Y y ≤ Z y - a) (hhi : ∀ᵐ y ∂μ, Z y - a ≤ 1) (hm : AEMeasurable Z μ) :
    (1 - exp (-t) / 2) * (∫ y, exp (t * Z y) *
      (exp (-(t * (Z y - a))) + t * (Z y - a) - 1) ∂μ) ≤
      (exp (-t) + t - 1) * ((∫ y, (Z y - a) * exp (t * Z y) ∂μ) +
        σ / 2 * ∫ y, exp (t * Z y) ∂μ) := by
  have hφ := exp_neg_add_sub_one_nonneg t
  have hI := hY.integrable one_le_two
  have hu : ∀ᵐ y ∂μ, Z y ≤ 1 + a := hhi.mono fun _ h ↦ sub_le_iff_le_add.mp h
  have hZ : Integrable Z μ := integrable_of_le_of_le hm.aestronglyMeasurable
    (hlo.mono fun _ h ↦ le_sub_iff_add_le.mp h) hu (hI.fun_add (integrable_const a))
    (integrable_const _)
  have hM := integrable_exp_mul_of_le t _ ht hm hu
  have hdiff := hZ.sub' (integrable_const a)
  have hA := hdiff.mul_exp_of_ae_le hm hu ht
  have ha : exp (t * a) ≤ ∫ y, exp (t * Z y) ∂μ := by
    have h := integral_mono_ae hI hdiff hlo
    rw [integral_sub hZ (integrable_const a), integral_const, probReal_univ,
      one_smul] at h
    simpa only [mgf] using (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ht)).trans
      (exp_mul_integral_le_mgf hZ hM)
  have hC := (hY.integrable_sq.div_const 2).sub hI
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_ ((hA.add
    (hC.mul_const (exp (t * a)))).const_mul (exp (-t) + t - 1)) ?_).trans ?_
  · filter_upwards with y
    exact mul_nonneg (one_sub_exp_neg_div_two_nonneg ht)
      (mul_nonneg (exp_pos _).le (exp_neg_add_sub_one_nonneg _))
  · filter_upwards [hhi, hlo] with y hy hy'
    have h := phi_neg_mul_le (β := 1 / 2) (by norm_num) ht hy
    have hq : (Z y - a) ^ 2 / 2 - (Z y - a) ≤ Y y ^ 2 / 2 - Y y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy') (by linarith :
        0 ≤ 2 - (Z y - a) - Y y)]
    dsimp
    linear_combination exp (t * Z y) * h + (exp (-t) + t - 1) * exp (t * a) * hq +
      (exp (-t) + t - 1) * ((Z y - a) ^ 2 / 2 - (Z y - a)) * t.exp_mul_exp_neg_mul_sub (Z y) a
  · rw [integral_const_mul, integral_add' hA (hC.mul_const _), integral_mul_const,
      integral_sub' (hY.integrable_sq.div_const _) hI, integral_div]
    grw [sub_le_self _ hmean]
    have hσ₀ : 0 ≤ σ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hσ
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul (by gcongr) ha (exp_pos _).le (by positivity))) hφ

namespace Bousquet

variable {ι T : Type*} [Fintype T] [Nonempty T] {Q : Measure (T → ℝ)}

variable [Fintype ι]

private theorem ae_maxCoord_sum_le_card (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1) (u : Finset ι) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι ↦ Q), maxCoord (∑ j ∈ u, x j) ≤ (u.card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    u.ae_maxCoord_sum_le_sum (Q := fun _ : ι ↦ Q) (b := fun _ ↦ 1)
      fun _ _ ↦ hle

private noncomputable def maxSum : (ι → T → ℝ) → ℝ :=
  fun x ↦ maxCoord (∑ j, x j)

private noncomputable def erasedMax [DecidableEq ι] (i : ι) (x : ι → T → ℝ) : ℝ :=
  maxCoord (∑ j ∈ univ.erase i, x j)

private noncomputable def weightedIncrement [DecidableEq ι] (t : ℝ) (i : ι) (x : ι → T → ℝ) : ℝ :=
  (maxSum x - erasedMax i x) * exp (t * maxSum x)

private noncomputable def weightedRemainder [DecidableEq ι] (t : ℝ) (i : ι) (x : ι → T → ℝ) : ℝ :=
  exp (t * maxSum x) *
    (exp (-(t * (maxSum x - erasedMax i x))) + t * (maxSum x - erasedMax i x) - 1)

private theorem integrable_terms [DecidableEq ι] [IsFiniteMeasure Q]
    (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1) (hI : ∀ s, Integrable (fun y ↦ y s) Q)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    Integrable (weightedIncrement t i) (Measure.pi fun _ ↦ Q) ∧
      Integrable (weightedRemainder t i) (Measure.pi fun _ ↦ Q) := by
  have hE (u : Finset ι) :=
    integrable_exp_mul_of_le t _ ht (by fun_prop) (ae_maxCoord_sum_le_card hle u)
  have hsum (u : Finset ι) :=
    u.integrable_maxCoord_sum (Q := fun _ ↦ Q) fun _ _ ↦ hI
  have hA : Integrable (weightedIncrement t i) (Measure.pi fun _ ↦ Q) := by
    unfold weightedIncrement maxSum erasedMax
    exact ((hsum univ).sub' (hsum _)).mul_exp_of_ae_le (by fun_prop)
      (ae_maxCoord_sum_le_card hle univ) ht
  refine ⟨hA, ?_⟩
  refine (((hE (univ.erase i)).sub (hE univ)).add (hA.const_mul t)).congr (.of_forall fun x ↦ ?_)
  have he := t.exp_mul_exp_neg_mul_sub (maxSum x) (erasedMax i x)
  simp only [Pi.add_apply, Pi.sub_apply, weightedIncrement, weightedRemainder, maxSum,
    erasedMax] at he ⊢
  linear_combination -he

variable [IsProbabilityMeasure Q]

private theorem integral_le [DecidableEq ι] (hmean : ∀ s, 0 ≤ ∫ y, y s ∂Q)
    (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1) (hL : ∀ s, MemLp (fun y ↦ y s) 2 Q)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (1 - exp (-t) / 2) * (∫ x, weightedRemainder t i x ∂(Measure.pi fun _ ↦ Q)) ≤
      (exp (-t) + t - 1) * ((∫ x, weightedIncrement t i x ∂(Measure.pi fun _ ↦ Q)) +
        maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q) / 2 * mgf maxSum (Measure.pi fun _ : ι ↦ Q) t) := by
  let P := fun _ : ι ↦ Q
  set σ := maxCoord fun s ↦ ∫ y, y s ^ 2 ∂Q
  obtain ⟨hA, hB⟩ := integrable_terms hle (fun s ↦ (hL s).integrable one_le_two) ht i
  have hM := integrable_exp_mul_of_le t _ ht (by fun_prop)
    (ae_maxCoord_sum_le_card hle (univ : Finset ι))
  simp only [mgf, maxSum]
  rw [← integral_integral_update_pi P i hB, ← integral_integral_update_pi P i hA,
    ← integral_integral_update_pi P i hM, ← integral_const_mul, ← integral_const_mul (σ / 2)]
  have M := integrable_comp_update_prod P i hM
  have hAu := integrable_comp_update_prod P i hA
  have C := integrable_comp_update_prod P i hB
  have H := M.integral_prod_left.const_mul (σ / 2)
  rw [← integral_add hAu.integral_prod_left H, ← integral_const_mul]
  -- On each section choose an index attaining the maximum off coordinate i.
  refine integral_mono (C.integral_prod_left.const_mul _)
    ((hAu.integral_prod_left.fun_add H).const_mul _) ?_
  intro x
  obtain ⟨s, hs⟩ := exists_eq_maxCoord (∑ j ∈ univ.erase i, x j)
  simp only [weightedIncrement, weightedRemainder, erasedMax, maxSum,
    sum_update_of_notMem (notMem_erase i univ),
    sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  exact bousquet_section (Z := fun y ↦ maxCoord (y + ∑ j ∈ univ.erase i, x j))
    (a := maxCoord (∑ j ∈ univ.erase i, x j))
    ht (hL s) (hmean s) (le_maxCoord (fun r ↦ ∫ y, y r ^ 2 ∂Q) s)
    (.of_forall (le_maxCoord_add_sub_of_eq_maxCoord hs))
    (hle.mono fun y hy ↦ (sub_le_iff_le_add.2 (maxCoord_add_le y _)).trans
      (maxCoord_le_iff.2 hy)) (by fun_prop)

private theorem entropy_le (hmean : ∀ s, 0 ≤ ∫ y, y s ∂Q)
    (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1) (hL : ∀ s, MemLp (fun y ↦ y s) 2 Q)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 - exp (-t) / 2) * (Measure.pi fun _ : ι ↦ Q).entropy (fun x ↦ exp (t * maxSum x)) ≤
      (exp (-t) + t - 1) * ((∫ x, maxSum x * exp (t * maxSum x) ∂(Measure.pi fun _ : ι ↦ Q)) +
        Fintype.card ι * maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q) / 2 *
          mgf maxSum (Measure.pi fun _ : ι ↦ Q) t) := by
  classical
  set μ := Measure.pi (fun _ : ι ↦ Q)
  have hI (s : T) := (hL s).integrable one_le_two
  have hF : Integrable (fun x ↦ maxSum x * exp (t * maxSum x)) μ := by
    unfold maxSum
    exact (univ.integrable_maxCoord_sum (Q := fun _ : ι ↦ Q) fun _ _ ↦ hI).mul_exp_of_ae_le
      (by fun_prop) (ae_maxCoord_sum_le_card hle univ) ht
  have hAB (i : ι) := integrable_terms hle hI ht i
  have hn (i : ι) (x : ι → T → ℝ) : 0 ≤ weightedRemainder t i x := by
    rw [weightedRemainder]
    exact mul_nonneg (exp_pos _).le (exp_neg_add_sub_one_nonneg _)
  have hEnt : μ.entropy (fun x ↦ exp (t * maxSum x)) ≤
      ∑ i, ∫ x, weightedRemainder t i x ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ ↦ integral_nonneg (hn i)),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg (hn i)]
    refine (entropy_exp_le_sum_lintegral (f := maxSum) (g := erasedMax) (by unfold maxSum; fun_prop)
      (fun _ ↦ by unfold erasedMax; fun_prop) (fun i x y ↦ by
        simp only [erasedMax, sum_update_of_notMem (notMem_erase i univ)]) hF).trans
      (sum_le_sum fun i _ ↦ ?_)
    simpa only [weightedRemainder] using
      (ofReal_integral_eq_lintegral_ofReal (hAB i).2 (.of_forall (hn i))).symm.le
  -- Sum the section bounds and use a single maximizer of the full sum.
  refine (mul_le_mul_of_nonneg_left hEnt (one_sub_exp_neg_div_two_nonneg ht)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun i _ ↦ integral_le hmean hle hL ht i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_neg_add_sub_one_nonneg t)
  refine add_le_add ?_ (le_of_eq (by ring))
  rw [← integral_finsetSum _ (fun i _ ↦ (hAB i).1)]
  apply integral_mono (integrable_finsetSum _ (fun i _ ↦ (hAB i).1)) hF
  intro x
  simp only [weightedIncrement, ← sum_mul, maxSum, erasedMax]
  exact mul_le_mul_of_nonneg_right (univ.sum_maxCoord_sub_maxCoord_sum_erase_le x) (exp_pos _).le

end Bousquet

section Herbst

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c t : ℝ}

-- Divide by the MGF and clear exp (-s) to obtain the differential inequality
-- f G' - f' G ≤ 0 for f(s) = exp s - 1 - s / 2 and G(s) = cgf(s) + s c / 2 - v f(s).
private theorem differential_ineq_of_bousquet_entropy_le [NeZero μ] {s : ℝ}
    (hs : s ∈ interior (integrableExpSet X μ))
    (hent : (1 - exp (-s) / 2) * μ.entropy (fun x ↦ exp (s * X x)) ≤ (exp (-s) + s - 1) *
      ((∫ x, X x * exp (s * X x) ∂μ) + c / 2 * mgf X μ s)) (v : ℝ) :
    (exp s - 1 - s / 2) * (deriv (cgf X μ) s + c / 2 - v * (exp s - 1 / 2)) -
      (exp s - 1 / 2) * (cgf X μ s + s * (c / 2) - v * (exp s - 1 - s / 2)) ≤ 0 := by
  have hM := mgf_pos' (NeZero.ne μ) (integrable_of_mem_integrableExpSet (interior_subset hs))
  have h : (1 - exp (-s) / 2) * (s * deriv (cgf X μ) s - cgf X μ s) ≤
      (exp (-s) + s - 1) * (deriv (cgf X μ) s + c / 2) := by
    rw [← entropy_exp_mul_div_mgf_eq hs, deriv_cgf hs]
    field_simp
    linarith only [hent]
  rw [exp_neg] at h
  field_simp at h
  linarith only [h]

variable [IsProbabilityMeasure μ]

-- The entropy estimate bounds the derivative of the MGF from below near zero.
private theorem integrable_of_bousquet_entropy_le (ht : 0 < t)
    (hint : Integrable (fun x ↦ exp (t * X x)) μ)
    (hent : ∀ s ∈ Ioo 0 t,
      (1 - exp (-s) / 2) * μ.entropy (fun x ↦ exp (s * X x)) ≤ (exp (-s) + s - 1) *
        ((∫ x, X x * exp (s * X x) ∂μ) + c / 2 * mgf X μ s)) :
    Integrable X μ := by
  have hM : Tendsto (mgf X μ) (𝓝[>] 0) (𝓝 1) := by
    rw [← mgf_zero (X := X) (μ := μ)]
    exact ((continuousOn_mgf_Icc (by simp) hint 0 ⟨le_rfl, ht.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self)).tendsto
  refine Frequently.integrable_of_le_deriv_mgf (b := -(c / 2 + 1)) (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT ht,
    (hM.const_mul (c / 2)).eventually (eventually_lt_nhds (by linarith : c / 2 * 1 < c / 2 + 1))]
    with s hs hb
  have hi := Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint hs
  refine ⟨interior_subset hi, ?_⟩
  have hD : Integrable (fun x ↦ X x * exp (s * X x)) μ := by
    simpa only [pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 1
  have hE := μ.entropy_nonneg (.of_forall fun x ↦ (exp_pos _).le)
    (integrable_of_mem_integrableExpSet (interior_subset hi))
    ((hD.const_mul s).congr (.of_forall fun x ↦ by simp only [log_exp]; ring))
  have hφ : 0 < exp (-s) + s - 1 :=
    sub_pos.2 (sub_lt_iff_lt_add.1 (one_sub_lt_exp_neg hs.1.ne'))
  have hd := one_sub_exp_neg_div_two_nonneg hs.1.le
  have h := nonneg_of_mul_nonneg_right ((mul_nonneg hd hE).trans (hent s hs)) hφ
  rw [deriv_mgf hi]
  linarith

/-- **Herbst's argument for Bousquet's entropy bound.** For `t ≥ 0`, suppose `exp (t X)`
is integrable under a probability measure and, for every `0 < s < t`,
`(1 - exp (-s) / 2) Ent(exp (s X)) ≤ φ(-s) E[(X + c/2) exp (s X)]`.
Then the cumulant generating function at `t` is at most `t E X + (2 E X + c) φ(t)`,
where `φ(t) = exp t - t - 1`. -/
theorem cgf_le_of_bousquet_entropy_le (ht : 0 ≤ t)
    (hint : Integrable (fun x ↦ exp (t * X x)) μ)
    (hent : ∀ s ∈ Ioo 0 t,
      (1 - exp (-s) / 2) * μ.entropy (fun x ↦ exp (s * X x)) ≤ (exp (-s) + s - 1) *
        ((∫ x, X x * exp (s * X x) ∂μ) + c / 2 * mgf X μ s)) :
    cgf X μ t ≤ t * (∫ x, X x ∂μ) + (2 * (∫ x, X x ∂μ) + c) * (exp t - t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let v := 2 * (∫ x, X x ∂μ) + c
  let f := fun s : ℝ ↦ exp s - 1 - s / 2
  -- Subtract the candidate bound so the comparison lemma has zero forcing term.
  let G := fun s ↦ cgf X μ s + s * (c / 2) - v * f s
  have hf (s : ℝ) : HasDerivAt f (exp s - 1 / 2) s :=
    ((hasDerivAt_exp s).sub_const 1).fun_sub ((hasDerivAt_id' s).div_const 2)
  have hp (s : ℝ) (hs : 0 < s) : 0 < f s := by dsimp [f]; linarith [add_one_le_exp s]
  have hi := Integrable.Ioo_subset_interior_integrableExpSet (a := 0) (by simp) hint
  have hG (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt G
      (deriv (cgf X μ) s + c / 2 - v * (exp s - 1 / 2)) s := by
    have h := (analyticAt_cgf (hi hs)).differentiableAt.hasDerivAt
    simpa only [one_mul] using (h.fun_add
      ((hasDerivAt_id' s).mul_const (c / 2))).fun_sub ((hf s).const_mul v)
  have hlim : Tendsto (fun s ↦ G s / f s) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (tendsto_cgf_div_nhdsGT_zero
      (integrable_of_bousquet_entropy_le ht hint hent) ht hint).add_const (c / 2)
    have h₂ : Tendsto (fun s ↦ f s / s) (𝓝[>] 0) (𝓝 (1 - 1 / 2)) := by
      have hf₀ : f 0 = 0 := by simp only [f, exp_zero, sub_self, zero_div]
      simpa only [zero_add, hf₀, sub_zero, smul_eq_mul, exp_zero, div_eq_inv_mul] using
        (hf 0).tendsto_slope_zero_right
    have h := (h₁.div h₂ (by norm_num)).sub_const v
    refine (h.congr' ?_).mono_right (le_of_eq (congrArg 𝓝 (by dsimp [v]; ring)))
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs₀ := mem_Ioi.1 hs
    dsimp [G]
    field_simp [(hp s hs₀).ne']
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 t) : f s * deriv G s - deriv f s * G s ≤ 0 := by
    rw [(hf s).deriv, (hG s hs).deriv]
    simpa only [G, f] using differential_ineq_of_bousquet_entropy_le (hi hs) (hent s hs) v
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t) (f := f) (G := G)
    (g := 0) (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ hp s hs.1) (fun s hs ↦ (hG s hs).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ by simpa only [Pi.zero_apply, mul_zero] using hderiv s hs)
  have hcont : ContinuousOn G (closure (Ioo 0 t)) := by
    rw [closure_Ioo ht.ne]
    have hc := (continuousOn_mgf_Icc (by simp) hint).log fun s hs ↦
      (mgf_pos (integrable_exp_mul_of_nonneg_of_le hint hs.1 hs.2)).ne'
    simp only [G, cgf]
    exact (hc.fun_add (by fun_prop)).fun_sub (by unfold f; fun_prop)
  have hle := le_on_closure (g := fun _ ↦ (0 : ℝ))
    (fun u hu ↦ by
      simpa only [Pi.zero_apply, intervalIntegral.integral_zero, mul_zero] using key u hu)
    hcont continuousOn_const (x := t) (by rw [closure_Ioo ht.ne]; exact ⟨ht.le, le_rfl⟩)
  dsimp [G, v, f] at hle
  linarith

end Herbst

variable (ι : Type*) [Fintype ι] {T : Type*} [Fintype T] [Nonempty T]
  {Q : Measure (T → ℝ)} [IsProbabilityMeasure Q]

/-- **Bousquet's inequality for exponential moments.** For i.i.d. vectors with square-integrable
components of nonnegative mean bounded above by one almost surely, let `Z` be the maximum of the
component sums. At each nonnegative rate its centred MGF is bounded by that of a Poisson variable
with mean `v = 2 E Z + card ι * maxₛ E[y(s)²]` after centring. -/
theorem bousquet_mgf_le (hmean : ∀ s, 0 ≤ ∫ y, y s ∂Q) (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1)
    (hL : ∀ s, MemLp (fun y ↦ y s) 2 Q) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun x ↦ maxCoord (∑ i : ι, x i) -
        ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi fun _ : ι ↦ Q))
      (Measure.pi fun _ : ι ↦ Q) t ≤
      exp ((2 * ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi fun _ : ι ↦ Q) +
        Fintype.card ι * maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q)) * (exp t - t - 1)) := by
  have hint := integrable_exp_mul_of_le t _ ht (by fun_prop)
    (Bousquet.ae_maxCoord_sum_le_card hle (univ : Finset ι))
  have h := cgf_le_of_bousquet_entropy_le ht hint
    (c := Fintype.card ι * maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q))
    (fun _ hs ↦ by
      simpa only [Bousquet.maxSum, mgf] using Bousquet.entropy_le (ι := ι) hmean hle hL hs.1.le)
  rw [mgf_sub_const, ← exp_cgf hint, ← exp_add, exp_le_exp, neg_add_le_iff_le_add]
  exact h

/-- **Bousquet's upper tail inequality** for the maximum `Z` of the component sums of i.i.d.
vectors with square-integrable components of nonnegative mean bounded above by one almost surely.
For `ε ≥ 0` the bound is `exp (-v h(ε/v))`, with `v = 2 E Z + card ι * maxₛ E[y(s)²]` and
Bennett's function `h`. For `v = 0` the bound is one. -/
theorem bousquet_measureReal_ge_le (hmean : ∀ s, 0 ≤ ∫ y, y s ∂Q)
    (hle : ∀ᵐ y ∂Q, ∀ s, y s ≤ 1) (hL : ∀ s, MemLp (fun y ↦ y s) 2 Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ Q).real
        {x | ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi fun _ : ι ↦ Q) +
          ε ≤ maxCoord (∑ i, x i)} ≤
      exp (-((2 * ∫ z, maxCoord (∑ i, z i) ∂(Measure.pi fun _ : ι ↦ Q) +
          Fintype.card ι * maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q)) *
        bennettH (ε / (2 * ∫ z, maxCoord (∑ i, z i)
          ∂(Measure.pi fun _ : ι ↦ Q) +
          Fintype.card ι * maxCoord (fun s ↦ ∫ y, y s ^ 2 ∂Q))))) := by
  simp only [← le_sub_iff_add_le']
  refine Probability.measureReal_ge_le_exp_neg_mul_bennettH_of_mgf_le hε ?_
    (fun _ ↦ bousquet_mgf_le ι hmean hle hL)
  exact fun s hs ↦ integrable_exp_mul_sub_const_iff.2
    (integrable_exp_mul_of_le s _ hs (by fun_prop) (Bousquet.ae_maxCoord_sum_le_card hle univ))

end TauCeti
