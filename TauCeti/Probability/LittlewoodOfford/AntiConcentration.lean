/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.LittlewoodOfford.ControlledSecondMoment
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SubGaussian.AntiConcentration

/-!
# Anti-concentration of random walks with controlled second moment

Let `x` have `κ`-controlled second moment and let `v = (vᵢ)` be a nonzero vector of complex
weights. The random walk `W_x(v) = ∑ᵢ vᵢ xᵢ` cannot put almost all of its mass in a small disc:
every closed disc of radius at most `‖v‖ / (8 κ²)`, where `‖v‖² = ∑ᵢ |vᵢ|²`, has walk-law mass at
most `1 - (2²² κ¹²)⁻¹`
(`TauCeti.Probability.HasControlledSecondMoment.smallBallProb_le_ofReal_one_sub`).
The bound depends on `κ` alone, not on the number of steps or on the shape of `v`.

This is the crude second moment estimate (40) in the proof of Lemma 11.4 of Tao and Vu: for a
unit weight vector and a radius tending to zero, the small ball probability stays at most
`1 - δ'` with `δ'` depending only on `κ`. It caps the probability that a single row of the
random matrix is almost orthogonal to a fixed unit vector, so that a union bound over a net of
such vectors decays exponentially.

## Main results

* `TauCeti.Probability.HasControlledSecondMoment.smallBallProb_le_ofReal_one_sub`: for a law `ν`
  with `κ`-controlled second moment and nonzero weights `v`, the small ball probability of the
  walk at any radius `r ≤ ‖v‖ / (8 κ²)` is at most `1 - (2²² κ¹²)⁻¹`.

## Implementation notes

Tao and Vu only say that the estimate follows from a crude second moment argument. Since `x`
need not have a finite fourth moment, the argument here truncates after symmetrizing.

* A phase `θ ∈ {1, -i}` puts at least half of `‖v‖²` into `∑ᵢ Re(θ vᵢ)²`, and a disc of radius
  `r` projects to an interval of length `2 r` for the real walk `∑ᵢ Re(θ vᵢ xᵢ)`.
* If that walk lies in an interval of length `2 r` with probability `p`, then the difference
  `F = ∑ᵢ Re(θ vᵢ (xᵢ - xᵢ'))` of two independent copies has `|F| ≤ 2 r` with probability at
  least `p²`.
* Swapping `xᵢ` and `xᵢ'` exactly when one of them leaves the disc `|x| ≤ κ` preserves the law of
  the pairs and fixes the truncated summands `aᵢ`, which vanish unless both `xᵢ` and `xᵢ'` lie in
  that disc. It flips the sign of every other summand of `F`, so `F` and its image average to
  `A = ∑ᵢ aᵢ`. Hence `A` is concentrated whenever `F` is.
* The `aᵢ` are independent, centred and bounded by `2 κ |vᵢ|`, so `A` is sub-Gaussian by
  Hoeffding's lemma, while controlled second moment gives `E A² ≥ ‖v‖² / (2 κ⁴)`. The fourth
  moment anti-concentration bound for sub-Gaussian variables then finishes the proof.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, proof of Lemma 11.4, estimate (40), https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {ν : Measure ℂ} {κ : ℝ}

/-- The truncated summand `Re(u (x - x'))`, kept only when both `x` and `x'` lie in the disc
`|x| ≤ κ`, changes sign when `x` and `x'` are exchanged. -/
private theorem indicator_re_mul_sub_swap (u : ℂ) (κ : ℝ) (p : ℂ × ℂ) :
    (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re)
        p.swap =
      -(closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
        (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re) p := by
  obtain ⟨x, y⟩ := p
  by_cases h : (x, y) ∈ closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ
  · have h' : (y, x) ∈ closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ := ⟨h.2, h.1⟩
    rw [Prod.swap_prod_mk, indicator_of_mem h', indicator_of_mem h]
    simp only [mul_sub, sub_re]
    ring
  · have h' : (y, x) ∉ closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ := fun h' ↦ h ⟨h'.2, h'.1⟩
    rw [Prod.swap_prod_mk, indicator_of_notMem h', indicator_of_notMem h, neg_zero]

/-- The truncated summand is centred: its integral against `ν.prod ν` vanishes. -/
private theorem integral_indicator_re_mul_sub_eq_zero (ν : Measure ℂ) [SFinite ν] (u : ℂ)
    (κ : ℝ) :
    ∫ p, (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
      (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re) p ∂(ν.prod ν) = 0 := by
  have h := integral_prod_swap (μ := ν) (ν := ν)
    ((closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
      (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re))
  simp only [indicator_re_mul_sub_swap, integral_neg] at h
  linarith

/-- The truncated summand is bounded by `2 κ |u|`. -/
private theorem abs_indicator_re_mul_sub_le (hκ : 0 ≤ κ) (u : ℂ) (p : ℂ × ℂ) :
    |(closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
      (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re) p| ≤ 2 * κ * ‖u‖ := by
  by_cases h : p ∈ closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ
  · rw [indicator_of_mem h]
    have h1 : ‖p.1‖ ≤ κ := mem_closedBall_zero_iff.1 h.1
    have h2 : ‖p.2‖ ≤ κ := mem_closedBall_zero_iff.1 h.2
    calc |(u * (p.1 - p.2)).re| ≤ ‖u * (p.1 - p.2)‖ := abs_re_le_norm _
      _ ≤ ‖u‖ * (‖p.1‖ + ‖p.2‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ 2 * κ * ‖u‖ := by nlinarith [norm_nonneg u]
  · rw [indicator_of_notMem h, abs_zero]
    positivity

/-- **Second moment of the truncated summand.** Controlled second moment makes the truncated
summand carry second moment at least `Re(u)² / κ⁴`. -/
private theorem re_sq_div_le_integral_indicator_re_mul_sub_sq
    (h : HasControlledSecondMoment ν κ) [IsProbabilityMeasure ν] (u : ℂ) :
    u.re ^ 2 / κ ^ 4 ≤ ∫ p, (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
      (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re) p ^ 2 ∂(ν.prod ν) := by
  have hκ := h.pos
  set B := closedBall (0 : ℂ) κ
  set f : ℂ × ℂ → ℝ := fun p ↦ (u * (p.1 - p.2)).re ^ 2
  have hf : Continuous f := by fun_prop
  have hsq : (fun p ↦ (B ×ˢ B).indicator (fun p : ℂ × ℂ ↦ (u * (p.1 - p.2)).re) p ^ 2) =
      (B ×ˢ B).indicator f := by
    ext p
    by_cases hp : p ∈ B ×ˢ B
    · rw [indicator_of_mem hp, indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, sq, zero_mul]
  have hint : IntegrableOn f (B ×ˢ B) (ν.prod ν) :=
    hf.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  rw [hsq, integral_indicator (measurableSet_closedBall.prod measurableSet_closedBall),
    setIntegral_prod f hint]
  -- The inner integral over `x'` is at least `Re(u)² / κ` by controlled second moment.
  have hinner (x : ℂ) : u.re ^ 2 / κ ≤ ∫ y in B, f (x, y) ∂ν := by
    refine (h.sq_re_div_le_setIntegral u (u * x)).trans_eq (setIntegral_congr_fun
      measurableSet_closedBall fun y _ ↦ ?_)
    simp only [f, mul_sub, sub_re]
    ring
  have hout : Integrable (fun x ↦ ∫ y in B, f (x, y) ∂ν) (ν.restrict B) := by
    have h' : Integrable f ((ν.restrict B).prod (ν.restrict B)) := by
      rw [Measure.prod_restrict]
      exact hint
    exact h'.integral_prod_left
  calc u.re ^ 2 / κ ^ 4 = (κ ^ 3)⁻¹ * (u.re ^ 2 / κ) := by field_simp
    _ ≤ ν.real B * (u.re ^ 2 / κ) :=
        mul_le_mul_of_nonneg_right h.inv_pow_three_le_measureReal_closedBall (by positivity)
    _ = ∫ _ in B, u.re ^ 2 / κ ∂ν := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in B, ∫ y in B, f (x, y) ∂ν ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hout (ae_of_all _ hinner)

/-- **Symmetrization.** If the real walk `∑ᵢ Re(uᵢ xᵢ)` lies in an interval of length `2 r` with
probability `p`, then the difference `∑ᵢ Re(uᵢ (xᵢ - xᵢ'))` of two independent copies is at most
`2 r` in size with probability at least `p²`. -/
private theorem measureReal_abs_sum_re_mul_sub_le_sq_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (u : ι → ℂ) (a r : ℝ) :
    (Measure.pi fun _ : ι ↦ ν).real {y | |∑ i, (u i * y i).re - a| ≤ r} ^ 2 ≤
      (Measure.pi fun _ : ι ↦ ν.prod ν).real
        {ω | |∑ i, (u i * ((ω i).1 - (ω i).2)).re| ≤ 2 * r} := by
  set P := Measure.pi fun _ : ι ↦ ν
  set E := {y : ι → ℂ | |∑ i, (u i * y i).re - a| ≤ r}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hpres := measurePreserving_arrowProdEquivProdArrow ℂ ℂ ι (fun _ ↦ ν) (fun _ ↦ ν)
  calc P.real E ^ 2 = (P.prod P).real (E ×ˢ E) := by
        rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
    _ = (Measure.pi fun _ : ι ↦ ν.prod ν).real
          (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ ι ⁻¹' (E ×ˢ E)) :=
        (hpres.measureReal_preimage (hE.prod hE).nullMeasurableSet).symm
    _ ≤ _ := by
        refine measureReal_mono fun ω ⟨h₁, h₂⟩ ↦ ?_
        simp only [E, mem_ofPred_eq, MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at h₁ h₂
        have hsplit : ∑ i, (u i * ((ω i).1 - (ω i).2)).re =
            (∑ i, (u i * (ω i).1).re - a) - (∑ i, (u i * (ω i).2).re - a) := by
          simp only [mul_sub, sub_re, Finset.sum_sub_distrib]
          ring
        rw [mem_ofPred_eq, hsplit]
        exact (abs_sub _ _).trans (by linarith)

/-- **Swapping outside the disc.** Exchanging `xᵢ` and `xᵢ'` exactly when one of them leaves the
disc `|x| ≤ κ` preserves the law of the pairs, fixes the truncated summands and flips the sign of
the others. Hence the difference walk `F = ∑ᵢ Re(uᵢ (xᵢ - xᵢ'))` and its image average to the
truncated walk `A`, and `P(|F| ≤ t) ≤ (1 + P(|A| ≤ t)) / 2`. -/
private theorem measureReal_abs_sum_re_mul_sub_le_le_one_add (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (u : ι → ℂ) (κ t : ℝ) :
    (Measure.pi fun _ : ι ↦ ν.prod ν).real {ω | |∑ i, (u i * ((ω i).1 - (ω i).2)).re| ≤ t} ≤
      (1 + (Measure.pi fun _ : ι ↦ ν.prod ν).real {ω |
        |∑ i, (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
          (fun p : ℂ × ℂ ↦ (u i * (p.1 - p.2)).re) (ω i)| ≤ t}) / 2 := by
  classical
  set Q := Measure.pi fun _ : ι ↦ ν.prod ν
  set G := (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ)
  have hG : MeasurableSet G := measurableSet_closedBall.prod measurableSet_closedBall
  set F : (ι → ℂ × ℂ) → ℝ := fun ω ↦ ∑ i, (u i * ((ω i).1 - (ω i).2)).re
  set Φ : (ι → ℂ × ℂ) → ι → ℂ × ℂ := fun ω i ↦ G.piecewise id Prod.swap (ω i)
  -- The swap outside `G` preserves `ν.prod ν`, because `G` is invariant under the swap.
  have hφ : MeasurePreserving (G.piecewise id Prod.swap) (ν.prod ν) (ν.prod ν) := by
    have hm : Measurable (G.piecewise id Prod.swap) := measurable_id.piecewise hG measurable_swap
    refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
    have hdiff : Prod.swap ⁻¹' s \ G = Prod.swap ⁻¹' (s \ G) := by
      rw [preimage_sdiff, preimage_swap_prod]
    have hdisj : Disjoint (id ⁻¹' s ∩ G) (Prod.swap ⁻¹' s \ G) :=
      disjoint_left.2 fun _ hx hx' ↦ hx'.2 hx.2
    rw [Measure.map_apply hm hs, piecewise_preimage, Set.ite,
      measure_union hdisj ((measurable_swap hs).diff hG), hdiff,
      (Measure.measurePreserving_swap (μ := ν) (ν := ν)).measure_preimage
        (hs.diff hG).nullMeasurableSet, preimage_id, measure_inter_add_sdiff s hG]
  have hΦ : MeasurePreserving Φ Q Q := measurePreserving_pi _ _ fun _ ↦ hφ
  have hF : Measurable F := by fun_prop
  have hS : MeasurableSet {ω | |F ω| ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp hF) measurable_const
  have hsub : {ω | |F ω| ≤ t} ∩ Φ ⁻¹' {ω | |F ω| ≤ t} ⊆
      {ω | |∑ i, G.indicator (fun p : ℂ × ℂ ↦ (u i * (p.1 - p.2)).re) (ω i)| ≤ t} := by
    rintro ω ⟨h₁, h₂⟩
    -- `F (Φ ω) + F ω` is twice the truncated walk at `ω`.
    have hFΦ : F (Φ ω) + F ω =
        2 * ∑ i, G.indicator (fun p : ℂ × ℂ ↦ (u i * (p.1 - p.2)).re) (ω i) := by
      simp only [F, Φ, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ω i ∈ G
      · rw [piecewise_eq_of_mem _ _ _ hi, indicator_of_mem hi, id]
        ring
      · rw [piecewise_eq_of_notMem _ _ _ hi, indicator_of_notMem hi]
        simp only [Prod.fst_swap, Prod.snd_swap, mul_sub, sub_re]
        ring
    rw [mem_preimage, mem_ofPred_eq, abs_le] at h₂
    rw [mem_ofPred_eq, abs_le] at h₁ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hunion := measureReal_union_add_inter (μ := Q) (s := {ω | |F ω| ≤ t}) (hΦ.measurable hS)
  have hle : Q.real ({ω | |F ω| ≤ t} ∪ Φ ⁻¹' {ω | |F ω| ≤ t}) ≤ 1 := measureReal_le_one
  linarith [measureReal_mono (μ := Q) hsub, hΦ.measureReal_preimage hS.nullMeasurableSet]

/-- **Anti-concentration of the truncated walk.** If at least half of `∑ᵢ |uᵢ|² = s²` lies in
`∑ᵢ Re(uᵢ)²`, the truncated walk `A = ∑ᵢ aᵢ` is at most `s / (4 κ²)` in size with probability at
most `1 - 9 / (2²⁰ √2 κ¹²)`. The summands are independent, centred and bounded by `2 κ |uᵢ|`, so
`A` is sub-Gaussian with variance proxy `4 κ² s²`, while `E A² ≥ s² / (2 κ⁴)`. -/
private theorem measureReal_abs_sum_indicator_le_le (h : HasControlledSecondMoment ν κ)
    [IsProbabilityMeasure ν] (u : ι → ℂ) {s : ℝ} (hs : 0 < s) (hu : ∑ i, ‖u i‖ ^ 2 = s ^ 2)
    (hre : s ^ 2 ≤ 2 * ∑ i, (u i).re ^ 2) :
    (Measure.pi fun _ : ι ↦ ν.prod ν).real {ω |
      |∑ i, (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ).indicator
        (fun p : ℂ × ℂ ↦ (u i * (p.1 - p.2)).re) (ω i)| ≤ s / (4 * κ ^ 2)} ≤
        1 - 9 / (2 ^ 20 * √2 * κ ^ 12) := by
  have hκ := h.pos
  set Q := Measure.pi fun _ : ι ↦ ν.prod ν
  set G := (closedBall (0 : ℂ) κ ×ˢ closedBall (0 : ℂ) κ)
  have hG : MeasurableSet G := measurableSet_closedBall.prod measurableSet_closedBall
  set η : ι → ℂ × ℂ → ℝ := fun i p ↦ (u i * (p.1 - p.2)).re
  have hη (i : ι) : Measurable (η i) := by fun_prop
  set Y : ι → (ι → ℂ × ℂ) → ℝ := fun i ω ↦ G.indicator (η i) (ω i)
  have hY (i : ι) : Measurable (Y i) := ((hη i).indicator hG).comp (measurable_pi_apply i)
  -- Integrals of functions of one pair of coordinates are integrals against `ν.prod ν`.
  have heval (i : ι) {g : ℂ × ℂ → ℝ} (hg : Measurable g) :
      ∫ ω, g (ω i) ∂Q = ∫ p, g p ∂(ν.prod ν) := by
    have h' := integral_map (μ := Q) (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : ι ↦ ν.prod ν) i).map_eq] at h'
    exact h'.symm
  have hind : iIndepFun Y Q := iIndepFun_pi fun i ↦ ((hη i).indicator hG).aemeasurable
  have hYint (i : ι) : ∫ ω, Y i ω ∂Q = 0 := by
    rw [heval i ((hη i).indicator hG)]
    exact integral_indicator_re_mul_sub_eq_zero ν (u i) κ
  have hYbd (i : ι) (ω : ι → ℂ × ℂ) : |Y i ω| ≤ 2 * κ * ‖u i‖ :=
    abs_indicator_re_mul_sub_le hκ.le (u i) (ω i)
  have hYmem (i : ι) : MemLp (Y i) 2 Q :=
    MemLp.of_bound (hY i).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hYbd i ω))
  -- Second moment: the variance of the sum is the sum of the variances.
  have hsecond : s ^ 2 / (2 * κ ^ 4) ≤ ∫ ω, (∑ i, Y i ω) ^ 2 ∂Q := by
    have hvar := IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hYmem i)
      fun i _ j _ hij ↦ hind.indepFun hij
    have hfun : (∑ i, Y i) = fun ω ↦ ∑ i, Y i ω := by
      ext ω
      simp
    have hAint : ∫ ω, ∑ i, Y i ω ∂Q = 0 := by
      rw [integral_finsetSum _ fun i _ ↦ (hYmem i).integrable one_le_two]
      simp [hYint]
    rw [hfun, variance_of_integral_eq_zero (Finset.measurable_sum _ fun i _ ↦ hY i).aemeasurable
      hAint] at hvar
    rw [hvar]
    calc s ^ 2 / (2 * κ ^ 4) ≤ ∑ i, (u i).re ^ 2 / κ ^ 4 := by
          rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hκ 4]
      _ ≤ ∑ i, variance (Y i) Q := Finset.sum_le_sum fun i _ ↦ by
          rw [variance_of_integral_eq_zero (hY i).aemeasurable (hYint i),
            heval i (((hη i).indicator hG).pow_const 2)]
          exact re_sq_div_le_integral_indicator_re_mul_sub_sq h (u i)
  have hvar1 : 1 ≤ ∫ ω, (2 * κ ^ 2 / s * ∑ i ∈ Finset.univ, Y i ω) ^ 2 ∂Q := by
    simp only [mul_pow]
    rw [integral_const_mul]
    calc (1 : ℝ) ≤ (2 * κ ^ 2 / s) ^ 2 * (s ^ 2 / (2 * κ ^ 4)) := by
          field_simp
          norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)
  -- Hoeffding's lemma for each summand; the rescaled sum has variance proxy `16 κ⁶`.
  obtain ⟨c, hc, hsum⟩ : ∃ c : ℝ≥0, (c : ℝ) = 16 * κ ^ 6 ∧
      HasSubgaussianMGF (fun ω ↦ 2 * κ ^ 2 / s * ∑ i ∈ Finset.univ, Y i ω) c Q := by
    refine ⟨_, ?_, (HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY i).aemeasurable
        (ae_of_all _ fun ω ↦ abs_le.1 (hYbd i ω)) (hYint i)).const_mul (2 * κ ^ 2 / s)⟩
    have hterm (i : ι) : ((‖2 * κ * ‖u i‖ - -(2 * κ * ‖u i‖)‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 =
        4 * κ ^ 2 * ‖u i‖ ^ 2 := by
      rw [NNReal.coe_div, coe_nnNorm, sub_neg_eq_add, Real.norm_of_nonneg (by positivity)]
      push_cast
      ring
    -- `HasSubgaussianMGF.const_mul` writes the factor `r ^ 2` as a subtype term, so the
    -- coercion of the product is unfolded by `change` rather than by `NNReal.coe_mul`.
    change (2 * κ ^ 2 / s) ^ 2 * ((∑ i, (‖2 * κ * ‖u i‖ - -(2 * κ * ‖u i‖)‖₊ / 2) ^ 2 : ℝ≥0) :
      ℝ) = 16 * κ ^ 6
    rw [NNReal.coe_sum]
    simp_rw [NNReal.coe_pow, hterm]
    rw [← Finset.mul_sum, hu]
    field_simp
    ring
  have hanti := hsum.measureReal_abs_sub_le_le_one_sub_div hvar1 0 (r := 1 / 2)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [hc] at hanti
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hanti.trans_eq (by field_simp; ring))
  rw [mem_ofPred_eq] at hω ⊢
  rw [sub_zero, abs_mul, abs_of_pos (by positivity)]
  calc 2 * κ ^ 2 / s * |∑ i ∈ Finset.univ, Y i ω| ≤ 2 * κ ^ 2 / s * (s / (4 * κ ^ 2)) :=
        mul_le_mul_of_nonneg_left hω (by positivity)
    _ = 1 / 2 := by field_simp; ring

/-- **The real-direction bound.** If at least half of `∑ᵢ |uᵢ|² = s²` lies in `∑ᵢ Re(uᵢ)²`, then
the real walk `∑ᵢ Re(uᵢ xᵢ)` lies in a given interval of length `2 r ≤ s / (4 κ²)` with
probability at most `1 - (2²² κ¹²)⁻¹`. -/
private theorem measureReal_abs_sum_re_mul_sub_le_le (h : HasControlledSecondMoment ν κ)
    [IsProbabilityMeasure ν] (u : ι → ℂ) {s : ℝ} (hs : 0 < s) (hu : ∑ i, ‖u i‖ ^ 2 = s ^ 2)
    (hre : s ^ 2 ≤ 2 * ∑ i, (u i).re ^ 2) (a : ℝ) {r : ℝ} (hr : r ≤ s / (8 * κ ^ 2)) :
    (Measure.pi fun _ : ι ↦ ν).real {y | |∑ i, (u i * y i).re - a| ≤ r} ≤
      1 - (2 ^ 22 * κ ^ 12)⁻¹ := by
  have hκ := h.pos
  -- `p² ≤ P(|F| ≤ 2 r) ≤ P(|F| ≤ s / (4 κ²)) ≤ (1 + P(|A| ≤ s / (4 κ²))) / 2 ≤ 1 - δ₁ / 2`.
  have hmono : (Measure.pi fun _ : ι ↦ ν.prod ν).real
      {ω | |∑ i, (u i * ((ω i).1 - (ω i).2)).re| ≤ 2 * r} ≤
        (Measure.pi fun _ : ι ↦ ν.prod ν).real
          {ω | |∑ i, (u i * ((ω i).1 - (ω i).2)).re| ≤ s / (4 * κ ^ 2)} := by
    refine measureReal_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq] at hω ⊢
    have h8 : s / (8 * κ ^ 2) * 2 = s / (4 * κ ^ 2) := by field_simp; ring
    linarith
  have h1 := measureReal_abs_sum_re_mul_sub_le_sq_le ν u a r
  have h2 := measureReal_abs_sum_re_mul_sub_le_le_one_add ν u κ (s / (4 * κ ^ 2))
  have h3 := measureReal_abs_sum_indicator_le_le h u hs hu hre
  set p := (Measure.pi fun _ : ι ↦ ν).real {y | |∑ i, (u i * y i).re - a| ≤ r}
  set δ₁ := 9 / (2 ^ 20 * √2 * κ ^ 12)
  have hp2 : p ^ 2 ≤ 1 - δ₁ / 2 := by linarith
  -- Hence `p ≤ 1 - δ₁ / 4 ≤ 1 - (2²² κ¹²)⁻¹`.
  have hsqrt : √2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hδ : (2 ^ 22 * κ ^ 12)⁻¹ ≤ δ₁ / 4 := by
    rw [div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hκ 12]
  have hδ1 : δ₁ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hκ12 : 1 ≤ κ ^ 12 := one_le_pow₀ h.one_le
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith
  have hpq : p ≤ 1 - δ₁ / 4 := by
    by_contra! hcon
    have h0 : 0 ≤ 1 - δ₁ / 4 := by linarith
    nlinarith [mul_lt_mul'' hcon hcon h0 h0, sq_nonneg δ₁, hp2]
  linarith

/-- **Crude anti-concentration of random walks** (Tao–Vu, estimate (40)). Let `ν` have
`κ`-controlled second moment and let `v` be a nonzero vector of complex weights, with
`‖v‖ = √(∑ᵢ |vᵢ|²)`. At every radius `r ≤ ‖v‖ / (8 κ²)`, the small ball probability of the random
walk `∑ᵢ vᵢ xᵢ` with independent steps of law `ν` is at most `1 - (2²² κ¹²)⁻¹`. -/
theorem HasControlledSecondMoment.smallBallProb_le_ofReal_one_sub
    (h : HasControlledSecondMoment ν κ) [IsProbabilityMeasure ν] {v : ι → ℂ} (hv : v ≠ 0)
    {r : ℝ} (hr : r ≤ √(∑ i, ‖v i‖ ^ 2) / (8 * κ ^ 2)) :
    smallBallProb ν v r ≤ ENNReal.ofReal (1 - (2 ^ 22 * κ ^ 12)⁻¹) := by
  set s := √(∑ i, ‖v i‖ ^ 2)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hs : 0 < s := Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hj) 2⟩)
  have hs2 : ∑ i, ‖v i‖ ^ 2 = s ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  -- A phase `θ ∈ {1, -i}` puts at least half of `‖v‖²` into the real parts.
  obtain ⟨θ, hθ, hre⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ s ^ 2 ≤ 2 * ∑ i, (θ * v i).re ^ 2 := by
    have hsum : s ^ 2 = ∑ i, (v i).re ^ 2 + ∑ i, (v i).im ^ 2 := by
      rw [← hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    by_cases hR : s ^ 2 ≤ 2 * ∑ i, (v i).re ^ 2
    · exact ⟨1, by simp, by simpa using hR⟩
    · refine ⟨-I, by simp, ?_⟩
      simp only [neg_mul, neg_re, I_mul_re, neg_neg]
      linarith
  have hu : ∑ i, ‖θ * v i‖ ^ 2 = s ^ 2 := by simp only [norm_mul, hθ, one_mul, hs2]
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  rw [weightedSumLaw_def, Measure.map_apply (by fun_prop) measurableSet_closedBall,
    ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono (fun y hy ↦ ?_)).trans
    (measureReal_abs_sum_re_mul_sub_le_le h (fun i ↦ θ * v i) hs hu hre (θ * z).re hr))
  rw [mem_preimage, mem_closedBall, dist_eq_norm] at hy
  rw [mem_ofPred_eq]
  have heq : ∑ i, (θ * v i * y i).re - (θ * z).re = (θ * (∑ i, v i * y i - z)).re := by
    simp only [mul_sub, Finset.mul_sum, sub_re, re_sum, mul_assoc]
  rw [heq]
  calc |(θ * (∑ i, v i * y i - z)).re| ≤ ‖θ * (∑ i, v i * y i - z)‖ := abs_re_le_norm _
    _ = ‖∑ i, v i * y i - z‖ := by rw [norm_mul, hθ, one_mul]
    _ ≤ r := hy

end TauCeti.Probability
