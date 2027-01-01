/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.ContinuousLimit
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.LeftStep
import TauCeti.Probability.Process.SimpleProcess.Martingale
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Squared increments of a bounded continuous martingale

Let `Z` be a bounded martingale on the time index `ℝ≥0`, with values in a real Hilbert space and
with almost surely continuous paths. This file proves that the sums of the squared increments of `Z`
along finer and finer finite sets of times converge, uniformly on compacts in probability, to a
predictable process `A` with almost surely continuous nondecreasing paths, and that
`‖Z‖² - ‖Z 0‖² - A` is a martingale. The filtration is arbitrary. Continuous local martingales are
treated in `TauCeti.Probability.Martingale.Local.QuadraticVariation`, by localization.

## Main statements

* `MeasureTheory.Martingale.exists_tendstoUcp_sum_norm_sub_leftStep_sq`: the convergence of the sums
  of squared increments and the properties of the limit.

## Proof

The sum of squared increments along a finite set `D` is `‖Z t‖² - ‖Z 0‖²` minus twice the Riemann
sum `∑ d, ⟪Z d⁻, Z d - Z d⁻⟫`, where `d⁻ = D.leftStep d` is the point before `d`. This Riemann sum
is the elementary integral of a simple process, hence a continuous martingale, and it is enough to
show that it is Cauchy in `L²` at each time.

On a common refinement `E` of two finite sets, the difference of the Riemann sums is
`∑ d ∈ E, ⟪v d, Z d - Z d⁻⟫`, where `v d` is the difference of the values of `Z` at the two left
steps. The terms are orthogonal, so the second moment is at most the expectation of
`(sup ‖v d‖²) * ∑ d ∈ E, ‖Z d - Z d⁻‖²`. The second factor is bounded in `L²` independently of `E`,
and the first one tends to zero in `L²` by uniform continuity of the paths on compact intervals and
dominated convergence.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, Theorem 1.3.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Z : ℝ≥0 → Ω → H} {C : ℝ}

/-- The sum of the squared increments along a finite set of times is square integrable, uniformly
in the finite set, if the martingale is bounded. -/
private theorem memLp_and_integral_sq_sum_le (hZ : Martingale Z ℱ P) (hC : ∀ t ω, ‖Z t ω‖ ≤ C)
    (E : Finset ℝ≥0) :
    MemLp (fun ω ↦ ∑ d ∈ E, ‖Z d ω - Z (E.leftStep d) ω‖ ^ 2) 2 P ∧
      ∫ ω, (∑ d ∈ E, ‖Z d ω - Z (E.leftStep d) ω‖ ^ 2) ^ 2 ∂P ≤
        10 * (2 * C) ^ 4 * P.real Set.univ := by
  have hsub (s t : ℝ≥0) (ω : Ω) : ‖Z t ω - Z s ω‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans (by linarith [hC t ω, hC s ω])
  have hm (s t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ ‖Z t ω - Z s ω‖ ^ 2) P :=
    (((hZ.integrable t).aestronglyMeasurable.sub
      (hZ.integrable s).aestronglyMeasurable).norm.pow 2)
  refine ⟨memLp_finsetSum _ fun d _ ↦ .of_bound (hm _ _) ((2 * C) ^ 2) (ae_of_all _ fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsub _ _ ω) 2
  obtain ⟨u, -, hus, -, huN, -⟩ :=
    (insert ⊥ E).exists_strictMonoOn_Iic_surj (Finset.insert_nonempty ⊥ E)
  have hsum (ω : Ω) := E.sum_leftStep_eq_sum_range hus (huN.trans (Finset.coe_insert _ _))
    (φ := fun s t ↦ ‖Z t ω - Z s ω‖ ^ 2) (by simp)
  simp only [hsum]
  exact hZ.integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure hus.monotoneOn
    (ae_of_all _ fun ω ↦ hsub _ _ ω)

/-- The second moment of a Riemann sum against a bounded martingale is at most the integral of the
squared height times the sum of the squared increments. -/
private theorem integral_sq_sum_inner_le (hZ : Martingale Z ℱ P) (hC : ∀ t ω, ‖Z t ω‖ ≤ C)
    (E : Finset ℝ≥0) {v : ℝ≥0 → Ω → H} {g : Ω → ℝ} {K : ℝ}
    (hv : ∀ d ∈ E, StronglyMeasurable[ℱ (E.leftStep d)] (v d))
    (hvg : ∀ d ∈ E, ∀ ω, ‖v d ω‖ ≤ g ω) (hg : Measurable g) (hgK : ∀ ω, |g ω| ≤ K) :
    ∫ ω, (∑ d ∈ E, ⟪v d ω, Z d ω - Z (E.leftStep d) ω⟫) ^ 2 ∂P ≤
      ∫ ω, g ω ^ 2 * ∑ d ∈ E, ‖Z d ω - Z (E.leftStep d) ω‖ ^ 2 ∂P := by
  have hsub (s t : ℝ≥0) (ω : Ω) : ‖Z t ω - Z s ω‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans (by linarith [hC t ω, hC s ω])
  have hm (s t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ Z t ω - Z s ω) P :=
    (hZ.integrable t).aestronglyMeasurable.sub (hZ.integrable s).aestronglyMeasurable
  have hle (d) (hd : d ∈ E) (ω : Ω) :
      ‖⟪v d ω, Z d ω - Z (E.leftStep d) ω⟫‖ ≤ g ω * ‖Z d ω - Z (E.leftStep d) ω‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hvg d hd ω) (norm_nonneg _))
  have hL (d) (hd : d ∈ E) :
      MemLp (fun ω ↦ ⟪v d ω, Z d ω - Z (E.leftStep d) ω⟫) 2 P := by
    refine .of_bound (((hv d hd).mono (ℱ.le _)).aestronglyMeasurable.inner (hm _ _)) (K * (2 * C))
      (ae_of_all _ fun ω ↦ (hle d hd ω).trans ?_)
    exact mul_le_mul ((le_abs_self _).trans (hgK ω)) (hsub _ _ ω) (norm_nonneg _)
      ((abs_nonneg _).trans (hgK ω))
  have horth := hZ.integral_norm_sq_sum_bilin_sub_of_pairwise_disjoint (innerSL ℝ) (I := E)
    (s := E.leftStep) (t := id) (v := v) (fun d _ ↦ E.leftStep_le d)
    (fun d hd d' hd' hne ↦ hne.lt_or_gt.imp (E.le_leftStep hd) (E.le_leftStep hd'))
    (fun d hd ↦ (hv d hd).aestronglyMeasurable)
    (by simpa only [innerSL_real_apply_apply, id_eq] using hL)
  simp only [innerSL_real_apply_apply, id_eq, Real.norm_eq_abs, sq_abs] at horth
  have hR (d : ℝ≥0) :
      Integrable (fun ω ↦ g ω ^ 2 * ‖Z d ω - Z (E.leftStep d) ω‖ ^ 2) P := by
    refine .of_bound ((hg.pow_const 2).aestronglyMeasurable.mul ((hm _ _).norm.pow 2))
      (K ^ 2 * (2 * C) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (g ω)]
    gcongr
    exacts [hgK ω, hsub _ _ ω]
  simp only [Finset.mul_sum]
  rw [horth, integral_finsetSum _ fun d _ ↦ hR d]
  refine Finset.sum_le_sum fun d hd ↦ integral_mono (hL d hd).integrable_sq (hR d) fun ω ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hle d hd ω) 2
  rwa [Real.norm_eq_abs, sq_abs, mul_pow] at h

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The largest difference of the values of a continuous process at the left steps along two
finite sets tends to zero in `L⁴` as both become finer. -/
private theorem tendsto_integral_sup_sub_leftStep {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) (t : ℝ≥0)
    {E : ℕ × ℕ → Finset ℝ≥0} (hE : ∀ p, ∀ d ∈ E p, d ≤ t) :
    ∃ g : ℕ × ℕ → Ω → ℝ, (∀ p, Measurable (g p)) ∧ (∀ p ω, |g p ω| ≤ 2 * C) ∧
      (∀ p, ∀ d ∈ E p, ∀ ω, ‖Z ((D p.1).leftStep d) ω - Z ((D p.2).leftStep d) ω‖ ≤ g p ω) ∧
      Tendsto (fun p ↦ ∫ ω, (g p ω ^ 2) ^ 2 ∂P) atTop (𝓝 0) := by
  let w (p : ℕ × ℕ) (d : ℝ≥0) (ω : Ω) : ℝ≥0 :=
    ‖Z ((D p.1).leftStep d) ω - Z ((D p.2).leftStep d) ω‖₊
  let g (p : ℕ × ℕ) (ω : Ω) : ℝ := ((E p).sup (w p) ω : ℝ≥0)
  have hgm (p) : Measurable (g p) :=
    (Finset.sup_induction (p := Measurable) measurable_const (fun _ h _ h' ↦ h.sup h')
      fun d _ ↦ ((hZ _).sub (hZ _)).nnNorm.measurable).coe_nnreal_real
  have hg_le (p : ℕ × ℕ) (ω : Ω) {K : ℝ} (hK : 0 ≤ K) (h : ∀ d ∈ E p, (w p d ω : ℝ) ≤ K) :
      g p ω ≤ K := by
    lift K to ℝ≥0 using hK
    simp only [g, Finset.sup_apply]
    exact_mod_cast Finset.sup_le fun d hd ↦ NNReal.coe_le_coe.1 (h d hd)
  have hg0 (p ω) : 0 ≤ g p ω := NNReal.coe_nonneg _
  have hgC (p ω) : |g p ω| ≤ 2 * C := by
    rw [abs_of_nonneg (hg0 p ω)]
    exact hg_le p ω (by linarith [(norm_nonneg _).trans (hC 0 ω)]) fun d _ ↦
      (norm_sub_le _ _).trans (by linarith [hC ((D p.1).leftStep d) ω, hC ((D p.2).leftStep d) ω])
  refine ⟨g, hgm, hgC, fun p d hd ω ↦ ?_, ?_⟩
  · simp only [g, Finset.sup_apply]
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun d ↦ w p d ω) hd)
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ((2 * C) ^ 2) ^ 2)
    (.of_forall fun p ↦ (((hgm p).pow_const 2).pow_const 2).aestronglyMeasurable)
    (.of_forall fun p ↦ ae_of_all _ fun ω ↦ ?_) (integrable_const _) ?_
  · rw [Real.norm_of_nonneg (by positivity), ← sq_abs (g p ω)]
    gcongr
    exact hgC p ω
  filter_upwards [hc] with ω hω
  suffices h : Tendsto (g · ω) atTop (𝓝 0) by simpa using (h.pow 2).pow 2
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun p ↦ ha.trans_le (hg0 p ω), fun a ha ↦ ?_⟩
  have h := Metric.tendstoUniformlyOn_iff.1 (hω.tendstoUniformlyOn_comp_leftStep hD t) (a / 3)
    (by positivity)
  rw [← prod_atTop_atTop_eq]
  filter_upwards [h.prod_mk h] with p hp
  refine (hg_le p ω (by positivity) fun d hd ↦ ?_).trans_lt (by linarith : 2 * (a / 3) < a)
  have h₁ := hp.1 d (hE p d hd)
  have h₂ := hp.2 d (hE p d hd)
  simp only [w, coe_nnNorm, ← dist_eq_norm]
  rw [dist_comm] at h₁
  linarith [dist_triangle (Z ((D p.1).leftStep d) ω) (Z d ω) (Z ((D p.2).leftStep d) ω)]

/-- The Riemann sums of `∫ ⟪Z, dZ⟫` along finer and finer finite sets of times, as elementary
integrals of simple processes, are Cauchy in `L²` at each time. -/
private theorem tendsto_integral_sq_integral_sub {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : Martingale Z ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) {V : ℕ → SimpleProcess H ℱ}
    (hV : ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), V n t = Z ((D n).leftStep t)) (t : ℝ≥0) :
    Tendsto (fun p : ℕ × ℕ ↦ ∫ ω, ((V p.1 ●[innerSL ℝ] Z) t ω - (V p.2 ●[innerSL ℝ] Z) t ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let E (p : ℕ × ℕ) : Finset ℝ≥0 := insert t
    (((V p.1).endpoints ∪ (V p.2).endpoints ∪ D p.1 ∪ D p.2).filter (· < t))
  have hEt (p) : ∀ d ∈ E p, d ≤ t := by grind
  have hEE (p) : insert t ((E p).filter (· < t)) = E p := by grind
  obtain ⟨g, hgm, hgC, hwg, hg⟩ := tendsto_integral_sup_sub_leftStep hD
    (fun t ↦ (hZ.stronglyMeasurable t).mono (ℱ.le t)) hc hC t hEt
  have hQ (p) := memLp_and_integral_sq_sum_le hZ hC (E p)
  have hg2 (p) : MemLp (fun ω ↦ g p ω ^ 2) 2 P := by
    refine .of_bound ((hgm p).pow_const 2).aestronglyMeasurable ((2 * C) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgC p ω) 2
  refine squeeze_zero' (.of_forall fun p ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
    (tendsto_integral_mul_of_integral_sq_le (.of_forall hg2) (.of_forall fun p ↦ (hQ p).1) hg
      (.of_forall fun p ↦ (hQ p).2))
  have hev : ∀ᶠ n : ℕ in atTop, t ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop t
  rw [← prod_atTop_atTop_eq]
  filter_upwards [hev.prod_mk hev] with p hp
  have hlE (n : ℕ) (hn : D n ⊆ D p.1 ∪ D p.2) (d) (hd : d ∈ E p) :
      (D n).leftStep d ≤ (E p).leftStep d :=
    Finset.leftStep_le_iff.2 fun j hj hjd ↦ Finset.le_leftStep (by grind) hjd
  have hI (n : ℕ) (hn : (V n).endpoints ⊆ (V p.1).endpoints ∪ (V p.2).endpoints) (htn : t ≤ n)
      (ω : Ω) : (V n ●[innerSL ℝ] Z) t ω =
        ∑ d ∈ E p, ⟪Z ((D n).leftStep d) ω, Z d ω - Z ((E p).leftStep d) ω⟫ := by
    rw [(V n).integral_apply_eq_sum_leftStep (D := E p) (by grind) Z ω, hEE]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [hV n d ((hEt p d hd).trans htn), innerSL_real_apply_apply]
  convert integral_sq_sum_inner_le hZ hC (E p)
    (v := fun d ω ↦ Z ((D p.1).leftStep d) ω - Z ((D p.2).leftStep d) ω)
    (fun d hd ↦ ((hZ.stronglyMeasurable _).mono (ℱ.mono (hlE _ (by grind) d hd))).sub
      ((hZ.stronglyMeasurable _).mono (ℱ.mono (hlE _ (by grind) d hd))))
    (hwg p) (hgm p) (hgC p) using 4 with ω
  rw [hI _ (by grind) hp.1, hI _ (by grind) hp.2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ (inner_sub_left _ _ _).symm

omit [CompleteSpace H] in
/-- The sum of the squared increments along a finite set, in terms of the Riemann sum. -/
private theorem sum_norm_sub_leftStep_sq (D : Finset ℝ≥0) (z : ℝ≥0 → H) (t : ℝ≥0) :
    ∑ d ∈ insert t (D.filter (· < t)), ‖z d - z (D.leftStep d)‖ ^ 2 =
      ‖z t‖ ^ 2 - ‖z 0‖ ^ 2 -
        2 * ∑ d ∈ insert t (D.filter (· < t)), ⟪z (D.leftStep d), z d - z (D.leftStep d)⟫ := by
  have h := D.sum_sub_leftStep (fun d ↦ ‖z d‖ ^ 2) t
  rw [bot_eq_zero] at h
  rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

omit [IsFiniteMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A limit, uniformly on compacts in probability, of the sums of squared increments of a continuous
process along finer and finer finite sets is almost surely nondecreasing and starts at zero. -/
private theorem ae_monotone_of_tendstoUcp {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) {A : ℝ≥0 → Ω → ℝ}
    (h : TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2) A) :
    ∀ᵐ ω ∂P, Monotone (A · ω) ∧ A 0 ω = 0 := by
  obtain ⟨φ, hφ, hlim⟩ := h.exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hc, hlim] with ω hω hlim
  have hA (t : ℝ≥0) := (hlim t).tendsto_at Set.self_mem_Iic
  have h0 (k : ℕ) : (D (φ k)).leftStep 0 = 0 := by rw [← bot_eq_zero, Finset.leftStep_bot]
  refine ⟨fun s t hst ↦ ?_, tendsto_nhds_unique (hA 0) (by simp [h0])⟩
  obtain rfl | hst := hst.eq_or_lt
  · exact le_rfl
  -- All terms of the sum at `s`, except the last one, are terms of the sum at `t`.
  have hlast : Tendsto (fun k ↦ ‖Z s ω - Z ((D (φ k)).leftStep s) ω‖ ^ 2) atTop (𝓝 0) := by
    have := (((hω.tendstoUniformlyOn_comp_leftStep hD s).tendsto_at Set.self_mem_Iic).const_sub
      (Z s ω)).norm.pow 2
    simpa [Function.comp_def] using this.comp hφ.tendsto_atTop
  refine le_of_tendsto_of_tendsto' (by simpa using (hA s).sub hlast) (hA t) fun k ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ ↦ sq_nonneg _

/-- The case of a predictable martingale bounded everywhere. -/
private theorem exists_tendstoUcp_of_forall_norm_le {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : Martingale Z ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N ℱ P ∧ IsStronglyPredictable ℱ N ∧
      (∀ᵐ ω ∂P, Continuous (N · ω)) ∧
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
          ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2)
        (fun t ω ↦ ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - 2 * N t ω) := by
  choose V hV _ hVI using fun n : ℕ ↦ SimpleProcess.exists_eq_comp_leftStep (F := H) (G := ℝ)
    (D := D n) (fun s _ ↦ hZ.stronglyMeasurable s) (fun s _ ↦ hC s) (n : ℝ≥0)
  have hmem (n : ℕ) (t : ℝ≥0) : MemLp ((V n ●[innerSL ℝ] Z) t) 2 P :=
    (V n).memLp_integral_apply fun s _ ↦
      .of_bound (hZ.integrable s).aestronglyMeasurable C (ae_of_all _ (hC s))
  have hcau (t : ℝ≥0) : CauchySeq fun n ↦ (hmem n t).toLp ((V n ●[innerSL ℝ] Z) t) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have h := (tendsto_integral_sq_integral_sub hD hZ hc hC hV t).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun p ↦ ?_
    rw [Lp.dist_edist, Lp.edist_toLp_toLp,
      ((hmem p.1 t).sub (hmem p.2 t)).eLpNorm_two_eq_ofReal_sqrt_integral,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  obtain ⟨N, hN, hNp, -, hlim, _, -, hNc⟩ :=
    MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp
    (fun n ↦ (V n).martingale_integral hZ) (fun n ↦ hc.mono fun ω hω ↦ (V n).continuous_integral hω)
    hmem hcau
  refine ⟨N, hN, hNp, hNc.mono fun _ h ↦ h.1, tendstoUcp_iff.2 fun T ε hε ↦ ?_⟩
  have h2 := tendstoUcp_iff.1 ((tendstoUcp_const (P := P) fun t ω ↦ ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2).sub
    (hlim.const_smul (2 : ℝ))) T ε hε
  refine h2.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
  congr! 7 with ω t ht
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hVI n (innerSL ℝ) Z t (ht.trans hn),
    innerSL_real_apply_apply, sum_norm_sub_leftStep_sq (D n) (Z · ω) t]

/-- **The quadratic variation of a bounded continuous martingale.** Let `Z` be a martingale with
values in a real Hilbert space, with almost surely continuous paths and almost surely bounded by a
constant. Along finite sets which are eventually fine, the sums of the squared increments of `Z`
converge, uniformly on compacts in probability, to a predictable process `A` with almost surely
continuous nondecreasing paths, `A 0 = 0`, and `‖Z‖² - ‖Z 0‖² - A` is a martingale. The filtration
need not be complete or right-continuous. -/
theorem _root_.MeasureTheory.Martingale.exists_tendstoUcp_sum_norm_sub_leftStep_sq
    (hZ : Martingale Z ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ A ∧
      (∀ᵐ ω ∂P, Continuous (A · ω) ∧ Monotone (A · ω) ∧ A 0 ω = 0) ∧
      Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - A t ω) ℱ P ∧
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2) A := by
  obtain ⟨Y, hYp, -, hYZ⟩ :=
    hZ.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous hc
  -- A predictable version of `Z` which is bounded everywhere.
  let W : ℝ≥0 → Ω → H := fun t ω ↦ {p : ℝ≥0 × Ω | ‖Y p.1 p.2‖ ≤ |C|}.indicator (Function.uncurry Y)
    (t, ω)
  have hWp : IsStronglyPredictable ℱ W :=
    StronglyMeasurable.indicator hYp (hYp.norm.measurable measurableSet_Iic)
  have hWZ : W ≡ᵐ[P] Z := by
    filter_upwards [hYZ, hC] with ω h hω t
    rw [← h t]
    exact Set.indicator_of_mem (by simpa [h t] using (hω t).trans (le_abs_self C)) _
  have hWa := hWp.isStronglyProgressive.stronglyAdapted
  have hWm : Martingale W ℱ P := hZ.congr hWa fun t ↦ (hWZ.ae_eq_eval t).symm
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hWZ, hc] with ω h hω
    simpa only [h] using hω
  obtain ⟨N, hN, hNp, hNc, hlim⟩ := exists_tendstoUcp_of_forall_norm_le hD hWm hWc
    (C := |C|) fun t ω ↦ by
      by_cases h : ‖Y t ω‖ ≤ |C|
      · simp [W, h]
      · simp [W, h]
  have hAp : IsStronglyPredictable ℱ fun t ω ↦ ‖W t ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 - 2 * N t ω :=
    ((hWp.norm.pow 2).sub ((isStronglyPredictable_const_bot
      (bot_eq_zero (α := ℝ≥0) ▸ hWa ⊥)).norm.pow 2)).sub (hNp.const_mul 2)
  refine ⟨_, hAp, ?_, ?_, ?_⟩
  · filter_upwards [hWc, hNc, ae_monotone_of_tendstoUcp hD hWc hlim] with ω h₁ h₂ h₃
    exact ⟨by fun_prop, h₃⟩
  · refine (hN.smul (2 : ℝ)).congr (fun t ↦ ((hZ.stronglyMeasurable t).norm.pow 2).sub
      (((hZ.stronglyMeasurable 0).mono (ℱ.mono zero_le)).norm.pow 2) |>.sub
        (hAp.isStronglyProgressive.stronglyAdapted t)) fun t ↦ ?_
    filter_upwards [hWZ] with ω h
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring
  · refine hlim.congr fun n ↦ hWZ.mono fun ω h t ↦ ?_
    simp only [h]

end TauCeti
