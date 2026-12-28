/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.HalfSpace
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Convex.Strip
import TauCeti.Analysis.Inequalities.Hardy.Integral
import TauCeti.Analysis.Inequalities.Hardy.Interval
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Inner
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Topology.Order.OpenInterval

/-!
# Hardy's inequality on convex domains

Let `Ω` be an open convex set in a finite-dimensional real inner product space `E`, let `d(x)` be
the distance from `x` to the complement of `Ω`, and let `p > 1`. Every real `C¹` function `u` that
vanishes outside `Ω` satisfies

`∫_Ω (|u| / d)^p ≤ (p / (p - 1))^p ∫_Ω ‖Du‖^p`.

The constant is that of Hardy's inequality on the half-line, in every dimension and for every open
convex set, bounded or not. At `p = 2` it is `4`. The weight `d⁻ᵖ` is singular on the whole boundary
of `Ω`, whereas `‖x‖⁻ᵖ` in Hardy's inequality on `E` (`TauCeti.hardy_fderiv_rpow_weight_le`) is
singular at one point.

The function `u` is real-valued because the proof recovers `‖Du(x)‖` from the directional
derivatives `Du(x) v`, by averaging `|Du(x) v|^p` over the unit vectors `v`. In dimension one no
averaging is needed, and `TauCeti.hardy_deriv_infEDist_compl_le` allows vector-valued functions.

## Main results

* `TauCeti.hardy_deriv_infEDist_compl_le`: the inequality on an open interval of `ℝ`, for locally
  Lipschitz functions with values in a finite-dimensional normed space.
* `TauCeti.hardy_fderiv_infEDist_compl_le`: the inequality on an open convex set, for any additive
  Haar measure. The distance is `Metric.infEDist x Ωᶜ`, which is `∞` when `Ω` is the whole space.
* `TauCeti.hardy_fderiv_openHalfSpace_le` and `TauCeti.hardy_fderiv_ball_le`: the cases of a
  half-space, where `d(x) = ⟪e, x⟫ / ‖e‖`, and of a ball, where `d(x) = r - dist x c`.

## Method

On a line in the direction of a unit vector `v`, the set `Ω` is an open interval, and Hardy's
inequality from the nearer end of this interval bounds the integral of `(|u| / d_v)^p` by that of
`|Du v|^p`, where `d_v` is the distance to the complement of `Ω` along the line. Tonelli's theorem
gives the same bound for the integrals over `Ω`. If `e` is the unit normal of a hyperplane that
supports `Ω` at a boundary point nearest to `x`, then `d_v(x) ≤ d(x) / |⟪e, v⟫|`. So the average of
`d_v(x)⁻ᵖ` over the unit vectors `v` is at least `A d(x)⁻ᵖ`, where `A` is the average of
`|⟪e, v⟫|^p`, and the average of `|Du v|^p` is `A ‖Du‖^p`.

## References

* E. B. Davies, *A review of Hardy inequalities*, arXiv:math/9809159v1 (1998), Lemma 1 and
  Theorem 2, pp. 2–3, and Theorem 12, p. 7.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 327.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### Dimension one -/

section Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ} {g : ℝ → F}

/-- The reflection `t ↦ -t` turns the distance to the left end `-b` into the distance to the right
end `b`. -/
private theorem hardy_right_of_left {J : Set ℝ} {b : ℝ} {C : ℝ≥0∞}
    (h : ∫⁻ t in Neg.neg ⁻¹' J, (‖g (-t)‖ₑ / ENNReal.ofReal (t - -b)) ^ p ≤
      C * ∫⁻ t in Neg.neg ⁻¹' J, ‖deriv (fun x ↦ g (-x)) t‖ₑ ^ p) :
    ∫⁻ t in J, (‖g t‖ₑ / ENNReal.ofReal (b - t)) ^ p ≤ C * ∫⁻ t in J, ‖deriv g t‖ₑ ^ p := by
  have hneg (f : ℝ → ℝ≥0∞) : ∫⁻ t in Neg.neg ⁻¹' J, f (-t) = ∫⁻ t in J, f t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f J
  rw [← hneg, ← hneg fun t ↦ ‖deriv g t‖ₑ ^ p]
  simpa [deriv_comp_neg, sub_eq_add_neg, add_comm] using h

/-- A translation moves the left end `a` to `0`. -/
private theorem hardy_left_of_zero {J : Set ℝ} {a : ℝ} {C : ℝ≥0∞}
    (h : ∫⁻ t in (· + a) ⁻¹' J, (‖g (t + a)‖ₑ / ENNReal.ofReal t) ^ p ≤
      C * ∫⁻ t in (· + a) ⁻¹' J, ‖deriv (fun x ↦ g (x + a)) t‖ₑ ^ p) :
    ∫⁻ t in J, (‖g t‖ₑ / ENNReal.ofReal (t - a)) ^ p ≤ C * ∫⁻ t in J, ‖deriv g t‖ₑ ^ p := by
  have hadd (f : ℝ → ℝ≥0∞) : ∫⁻ t in (· + a) ⁻¹' J, f (t + a) = ∫⁻ t in J, f t :=
    (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight a) f J
  rw [← hadd, ← hadd fun t ↦ ‖deriv g t‖ₑ ^ p]
  simpa only [deriv_comp_add_const, add_sub_cancel_right] using h

omit [NormedSpace ℝ F] in
/-- A lower bound `δ` for the distance to the complement of `I` on a part `J` of `I` gives an upper
bound for the integral over `J` in Hardy's inequality. -/
private theorem setLIntegral_div_infEDist_compl_rpow_le (hp : 0 ≤ p) {I J : Set ℝ}
    (hJ : MeasurableSet J) {δ : ℝ → ℝ} (hδ : ∀ t ∈ J, ∀ s ∉ I, δ t ≤ |t - s|) :
    ∫⁻ t in J, (‖g t‖ₑ / infEDist t Iᶜ) ^ p ≤
      ∫⁻ t in J, (‖g t‖ₑ / ENNReal.ofReal (δ t)) ^ p := by
  refine setLIntegral_mono' hJ fun t ht ↦ ?_
  gcongr
  refine le_infEDist.2 fun s hs ↦ ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (hδ t ht s hs)

variable [FiniteDimensional ℝ F]

/-- Hardy's inequality on `(a, m]` for the distance to `a`. -/
private theorem hardy_Ioc_left_le (hp : 1 < p) (hg : LocallyLipschitz g) {a : ℝ}
    (ha : g a = 0) (m : ℝ) :
    ∫⁻ t in Ioc a m, (‖g t‖ₑ / ENNReal.ofReal (t - a)) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ t in Ioc a m, ‖deriv g t‖ₑ ^ p := by
  have hF : LocallyLipschitz fun x ↦ g (x + a) :=
    hg.comp (isometry_add_right a).lipschitzWith.locallyLipschitz
  refine hardy_left_of_zero ?_
  simpa using
    hardy_deriv_Ioc_le hp (hF.absolutelyContinuousOnInterval 0 (m - a)) (by simpa using ha)

/-- Hardy's inequality on `(a, ∞)` for the distance to `a`. -/
private theorem hardy_Ioi_left_le (hp : 1 < p) (hg : LocallyLipschitz g) {a : ℝ}
    (ha : g a = 0) :
    ∫⁻ t in Ioi a, (‖g t‖ₑ / ENNReal.ofReal (t - a)) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ t in Ioi a, ‖deriv g t‖ₑ ^ p := by
  have hF : LocallyLipschitz fun x ↦ g (x + a) :=
    hg.comp (isometry_add_right a).lipschitzWith.locallyLipschitz
  refine hardy_left_of_zero ?_
  simpa [ha] using
    hardy_deriv_Ioi_le hp le_rfl fun x _ ↦ hF.absolutelyContinuousOnInterval 0 x

/-- **Hardy's inequality for the distance to the ends of an interval.** Let `I ⊆ ℝ` be an open
interval, bounded or not, and let `g` be a locally Lipschitz function that vanishes outside `I`.
Then `∫_I (‖g(t)‖ / d(t))^p dt ≤ (p / (p - 1))^p ∫_I ‖g'(t)‖^p dt` for `p > 1`, where `d(t)` is the
distance from `t` to the complement of `I`. -/
theorem hardy_deriv_infEDist_compl_le (hp : 1 < p) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hg : LocallyLipschitz g) (h0 : Function.support g ⊆ I) :
    ∫⁻ t in I, (‖g t‖ₑ / infEDist t Iᶜ) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ t in I, ‖deriv g t‖ₑ ^ p := by
  have hp0 : 0 < p := one_pos.trans hp
  have hz {t : ℝ} (ht : t ∉ I) : g t = 0 := Function.notMem_support.1 fun h ↦ ht (h0 h)
  have hgn : LocallyLipschitz fun x ↦ g (-x) := hg.comp LipschitzWith.id.neg.locallyLipschitz
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have hIp := hIc.isPreconnected
  by_cases ha : BddBelow I <;> by_cases hb : BddAbove I
  · -- `I = (a, b)`: split at the midpoint `m`.
    obtain ⟨a, b, rfl⟩ : ∃ a b, I = Ioo a b :=
      ⟨_, _, hIp.eq_Ioo_csInf_csSup_of_isOpen hI hne ha hb⟩
    have hab : a < b := nonempty_Ioo.1 hne
    obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
    have hd : Disjoint (Ioc a m) (Ioo m b) :=
      disjoint_left.2 fun t ht ht' ↦ ht'.1.not_ge ht.2
    rw [← Ioc_union_Ioo_eq_Ioo (a := a) (b := m) (c := b) (by linarith) (by linarith),
      lintegral_union measurableSet_Ioo hd, lintegral_union measurableSet_Ioo hd, mul_add,
      Ioc_union_Ioo_eq_Ioo (by linarith) (by linarith)]
    refine add_le_add ?_ ?_
    · refine (setLIntegral_div_infEDist_compl_rpow_le hp0.le measurableSet_Ioc
        (δ := fun t ↦ t - a) fun t ht s hs ↦ ?_).trans
        (hardy_Ioc_left_le hp hg (hz left_notMem_Ioo) m)
      grind
    · refine (setLIntegral_div_infEDist_compl_rpow_le hp0.le measurableSet_Ioo
        (δ := fun t ↦ b - t) fun t ht s hs ↦ ?_).trans ?_
      · grind
      · rw [restrict_Ioo_eq_restrict_Ico]
        refine hardy_right_of_left ?_
        simpa using hardy_Ioc_left_le hp hgn (a := -b) (by simpa using hz right_notMem_Ioo) (-m)
  · obtain ⟨a, rfl⟩ : ∃ a, I = Ioi a := ⟨_, hIp.eq_Ioi_csInf_of_isOpen hI ha hb⟩
    refine (setLIntegral_div_infEDist_compl_rpow_le hp0.le measurableSet_Ioi
      (δ := fun t ↦ t - a) fun t _ s hs ↦ ?_).trans
      (hardy_Ioi_left_le hp hg (hz self_notMem_Ioi))
    have := notMem_Ioi.1 hs
    exact (by linarith : t - a ≤ t - s).trans (le_abs_self _)
  · obtain ⟨b, rfl⟩ : ∃ b, I = Iio b := ⟨_, hIp.eq_Iio_csSup_of_isOpen hI ha hb⟩
    refine (setLIntegral_div_infEDist_compl_rpow_le hp0.le measurableSet_Iio
      (δ := fun t ↦ b - t) fun t _ s hs ↦ ?_).trans
      (hardy_right_of_left ?_)
    · have := notMem_Iio.1 hs
      exact (by linarith : b - t ≤ -(t - s)).trans (neg_le_abs _)
    · simpa using hardy_Ioi_left_le hp hgn (a := -b) (by simpa using hz self_notMem_Iio)
  · obtain rfl : I = univ := hIp.eq_univ_of_unbounded ha hb
    simp [ENNReal.zero_rpow_of_pos hp0]

end Interval

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set E} {p : ℝ} {u : E → ℝ}

/-- The distance from `x` to the complement of `Ω` along the line in the direction `v`. -/
private noncomputable def lineDist (Ω : Set E) (v x : E) : ℝ≥0∞ :=
  infEDist 0 {s : ℝ | x + s • v ∉ Ω}

private theorem add_smul_mem_of_lt_lineDist {v x : E} {s : ℝ} (h : ‖s‖ₑ < lineDist Ω v x) :
    x + s • v ∈ Ω := by
  by_contra hs
  refine h.not_ge ((infEDist_le_edist_of_mem (s := {s : ℝ | x + s • v ∉ Ω}) hs).trans_eq ?_)
  rw [edist_comm, edist_zero_right]

private theorem lowerSemicontinuous_lineDist (hΩ : IsOpen Ω) :
    LowerSemicontinuous fun q : E × E ↦ lineDist Ω q.1 q.2 := by
  intro q c hc
  obtain ⟨r, hcr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hev : ∀ᶠ q' : E × E in 𝓝 q, ∀ s ∈ closedBall (0 : ℝ) r, q'.2 + s • q'.1 ∈ Ω := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun s hs ↦ ?_
    refine (hΩ.preimage (f := fun z : (E × E) × ℝ ↦ z.1.2 + z.2 • z.1.1)
      (by fun_prop)).mem_nhds (add_smul_mem_of_lt_lineDist (lt_of_le_of_lt ?_ hr))
    rwa [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _), ENNReal.ofReal_le_coe,
      ← mem_closedBall_zero_iff]
  filter_upwards [hev] with q' hq'
  refine hcr.trans_le (le_infEDist.2 fun s hs ↦ le_of_not_gt fun hlt ↦ hs (hq' s ?_))
  rw [edist_comm, edist_zero_right] at hlt
  rw [mem_closedBall_zero_iff, ← coe_nnNorm]
  exact_mod_cast hlt.le

/-- On the line `t ↦ y + t v`, the distance to the complement of `Ω` along the line is the distance
to the complement of the section of `Ω`. -/
private theorem lineDist_add_smul (Ω : Set E) (v y : E) (t : ℝ) :
    lineDist Ω v (y + t • v) = infEDist t {s : ℝ | y + s • v ∈ Ω}ᶜ := by
  have := infEDist_image (Φ := fun s : ℝ ↦ t + s) (x := 0)
    (t := {s : ℝ | y + t • v + s • v ∉ Ω}) (isometry_add_left t)
  rw [lineDist, ← this, add_zero]
  congr 1
  ext s
  simp only [mem_image, mem_ofPred_eq, mem_compl_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rwa [add_smul, ← add_assoc]
  · exact fun h ↦ ⟨s - t, by rwa [add_assoc, ← add_smul, add_sub_cancel], by ring⟩

variable [FiniteDimensional ℝ E]

/-- Seen from `x ∈ Ω`, there is a unit vector `e` such that the distance to the complement along
every direction `v` is at most `dist(x, Ωᶜ) / |⟪e, v⟫|`. -/
private theorem exists_forall_mul_lineDist_le (hΩc : Convex ℝ Ω) (hne : Ω ≠ univ) {x : E}
    (hx : x ∈ Ω) : ∃ e : E, ‖e‖ = 1 ∧ ∀ v, ‖⟪e, v⟫‖ₑ * lineDist Ω v x ≤ infEDist x Ωᶜ := by
  obtain ⟨e, he, h⟩ := hΩc.exists_norm_eq_one_forall_inner_sub_le_infDist_compl hne hx
  refine ⟨e, he, fun v ↦ ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_⟩
  lift b to NNReal using hb.ne_top
  have hmem (s : ℝ) (hs : ‖s‖ₑ = b) : s * ⟪e, v⟫ ≤ infDist x Ωᶜ := by
    simpa [inner_smul_left, real_inner_comm] using
      h _ (add_smul_mem_of_lt_lineDist (Ω := Ω) (v := v) (x := x) (s := s) (hs ▸ hb))
  have h1 := hmem b (by simp)
  have h2 := hmem (-b) (by simp)
  have h3 : ‖⟪e, v⟫‖ₑ * b ≤ infEDist x Ωᶜ := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal (infEDist_ne_top (nonempty_compl.2 hne)), ← infDist,
      ← abs_of_nonneg b.coe_nonneg, ← abs_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact (mul_le_mul_left ha.le _).trans h3

variable [MeasurableSpace E] [BorelSpace E]

/-- The function `(|u(x)| / d_v(x))^p` of `(x, v)`, where `d_v` is the distance to the complement of
`Ω` in the direction `v`, is measurable. -/
private theorem measurable_div_lineDist_rpow (hΩ : IsOpen Ω) (hu : Continuous u) :
    Measurable fun q : E × E ↦ (‖u q.1‖ₑ / lineDist Ω q.2 q.1) ^ p :=
  ((hu.measurable.comp measurable_fst).eNorm.div
    ((lowerSemicontinuous_lineDist hΩ).measurable.comp measurable_swap)).pow_const p

/-- **Hardy's inequality in one direction**: `∫_Ω (|u| / d_v)^p ≤ (p / (p - 1))^p ∫_Ω |Du v|^p` for
a unit vector `v`, where `d_v` is the distance to the complement of `Ω` along the lines in the
direction `v`. -/
private theorem hardy_lineDist_le (hp : 1 < p) (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ContDiff ℝ 1 u) (h0 : Function.support u ⊆ Ω) {v : E} (hv : ‖v‖ = 1) :
    ∫⁻ x in Ω, (‖u x‖ₑ / lineDist Ω v x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ω, ‖fderiv ℝ u x v‖ₑ ^ p := by
  have hm₁ : Measurable fun x ↦ (‖u x‖ₑ / lineDist Ω v x) ^ p :=
    (measurable_div_lineDist_rpow hΩ hu.continuous).comp measurable_prodMk_right
  have hm₂ : Measurable fun x ↦ ‖fderiv ℝ u x v‖ₑ ^ p :=
    (measurable_fderiv_apply_const ℝ u v).eNorm.pow_const p
  -- Integrate over the lines `t ↦ y + t v`, whose sections of `Ω` are open intervals.
  have hsec (f : E → ℝ≥0∞) (y : E) : ∫⁻ t : ℝ, Ω.indicator f (y + t • v) =
      ∫⁻ t in {t : ℝ | y + t • v ∈ Ω}, f (y + t • v) :=
    (lintegral_indicator (hΩ.measurableSet.preimage (by fun_prop)) _)
  rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_indicator hΩ.measurableSet,
    lintegral_eq_lintegral_lintegral_line v hv (hm₁.indicator hΩ.measurableSet).aemeasurable,
    lintegral_eq_lintegral_lintegral_line v hv (hm₂.indicator hΩ.measurableSet).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rw [hsec, hsec]
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (y : E) + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add (y : E)
  have hderiv (t : ℝ) :
      deriv (fun s : ℝ ↦ u (y + s • v)) t = fderiv ℝ u (y + t • v) v :=
    ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h := hardy_deriv_infEDist_compl_le (g := fun t : ℝ ↦ u (y + t • v)) hp
    (I := {t : ℝ | (y : E) + t • v ∈ Ω}) (hΩ.preimage (by fun_prop))
    ((hΩc.translate_preimage_right (y : E)).is_linear_preimage (IsLinearMap.isLinearMap_smul' v))
    (hu.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ (y : E) + t • v)).locallyLipschitz
    fun t ht ↦ h0 ht
  simpa only [hderiv, lineDist_add_smul] using h

/-- The average over the directions `v` of `(c / d_v(x))^p` is at least `A (c / d(x))^p`, where
`d(x)` is the distance from `x` to the complement of `Ω`, `d_v(x)` is this distance in the direction
`v`, and `A` is the integral of `|⟪e₀, v⟫|^p` over the unit sphere. -/
private theorem mul_div_infEDist_rpow_le (hp : 0 ≤ p) (hΩc : Convex ℝ Ω) (hne : Ω ≠ univ) {x : E}
    (hx : x ∈ Ω) (c : ℝ≥0∞) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    (∫⁻ v : sphere (0 : E) 1, ‖⟪e₀, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere) *
        (c / infEDist x Ωᶜ) ^ p ≤
      ∫⁻ v : sphere (0 : E) 1, (c / lineDist Ω v x) ^ p ∂(volume : Measure E).toSphere := by
  obtain ⟨e, he, h⟩ := exists_forall_mul_lineDist_le hΩc hne hx
  have hc : Continuous fun v : sphere (0 : E) 1 ↦ ‖⟪e, (v : E)⟫‖ₑ ^ p := by fun_prop
  rw [lintegral_toSphere_eNorm_inner_rpow_congr p (he₀.trans he.symm),
    ← lintegral_mul_const _ hc.measurable]
  refine lintegral_mono fun v ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, mul_div_assoc', mul_comm, mul_div_assoc,
    div_eq_mul_inv c (lineDist Ω v x)]
  gcongr
  rw [ENNReal.le_inv_iff_mul_le, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by simpa using h v)

/-- Hardy's inequality on convex domains, for the volume. -/
private theorem hardy_fderiv_infEDist_compl_volume_le (hp : 1 < p) (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hu : ContDiff ℝ 1 u) (h0 : Function.support u ⊆ Ω) :
    ∫⁻ x in Ω, (‖u x‖ₑ / infEDist x Ωᶜ) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ^ p := by
  have hp0 : 0 < p := one_pos.trans hp
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases eq_or_ne Ω univ with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hp0]
  obtain ⟨e, he, -⟩ := exists_forall_mul_lineDist_le hΩc hne hx₀
  set σ := (volume : Measure E).toSphere
  have hA0 := lintegral_toSphere_eNorm_inner_rpow_ne_zero p he
  have hAtop := lintegral_toSphere_eNorm_inner_rpow_ne_top hp0.le he
  have hright (x : E) := lintegral_toSphere_eNorm_apply_rpow hp0.le he (fderiv ℝ u x)
  have hleft (x : E) (hx : x ∈ Ω) := mul_div_infEDist_rpow_le hp0.le hΩc hne hx ‖u x‖ₑ he
  -- `A` is the integral of `|⟪e, v⟫|^p` over the unit sphere.
  generalize ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂σ = A at hA0 hAtop hright hleft
  have hm : Measurable fun q : E × sphere (0 : E) 1 ↦ (‖u q.1‖ₑ / lineDist Ω q.2 q.1) ^ p :=
    (measurable_div_lineDist_rpow hΩ hu.continuous).comp
      (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hm' : Continuous fun q : sphere (0 : E) 1 × E ↦ ‖fderiv ℝ u q.2 q.1‖ₑ ^ p := by
    have := hu.continuous_fderiv one_ne_zero
    fun_prop
  refine (ENNReal.mul_le_mul_iff_right hA0 hAtop).1 ?_
  calc A * ∫⁻ x in Ω, (‖u x‖ₑ / infEDist x Ωᶜ) ^ p
      = ∫⁻ x in Ω, A * (‖u x‖ₑ / infEDist x Ωᶜ) ^ p := (lintegral_const_mul' _ _ hAtop).symm
    _ ≤ ∫⁻ x in Ω, ∫⁻ v : sphere (0 : E) 1, (‖u x‖ₑ / lineDist Ω v x) ^ p ∂σ :=
        setLIntegral_mono' hΩ.measurableSet hleft
    _ = ∫⁻ v : sphere (0 : E) 1, (∫⁻ x in Ω, (‖u x‖ₑ / lineDist Ω v x) ^ p) ∂σ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ v : sphere (0 : E) 1, ENNReal.ofReal ((p / (p - 1)) ^ p) *
          (∫⁻ x in Ω, ‖fderiv ℝ u x v‖ₑ ^ p) ∂σ :=
        lintegral_mono fun v ↦ hardy_lineDist_le hp hΩ hΩc hu h0 (by simp)
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) *
          ∫⁻ x in Ω, ∫⁻ v : sphere (0 : E) 1, ‖fderiv ℝ u x v‖ₑ ^ p ∂σ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hm'.measurable.aemeasurable]
    _ = A * (ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ^ p) := by
        rw [lintegral_congr hright, lintegral_mul_const' _ _ hAtop]
        ring

end Lines

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {p : ℝ}
  {u : E → ℝ}

/-- **Hardy's inequality on convex domains** (Davies, Theorems 2 and 12): let `Ω` be an open convex
set in a finite-dimensional real inner product space, `p > 1`, and `u` a real `C¹` function that
vanishes outside `Ω`. Then `∫_Ω (|u| / d)^p ≤ (p / (p - 1))^p ∫_Ω ‖Du‖^p`, where `d(x)` is the
distance from `x` to the complement of `Ω`. If `Ω` is the whole space, then `d = ∞` and the left
side is `0`. -/
theorem hardy_fderiv_infEDist_compl_le (hp : 1 < p) (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hu : ContDiff ℝ 1 u) (h0 : Function.support u ⊆ Ω) :
    ∫⁻ x in Ω, (‖u x‖ₑ / infEDist x Ωᶜ) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ^ p ∂μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, mul_smul_comm]
  gcongr
  exact hardy_fderiv_infEDist_compl_volume_le hp hΩ hΩc hu h0

/-- **Hardy's inequality on a half-space**: for `p > 1` and a real `C¹` function `u` that vanishes
where `⟪e, x⟫ ≤ 0`, `∫ (|u(x)| / d(x))^p ≤ (p / (p - 1))^p ∫ ‖Du‖^p`, for the integrals over
`⟪e, x⟫ > 0`, where `d(x) = ⟪e, x⟫ / ‖e‖` is the distance from `x` to the bounding hyperplane. -/
theorem hardy_fderiv_openHalfSpace_le (hp : 1 < p) (e : E) (hu : ContDiff ℝ 1 u)
    (h0 : Function.support u ⊆ openHalfSpace e) :
    ∫⁻ x in openHalfSpace e, (‖u x‖ₑ / ENNReal.ofReal (⟪e, x⟫ / ‖e‖)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in openHalfSpace e, ‖fderiv ℝ u x‖ₑ ^ p ∂μ := by
  have hc : Convex ℝ (openHalfSpace e : Set E) := by
    rw [coe_openHalfSpace]
    exact convex_halfSpace_gt (innerSL ℝ e).isLinear 0
  refine (setLIntegral_mono' (openHalfSpace e).isOpen.measurableSet fun x hx ↦ ?_).trans
    (hardy_fderiv_infEDist_compl_le hp (openHalfSpace e).isOpen hc hu h0)
  rw [SetLike.mem_coe, mem_openHalfSpace] at hx
  have he : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 fun h ↦ by simp [h] at hx
  gcongr
  -- The orthogonal projection of `x` to the hyperplane is at distance `⟪e, x⟫ / ‖e‖`.
  have hmem : x - (⟪e, x⟫ / ‖e‖ ^ 2) • e ∈ (openHalfSpace e : Set E)ᶜ := by
    rw [mem_compl_iff, SetLike.mem_coe, mem_openHalfSpace, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 he),
      sub_self]
    exact lt_irrefl 0
  refine (infEDist_le_edist_of_mem hmem).trans_eq ?_
  rw [edist_dist, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  field_simp

/-- **Hardy's inequality on a ball**: for `p > 1` and a real `C¹` function `u` that vanishes outside
the ball `B` of centre `c` and radius `r`,
`∫_B (|u(x)| / (r - dist x c))^p ≤ (p / (p - 1))^p ∫_B ‖Du‖^p`. In dimension zero, `B` can be the
whole space and `u` a nonzero constant, so the space is assumed to be nontrivial. -/
theorem hardy_fderiv_ball_le [Nontrivial E] (hp : 1 < p) {c : E} {r : ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : Function.support u ⊆ ball c r) :
    ∫⁻ x in ball c r, (‖u x‖ₑ / ENNReal.ofReal (r - dist x c)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in ball c r, ‖fderiv ℝ u x‖ₑ ^ p ∂μ := by
  refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
    (hardy_fderiv_infEDist_compl_le hp isOpen_ball (convex_ball c r) hu h0)
  gcongr
  -- The point of the sphere on the ray from `c` through `x` is at distance `r - dist x c`.
  obtain ⟨e, he, hxe⟩ : ∃ e : E, ‖e‖ = 1 ∧ x - c = dist x c • e := by
    rcases eq_or_ne x c with rfl | hxc
    · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      exact ⟨e, he, by simp⟩
    · have hxc' := sub_ne_zero.2 hxc
      exact ⟨‖x - c‖⁻¹ • (x - c), norm_smul_inv_norm (𝕜 := ℝ) hxc', by
        rw [dist_eq_norm, smul_inv_smul₀ (norm_ne_zero_iff.2 hxc')]⟩
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hx)
  have hmem : c + r • e ∈ (ball c r)ᶜ := by
    simp [dist_eq_norm, norm_smul, he, abs_of_pos hr]
  refine (infEDist_le_edist_of_mem hmem).trans_eq ?_
  have hsub : x - (c + r • e) = (dist x c - r) • e := by
    rw [← sub_sub, hxe, sub_smul]
  rw [edist_dist, dist_eq_norm x (c + r • e), hsub, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_neg (sub_neg.2 (mem_ball.1 hx)), neg_sub]

end Main

end TauCeti
