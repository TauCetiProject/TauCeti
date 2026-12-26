/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.RicciFlow.ReducedGeometry.ActionStability
import TauCeti.Geometry.RicciFlow.ReducedGeometry.BrokenAction
import TauCeti.Geometry.RicciFlow.ReducedGeometry.SlabBounds
import TauCeti.Topology.Connected.EMetricSpace

/-!
# Joint continuity of reduced distance on positive compact slabs

A competitor can be rescaled in square time and then joined to a short reference geodesic.
Uniform control of the rescaling and of the connector gives continuity of the action infimum.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T A B a b c C K : ℝ} {p q x : M}

local instance isContinuousRiemannianBundle_reducedDistanceContinuity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private theorem exists_connector (hB : 0 ≤ B) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ B)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hpot : ∀ s ∈ Icc 0 B, ∀ x : M, 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x ≤ K) :
    ∃ β : ℝ → M, β a = p ∧ β b = q ∧ ContMDiff 𝓘(ℝ) I 2 β ∧
      IntervalIntegrable (regularizedReducedActionDensity g T β) volume a b ∧
        regularizedReducedAction I g T β a b ≤ C * (edist p q).toReal ^ 2 / (2 * (b - a)) +
          K * (b - a) := by
  have hpq := (IsPreconnected.edist_ne_top' isPreconnected_univ (mem_univ p) (mem_univ q)).lt_top
  obtain ⟨β, hβa, hβb, hβ, hn⟩ := exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div
    (I := I) hab hpq
  have ht := (Real.mapsTo_sub_sq_Icc (T := T) hB).mono (Icc_subset_Icc ha hb) Subset.rfl
  have hint : IntervalIntegrable (regularizedReducedActionDensity g T β) volume a b :=
    (continuousOn_regularizedReducedActionDensity hg.isContinuousMetricFamilyOn ht
    (fun s _ ↦ (hβ.of_le one_le_two).contMDiffAt (x := s))
    (continuousOn_scalarCurvature_Icc g hg)).intervalIntegrable_of_Icc hab.le
  let L : ℝ := C * ((edist p q).toReal / (b - a)) ^ 2 / 2 + K
  refine ⟨β, hβa, hβb, hβ, hint, ?_⟩
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) : regularizedReducedActionDensity g T β s ≤ L := by
    have h₁ := hkin _ (ht hs) (β s) (curveVelocity I β s)
    rw [hn] at h₁
    have h₂ := hpot s (Icc_subset_Icc ha hb hs) (β s)
    rw [regularizedReducedActionDensity_def]
    dsimp only [L]
    linarith only [h₁, h₂]
  have h := intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const hpoint
  rw [← regularizedReducedAction_def, intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans_eq ?_
  dsimp only [L]
  field_simp [sub_ne_zero.mpr hab.ne']

omit [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem squareDistance_eq (hb : 0 < b) (hbB : b ≤ B)
    (hS : Icc (T - B ^ 2) T ⊆ S)
    (hne : (reducedActionValues I g T b p q).Nonempty)
    (hbelow : BddBelow (reducedActionValues I g T b p q)) :
    reducedDistance I g S T p q (b ^ 2) =
      ((sInf (reducedActionValues I g T b p q) / (2 * b) : ℝ) : EReal) := by
  have hsub : Icc (T - b ^ 2) T ⊆ Icc (T - B ^ 2) T :=
    Icc_subset_Icc_left (sub_le_sub_left (pow_le_pow_left₀ hb.le hbB 2) T)
  have hsq : Real.sqrt (b ^ 2) = b := Real.sqrt_sq hb.le
  rw [reducedDistance_eq_coe_csInf_div (sq_pos_of_pos hb) (hsub.trans hS)
    (by rwa [hsq]) (by rwa [hsq]), hsq]

omit [CompactSpace M] [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem sInf_le_of_connector {α β : ℝ → M} (ha : 0 < a) (hab : a < b)
    (hbB : b ≤ B) (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hS : Icc (T - B ^ 2) T ⊆ S) (hne : (reducedActionValues I g T b p q).Nonempty)
    (hbelow : BddBelow (reducedActionValues I g T b p q))
    (hα₀ : α 0 = p) (hβb : β b = q) (heq : α a = β a)
    (hαc : ContinuousOn α (Icc 0 a)) (hβc : ContinuousOn β (Icc a b))
    (hαd : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 a)) (hβd : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo a b))
    (hαi : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 a)
    (hβi : IntervalIntegrable (regularizedReducedActionDensity g T β) volume a b) :
    sInf (reducedActionValues I g T b p q) ≤
      regularizedReducedAction I g T α 0 a + regularizedReducedAction I g T β a b := by
  have hb : 0 < b := ha.trans hab
  have hsub : Icc (T - b ^ 2) T ⊆ Icc (T - B ^ 2) T :=
    Icc_subset_Icc_left (sub_le_sub_left (pow_le_pow_left₀ hb.le hbB 2) T)
  have hsq : Real.sqrt (b ^ 2) = b := Real.sqrt_sq hb.le
  have hg' := hg.mono hsub
  have h := reducedDistance_le_regularizedReducedAction_add_div
    (τ := b ^ 2) (by rw [hsq]; exact ⟨ha, hab⟩) heq hαc (by rwa [hsq])
    hαd (by rwa [hsq]) hαi (by rwa [hsq]) hg'.isContinuousMetricFamilyOn
    (continuousOn_scalarCurvature_Icc g hg') (hsub.trans hS)
  rw [hsq, hα₀, hβb, squareDistance_eq hb hbB hS hne hbelow, EReal.coe_le_coe_iff] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * b)).mp h

private theorem sInf_le_of_dilation_and_connector {α : ℝ → M} {d r ε : ℝ}
    (hB : 0 < B) (ha : 0 < a) (hab : a < b) (hbB : b ≤ B)
    (hr : 0 < r) (hrd : r * d = a) (hα : IsReducedActionPath I g T d p q α)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) (hS : Icc (T - B ^ 2) T ⊆ S)
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hpot : ∀ s ∈ Icc 0 B, ∀ x : M, 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hne : (reducedActionValues I g T b p x).Nonempty)
    (hbelow : BddBelow (reducedActionValues I g T b p x))
    (hint : IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r)))
      volume 0 a)
    (herr : |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 a -
      regularizedReducedAction I g T α 0 d| ≤ ε) :
    sInf (reducedActionValues I g T b p x) ≤ regularizedReducedAction I g T α 0 d + ε +
      (C * (edist q x).toReal ^ 2 / (2 * (b - a)) + K * (b - a)) := by
  obtain ⟨β, hβa, hβb, hβ, hβi, hβle⟩ :=
    exists_connector (p := q) (q := x) hB.le ha.le hab hbB hg hkin hpot
  have hdr : a / r = d := (div_eq_iff hr.ne').mpr (hrd.symm.trans (mul_comm _ _))
  have h₀ : α (0 / r) = p := by simpa only [zero_div] using hα.source
  have hjoin : α (a / r) = β a := by rw [hdr, hα.target, hβa]
  have hcont : ContinuousOn (fun u ↦ α (u / r)) (Icc 0 a) :=
    hα.continuousOn.comp (continuous_id.div_const r).continuousOn fun u hu ↦
      ⟨div_nonneg hu.1 hr.le, (div_le_div_of_nonneg_right hu.2 hr.le).trans_eq hdr⟩
  have hdiff : ContMDiffOn 𝓘(ℝ) I 1 (fun u ↦ α (u / r)) (Ioo 0 a) :=
    hα.contMDiffOn.comp ((contDiff_id.div_const r).contMDiff.contMDiffOn) fun u hu ↦
      ⟨div_pos hu.1 hr, (div_lt_div_of_pos_right hu.2 hr).trans_eq hdr⟩
  have h := sInf_le_of_connector ha hab hbB hg hS hne hbelow h₀ hβb hjoin hcont
    hβ.continuous.continuousOn hdiff (hβ.of_le one_le_two).contMDiffOn hint hβi
  exact h.trans (add_le_add (by linarith only [(abs_le.mp herr).2]) hβle)

/-- A full duration reference geodesic gives an action upper bound independent of the endpoint
and of the duration on a slab bounded away from zero. -/
private theorem exists_uniform_competitor_budget (hB : 0 < B) (hl : 0 < a)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hpot : ∀ s ∈ Icc 0 B, ∀ x : M, 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hbelow : ∀ (q : M) (d : ℝ), d ∈ Icc a B → BddBelow (reducedActionValues I g T d p q)) :
    ∃ L, ∀ (q : M) (d : ℝ), d ∈ Icc a B →
      (reducedActionValues I g T d p q).Nonempty ∧ sInf (reducedActionValues I g T d p q) ≤ L := by
  have hdist : Continuous (fun q : M ↦ (edist p q).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hfin := IsPreconnected.edist_ne_top' isPreconnected_univ (mem_univ p) (mem_univ q)
    exact (ENNReal.continuousAt_toReal hfin).comp
      (continuous_const.edist continuous_id).continuousAt
  obtain ⟨D, hD⟩ := (isCompact_range hdist).bddAbove
  refine ⟨C * (max 0 D) ^ 2 / (2 * a) + K * B, fun q d hd ↦ ?_⟩
  have hd₀ : 0 < d := hl.trans_le hd.1
  obtain ⟨α, hα₀, hαd, hα, hαi, hαle⟩ := exists_connector (p := p) (q := q)
    hB.le le_rfl hd₀ hd.2 hg hkin hpot
  have hval : regularizedReducedAction I g T α 0 d ∈ reducedActionValues I g T d p q :=
    mem_reducedActionValues_iff.mpr ⟨α, ⟨hd₀.le, hα₀, hαd, hα.continuous.continuousOn,
      (hα.of_le one_le_two).contMDiffOn, hαi⟩, rfl⟩
  refine ⟨⟨_, hval⟩, (csInf_le (hbelow q d hd) hval).trans (hαle.trans ?_)⟩
  simp only [sub_zero]
  have hqD := (hD (mem_range_self q)).trans (le_max_right 0 D)
  have hnum := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hqD 2) hC
  exact add_le_add ((div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hd.1])))
    (mul_le_mul_of_nonneg_left hd.2 hK)

/-- Reserve time for the short connector while keeping the time dilation and both parts of
the connector action within their allotted budgets. -/
private theorem exists_connector_tolerances {δ ε : ℝ} (hl : 0 < a) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ e > 0, ∃ Δ > 0, ∃ ρ > 0, K * e ≤ ε / 4 ∧
      ∀ {d b w : ℝ}, a ≤ d → a ≤ b → |b - d| < Δ → 0 ≤ w → w < ρ →
        0 < b - e ∧ |(b - e) / d - 1| < δ ∧ C * w ^ 2 / (2 * e) ≤ ε / 4 := by
  let e := min (a / 2) (min (δ * a / 4) (ε / (4 * (K + 1))))
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ a / 2 := min_le_left _ _
  have he₂ : e ≤ δ * a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hKe : K * e ≤ ε / 4 := by
    have he₃ : e ≤ ε / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp he₃
    nlinarith only [h, he.le]
  refine ⟨e, he, δ * a / 4, by positivity, min 1 (ε * e / (2 * (C + 1))), by positivity, hKe, ?_⟩
  intro d b w hd hb hdb hw hwρ
  have hd₀ := hl.trans_le hd
  refine ⟨by linarith only [hl, hb, he₁], ?_, ?_⟩
  · have h := (abs_sub (b - d) e).trans_lt (show |b - d| + |e| < δ * d by
      rw [abs_of_pos he]
      have hda := mul_le_mul_of_nonneg_left hd hδ.le
      nlinarith only [hda, hdb, he₂, mul_pos hδ hl])
    have hrew : (b - e) / d - 1 = ((b - d) - e) / d := by field_simp; ring
    rw [hrew, abs_div, abs_of_pos hd₀]
    exact (div_lt_iff₀ hd₀).mpr h
  · have hm := lt_min_iff.mp hwρ
    have hsq : w ^ 2 ≤ w := by nlinarith only [mul_nonneg hw (sub_nonneg.mpr hm.1.le)]
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hm.2
    have h₁ := mul_le_mul_of_nonneg_left hsq hC
    apply (div_le_iff₀ (by positivity : 0 < 2 * e)).mpr
    nlinarith only [h, h₁, hw]

private theorem sInf_comparison (hB : 0 < B) (hl : 0 < a)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) (hS : Icc (T - B ^ 2) T ⊆ S)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ > 0, ∀ (q x : M) (d b : ℝ), d ∈ Icc a B → b ∈ Icc a B →
      |b - d| < δ → (edist q x).toReal < ρ →
      sInf (reducedActionValues I g T b p x) < sInf (reducedActionValues I g T d p q) + ε := by
  obtain ⟨_, _, C, hC, hkin⟩ := hg.isContinuousMetricFamilyOn.exists_uniform_kinetic_bounds
  obtain ⟨K, hK, hcurv⟩ := hg.exists_uniform_scalar_bound
  let P := 2 * B ^ 2 * K
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have ht (s : ℝ) (hs : s ∈ Icc 0 B) : T - s ^ 2 ∈ Icc (T - B ^ 2) T :=
    Real.mapsTo_sub_sq_Icc (T := T) hB.le hs
  have hpot (s : ℝ) (hs : s ∈ Icc 0 B) (x : M) :
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x ≤ P := by
    have hs₂ := pow_le_pow_left₀ hs.1 hs.2 2
    have h := (abs_le.mp (hcurv _ (ht s hs) x)).2
    calc
      _ ≤ 2 * s ^ 2 * K := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ P := by dsimp [P]; nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hs₂)]
  have hbelow (q : M) (d : ℝ) (hd : d ∈ Icc a B) :
      BddBelow (reducedActionValues I g T d p q) :=
    bddBelow_reducedActionValues_of_scalar_lower_bound fun s hs q ↦
      (abs_le.mp (hcurv _ (ht s ⟨hs.1.le, hs.2.le.trans hd.2⟩) q)).1
  obtain ⟨L, hdata⟩ := exists_uniform_competitor_budget hB hl hg hC.le hP
    (fun t ht x v ↦ (hkin t ht x v).2) hpot hbelow
  obtain ⟨δ, hδ, hdilate⟩ := exists_uniform_action_dilation_bound hB hg (L + ε / 4)
    (show 0 < ε / 4 by positivity)
  obtain ⟨e, he, Δ, hΔ, ρ, hρ, hPe, hfit⟩ := exists_connector_tolerances hl hC.le hP hδ hε
  refine ⟨Δ, hΔ, ρ, hρ, ?_⟩
  intro q x d b hd hb hdb hqx
  obtain ⟨he', hrδ, hcost⟩ := hfit hd.1 hb.1 hdb ENNReal.toReal_nonneg hqx
  have hd₀ := hl.trans_le hd.1
  let r := (b - e) / d
  have hr : 0 < r := div_pos he' hd₀
  have hrd : r * d = b - e := div_mul_cancel₀ _ hd₀.ne'
  obtain ⟨v, hv, hvlt⟩ := exists_lt_of_csInf_lt (hdata q d hd).1
    (show sInf (reducedActionValues I g T d p q) < _ from
      lt_add_of_pos_right _ (by positivity : 0 < ε / 4))
  obtain ⟨α, hα, rfl⟩ := mem_reducedActionValues_iff.mp hv
  have hαL := hvlt.le.trans (add_le_add_left ((hdata q d hd).2) (ε / 4))
  obtain ⟨hint, herr⟩ := hdilate hd.2 hr (hrd ▸ (sub_le_self b he.le).trans hb.2) hrδ hα hαL
  rw [hrd] at hint herr
  have hsplit := sInf_le_of_dilation_and_connector hB he' (sub_lt_self b he) hb.2 hr hrd hα
    hg hS (fun t ht x v ↦ (hkin t ht x v).2) hpot (hdata x b hb).1 (hbelow x b hb) hint herr
  rw [sub_sub_cancel] at hsplit
  linarith only [hsplit, hvlt, hPe, hcost]

private theorem continuousOn_sInf_reducedActionValues (hB : 0 < B)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) (hS : Icc (T - B ^ 2) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ sInf (reducedActionValues I g T z.2 p z.1))
      (univ ×ˢ Ioc 0 B) := by
  apply Metric.continuousOn_iff'.2
  intro z hz ε hε
  let d := z.2
  have hd : 0 < d := hz.2.1
  have hzB : d ≤ B := hz.2.2
  obtain ⟨δ, hδ, ρ, hρ, hcmp⟩ := sInf_comparison hB (half_pos hd) hg hS p hε
  have hq' : ContinuousAt (fun q : M ↦ (edist z.1 q).toReal) z.1 :=
    (ENNReal.continuousAt_toReal (by simp : edist z.1 z.1 ≠ ⊤)).comp
      (continuous_const.edist continuous_id).continuousAt
  have hq : ContinuousAt (fun y : M × ℝ ↦ (edist z.1 y.1).toReal) z :=
    hq'.comp continuous_fst.continuousAt
  have hqu : ∀ᶠ y in 𝓝 z, (edist z.1 y.1).toReal < ρ := by
    apply hq.eventually_lt continuousAt_const
    simpa using hρ
  have hyu : ∀ᶠ y : M × ℝ in 𝓝 z, |y.2 - d| < min δ (d / 2) :=
    (Metric.continuousAt_iff'.1 continuous_snd.continuousAt (min δ (d / 2)) (by positivity)).mono
      (fun y hy ↦ by simpa only [Real.dist_eq] using hy)
  filter_upwards [self_mem_nhdsWithin, hqu.filter_mono nhdsWithin_le_nhds,
    hyu.filter_mono nhdsWithin_le_nhds] with y hy hyq hyt
  have hyB : y.2 ∈ Icc (d / 2) B :=
    ⟨by linarith only [(abs_lt.mp (lt_min_iff.mp hyt).2).1], hy.2.2⟩
  have hzI : d ∈ Icc (d / 2) B := ⟨by linarith only [hd], hzB⟩
  have h₁ := hcmp z.1 y.1 d y.2 hzI hyB (lt_min_iff.mp hyt).1 hyq
  have h₂ := hcmp y.1 z.1 y.2 d hyB hzI
    (by rw [abs_sub_comm]; exact (lt_min_iff.mp hyt).1) (by rwa [edist_comm])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- On a positive compact slab, the reduced distance is the inclusion of a real action infimum. -/
theorem reducedDistance_eq_coe_csInf_div_of_compact
    (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T)) (hS : Icc (T - A) T ⊆ S)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 A) : reducedDistance I g S T p q τ =
      ((sInf (reducedActionValues I g T (Real.sqrt τ) p q) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  have hsub : Icc (T - τ) T ⊆ Icc (T - A) T := Icc_subset_Icc_left (sub_le_sub_left hτ.2 T)
  have hslab : Icc (T - (Real.sqrt τ) ^ 2) T ⊆ Icc (T - A) T := by
    rwa [Real.sq_sqrt hτ.1.le]
  obtain ⟨K, _, hK⟩ := hg.exists_uniform_scalar_bound
  obtain ⟨α, hα, _⟩ := exists_isReducedActionPath_norm_curveVelocity_eq (I := I)
    (p := p) (q := q) (T := T) (Real.sqrt_pos.2 hτ.1)
    (IsPreconnected.edist_ne_top' isPreconnected_univ (mem_univ p) (mem_univ q)).lt_top hg hslab
  have hbelow : BddBelow (reducedActionValues I g T (Real.sqrt τ) p q) :=
    bddBelow_reducedActionValues_of_scalar_lower_bound fun s hs x ↦
      (abs_le.mp (hK _ (hslab (Real.mapsTo_sub_sq_Icc (T := T) (Real.sqrt_nonneg _)
        (Ioo_subset_Icc_self hs))) x)).1
  exact reducedDistance_eq_coe_csInf_div hτ.1 (hsub.trans hS)
    ⟨_, mem_reducedActionValues_iff.mpr ⟨α, hα, rfl⟩⟩ hbelow

/-- On a compact, preconnected boundaryless Riemannian manifold, the reduced distance from
a fixed basepoint is jointly continuous in the endpoint and positive backward time. -/
theorem continuousOn_reducedDistance (hg : IsSmoothMetricFamilyOn g (Icc (T - A) T))
    (hS : Icc (T - A) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ reducedDistance I g S T p z.1 z.2) (univ ×ˢ Ioc 0 A) := by
  by_cases hA : 0 < A
  · let B := Real.sqrt A
    have hB : 0 < B := Real.sqrt_pos.2 hA
    have hBA : B ^ 2 = A := Real.sq_sqrt hA.le
    have hg' : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T) := by rwa [hBA]
    have hS' : Icc (T - B ^ 2) T ⊆ S := by rwa [hBA]
    have hc := continuousOn_sInf_reducedActionValues hB hg' hS' p
    have hm : MapsTo (fun z : M × ℝ ↦ (z.1, Real.sqrt z.2))
        (univ ×ˢ Ioc 0 A) (univ ×ˢ Ioc 0 B) := fun _ hz ↦
      ⟨hz.1, Real.sqrt_pos.2 hz.2.1, Real.sqrt_le_sqrt hz.2.2⟩
    have hcomp : Continuous (fun z : M × ℝ ↦ (z.1, Real.sqrt z.2)) :=
      continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)
    have hnorm := (hc.comp hcomp.continuousOn hm).div
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)).continuousOn
      (fun z hz ↦ (show 0 < 2 * Real.sqrt z.2 by have := hz.2.1; positivity).ne')
    refine (continuous_coe_real_ereal.comp_continuousOn hnorm).congr ?_
    exact fun _ hz ↦ reducedDistance_eq_coe_csInf_div_of_compact hg hS hz.2
  · simp [Ioc_eq_empty hA]

end TauCeti.Manifold
