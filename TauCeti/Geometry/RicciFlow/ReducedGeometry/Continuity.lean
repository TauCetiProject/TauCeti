/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Compact
import TauCeti.Geometry.RicciFlow.ReducedGeometry.ActionStability
import TauCeti.Geometry.RicciFlow.ReducedGeometry.BrokenAction
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Rescaling
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Joint continuity of reduced distance on positive compact slabs

A competitor can be rescaled in square time and then joined to a short reference geodesic.
Uniform control of the rescaling and of the connector gives continuity of the action infimum.
The reduced distance is infinite off the component of the basepoint.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology intervalIntegral

namespace TauCeti.Manifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*}

section ReferenceMetric

variable [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T A B a b c C K : ℝ} {p q x : M}

private theorem exists_connector (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ B)
    (hpq : edist p q < ⊤)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hK : 0 ≤ K)
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hR : ∀ t ∈ Icc (T - B ^ 2) T, ∀ x : M, (g t).scalarCurvature x ≤ K) :
    ∃ β : ℝ → M, β a = p ∧ β b = q ∧ ContMDiff 𝓘(ℝ) I 2 β ∧
      IntervalIntegrable (regularizedReducedActionDensity g T β) volume a b ∧
        regularizedReducedAction I g T β a b ≤ C * (edist p q).toReal ^ 2 / (2 * (b - a)) +
          (2 * B ^ 2 * K) * (b - a) := by
  have hb₀ := ha.trans hab.le
  have hslab : Icc (T - b ^ 2) T ⊆ Icc (T - B ^ 2) T :=
    Icc_subset_Icc_left (sub_le_sub_left (pow_le_pow_left₀ hb₀ hb 2) T)
  have ht (s : ℝ) (hs : s ∈ Ioo a b) : T - s ^ 2 ∈ Icc (T - B ^ 2) T :=
    Real.mapsTo_sub_sq_Icc (T := T) (hb₀.trans hb) ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
  obtain ⟨β, hβa, hβb, hβ, hβi, hβle⟩ :=
    exists_contMDiff_regularizedReducedAction_le_of_kinetic_comparison ha hab hpq hg hc hslab
      (fun s hs x ↦ hR _ (ht s hs) x) (fun s hs x v ↦ hkin _ (ht s hs) x v)
  refine ⟨β, hβa, hβb, hβ, hβi, hβle.trans (add_le_add_right ?_ _)⟩
  have haB := hab.le.trans hb
  have hsum : b ^ 2 + a * b + a ^ 2 ≤ 3 * B ^ 2 := by
    have hbb := pow_le_pow_left₀ hb₀ hb 2
    have haa := pow_le_pow_left₀ ha haB 2
    have hab' : a * b ≤ B ^ 2 := by
      simpa only [pow_two] using mul_le_mul haB hb hb₀ (ha.trans haB)
    linarith only [hbb, haa, hab']
  have hpow : b ^ 3 - a ^ 3 ≤ (3 * B ^ 2) * (b - a) := calc
    _ = (b ^ 2 + a * b + a ^ 2) * (b - a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab.le)
  linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * K by positivity)]

omit [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem sInf_le_of_connector {α β : ℝ → M} (ha : 0 < a) (hab : a < b)
    (hbB : b ≤ B) (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ))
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
  have h := reducedDistance_le_regularizedReducedAction_add_div
    (τ := b ^ 2) (by rw [hsq]; exact ⟨ha, hab⟩) heq hαc (by rwa [hsq])
    hαd (by rwa [hsq]) hαi (by rwa [hsq]) (hg.mono hsub)
    (hc.mono (prod_mono hsub Subset.rfl)) (hsub.trans hS)
  rw [hsq, hα₀, hβb, reducedDistance_eq_coe_csInf_div (sq_pos_of_pos hb) (hsub.trans hS)
    (by rwa [hsq]) (by rwa [hsq]), hsq, EReal.coe_le_coe_iff] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * b)).mp h

private theorem sInf_le_of_dilation_and_connector {α : ℝ → M} {d r ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hbB : b ≤ B) (hqx : edist q x < ⊤)
    (hr : 0 < r) (hrd : r * d = a) (hα : IsReducedActionPath I g T d p q α)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hS : Icc (T - B ^ 2) T ⊆ S) (hK : 0 ≤ K)
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hR : ∀ t ∈ Icc (T - B ^ 2) T, ∀ x : M, (g t).scalarCurvature x ≤ K)
    (hne : (reducedActionValues I g T b p x).Nonempty)
    (hbelow : BddBelow (reducedActionValues I g T b p x))
    (hint : IntervalIntegrable (regularizedReducedActionDensity g T (fun u ↦ α (u / r)))
      volume 0 a)
    (herr : |regularizedReducedAction I g T (fun u ↦ α (u / r)) 0 a -
      regularizedReducedAction I g T α 0 d| ≤ ε) :
    sInf (reducedActionValues I g T b p x) ≤ regularizedReducedAction I g T α 0 d + ε +
      (C * (edist q x).toReal ^ 2 / (2 * (b - a)) + (2 * B ^ 2 * K) * (b - a)) := by
  obtain ⟨β, hβa, hβb, hβ, hβi, hβle⟩ :=
    exists_connector (p := q) (q := x) ha.le hab hbB hqx hg hc hK hkin hR
  have hscaled := (isReducedActionPath_parabolicRescale_iff (α := α) 0 (pow_pos hr 2)).mpr hα
  simp only [Real.sqrt_sq hr.le, hrd] at hscaled
  have h := sInf_le_of_connector ha hab hbB hg hc hS hne hbelow hscaled.source hβb
    (hscaled.target.trans hβa.symm) hscaled.continuousOn hβ.continuous.continuousOn
    hscaled.contMDiffOn (hβ.of_le one_le_two).contMDiffOn hint hβi
  exact h.trans (add_le_add (by linarith only [(abs_le.mp herr).2]) hβle)

/-- A full duration reference geodesic bounds actions uniformly for endpoints at finite distance
and durations in a compact interval bounded away from zero. -/
private theorem exists_uniform_competitor_budget (hl : 0 < a)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hkin : ∀ t ∈ Icc (T - B ^ 2) T, ∀ (x : M) (v : TangentSpace I x),
      (g t).inner x v v ≤ C * ‖v‖ ^ 2)
    (hR : ∀ t ∈ Icc (T - B ^ 2) T, ∀ x : M, (g t).scalarCurvature x ≤ K)
    (hbelow : ∀ (q : M) (d : ℝ), d ∈ Icc a B → BddBelow (reducedActionValues I g T d p q)) :
    ∃ L, ∀ (q : M) (d : ℝ), edist p q < ⊤ → d ∈ Icc a B →
      (reducedActionValues I g T d p q).Nonempty ∧ sInf (reducedActionValues I g T d p q) ≤ L := by
  obtain ⟨D, hD⟩ := (isCompact_range (TauCeti.lipschitzWith_toReal_edist p).continuous).bddAbove
  refine ⟨C * (max 0 D) ^ 2 / (2 * a) + (2 * B ^ 2 * K) * B, fun q d hpq hd ↦ ?_⟩
  have hd₀ : 0 < d := hl.trans_le hd.1
  obtain ⟨α, hα₀, hαd, hα, hαi, hαle⟩ := exists_connector (p := p) (q := q)
    le_rfl hd₀ hd.2 hpq hg hc hK hkin hR
  have hpath : IsReducedActionPath I g T d p q α :=
    ⟨hd₀.le, hα₀, hαd, hα.continuous.continuousOn, (hα.of_le one_le_two).contMDiffOn, hαi⟩
  have hval := hpath.action_mem
  refine ⟨⟨_, hval⟩, (csInf_le (hbelow q d hd) hval).trans (hαle.trans ?_)⟩
  simp only [sub_zero]
  have hqD := (hD (mem_range_self q)).trans (le_max_right 0 D)
  have hnum := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hqD 2) hC
  exact add_le_add ((div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hd.1])))
    (mul_le_mul_of_nonneg_left hd.2 (by positivity))

private theorem sInf_comparison (hB : 0 < B) (hl : 0 < a)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hS : Icc (T - B ^ 2) T ⊆ S)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ > 0, ∀ (q x : M) (d b : ℝ), d ∈ Icc a B → b ∈ Icc a B →
      edist p q < ⊤ → edist p x < ⊤ → edist q x < ⊤ → |b - d| < δ → (edist q x).toReal < ρ →
      sInf (reducedActionValues I g T b p x) < sInf (reducedActionValues I g T d p q) + ε := by
  obtain ⟨_, _, C, hC, hkin⟩ := IsContinuousMetricFamilyOn.exists_uniform_inner_bounds
    (M := M) (F := E) (V := TangentSpace I) hg isCompact_Icc isCompact_univ
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  let K := max 0 N
  have hK : 0 ≤ K := le_max_left _ _
  have hcurv (t : ℝ) (ht : t ∈ Icc (T - B ^ 2) T) (x : M) : |(g t).scalarCurvature x| ≤ K :=
    (Real.norm_eq_abs _ ▸ hN (t, x) ⟨ht, mem_univ x⟩).trans (le_max_right _ _)
  let P := 2 * B ^ 2 * K
  have ht (s : ℝ) (hs : s ∈ Icc 0 B) : T - s ^ 2 ∈ Icc (T - B ^ 2) T :=
    Real.mapsTo_sub_sq_Icc (T := T) hB.le hs
  have hR (t : ℝ) (ht : t ∈ Icc (T - B ^ 2) T) (x : M) : (g t).scalarCurvature x ≤ K :=
    (abs_le.mp (hcurv t ht x)).2
  have hbelow (q : M) (d : ℝ) (hd : d ∈ Icc a B) :
      BddBelow (reducedActionValues I g T d p q) :=
    bddBelow_reducedActionValues_of_scalar_lower_bound (R := -K) fun s hs x ↦
      (abs_le.mp (hcurv _ (ht s ⟨hs.1.le, hs.2.le.trans hd.2⟩) x)).1
  obtain ⟨L, hdata⟩ := exists_uniform_competitor_budget hl hg hc hC.le hK
    (fun t ht x v ↦ (hkin t ht x (mem_univ x) v).2) hR hbelow
  obtain ⟨δ, hδ, hdilate⟩ := exists_uniform_action_dilation_bound isCompact_univ (B := B) hg hc
    (L + ε / 4)
    (show 0 < ε / 4 by positivity)
  obtain ⟨e, he, Δ, hΔ, ρ, hρ, hPe, hfit⟩ := exists_pos_shift_tolerances (C := C) (K := P) hl hδ hε
  refine ⟨Δ, hΔ, ρ, hρ, ?_⟩
  intro q x d b hd hb hpq hpx hfin hdb hqx
  obtain ⟨he', hrδ, hcost⟩ := hfit hd.1 hb.1 hdb ENNReal.toReal_nonneg hqx
  have hd₀ := hl.trans_le hd.1
  let r := (b - e) / d
  have hr : 0 < r := div_pos he' hd₀
  have hrd : r * d = b - e := div_mul_cancel₀ _ hd₀.ne'
  have hrdB : r * d ≤ B := by
    rw [hrd]
    exact (sub_le_self b he.le).trans hb.2
  obtain ⟨v, hv, hvlt⟩ := exists_lt_of_csInf_lt (hdata q d hpq hd).1
    (show sInf (reducedActionValues I g T d p q) < _ from
      lt_add_of_pos_right _ (by positivity : 0 < ε / 4))
  obtain ⟨α, hα, rfl⟩ := mem_reducedActionValues_iff.mp hv
  have hαL := hvlt.le.trans (add_le_add_left ((hdata q d hpq hd).2) (ε / 4))
  obtain ⟨hint, herr⟩ := hdilate (b := d) (r := r) hd.2 hrdB hrδ hα
    (fun _ _ ↦ mem_univ _) hαL
  rw [hrd] at hint herr
  have hsplit := sInf_le_of_dilation_and_connector he' (sub_lt_self b he) hb.2 hfin hr hrd hα
    hg hc hS hK (fun t ht x v ↦ (hkin t ht x (mem_univ x) v).2) hR (hdata x b hpx hb).1
    (hbelow x b hb) hint herr
  rw [sub_sub_cancel] at hsplit
  dsimp only [P] at hPe
  linarith only [hsplit, hvlt, hPe, hcost]

private theorem continuousOn_sInf_reducedActionValues (hB : 0 < B)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) (hS : Icc (T - B ^ 2) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ sInf (reducedActionValues I g T z.2 p z.1))
      (Metric.eball p ⊤ ×ˢ Ioc 0 B) := by
  apply Metric.continuousOn_iff'.2
  intro z hz ε hε
  let d := z.2
  have hd : 0 < d := hz.2.1
  have hzB : d ≤ B := hz.2.2
  obtain ⟨δ, hδ, ρ, hρ, hcmp⟩ := sInf_comparison hB (half_pos hd) hg hc hS p hε
  have hq : ContinuousAt (fun y : M × ℝ ↦ (edist z.1 y.1).toReal) z :=
    ((TauCeti.lipschitzWith_toReal_edist z.1).continuous.comp continuous_fst).continuousAt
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
  have hpz : edist p z.1 < ⊤ := edist_comm z.1 p ▸ hz.1
  have hpy : edist p y.1 < ⊤ := edist_comm y.1 p ▸ hy.1
  have hzy : edist z.1 y.1 < ⊤ := (edist_ne_top_of_mem_ball ⟨z.1, hz.1⟩ ⟨y.1, hy.1⟩).lt_top
  have h₁ := hcmp z.1 y.1 d y.2 hzI hyB hpz hpy hzy (lt_min_iff.mp hyt).1 hyq
  have h₂ := hcmp y.1 z.1 y.2 d hyB hzI hpy hpz (edist_comm z.1 y.1 ▸ hzy)
    (by rw [abs_sub_comm]; exact (lt_min_iff.mp hyt).1) (by rwa [edist_comm])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem continuousOn_reducedDistance_eball
    (hg : IsContinuousMetricFamilyOn g (Icc (T - A) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - A) T ×ˢ univ))
    (hS : Icc (T - A) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ reducedDistance I g S T p z.1 z.2)
      (Metric.eball p ⊤ ×ˢ Ioc 0 A) := by
  by_cases hA : 0 < A
  · let B := Real.sqrt A
    have hB : 0 < B := Real.sqrt_pos.2 hA
    have hBA : B ^ 2 = A := Real.sq_sqrt hA.le
    have hsub : Icc (T - B ^ 2) T ⊆ Icc (T - A) T := by rw [hBA]
    have hS' : Icc (T - B ^ 2) T ⊆ S := by rwa [hBA]
    have hc := continuousOn_sInf_reducedActionValues hB (hg.mono hsub)
      (hR.mono (prod_mono hsub Subset.rfl)) hS' p
    have hm : MapsTo (fun z : M × ℝ ↦ (z.1, Real.sqrt z.2))
        (Metric.eball p ⊤ ×ˢ Ioc 0 A) (Metric.eball p ⊤ ×ˢ Ioc 0 B) := fun _ hz ↦
      ⟨hz.1, Real.sqrt_pos.2 hz.2.1, Real.sqrt_le_sqrt hz.2.2⟩
    have hcomp : Continuous (fun z : M × ℝ ↦ (z.1, Real.sqrt z.2)) :=
      continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)
    have hnorm := (hc.comp hcomp.continuousOn hm).div
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)).continuousOn
      (fun z hz ↦ (show 0 < 2 * Real.sqrt z.2 by have := hz.2.1; positivity).ne')
    let : IsLengthSpace M := isLengthSpace I
    refine (continuous_coe_real_ereal.comp_continuousOn hnorm).congr ?_
    intro z hz
    have hsub : Icc (T - z.2) T ⊆ Icc (T - A) T := Icc_subset_Icc_left (sub_le_sub_left hz.2.2 T)
    exact reducedDistance_eq_coe_csInf_div_of_compact (hg.mono hsub)
      (hR.mono (prod_mono hsub Subset.rfl)) (hsub.trans hS) hz.2.1
      (IsLengthSpace.joined_of_edist_ne_top (Metric.mem_eball'.mp hz.1).ne)
  · simp [Ioc_eq_empty hA]

private theorem continuousOn_reducedDistance_of_referenceMetric
    (hg : IsContinuousMetricFamilyOn g (Icc (T - A) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - A) T ×ˢ univ))
    (hS : Icc (T - A) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ reducedDistance I g S T p z.1 z.2) (univ ×ˢ Ioc 0 A) := by
  let U : Set M := Metric.eball p ⊤
  have hU : IsClopen U := Metric.isClopen_eball_top
  have hfinite := continuousOn_reducedDistance_eball hg hc hS p
  have hinfinite : ContinuousOn (fun z : M × ℝ ↦ reducedDistance I g S T p z.1 z.2)
      (Uᶜ ×ˢ Ioc 0 A) := by
    refine (continuousOn_const (c := (⊤ : EReal))).congr ?_
    intro z hz
    apply reducedDistance_eq_top_of_edist_eq_top
    exact edist_comm z.1 p ▸ top_unique (not_lt.mp hz.1)
  intro z hz
  by_cases hzU : z.1 ∈ U
  · have hmem : Prod.fst ⁻¹' U ∈ 𝓝 z := (hU.2.preimage continuous_fst).mem_nhds hzU
    rw [← continuousWithinAt_inter hmem]
    exact (hfinite z ⟨hzU, hz.2⟩).mono (fun _ hy ↦ ⟨hy.2, hy.1.2⟩)
  · have hmem : Prod.fst ⁻¹' Uᶜ ∈ 𝓝 z :=
      (hU.1.isOpen_compl.preimage continuous_fst).mem_nhds hzU
    rw [← continuousWithinAt_inter hmem]
    exact (hinfinite z ⟨hzU, hz.2⟩).mono (fun _ hy ↦ ⟨hy.2, hy.1.2⟩)

end ReferenceMetric

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T A : ℝ}

/-- On a compact boundaryless manifold, for a continuous metric family with continuous scalar
curvature on `[T - A, T] ⊆ S`, the reduced distance from a fixed basepoint is jointly continuous
in the endpoint and backward time `τ ∈ (0, A]`. -/
theorem continuousOn_reducedDistance (hg : IsContinuousMetricFamilyOn g (Icc (T - A) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - A) T ×ˢ univ))
    (hS : Icc (T - A) T ⊆ S) (p : M) :
    ContinuousOn (fun z : M × ℝ ↦ reducedDistance I g S T p z.1 z.2) (univ ×ˢ Ioc 0 A) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle (g T)
  let : EMetricSpace M := .ofRiemannianMetric I M
  exact continuousOn_reducedDistance_of_referenceMetric hg hc hS p

end TauCeti.Manifold
