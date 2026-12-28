/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Interpolation
import TauCeti.Topology.UnitInterval.SmoothTransition

/-!
# Smoothing paths of Riemannian metrics

A continuous family of paths of smooth metrics can be smoothed in the time variable, keeping
both endpoints and extending by constants on the two tails. Joint smoothness in space and time
is expressed by a smooth metric on the cylinder whose value at `(x,t)` is `g(t) + dt²`.
Continuity in auxiliary parameters is measured in the chart C² topology, including for the
metrics on the cylinder.

`Continuous.exists_smoothMetricPath_of_cover` gives local control of the smoothing. At each
time the new metric interpolates between two samples of the original path in one member of a
prescribed open cover. The sample times and weight work simultaneously for all parameters.
This allows open conditions on the metrics to be preserved uniformly over compact families.

For compact parameter spaces, `Continuous.exists_smoothMetricPath_mem` keeps the whole
straight homotopy inside a prescribed neighbourhood of the graph, with time unchanged.
The cylinder interpolation extends the straight segment construction in
`ContMDiffRiemannianMetric.concordant_of_forall_hasPositiveScalarCurvature_convexCombination`
to successive transitions between families.

We use Mathlib's `exists_monotone_Icc_subset_open_cover_unitInterval` and
`unitInterval.smoothTransition`. At each subdivision step we interpolate the entire cylinder
metric with the next constant cylinder using `ContMDiffRiemannianMetric.convexCombinationFun`.
The old path is already constant wherever the new weight is nonzero.
-/

public section

open Bundle Set
open scoped Manifold ContDiff TauCeti.MetricC2

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [TopologicalSpace P]

local notation "Metrics" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "Cylinders" => ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
  (fun q : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) q)

namespace Bundle.ContMDiffRiemannianMetric

/-- Append a smooth transition to the family `h` on `[a,b]`, leaving the earlier path intact. -/
private theorem append_transition {a b : ℝ} (hab : a < b)
    {g : P × ℝ → Metrics} {G : P → Cylinders} (hg : Continuous g) (hG : Continuous G)
    (hinner : ∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q)
    {h : P → Metrics} (hh : Continuous h) :
    ∃ (f : P × ℝ → Metrics) (F : P → Cylinders), Continuous f ∧ Continuous F ∧
      (∀ p q, (F p).inner q = (f (p, q.2)).cylinder.inner q) ∧
      (∀ p t, t ≤ a → f (p, t) = g (p, t)) ∧ (∀ p t, b ≤ t → f (p, t) = h p) ∧
      ∀ t, ∃ u, ∀ p, f (p, t) = (g (p, t)).convexCombination (h p) u := by
  let w (t : ℝ) := unitInterval.smoothTransition ((t - a) / (b - a))
  have hw : Continuous w := unitInterval.continuous_smoothTransition.comp (by fun_prop)
  have hw' : ContDiff ℝ ∞ (fun t ↦ (w t : ℝ)) := by
    simp only [w, unitInterval.coe_smoothTransition]
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)
  let v (q : M × ℝ) := (w q.2 : ℝ)
  have hv : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ v := hw'.contMDiff.comp contMDiff_snd
  have hv₀ (q) : 0 ≤ v q := (w q.2).property.1
  have hv₁ (q) : v q ≤ 1 := (w q.2).property.2
  have hc : Continuous fun p ↦ (h p).cylinder := by
    simp_rw [cylinder_eq_prodTangentSpace]
    exact continuous_prodTangentSpace 2 hh continuous_const
  refine ⟨fun z ↦ (g z).convexCombination (h z.1) (w z.2),
    fun p ↦ (G p).convexCombinationFun (h p).cylinder v hv hv₀ hv₁,
    continuous_convexCombination hg (hh.comp continuous_fst) (hw.comp continuous_snd),
    (continuous_convexCombinationFun 2 v hv hv₀ hv₁).comp (hG.prodMk hc), ?_, ?_, ?_,
    fun t ↦ ⟨w t, fun _ ↦ rfl⟩⟩
  · intro p q
    ext u u'
    simp only [convexCombinationFun_inner, hinner, cylinder_inner, convexCombination_inner, v]
    ring
  · intro p t ht
    have hw₀ : w t = 0 := unitInterval.smoothTransition_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))
    simp only [hw₀, convexCombination_zero]
  · intro p t ht
    have hw₁ : w t = 1 := unitInterval.smoothTransition_of_one_le
      ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub ht le_rfl))
    simp only [hw₁, convexCombination_one]

end Bundle.ContMDiffRiemannianMetric

open Bundle.ContMDiffRiemannianMetric

/-- Smooth a family of metric paths in time, subordinate to an open cover of the interval.
For each time `t`, all parameters use the same interpolation weight and the same two sample
times `a ≤ t ≤ b`, with the whole interval `[a,b]` in one member of the cover. The resulting
paths have constant tails and are smooth in space and time as witnessed by `G`. -/
theorem Continuous.exists_smoothMetricPath_of_cover {γ : P × unitInterval → Metrics}
    (hγ : Continuous γ) {ι : Type*} {U : ι → Set unitInterval} (hU : ∀ i, IsOpen (U i))
    (hcover : univ ⊆ ⋃ i, U i) :
    ∃ (g : P × ℝ → Metrics) (G : P → Cylinders), Continuous g ∧ Continuous G ∧
      (∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q) ∧
      (∀ p t, t ≤ 0 → g (p, t) = γ (p, 0)) ∧ (∀ p t, 1 ≤ t → g (p, t) = γ (p, 1)) ∧
      ∀ t : unitInterval, ∃ i a b u, t ∈ Icc a b ∧ Icc a b ⊆ U i ∧
        ∀ p, g (p, t) = (γ (p, a)).convexCombination (γ (p, b)) u := by
  obtain ⟨s, hs, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU hcover
  have aux (n : ℕ) :
      ∃ (g : P × ℝ → Metrics) (G : P → Cylinders), Continuous g ∧ Continuous G ∧
        (∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q) ∧
        (∀ p t, t ≤ 0 → g (p, t) = γ (p, 0)) ∧
        (∀ p t, (s n : ℝ) ≤ t → g (p, t) = γ (p, s n)) ∧
        ∀ t : unitInterval, t ≤ s n → ∃ i a b u, t ∈ Icc a b ∧ Icc a b ⊆ U i ∧
          ∀ p, g (p, t) = (γ (p, a)).convexCombination (γ (p, b)) u := by
    induction n with
    | zero =>
      rw [hs]
      have hc : Continuous fun p : P ↦ γ (p, 0) := hγ.comp (continuous_id.prodMk continuous_const)
      refine ⟨fun z ↦ γ (z.1, 0), fun p ↦ (γ (p, 0)).cylinder, hc.comp continuous_fst,
        ?_, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
      · simp_rw [cylinder_eq_prodTangentSpace]
        exact continuous_prodTangentSpace 2 hc continuous_const
      · intro t ht
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (0 : unitInterval)))
        exact ⟨i, 0, 0, 0, ⟨t.property.1, ht⟩, by simpa using hi, fun p ↦ by simp⟩
    | succ n ih =>
      -- A repeated subdivision point contributes no transition.
      rcases (hmono (Nat.le_succ n)).eq_or_lt with he | he
      · rwa [← he]
      obtain ⟨g, G, hg, hG, hi, hl, hr, hloc⟩ := ih
      obtain ⟨f, F, hf, hF, hi', hprev, hnext, hw⟩ := append_transition
        (a := (s n : ℝ)) (b := (s (n + 1) : ℝ)) he hg hG hi
        (h := fun p ↦ γ (p, s (n + 1))) (hγ.comp (continuous_id.prodMk continuous_const))
      refine ⟨f, F, hf, hF, hi', fun p t ht ↦ (hprev p t (ht.trans (s n).property.1)).trans
        (hl p t ht), hnext, fun t ht ↦ ?_⟩
      -- Before the new interval the old samples still work. On it use the two endpoints.
      rcases le_total t (s n) with ht' | ht'
      · obtain ⟨i, a, b, u, hmem, hsu, hu⟩ := hloc t ht'
        exact ⟨i, a, b, u, hmem, hsu, fun p ↦ (hprev p t ht').trans (hu p)⟩
      · obtain ⟨i, hsu⟩ := hsub n
        obtain ⟨u, hu⟩ := hw t
        exact ⟨i, s n, s (n + 1), u, ⟨ht', ht⟩, hsu, fun p ↦ by rw [hu, hr p t ht']⟩
  obtain ⟨g, G, hg, hG, hi, hl, hr, hloc⟩ := aux N
  rw [hN N le_rfl] at hr hloc
  exact ⟨g, G, hg, hG, hi, hl, hr, fun t ↦ hloc t t.property.2⟩

open Filter Topology

variable [CompactSpace P]
variable {γ : P × unitInterval → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {W : Set ((P × unitInterval) ×
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))}

/-- Near a given time, interpolating two samples and then interpolating back to the path
keeps the graph in `W`, uniformly in the parameter and both weights. -/
private theorem Continuous.exists_open_interpolation_times (hγ : Continuous γ) (hW : IsOpen W)
    (hmem : ∀ z, (z, γ z) ∈ W) (r : unitInterval) :
    ∃ U : Set unitInterval, IsOpen U ∧ r ∈ U ∧ ∀ t ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ p u v,
      ((p, t), (γ (p, t)).convexCombination
        ((γ (p, a)).convexCombination (γ (p, b)) u) v) ∈ W := by
  let F (z : (unitInterval × unitInterval × unitInterval) × (P × unitInterval × unitInterval)) :=
    ((z.2.1, z.1.1), (γ (z.2.1, z.1.1)).convexCombination
      ((γ (z.2.1, z.1.2.1)).convexCombination (γ (z.2.1, z.1.2.2)) z.2.2.1) z.2.2.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hev : ∀ᶠ x in 𝓝 (r, r, r), ∀ y ∈ univ, F (x, y) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦
      (hc.continuousAt (x := ((r, r, r), y))).preimage_mem_nhds (hW.mem_nhds ?_)
    simpa only [F, convexCombination_self] using hmem (y.1, r)
  obtain ⟨A, B, hA, ha, hB, hb, hsub⟩ := mem_nhds_prod_iff'.mp hev
  obtain ⟨C, D, hC, hc', hD, hd, hcd⟩ := mem_nhds_prod_iff'.mp (hB.mem_nhds hb)
  exact ⟨A ∩ (C ∩ D), hA.inter (hC.inter hD), ⟨ha, hc', hd⟩,
    fun t ht a ha b hb p u v ↦ hsub (a := (t, a, b)) ⟨ht.1, hcd ⟨ha.2.1, hb.2.2⟩⟩
      (p, u, v) (mem_univ _)⟩

/-- Smooth a compact family of paths within a prescribed open neighbourhood of its graph.
The entire straight homotopy to the smoothed family stays in that neighbourhood. At each
parameter, the smoothing preserves the inner product at every point where the path is constant.
Taking `P` to be a point gives the relative approximation of a single path. -/
theorem Continuous.exists_smoothMetricPath_mem (hγ : Continuous γ) (hW : IsOpen W)
    (hmem : ∀ z, (z, γ z) ∈ W) :
    ∃ (g : P × ℝ → Metrics) (G : P → Cylinders), Continuous g ∧ Continuous G ∧
      (∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q) ∧
      (∀ p t, t ≤ 0 → g (p, t) = γ (p, 0)) ∧ (∀ p t, 1 ≤ t → g (p, t) = γ (p, 1)) ∧
      (∀ p x, (∀ t, (γ (p, t)).inner x = (γ (p, 0)).inner x) →
        ∀ t, (g (p, t)).inner x = (γ (p, 0)).inner x) ∧
      ∀ z : P × unitInterval, ∀ v, (z, (γ z).convexCombination (g (z.1, z.2)) v) ∈ W := by
  choose U hU hr hlocal using hγ.exists_open_interpolation_times hW hmem
  obtain ⟨g, G, hg, hG, hi, hl, hu, hloc⟩ :=
    hγ.exists_smoothMetricPath_of_cover hU fun t _ ↦ mem_iUnion.mpr ⟨t, hr t⟩
  refine ⟨g, G, hg, hG, hi, hl, hu, ?_, ?_⟩
  · intro p x hx t
    rcases le_total t 0 with ht | ht
    · rw [hl p t ht]
    rcases le_total 1 t with ht' | ht'
    · rw [hu p t ht', hx]
    obtain ⟨_, a, b, u, -, -, he⟩ := hloc ⟨t, ht, ht'⟩
    rw [he p, convexCombination_inner_eq_of_eq _ _ _ ((hx a).trans (hx b).symm), hx]
  · rintro ⟨p, t⟩ v
    obtain ⟨i, a, b, u, ht, hsub, he⟩ := hloc t
    have hab := ht.1.trans ht.2
    dsimp only
    rw [he]
    exact hlocal i t (hsub ht) a (hsub (left_mem_Icc.mpr hab)) b
      (hsub (right_mem_Icc.mpr hab)) p u v
