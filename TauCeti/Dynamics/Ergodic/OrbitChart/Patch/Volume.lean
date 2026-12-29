/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.OrbitPatch.FrameChange
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.Data.ENNReal.Mul
import TauCeti.Dynamics.Ergodic.OrbitChart.UniformBounds
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Topology.Algebra.GroupAction.Covering
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mass bounds for exponential patches on conjugate orbits

Fix a closed linear embedding and a measure invariant under the subgroup.
If the original orbit has positive mass, each ball of positive radius in its
tangent frame gives a patch of positive mass. Near a point where the orbit
map is open and the stabilizer is discrete, bounds on the frames
and their coordinate projections give a uniform lower bound on the patch mass
times the absolute determinant of the change of coordinates.

One patch of finite mass and positive radius gives a countable cover of the orbit
by sets of finite mass. We can then apply the chart estimates on the orbit.
Otherwise all patches of positive radius have infinite mass.
-/

public section

open TopologicalSpace Set Filter Topology NormedSpace Metric MeasureTheory MulAction TauCeti
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [TopologicalSpace G] [MulAction G X] {ρ : G →* Rˣ} {H : Subgroup G}
  {B D : (Fin k → ℝ) →L[ℝ] R} {P Q : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ H B P) {g : G}
  (h' : IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q)
  [MeasurableSpace X] {x : X} {μ : Measure X}

omit [MeasurableSpace X] in
include h in
private theorem IsTangentFrame.exists_expPatch_cover (hρ : IsClosedEmbedding ρ) (x : X)
    {A : Set (Fin k → ℝ)} (ha : A ∈ 𝓝 0) :
    ∃ f : ℕ → H, orbit H x ⊆ ⋃ n, (f n • ·) ⁻¹' ρ.expPatch B x A := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp ha
  refine ⟨denseSeq H, ?_⟩
  rintro _ ⟨a, rfl⟩
  have ht : Tendsto (· * a) (𝓝 a⁻¹) (𝓝 1) := by
    simpa using (continuous_mul_const a).tendsto a⁻¹
  obtain ⟨n, z, hz, he⟩ := (denseRange_denseSeq H).mem_nhds (ht (h.image_mem_nhds_one hρ hr))
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [mem_preimage]
  dsimp only at he
  rw [← mul_smul, ← he]
  exact MonoidHom.mem_expPatch_iff.mpr ⟨z, hsub hz, rfl⟩

include h in
/-- For an invariant measure, each coordinate neighborhood of zero gives a patch
of positive mass on an orbit of positive mass. The stabilizer need not be discrete. -/
theorem IsTangentFrame.measure_expPatch_pos (hρ : IsClosedEmbedding ρ)
    [SMulInvariantMeasure H X μ] (hμ : 0 < μ (orbit H x))
    {A : Set (Fin k → ℝ)} (ha : A ∈ 𝓝 0) : 0 < μ (ρ.expPatch B x A) := by
  obtain ⟨f, hf⟩ := h.exists_expPatch_cover hρ x ha
  refine pos_iff_ne_zero.mpr fun hz ↦ hμ.ne' (measure_mono_null hf ?_)
  exact measure_iUnion_null fun n ↦ measure_preimage_smul_null hz (f n)

include h in
private theorem IsTangentFrame.measure_expPatch_eq_top (hρ : IsClosedEmbedding ρ)
    [SMulInvariantMeasure H X μ]
    (hσ : ¬ SigmaFinite (μ.restrict (orbit H x)))
    {A : Set (Fin k → ℝ)} (ha : A ∈ 𝓝 0) : μ (ρ.expPatch B x A) = ∞ := by
  obtain ⟨f, hf⟩ := h.exists_expPatch_cover hρ x ha
  by_contra hfin
  have := μ.sigmaFinite_restrict_iUnion (fun n ↦ (f n • ·) ⁻¹' ρ.expPatch B x A)
    (fun n ↦ (measure_preimage_smul_le μ (f n) _).trans_lt (lt_top_iff_ne_top.mpr hfin))
  exact hσ (Measure.sigmaFinite_of_le _ (Measure.restrict_mono hf le_rfl))

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] [ContinuousSMul G X]
  [MeasurableConstSMul G X]

include h h' in
private theorem frameChange_estimate (hρ : IsEmbedding ρ) {K : ℝ≥0} {r : ℝ} (hr : 0 < r)
    {p q : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ}
    (hc : HasChartBounds (fun z ↦ linearExp ρ (B z)) p K r)
    (hc' : HasChartBounds (fun z ↦ linearExp ρ (D z)) q K r)
    (hi : InjOn (fun z ↦ linearExp ρ (B z)) (closedBall 0 (K * (K * r))))
    (hi' : InjOn (fun z ↦ linearExp ρ (D z) • (g • x)) (closedBall 0 (K * (K * r))))
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ] :
    (μ (ρ.expPatch B x (closedBall 0 r)) * volume (closedBall (0 : Fin k → ℝ) r)) /
      ((K : ℝ≥0∞) ^ k * (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * r))) ≤
        ENNReal.ofReal |(ρ.frameChange B g Q).det| *
          μ.map (g • ·) (ρ.expPatch D (g • x) (closedBall 0 (K * r))) := by
  let T := ρ.frameChange B g Q
  have ht : T ⁻¹' closedBall 0 r ∈ 𝓝 0 :=
    T.continuous_of_finiteDimensional.continuousAt
      (by rw [map_zero]; exact closedBall_mem_nhds _ hr)
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds _ hr) ht)
  let A := closedBall (0 : Fin k → ℝ) s
  have ha : IsCompact A := isCompact_closedBall _ _
  have hp (z) : MeasurePreserving (linearExp ρ (B z) • ·) μ μ :=
    measurePreserving_smul (⟨_, h.linearExp_mem hρ.injective z⟩ : H) μ
  have := smulInvariantMeasure_map_conj (H := H) (μ := μ) g
  have hp' (z) : MeasurePreserving (linearExp ρ (D z) • ·) (μ.map (g • ·)) (μ.map (g • ·)) :=
    measurePreserving_smul
      (⟨_, h'.linearExp_mem hρ.injective z⟩ : H.map (MulAut.conj g).toMonoidHom) _
  have hcont := TauCeti.continuous_linearExp hρ.isInducing B.continuous h.mem
  have hcont' := TauCeti.continuous_linearExp hρ.isInducing D.continuous h'.mem
  have hl := hc.volume_mul_measure_image_closedBall_le (y := x)
    ((hcont.comp continuous_fst).smul continuous_snd) hp
    hi ha.measurableSet.nullMeasurableSet
    (fun _ hz ↦ (hs' hz).1)
  have hu := hc'.measure_image_mul_volume_closedBall_le (A := T '' A)
    ((hcont'.comp continuous_fst).smul continuous_snd) hp' hi'
    (image_subset_iff.mpr (fun _ hz ↦ (hs' hz).2))
  rw [← MonoidHom.expPatch_def ρ D (g • x) (T '' A)] at hu
  rw [h.expPatch_frameChange h' hρ.injective, Measure.addHaar_image_linearMap] at hu
  rw [(measurableEmbedding_const_smul g).map_apply_image] at hu
  simp only [Fintype.card_fin] at hl hu
  simp only [MonoidHom.expPatch_def] at hu ⊢
  exact ENNReal.mul_div_le_mul_of_mul_le_of_mul_le
    (volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ hs)) ha.measure_lt_top.ne hl hu

include h in
private theorem IsTangentFrame.exists_local_expPatch_bound_of_sFinite
    (hρ : IsClosedEmbedding ρ)
    [SFinite μ] [SMulInvariantMeasure H X μ] (hμ : 0 < μ (orbit H x)) (y : X)
    [DiscreteTopology (stabilizer G y)] (ho : IsOpenMap (fun a : G ↦ a • y)) (N : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ z in 𝓝 y, ∀ g : G, g • x = z →
      ∀ {D : (Fin k → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin k → ℝ)},
        IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q →
        ‖D‖ ≤ N → ‖Q‖ ≤ N →
        c ≤ ENNReal.ofReal |(ρ.frameChange B g Q).det| *
          μ.map (g • ·) (ρ.expPatch D z (closedBall 0 δ)) := by
  have := hρ.isInducing.isTopologicalGroup ρ
  obtain ⟨U, hu, W, hw, hj⟩ := ho.exists_uniform_injOn_smul_const
  let M := max 1 (max N (max ‖B‖₊ ‖P‖₊))
  have hm : 1 ≤ M := le_max_left ..
  obtain ⟨r, K, hr, hk, hK⟩ :=
    exists_uniform_chart_bounds (k := k) hρ hu hm
  have kn : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 < (K : ℝ) := zero_lt_one.trans_le kn
  let s := min r (δ / K)
  have hs : 0 < s := lt_min hr (div_pos hδ kp)
  have hsr : s ≤ r := min_le_left ..
  have hsδ : (K : ℝ) * s ≤ δ := (le_div_iff₀' kp).mp (min_le_right ..)
  have hb : ‖B‖ ≤ (M : ℝ) := by simp [M]
  have hp : ‖P‖ ≤ (M : ℝ) := by simp [M]
  have hn : (N : ℝ) ≤ (M : ℝ) := by simp [M]
  obtain ⟨⟨p, hc⟩, _, hiv⟩ := hK h hb hp s hs hsr
  have hpos := h.measure_expPatch_pos hρ hμ (closedBall_mem_nhds _ hs)
  refine ⟨(μ (ρ.expPatch B x (closedBall 0 s)) * volume (closedBall (0 : Fin k → ℝ) s)) /
    ((K : ℝ≥0∞) ^ k * (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * s))),
    ENNReal.div_pos (mul_ne_zero hpos.ne' (volume.measure_pos_of_mem_nhds
      (closedBall_mem_nhds _ hs)).ne') (ENNReal.mul_ne_top (by finiteness)
        (isCompact_closedBall _ _).measure_lt_top.ne), ?_⟩
  filter_upwards [hw] with z hz
  rintro g rfl D Q hd hd' hq
  obtain ⟨⟨q, hc'⟩, hmu, hiu⟩ := hK hd (hd'.trans hn) (hq.trans hn) s hs hsr
  have hj' : InjOn (fun z ↦ linearExp ρ (D z) • (g • x)) (closedBall 0 (K * (K * s))) :=
    (hj _ hz).comp hiu hmu
  refine (frameChange_estimate h hd hρ.isEmbedding hs hc hc' hiv hj' μ).trans
    (mul_le_mul_right (measure_mono ?_) _)
  exact MonoidHom.expPatch_mono (closedBall_subset_closedBall hsδ)

include h in
/-- For each fixed positive radius, the absolute determinant times the mass of the new patch
has a positive lower bound. The bound is uniform over all nearby translates and
all frames and coordinate projections of norm at most `N`. -/
theorem IsTangentFrame.exists_local_expPatch_bound (hρ : IsClosedEmbedding ρ)
    [SMulInvariantMeasure H X μ] (hμ : 0 < μ (orbit H x)) (y : X)
    [DiscreteTopology (stabilizer G y)] (ho : IsOpenMap (fun a : G ↦ a • y)) (N : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ z in 𝓝 y, ∀ g : G, g • x = z →
      ∀ {D : (Fin k → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin k → ℝ)},
        IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q →
        ‖D‖ ≤ N → ‖Q‖ ≤ N →
        c ≤ ENNReal.ofReal |(ρ.frameChange B g Q).det| *
          μ.map (g • ·) (ρ.expPatch D z (closedBall 0 δ)) := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have : SigmaCompactSpace H := h.closed.sigmaCompactSpace
  have hm := MulAction.measurableSet_orbit H x (continuous_id.smul continuous_const)
  by_cases hσ : SigmaFinite (μ.restrict (orbit H x))
  · have := SMulInvariantMeasure.restrict (G := H) (μ := μ) hm
      (fun b ↦ by rw [preimage_smul, smul_orbit])
    have hp : 0 < μ.restrict (orbit H x) (orbit H x) := by
      rwa [Measure.restrict_apply_self]
    obtain ⟨c, hc, hb⟩ := h.exists_local_expPatch_bound_of_sFinite hρ hp y ho N hδ
    refine ⟨c, hc, ?_⟩
    filter_upwards [hb] with z hz
    intro g hg D Q hd hd' hq
    have hle : (μ.restrict (orbit H x)).map (g • ·) ≤ μ.map (g • ·) :=
      Measure.map_mono Measure.restrict_le_self (measurable_const_smul g)
    exact (hz g hg hd hd' hq).trans (mul_le_mul_right (hle _) _)
  refine ⟨1, one_pos, Eventually.of_forall ?_⟩
  rintro _ g rfl D Q hd _ _
  let T := ρ.frameChange B g Q
  let A := T ⁻¹' closedBall 0 δ
  have ha : A ∈ 𝓝 0 := T.continuous_of_finiteDimensional.continuousAt
    (by rw [map_zero]; exact closedBall_mem_nhds _ hδ)
  have he : μ.map (g • ·) (ρ.expPatch D (g • x) (closedBall 0 δ)) = ∞ := by
    apply top_unique
    rw [← h.measure_expPatch_eq_top hρ hσ ha]
    refine (Measure.le_map_apply_image (measurable_const_smul g).aemeasurable _).trans
      (measure_mono ?_)
    rw [← h.expPatch_frameChange hd hρ.injective]
    exact MonoidHom.expPatch_mono (image_preimage_subset _ _)
  have ht := h.frameChange_injective hd
  have hdet : T.det ≠ 0 := (T.isUnit_det ((Module.End.isUnit_iff _).mpr
    ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩)).ne_zero
  rw [he, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hdet))]
  exact le_top

end Subgroup
