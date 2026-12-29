/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Patch.Rank
public import TauCeti.Dynamics.Ergodic.OrbitChart.Patch.Volume
import TauCeti.Dynamics.Ergodic.Action.Map
public import TauCeti.Geometry.Lie.Subgroup.OrbitPatch.Convergence
public import TauCeti.MeasureTheory.Measure.Vague.Symmetries
import TauCeti.MeasureTheory.Group.Action
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Tangent spaces from vague limits of orbit measures

Suppose tangent frames and base points converge in a closed linear embedding.
Let the measures have a regular vague limit on a locally compact Hausdorff space.
If each limiting direction comes from symmetries along a frequent set of indices,
it is tangent to the connected stabilizer of the limit measure.
In addition to these translation symmetries, suppose that for each positive radius
the corresponding patches have a strictly positive lower mass bound on a frequent
set of indices. The bound can depend on the radius and is uniform over that set.
Then the limit orbit has positive mass. When its stabilizer in the connected
group is discrete, the range of the limiting frame is the full tangent space.

For translates of an orbit of positive mass, bounds on the coordinate projections
and the determinants of the changes of frame give the required mass bounds.
Here the orbit map at the limiting point must be open with discrete stabilizer.
-/

public section

open Set Filter Topology Metric MeasureTheory MulAction TauCeti Subgroup
open scoped ENNReal NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : ℕ} {G R X ι : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} [TopologicalSpace G]
  {l : Filter ι} {F : ι → (Fin k → ℝ) →L[ℝ] R} {B : (Fin k → ℝ) →L[ℝ] R}

variable [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {y : ι → X} {x : X}

namespace MeasureTheory.HasVagueLimit

variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  {μ : ι → Measure X} {ν : Measure X} [ν.Regular] [IsTopologicalGroup G]

/-- The connected stabilizer of the vague limit contains the exponential line
in each limiting direction when the corresponding translations frequently
preserve the measures. -/
theorem mem_linearTangent {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → E →L[ℝ] R} {B : E →L[ℝ] R} (hv : HasVagueLimit μ l ν) (hρ : IsEmbedding ρ)
    (ht : ∀ w, Tendsto (fun i ↦ F i w) l (𝓝 (B w)))
    (hm : ∀ z, ∀ᶠ i in l, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∃ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (z : E) : B z ∈ linearTangent ρ (ν.connectedSMulStabilizer G) := by
  have := (hp 0).neBot
  have hb (w) : B w ∈ linearTangent ρ ⊤ :=
    (linearTangent ρ ⊤).isClosed_of_finiteDimensional.mem_of_tendsto
      (ht w) (hm w)
  let f (w) := linearExp ρ (B w)
  have hf : Continuous f := TauCeti.continuous_linearExp hρ.isInducing B.continuous hb
  have hfH (w) : f w ∈ ν.smulStabilizer G :=
    Measure.mem_smulStabilizer.mpr
      (hv.measurePreserving_smul (hρ.isInducing.tendsto_linearExp (ht w) (hm w)) (hp w))
  apply mem_linearTangent_iff.mpr
  intro t
  rw [← map_smul, Measure.connectedSMulStabilizer_def]
  exact ⟨f (t • z), Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hf hfH
    (x₀ := 0) (by simp [f, linearExp_zero hρ.injective]) (t • z), map_linearExp (hb (t • z))⟩

/-- Assume the translations in each direction frequently preserve the measures.
Assume also that for each positive radius, the patch masses have a strictly positive
lower bound independent of the indices in a frequent set. Then the orbit of the
limiting point has positive mass. For a discrete stabilizer in the connected
symmetry group, the limiting frame spans its tangent space. -/
theorem measure_orbit_pos_and_range_eq_linearTangent [T2Space X]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ι → E →L[ℝ] R} {B : E →L[ℝ] R}
    (hv : HasVagueLimit μ l ν) (hρ : IsClosedEmbedding ρ)
    [DiscreteTopology (stabilizer (ν.connectedSMulStabilizer G) x)]
    (ht : Tendsto F l (𝓝 B)) (hy : Tendsto y l (𝓝 x))
    (hm : ∀ᶠ i in l, ∀ z, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∃ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    (hl : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧ ∃ᶠ i in l,
      c ≤ μ i (ρ.expPatch (F i) (y i) (closedBall 0 r))) :
    0 < ν (orbit (ν.connectedSMulStabilizer G) x) ∧
      LinearMap.range B.toLinearMap = linearTangent ρ (ν.connectedSMulStabilizer G) := by
  let H := ν.connectedSMulStabilizer G
  have hH : IsClosed (H : Set G) := ν.isClosed_connectedSMulStabilizer_of_regular G
  have hb (z) : B z ∈ linearTangent ρ H :=
    hv.mem_linearTangent hρ.isEmbedding (fun w ↦ ht.eval_const w)
      (fun w ↦ hm.mono fun _ hi ↦ hi w) hp z
  have hpos (r : ℝ) (hr : 0 < r) : 0 < ν (ρ.expPatch B x (closedBall 0 r)) := by
    have hc : Continuous (fun z ↦ linearExp ρ (B z) • x) :=
      (TauCeti.continuous_linearExp hρ.isInducing B.continuous hb).smul continuous_const
    obtain ⟨c, hc', hc''⟩ := hl r hr
    have hcmp : IsCompact (ρ.expPatch B x (closedBall 0 r)) := by
      rw [MonoidHom.expPatch_def]
      exact (isCompact_closedBall _ _).image hc
    refine hc'.trans_le ((le_limsup_of_frequently_le hc'').trans
      (hv.limsup_measure_le_of_eventually_subset hcmp ?_))
    exact fun _ ho hs ↦
      hρ.isInducing.eventually_expPatch_subset ht hy hm (isCompact_closedBall _ _) ho hs
  have hsub (r : ℝ) : ρ.expPatch B x (closedBall 0 r) ⊆ orbit H x := by
    rw [MonoidHom.expPatch_def]
    rintro _ ⟨z, _, rfl⟩
    exact ⟨⟨_, linearExp_mem hρ.injective (hb z)⟩, rfl⟩
  have h₁ := (hpos 1 one_pos).trans_le (measure_mono (hsub 1))
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have horb : IsSigmaCompact (orbit H x) :=
    (continuous_id.smul continuous_const).isSigmaCompact_orbit
  have := SMulInvariantMeasure.restrict (G := H) (μ := ν) horb.measurableSet
    (fun g ↦ by rw [preimage_smul, smul_orbit])
  have : SigmaFinite (ν.restrict (orbit H x)) := horb.sigmaFinite_restrict
  refine ⟨h₁, hρ.range_eq_linearTangent_of_expPatch_pos (μ := ν.restrict (orbit H x))
    (x := x) hH hb ?_⟩
  intro r hr
  rw [Measure.restrict_apply' horb.measurableSet, inter_eq_self_of_subset_left (hsub r)]
  exact hpos r hr

/-- Consider translates of an invariant measure on an orbit of positive mass.
Suppose the base points and frames converge and the orbit map at the limiting
point is open with discrete stabilizer. If the coordinate projections and
the absolute determinants of the changes of frame are frequently bounded together,
then the limit orbit has positive mass and the limiting frame spans the tangent
space of the connected stabilizer of the vague limit. -/
theorem measure_orbit_pos_and_range_eq_linearTangent_of_bounded_frameChange_det [T2Space X]
    {g : ι → G} {H : Subgroup G} {x₀ : X} {σ : Measure X} [SMulInvariantMeasure H X σ]
    {D : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
    (hv : HasVagueLimit (fun i ↦ σ.map (g i • ·)) l ν) (hρ : IsClosedEmbedding ρ)
    (h : IsTangentFrame ρ H D P) (hσ : 0 < σ (orbit H x₀))
    [DiscreteTopology (stabilizer G x)] (ho : IsOpenMap (fun a : G ↦ a • x))
    (hy : Tendsto (fun i ↦ g i • x₀) l (𝓝 x)) (ht : Tendsto F l (𝓝 B))
    {Q : ι → R →L[ℝ] (Fin k → ℝ)} {N : ℝ≥0}
    (hN : ∃ᶠ i in l, IsTangentFrame ρ (H.map (MulAut.conj (g i)).toMonoidHom) (F i) (Q i) ∧
      ‖Q i‖ ≤ N ∧ |(ρ.frameChange D (g i) (Q i)).det| ≤ N) :
    0 < ν (orbit (ν.connectedSMulStabilizer G) x) ∧
      LinearMap.range B.toLinearMap = linearTangent ρ (ν.connectedSMulStabilizer G) := by
  have : DiscreteTopology (stabilizer (ν.connectedSMulStabilizer G) x) := by
    rw [← stabilizer_subgroupOf]
    infer_instance
  let S := {i | IsTangentFrame ρ (H.map (MulAut.conj (g i)).toMonoidHom) (F i) (Q i) ∧
    ‖Q i‖ ≤ N ∧ |(ρ.frameChange D (g i) (Q i)).det| ≤ N}
  have : (l ⊓ 𝓟 S).NeBot := hN.neBot'
  have hs : ∀ᶠ i in l ⊓ 𝓟 S, i ∈ S := mem_inf_of_right (mem_principal_self _)
  refine (hv.mono (inf_le_left (a := l) (b := 𝓟 S))).measure_orbit_pos_and_range_eq_linearTangent
    hρ (ht.mono_left inf_le_left) (hy.mono_left inf_le_left)
    (hs.mono fun i hi z ↦ linearTangent_mono ρ le_top (hi.1.mem z)) ?_ ?_
  · intro z
    apply Eventually.frequently
    filter_upwards [hs] with i hi
    have := smulInvariantMeasure_map_conj (μ := σ) (H := H) (g i)
    exact MeasureTheory.measurePreserving_smul
      (⟨_, hi.1.linearExp_mem hρ.injective z⟩ : H.map (MulAut.conj (g i)).toMonoidHom) _
  intro r hr
  let M := max N (‖B‖₊ + 1)
  have hnB : ‖B‖ + 1 ≤ (M : ℝ) := by simp [M]
  have ht' : Tendsto (fun i ↦ ‖F i‖) l (𝓝 ‖B‖) := Filter.Tendsto.norm (f := F) ht
  have hB := ht'.eventually (ge_mem_nhds ((lt_add_one ‖B‖).trans_le hnB))
  have hn : (N : ℝ) ≤ M := by simp [M]
  obtain ⟨c, hc, hbound⟩ := h.exists_local_expPatch_bound hρ hσ x ho M hr
  refine ⟨c / (N + 1 : ℝ≥0∞), ENNReal.div_pos hc.ne' (by finiteness), ?_⟩
  apply Eventually.frequently
  filter_upwards [hs, hB.filter_mono inf_le_left,
    (hy.eventually hbound).filter_mono inf_le_left] with i hi hb' hbound'
  apply ENNReal.div_le_of_le_mul'
  refine (hbound' (g i) rfl hi.1 hb' (hi.2.1.trans hn)).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.ofReal_le_coe.mpr hi.2.2).trans le_self_add

end MeasureTheory.HasVagueLimit
