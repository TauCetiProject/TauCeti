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
public import TauCeti.MeasureTheory.Measure.Vague.LinearTangent
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Tangent spaces from vague limits of orbit measures

Suppose the representation induces the topology of the group.
Let the measures have a regular vague limit on a locally compact space.
If each limiting direction comes from symmetries along a frequent set of indices,
it is tangent to the connected stabilizer of the limit measure.

Suppose also that the representation is an embedding and the frames and base points
converge. In addition to the translation symmetries, fix a compact parameter set.
Assume that the masses of the corresponding patches have a uniform positive lower
bound on a frequent set of indices.
Then the orbit of the limiting point under the connected stabilizer of the limit
measure has positive mass.

For the rank conclusion, suppose the action space is Hausdorff, the representation
is a closed embedding and the point stabilizer in the connected group is discrete.
Assume the mass bound holds for every positive radius. The bound can depend on
the radius and is uniform over the corresponding frequent set. Then the range of
the limiting frame is the full tangent space of the connected group.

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

section

variable [MeasurableSpace X] [LocallyCompactSpace X]
  {μ : ι → Measure X} {ν : Measure X} [ν.OuterRegular]

/-- Suppose the frames and base points converge and the frames eventually take tangent
values on a compact parameter set. A frequent lower bound on the patch masses also
bounds the mass of the limiting patch from below. -/
theorem le_measure_expPatch {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → E →L[ℝ] R} {B : E →L[ℝ] R}
    (hv : HasVagueLimit μ l ν) (hρ : IsInducing ρ)
    (ht : Tendsto F l (𝓝 B)) (hy : Tendsto y l (𝓝 x)) {A : Set E} (ha : IsCompact A)
    (hm : ∀ᶠ i in l, ∀ z ∈ A, F i z ∈ linearTangent ρ ⊤)
    {c : ℝ≥0∞} (hl : ∃ᶠ i in l, c ≤ μ i (ρ.expPatch (F i) (y i) A)) :
    c ≤ ν (ρ.expPatch B x A) := by
  have := hl.neBot
  have hb (z) (hz : z ∈ A) : B z ∈ linearTangent ρ ⊤ :=
    (linearTangent ρ ⊤).isClosed_of_finiteDimensional.mem_of_tendsto (ht.eval_const z)
      (hm.mono fun _ hi ↦ hi z hz)
  have hcmp : IsCompact (ρ.expPatch B x A) :=
    hρ.isCompact_expPatch B.continuous.continuousOn hb ha
  refine (le_limsup_of_frequently_le hl).trans (hv.limsup_measure_le_of_eventually_subset hcmp ?_)
  exact fun _ ho hs ↦ hρ.eventually_expPatch_subset ht hy hm ha ho hs

end

variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  {μ : ι → Measure X} {ν : Measure X} [ν.Regular] [IsTopologicalGroup G]

/-- Suppose the representation is an embedding and the frames and base points converge.
Assume the translations in each direction frequently preserve the measures.
Fix a compact parameter set. If the patch masses have a uniform positive lower bound
on a frequent set of indices, the orbit under the connected stabilizer has positive mass. -/
theorem measure_orbit_pos
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → E →L[ℝ] R} {B : E →L[ℝ] R}
    (hv : HasVagueLimit μ l ν) (hρ : IsEmbedding ρ)
    (ht : Tendsto F l (𝓝 B)) (hy : Tendsto y l (𝓝 x))
    (hm : ∀ᶠ i in l, ∀ z, F i z ∈ linearTangent ρ ⊤)
    (hp : ∀ z, ∃ᶠ i in l, MeasurePreserving (linearExp ρ (F i z) • ·) (μ i) (μ i))
    {A : Set E} (ha : IsCompact A) {c : ℝ≥0∞} (hc : 0 < c)
    (hl : ∃ᶠ i in l, c ≤ μ i (ρ.expPatch (F i) (y i) A)) :
    0 < ν (orbit (ν.connectedSMulStabilizer G) x) := by
  have hsub : ρ.expPatch B x A ⊆ orbit (ν.connectedSMulStabilizer G) x :=
    hρ.injective.expPatch_subset_orbit fun z _ ↦
      hv.mem_linearTangent (F := fun i ↦ F i) (B := B) hρ.isInducing (fun w ↦ ht.eval_const w)
        (fun w ↦ hm.mono fun _ hi ↦ hi w) hp z
  exact (hc.trans_le (hv.le_measure_expPatch hρ.isInducing ht hy ha
    (hm.mono fun _ hi z _ ↦ hi z) hl)).trans_le (measure_mono hsub)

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
    hv.mem_linearTangent (F := fun i ↦ F i) (B := B) hρ.isInducing (fun w ↦ ht.eval_const w)
      (fun w ↦ hm.mono fun _ hi ↦ hi w) hp z
  have hpos (r : ℝ) (hr : 0 < r) : 0 < ν (ρ.expPatch B x (closedBall 0 r)) := by
    obtain ⟨c, hc, hbound⟩ := hl r hr
    exact hc.trans_le (hv.le_measure_expPatch hρ.isInducing ht hy (isCompact_closedBall _ _)
      (hm.mono fun _ hi z _ ↦ hi z) hbound)
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have horb : IsSigmaCompact (orbit H x) :=
    (continuous_id.smul continuous_const).isSigmaCompact_orbit
  have : SigmaFinite (ν.restrict (orbit H x)) := horb.sigmaFinite_restrict
  obtain ⟨c, hc, hbound⟩ := hl 1 one_pos
  exact ⟨hv.measure_orbit_pos hρ.isEmbedding ht hy hm hp (isCompact_closedBall (0 : E) 1) hc hbound,
    hρ.range_eq_linearTangent_of_expPatch_pos (μ := ν) (x := x) hH hb hpos⟩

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
      ‖Q i‖ ≤ N ∧ |(ρ.frameChange D.toLinearMap (g i) (Q i).toLinearMap).det| ≤ N) :
    0 < ν (orbit (ν.connectedSMulStabilizer G) x) ∧
      LinearMap.range B.toLinearMap = linearTangent ρ (ν.connectedSMulStabilizer G) := by
  have : DiscreteTopology (stabilizer (ν.connectedSMulStabilizer G) x) := by
    rw [← stabilizer_subgroupOf]
    infer_instance
  let S := {i | IsTangentFrame ρ (H.map (MulAut.conj (g i)).toMonoidHom) (F i) (Q i) ∧
    ‖Q i‖ ≤ N ∧ |(ρ.frameChange D.toLinearMap (g i) (Q i).toLinearMap).det| ≤ N}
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
