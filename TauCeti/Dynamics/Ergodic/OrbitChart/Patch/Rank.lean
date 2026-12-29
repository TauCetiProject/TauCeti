/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.OrbitPatch
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.Dynamics.Ergodic.OrbitChart.UniformBounds
import TauCeti.Topology.Algebra.GroupAction.Covering

/-!
# Dimension from positive chart mass

Fix a closed linear embedding. Suppose the acting subgroup is closed and the
stabilizer in this subgroup is discrete.
If an s-finite invariant measure gives positive mass to arbitrarily
small pieces of the exponential image of a subspace, then the subspace
is the whole tangent space of the acting subgroup.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory MulAction
open scoped NNReal ENNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti

namespace Subgroup

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : E →L[ℝ] R}
  [TopologicalSpace G]

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [SFinite μ] [MeasurableConstSMul H X] [SMulInvariantMeasure H X μ]
  (hρ : IsClosedEmbedding ρ) {x : X}

include hρ in
private theorem range_eq_top_of_expPatch_pos {m : ℕ} {D : (Fin m → ℝ) →L[ℝ] R}
    {Q : R →L[ℝ] (Fin m → ℝ)} (h : IsTangentFrame ρ H D Q)
    [DiscreteTopology (stabilizer H x)]
    (T : E →L[ℝ] (Fin m → ℝ))
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (ρ.expPatch D x (T '' closedBall 0 r))) :
    LinearMap.range T.toLinearMap = ⊤ := by
  have := hρ.isInducing.isTopologicalGroup ρ
  obtain ⟨W, hw, hi⟩ := isLocallyInjective_iff_nhds.mp
    (TauCeti.isLocallyInjective_smul_const (y := x)) (1 : H)
  rw [nhds_subtype] at hw
  obtain ⟨V, hv, hV⟩ := Filter.mem_comap.mp hw
  let N := max 1 (max ‖D‖₊ ‖Q‖₊)
  have hn : 1 ≤ N := le_max_left ..
  obtain ⟨r, K, hr, -, hK⟩ := exists_uniform_chart_bounds (k := m) hρ hv hn
  obtain ⟨⟨p, hc⟩, hmv, hiv⟩ := hK h (by simp [N]) (by simp [N]) r hr le_rfl
  have hcont := TauCeti.continuous_linearExp hρ.isInducing D.continuous h.mem
  have hw (z) (hz : z ∈ closedBall 0 (K * (K * r))) :
      (⟨_, h.linearExp_mem hρ.injective z⟩ : H) ∈ W := hV (hmv hz)
  have hi' : InjOn (fun z ↦ linearExp ρ (D z) • x) (closedBall 0 (K * (K * r))) :=
    fun z hz w hw' he ↦ hiv hz hw' (congrArg Subtype.val (hi (hw z hz) (hw w hw') he))
  have ht : T ⁻¹' closedBall 0 r ∈ 𝓝 0 :=
    T.continuous.continuousAt
      (by rw [map_zero]; exact closedBall_mem_nhds _ hr)
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hμ (z) : MeasurePreserving (linearExp ρ (D z) • ·) μ μ :=
    measurePreserving_smul (⟨_, h.linearExp_mem hρ.injective z⟩ : H) μ
  have hu := hc.measure_image_mul_volume_closedBall_le
    ((hcont.comp continuous_fst).smul continuous_snd) hμ hi'
    (image_subset_iff.mpr hs')
  by_contra hh
  have hz : volume (T '' closedBall 0 s) = 0 :=
    measure_mono_null (image_subset_range T _) (volume.addHaar_submodule _ hh)
  rw [hz, mul_zero, zero_mul, nonpos_iff_eq_zero] at hu
  simp only [MonoidHom.expPatch_def] at hp
  exact (mul_ne_zero (hp s hs).ne'
    (volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ hr)).ne') hu

include hρ in
/-- For a closed linear embedding, a closed subgroup and a discrete stabilizer in it,
a tangent subspace whose small exponential patches have positive
mass for an invariant s-finite measure equals the whole tangent space. -/
theorem _root_.Topology.IsClosedEmbedding.range_eq_linearTangent_of_expPatch_pos
    [DiscreteTopology (stabilizer H x)] (hH : IsClosed (H : Set G))
    (hb : ∀ z, B z ∈ linearTangent ρ H)
    (hp : ∀ r : ℝ, 0 < r → 0 < μ (ρ.expPatch B x (closedBall 0 r))) :
    LinearMap.range B.toLinearMap = linearTangent ρ H := by
  obtain ⟨D, Q, h⟩ := TauCeti.exists_isTangentFrame (ρ := ρ) hH rfl
  let T := Q.comp B
  have he (z : E) : D (T z) = B z := h.right_inv (hb z)
  have hr : LinearMap.range T.toLinearMap = ⊤ := by
    apply range_eq_top_of_expPatch_pos (μ := μ) (x := x) hρ h T
    intro r hr
    simpa only [MonoidHom.expPatch_def, image_image, he] using hp r hr
  have he' : D.toLinearMap ∘ₗ T.toLinearMap = B.toLinearMap := LinearMap.ext he
  rw [← he', LinearMap.range_comp_of_range_eq_top _ hr, h.range_eq]

end Subgroup
