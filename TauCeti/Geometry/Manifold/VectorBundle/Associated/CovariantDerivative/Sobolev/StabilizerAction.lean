/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Velocity
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SmoothAction
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieAlgebra
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge.Stabilizer
import TauCeti.Topology.Algebra.GroupAction.InvariantBasis

/-!
# The stabilizer of a connection acting on the connections of class `H^s`

Let `P` be a principal `G`-bundle over a connected compact manifold `M`, with an `Ad`-invariant norm
on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P`. The stabilizer `Z_Θ` of `Θ`
in the gauge group acts linearly on the space `H^s(T*M ⊗ ad P)` of one-forms of class `H^s`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer`). This
file defines this representation and shows that it acts by uniformly bounded operators, so that `0`
has arbitrarily small open neighbourhoods invariant under `Z_Θ`.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevStabilizerRepresentation`: the representation of the stabilizer
  of `Θ` on `H^s(T*M ⊗ ad P)`.

## Main results

* `TauCeti.AssociatedBundle.exists_forall_norm_sobolevGaugeTransform_le`: the stabilizer of `Θ` acts
  on `H^s(T*M ⊗ ad P)` by uniformly bounded operators.
* `TauCeti.AssociatedBundle.exists_isOpen_forall_sobolevGaugeTransform_mem_subset`: `0` has
  arbitrarily small open neighbourhoods in `H^s(T*M ⊗ ad P)` invariant under the stabilizer of `Θ`.
* `TauCeti.AssociatedBundle.isBounded_range_sobolevStabilizerRepresentation`: the operators of the
  representation form a bounded set.
* `TauCeti.AssociatedBundle.exists_hasDerivAt_sobolevStabilizerRepresentation`: a parallel section
  `ξ` of `ad(P)` is the generator of a curve in the stabilizer whose velocity on `H^s` is the
  infinitesimal action of `ξ`.

## Implementation notes

The group `G` need not be compact and `Z_Θ` carries no topology here, so invariant neighbourhoods do
not come from a compactness argument. Instead, elements of `Z_Θ` are parallel, so in suitable frames
an element `u` acts on `ad P` through `Ad(u(x₀))`, for a fixed point `x₀` of `P`
(`TauCeti.AssociatedBundle.exists_forall_gaugeAction_mk_eq`). Hence every linear relation between
the operators `Ad(u(x₀))` on `𝔤` holds between the actions of the `u` on `H^s(T*M ⊗ ad P)`: the
action of `u` is the image of `Ad(u(x₀))` under a fixed linear map from the finite-dimensional space
`End(𝔤)`. As the `Ad(u(x₀))` are isometries, the actions are bounded
(`TauCeti.exists_forall_norm_apply_le_mul_of_ker_linearCombination_le`).

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {κ : Type*} [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) (s : ℝ)

omit [PreconnectedSpace M] in
/-- The representation of the stabilizer `Z_Θ` of a connection form `Θ` on the `ad(P)`-valued
one-forms of class `H^s`, the tangent vectors at `Θ` to the connections of class `H^s`. An element
`u` acts by `TauCeti.AssociatedBundle.sobolevGaugeTransform`, the gauge action on connections in the
coordinate `a ↦ Θ + a`, which is linear for `u ∈ Z_Θ`. -/
def sobolevStabilizerRepresentation :
    ContRepresentation ℝ (gaugeStabilizer Θ) (B.sobolevSpace s) :=
  .ofMonoidHom
    { toFun u := B.sobolevMapCLM B
        (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s
      map_one' := ContinuousLinearMap.ext fun a ↦ by
        rw [← sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s (one_mem _)]
        exact sobolevGaugeTransform_one hΘ B s a
      map_mul' u v := ContinuousLinearMap.ext fun a ↦ by
        rw [mul_apply_eq_comp]
        iterate 3 rw [← sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s
          (Subtype.property _)]
        exact sobolevGaugeTransform_mul hΘ B s u v a }

omit [PreconnectedSpace M] in
@[simp]
theorem sobolevStabilizerRepresentation_apply (u : gaugeStabilizer Θ) (a : B.sobolevSpace s) :
    sobolevStabilizerRepresentation hΘ B s u a = sobolevGaugeTransform hΘ B s u a :=
  (sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s u.property a).symm

include hΘ in
/-- A linear relation between the operators `Ad(u(x₀))`, for `u` in the stabilizer of `Θ`, holds
between the actions of the `u` on `ad(P)`-valued one-forms of class `H^s`. -/
private theorem linearCombination_sobolevMapCLM_gaugeActionOneForm_eq_zero
    (x₀ : ManifoldTotalSpace G P) {c : gaugeStabilizer Θ →₀ ℝ}
    (hc : ∀ v : AdjointModule IG G, Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      ((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀ • v) c = 0) :
    Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s) c =
        0 := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  refine DFunLike.coe_injective ((B.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun σ ↦ ?_))
  -- On a smooth one-form `σ` the combination is the pointwise one.
  have hσ : Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).clmApply σ) c =
        0 := by
    refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
    have h := Finsupp.apply_linearCombination ℝ
      ((ContinuousLinearMap.applyₗ _ (RingHom.id ℝ) X).toLinearMap ∘ₗ
        ContMDiffSection.evalLinearMap 𝓘(ℝ, E) (E →L[ℝ] AdjointModule IG G) ∞ _ x)
      (fun u : gaugeStabilizer Θ ↦
        (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).clmApply σ) c
    simp only [LinearMap.coe_comp, Function.comp_def, ContMDiffSection.evalLinearMap_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.applyₗ_apply_apply,
      clmApply_gaugeActionOneForm_apply_apply] at h
    rw [h, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply]
    exact linearCombination_gaugeAction_eq_zero hΘ x₀ hc (σ x X)
  have h := Finsupp.apply_linearCombination ℝ
    (ContinuousLinearMap.apply ℝ _ (B.ofContMDiffSection s σ)).toLinearMap
    (fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s) c
  have h' := Finsupp.apply_linearCombination ℝ (B.ofContMDiffSection s)
    (fun u : gaugeStabilizer Θ ↦
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).clmApply σ) c
  rw [hσ, map_zero] at h'
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply, Function.comp_def,
    SquareChartPartition.sobolevMapCLM_contMDiff_ofContMDiffSection] at h h'
  rw [Function.comp_apply, Function.comp_apply, zero_apply, h, ← h']

/-- **The stabilizer of a connection acts on `H^s` by uniformly bounded operators**, over a
connected base and for an `Ad`-invariant norm on the Lie algebra. -/
theorem exists_forall_norm_sobolevGaugeTransform_le [IsIsometricSMul G (AdjointModule IG G)] :
    ∃ C, ∀ u ∈ gaugeStabilizer Θ, ∀ a, ‖sobolevGaugeTransform hΘ B s u a‖ ≤ C * ‖a‖ := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with _ | ⟨⟨x₀⟩⟩
  · refine ⟨1, fun u _ a ↦ ?_⟩
    rw [show u = 1 from Subtype.ext (funext isEmptyElim), sobolevGaugeTransform_one, one_mul]
  let ρ (g : G) : AdjointModule IG G →L[ℝ] AdjointModule IG G :=
    (ContinuousLinearEquiv.smulLeft g : AdjointModule IG G ≃L[ℝ] AdjointModule IG G)
  have hρ (g : G) : ‖ρ g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [ρ] using (dist_smul g v 0).le
  obtain ⟨C, hC⟩ := exists_forall_norm_apply_le_mul_of_ker_linearCombination_le
    (f := fun u : gaugeStabilizer Θ ↦
      ρ (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀))
    (T := fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s)
    fun c hc ↦ linearCombination_sobolevMapCLM_gaugeActionOneForm_eq_zero hΘ B s x₀ fun v ↦ by
      have h := Finsupp.apply_linearCombination ℝ (ContinuousLinearMap.apply ℝ _ v).toLinearMap
        (fun u : gaugeStabilizer Θ ↦
          ρ (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀)) c
      rw [LinearMap.mem_ker.1 hc, map_zero] at h
      simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply, Function.comp_def,
        ρ, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply] using h.symm
  -- As the `ρ g` have norm at most one, `|C|` bounds every action.
  refine ⟨|C|, fun u hu a ↦ ?_⟩
  rw [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu]
  refine (hC ⟨u, hu⟩ a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg C) (hρ _))

/-- The operators of the representation of the stabilizer of a connection on `H^s` form a bounded
set, over a connected base and for an `Ad`-invariant norm on the Lie algebra. -/
theorem isBounded_range_sobolevStabilizerRepresentation [IsIsometricSMul G (AdjointModule IG G)] :
    Bornology.IsBounded (Set.range (sobolevStabilizerRepresentation hΘ B s)) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sobolevGaugeTransform_le hΘ B s
  refine (isBounded_iff_forall_norm_le (E := B.sobolevSpace s →L[ℝ] B.sobolevSpace s)).2
    ⟨max C 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun a ↦ ?_
  rw [sobolevStabilizerRepresentation_apply]
  exact (hC u u.property a).trans (by gcongr; exact le_max_left C 0)

/-- **Invariant neighbourhoods of a connection.** Every neighbourhood of `0` in `H^s(T*M ⊗ ad P)`
contains an open neighbourhood of `0` invariant under the stabilizer of `Θ`. -/
theorem exists_isOpen_forall_sobolevGaugeTransform_mem_subset
    [IsIsometricSMul G (AdjointModule IG G)] {U : Set (B.sobolevSpace s)} (hU : U ∈ 𝓝 0) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ W, sobolevGaugeTransform hΘ B s u a ∈ W) ∧ W ⊆ U := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sobolevGaugeTransform_le hΘ B s
  -- The stabilizer acts on `H^s` by homeomorphisms.
  let _ : MulAction (gaugeStabilizer Θ) (B.sobolevSpace s) :=
    MulAction.compHom _ ((sobolevGaugeHomeomorph hΘ B s).comp (gaugeStabilizer Θ).subtype)
  have hsmul (u : gaugeStabilizer Θ) (a : B.sobolevSpace s) :
      u • a = sobolevGaugeTransform hΘ B s u a := by
    rw [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Homeomorph.smul_def, sobolevGaugeHomeomorph_apply]
  have : ContinuousConstSMul (gaugeStabilizer Θ) (B.sobolevSpace s) :=
    ⟨fun u ↦ by simpa only [funext (hsmul u)] using continuous_sobolevGaugeTransform hΘ B s u⟩
  obtain ⟨W, hWo, hW0, hW, hWU⟩ := exists_isOpen_forall_smul_mem_subset_of_norm_smul_le
    (fun u a ↦ (hsmul u a).symm ▸ hC u u.property a) hU
  exact ⟨W, hWo, hW0, fun u hu a ha ↦ hsmul ⟨u, hu⟩ a ▸ hW ⟨u, hu⟩ a ha, hWU⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [PreconnectedSpace M] in
/-- **The infinitesimal action of the stabilizer on `H^s`.** Let `ξ` be a parallel section of
`ad(P)`, an element of the Lie algebra of the stabilizer of `Θ`, and let `dim M < 2 s`. There is a
curve in the stabilizer, with the value `1` at `0`, namely `t ↦ exp(t ξ)`, whose action on every
smooth one-form has the velocity `a ↦ -[a, ξ]` at `0`. -/
theorem exists_hasDerivAt_sobolevStabilizerRepresentation [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {s : ℝ}
    (hs : finrank ℝ E < 2 * s) {ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0}
    (hξ : adCovariantDeriv hβ hΘ ξ = 0) :
    ∃ c : ℝ → gaugeStabilizer Θ, c 0 = 1 ∧ ∀ η : adTensorialForms G P 𝓘(ℝ, E) IG 1,
      HasDerivAt (fun t ↦ sobolevStabilizerRepresentation hΘ B s (c t)
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)))
        (sobolevInfinitesimalAction B hs ξ
          (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))) 0 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hξ' (t : ℝ) : adCovariantDeriv hβ hΘ (t • -ξ) = 0 := by
    rw [LinearMap.map_smul, LinearMap.map_neg, hξ, neg_zero, smul_zero]
  -- `Φ_{exp ζ}^*` is the action of `(exp ζ)⁻¹`, so the curve is `t ↦ (exp (-t ξ))⁻¹`.
  let c (t : ℝ) : gaugeStabilizer Θ :=
    ⟨_, inv_mem (hΘ.mulInvariantExp_mem_gaugeStabilizer hβ (hξ' t))⟩
  have hc (t : ℝ) (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
      gaugeTransform hΘ (c t) η = expGaugeTransform hΘ (t • -ξ) η := by
    refine Subtype.ext (add_left_cancel (a := Θ) ?_)
    rw [add_coe_expGaugeTransform_eq_inv_smul, coe_gaugeTransform, add_sub_cancel]
  refine ⟨c, ?_, fun η ↦ ?_⟩
  · refine Subtype.ext (inv_eq_one.2 (Subtype.ext (funext fun y ↦ ?_)))
    have h0 : ((0 : ℝ) • -ξ).val.val y 0 = 0 := by
      rw [zero_smul, ZeroMemClass.coe_zero, SmoothBundleForm.val_zero_apply]
    exact (congrArg (mulInvariantExp (I := IG) (G := G)) h0).trans mulInvariantExp_zero
  · simp only [sobolevStabilizerRepresentation_apply, sobolevGaugeTransform_ofContMDiffSection, hc]
    rw [sobolevInfinitesimalAction_ofContMDiffSection_of_parallel hβ hΘ B hs hξ,
      ← LinearMap.map_neg]
    exact hasDerivAt_ofContMDiffSection_expGaugeTransform_smul hβ hΘ B hs (-ξ) η

end TauCeti.AssociatedBundle
