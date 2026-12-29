/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Topology.Algebra.GroupAction.InvariantBasis

/-!
# Kuranishi's chart on a neighbourhood invariant under the stabilizer

Let `P` be a principal `G`-bundle over a connected compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P`.
The stabilizer `Z_Θ` of `Θ` in the gauge group acts linearly on the space `H^s(T*M ⊗ ad P)` of
one-forms of class `H^s`. If the curvature of `Θ` is central, Kuranishi's chart straightens the
connections near `Θ` with `d_Θ^* η = 0` and `d_Θ^* (F_{Θ + η} - F_Θ) = 0` onto the harmonic
one-forms, and it commutes with `Z_Θ`
(`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`). This file shows
that its domain can be taken invariant under `Z_Θ`. The chart then identifies the `Z_Θ`-orbits in
the thickening near `Θ`, and their stabilizers, with those of the linear action of `Z_Θ` on the
finite-dimensional space of harmonic one-forms.

## Main results

* `TauCeti.AssociatedBundle.exists_forall_gaugeAction_mk_eq`: the stabilizer of `Θ` acts on each
  fibre of an associated bundle through its values at one point of `P`.
* `TauCeti.AssociatedBundle.exists_forall_norm_sobolevGaugeTransform_le`: the stabilizer of `Θ` acts
  on `H^s(T*M ⊗ ad P)` by uniformly bounded operators.
* `TauCeti.AssociatedBundle.exists_isOpen_forall_sobolevGaugeTransform_mem_subset`: `0` has
  arbitrarily small open neighbourhoods in `H^s(T*M ⊗ ad P)` invariant under the stabilizer of `Θ`.
* `exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source`, in the namespace
  `TauCeti.AssociatedBundle`: Kuranishi's chart with invariant source and target.

## Implementation notes

The group `G` need not be compact and `Z_Θ` carries no topology here, so invariant neighbourhoods do
not come from a compactness argument. Instead, elements of `Z_Θ` are parallel, so in suitable frames
an element `u` acts on `ad P` through `Ad(u(x₀))`, for a fixed point `x₀` of `P`. Hence every linear
relation between the operators `Ad(u(x₀))` on `𝔤` holds between the actions of the `u` on
`H^s(T*M ⊗ ad P)`: the action of `u` is the image of `Ad(u(x₀))` under a fixed linear map from the
finite-dimensional space `End(𝔤)`. As the `Ad(u(x₀))` are isometries, the actions are bounded.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models for moduli spaces of connections).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module MulOpposite
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

section Parallel

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [PreconnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The stabilizer of a connection acts on the fibres through its values at one point.** Let `x₀`
be a point of the total space of `P`, over a connected base. In the frame `p` the gauge
transformations `u` with `Φ_u^* Θ = Θ` act on the fibre of `P ×_G F` by `v ↦ g⁻¹ u(x₀) g v`, for an
element `g` of `G` which does not depend on `u`: the holonomy of `Θ` from `x₀` to `p`. -/
theorem exists_forall_gaugeAction_mk_eq (hΘ : IsConnectionForm Θ) (x₀ : ManifoldTotalSpace G P)
    {b : B} (p : P b) :
    ∃ g : G, ∀ u ∈ gaugeStabilizer Θ, ∀ v : F, gaugeAction ℝ F b u (mk G p v) =
      mk G p (g⁻¹ • (u : ManifoldTotalSpace G P → G) x₀ • g • v) := by
  obtain ⟨γ, -, -, g, hg⟩ := hΘ.exists_op_smul_horizontalLift_eq x₀
    (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  refine ⟨g, fun u hu v ↦ ?_⟩
  rw [gaugeAction_mk, ← hg, apply_op_smul_of_mem_gaugeGroup u.property,
    hΘ.apply_horizontalLift_of_mem_gaugeStabilizer hu, mul_smul, mul_smul]

/-- A linear relation between the actions on `F` of the values at `x₀` of elements of the stabilizer
of `Θ` holds between their actions on each fibre of `P ×_G F`. -/
theorem linearCombination_gaugeAction_eq_zero (hΘ : IsConnectionForm Θ)
    (x₀ : ManifoldTotalSpace G P) {c : gaugeStabilizer Θ →₀ ℝ}
    (hc : ∀ v : F, Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ • v) c = 0)
    {b : B} (w : AssociatedBundle G P F b) :
    Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      gaugeAction ℝ F b (u : gaugeGroup G P IB IG) w) c = 0 := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  obtain ⟨v, rfl⟩ := (mkContinuousLinearEquiv ℝ G (F := F) p).surjective w
  obtain ⟨g, hg⟩ := exists_forall_gaugeAction_mk_eq (F := F) hΘ x₀ p
  have h := Finsupp.apply_linearCombination ℝ
    ((mkContinuousLinearEquiv ℝ G (F := F) p).toLinearMap ∘ₗ DistribSMul.toLinearMap ℝ F g⁻¹)
    (fun u : gaugeStabilizer Θ ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ • g • v) c
  rw [hc, map_zero] at h
  rw [h]
  congr 2
  ext u
  simp [hg u u.property]

end Parallel

section Bound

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
    (ContinuousLinearMap.continuous _) continuous_const (funext fun σ ↦ ?_))
  -- On a smooth one-form `σ` the combination is the pointwise one.
  have hσ : Finsupp.linearCombination ℝ (fun u : gaugeStabilizer Θ ↦
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).clmApply σ) c =
        0 := by
    refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
    have h := linearCombination_gaugeAction_eq_zero hΘ x₀ hc (σ x X)
    let ev : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] AdjointModule IG G,
        fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x⟯ →ₗ[ℝ]
          AdjointBundle IG G P x :=
      { toFun σ := σ x X, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine (Finsupp.apply_linearCombination ℝ ev _ c).trans (Eq.trans ?_ h)
    exact congrArg (Finsupp.linearCombination ℝ · c) (funext fun u ↦
      clmApply_gaugeActionOneForm_apply_apply (F := AdjointModule IG G)
        (u : gaugeGroup G P 𝓘(ℝ, E) IG) σ x X)
  let ev : (B.sobolevSpace s →L[ℝ] B.sobolevSpace s) →ₗ[ℝ] B.sobolevSpace s :=
    { toFun T := T (B.ofContMDiffSection s σ), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  refine (Finsupp.apply_linearCombination ℝ ev _ c).trans ?_
  refine Eq.trans ?_ ((congrArg (B.ofContMDiffSection s) hσ).trans (map_zero _))
  rw [Finsupp.apply_linearCombination]
  exact congrArg (Finsupp.linearCombination ℝ · c) (funext fun u ↦
    B.sobolevMapCLM_ofContMDiffSection B _ σ)

/-- A family of operators on `X` whose linear relations include those of a bounded family of vectors
of a finite-dimensional space is bounded. -/
private theorem exists_forall_norm_apply_le_mul {ι V X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ι → V} {T : ι → X →L[ℝ] X} (hf : ∀ i, ‖f i‖ ≤ 1)
    (h : LinearMap.ker (Finsupp.linearCombination ℝ f) ≤
      LinearMap.ker (Finsupp.linearCombination ℝ T)) : ∃ C, ∀ i x, ‖T i x‖ ≤ C * ‖x‖ := by
  have : FiniteDimensional ℝ (Submodule.map (Finsupp.linearCombination ℝ f) ⊤) :=
    FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨C, hC⟩ := LinearMap.exists_norm_le_mul_norm_of_inf_ker_le
    (Finsupp.linearCombination ℝ T) (S := ⊤) (inf_le_right.trans h)
  refine ⟨|C|, fun i ↦ (T i).le_of_opNorm_le ?_⟩
  have hi := hC (Finsupp.single i 1) Submodule.mem_top
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg C) (hf i)))

/-- Let a group act on a normed space by homeomorphisms with `‖g x‖ ≤ C ‖x‖`. Then `0` has
arbitrarily small invariant open neighbourhoods. -/
private theorem exists_isOpen_forall_mem_subset_of_norm_le {Γ X : Type*} [Group Γ]
    [SeminormedAddCommGroup X] (ρ : Γ →* (X ≃ₜ X)) {C : ℝ} (hC : ∀ g x, ‖ρ g x‖ ≤ C * ‖x‖)
    {U : Set X} (hU : U ∈ 𝓝 0) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧ (∀ g, ∀ x ∈ W, ρ g x ∈ W) ∧ W ⊆ U := by
  let _ : MulAction Γ X := MulAction.compHom X ρ
  have : ContinuousConstSMul Γ X := ⟨fun g ↦ (ρ g).continuous⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hlim : Filter.Tendsto (fun x : X ↦ C * ‖x‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' _ _ (by simp)
  refine exists_isOpen_forall_smul_mem_subset_of_eventually (G := Γ) ?_
  filter_upwards [hlim.eventually_lt_const hr] with x hx g
  exact hrU (mem_ball_zero_iff.2 ((hC g x).trans_lt hx))

/-- **The stabilizer of a connection acts on `H^s` by uniformly bounded operators**, over a
connected base and for an `Ad`-invariant norm on the Lie algebra. -/
theorem exists_forall_norm_sobolevGaugeTransform_le [IsIsometricSMul G (AdjointModule IG G)] :
    ∃ C, ∀ u ∈ gaugeStabilizer Θ, ∀ a, ‖sobolevGaugeTransform hΘ B s u a‖ ≤ C * ‖a‖ := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with _ | ⟨⟨x₀⟩⟩
  · refine ⟨1, fun u _ a ↦ ?_⟩
    rw [show u = 1 from Subtype.ext (funext isEmptyElim), sobolevGaugeTransform_one, one_mul]
  let ρ (g : G) : AdjointModule IG G →L[ℝ] AdjointModule IG G :=
    (DistribSMul.toLinearMap ℝ (AdjointModule IG G) g).toContinuousLinearMap
  have hρ (g : G) : ‖ρ g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [ρ] using (dist_smul g v 0).le
  obtain ⟨C, hC⟩ := exists_forall_norm_apply_le_mul
    (f := fun u : gaugeStabilizer Θ ↦
      ρ (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀))
    (T := fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s)
    (fun _ ↦ hρ _)
    fun c hc ↦ linearCombination_sobolevMapCLM_gaugeActionOneForm_eq_zero hΘ B s x₀ fun v ↦ by
      let ev : (AdjointModule IG G →L[ℝ] AdjointModule IG G) →ₗ[ℝ] AdjointModule IG G :=
        { toFun T := T v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (Finsupp.apply_linearCombination ℝ ev _ c).symm.trans (congrArg ev hc)
  refine ⟨C, fun u hu a ↦ ?_⟩
  rw [sobolevGaugeTransform_eq_sobolevMapCLM hΘ B s hu]
  exact hC ⟨u, hu⟩ a

/-- **Invariant neighbourhoods of a connection.** Every neighbourhood of `0` in `H^s(T*M ⊗ ad P)`
contains an open neighbourhood of `0` invariant under the stabilizer of `Θ`. -/
theorem exists_isOpen_forall_sobolevGaugeTransform_mem_subset
    [IsIsometricSMul G (AdjointModule IG G)] {U : Set (B.sobolevSpace s)} (hU : U ∈ 𝓝 0) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ W, sobolevGaugeTransform hΘ B s u a ∈ W) ∧ W ⊆ U := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sobolevGaugeTransform_le hΘ B s
  obtain ⟨W, hWo, hW0, hW, hWU⟩ := exists_isOpen_forall_mem_subset_of_norm_le
    ((sobolevGaugeHomeomorph hΘ B s).comp (gaugeStabilizer Θ).subtype)
    (fun u a ↦ by simpa using hC u u.property a) hU
  exact ⟨W, hWo, hW0, fun u hu a ha ↦ by simpa using hW ⟨u, hu⟩ a ha, hWU⟩

end Bound

section Chart

open SmoothBundleForm

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

variable (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

variable [PreconnectedSpace M]

include hβ in
/-- **Kuranishi's chart on an invariant neighbourhood.** Let `Θ` be a connection form with central
curvature on a principal `G`-bundle `P` over a connected compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra, and let `dim M < 2 s`. Kuranishi's chart `φ` of
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`, which straightens
the thickening of the connections with curvature `F_Θ` onto the harmonic one-forms and commutes with
the stabilizer of `Θ` in the gauge group, can be chosen with source and target invariant under this
stabilizer. -/
theorem exists_openPartialHomeomorph_forall_sobolevGaugeTransform_mem_source
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ φ.source, sobolevGaugeTransform hΘ B s u a ∈ φ.source) ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a ∈ φ.target, sobolevGaugeTransform hΘ B s u a ∈ φ.target) ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ a, φ (sobolevGaugeTransform hΘ B s u a) =
        sobolevGaugeTransform hΘ B s u (φ a)) ∧
      φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφu, hφk⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hcentral B hs
  obtain ⟨W, hWo, hW0, hW, hWφ⟩ := exists_isOpen_forall_sobolevGaugeTransform_mem_subset hΘ B s
    (φ.open_source.mem_nhds h0)
  have hsource : (φ.restrOpen W hWo).source = W := by
    rw [φ.restrOpen_source W hWo, Set.inter_eq_right.2 hWφ]
  refine ⟨φ.restrOpen W hWo, by rwa [hsource], hφ0, hφ', hφ, hφs.mono fun _ hb ↦ hb.1,
    by rwa [hsource], fun u hu b hb ↦ ?_, hφu, hφk⟩
  -- The target is the image of the invariant source.
  rw [← OpenPartialHomeomorph.image_source_eq_target, hsource] at hb ⊢
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨_, hW u hu a ha, hφu u hu a⟩

end Chart

end TauCeti.AssociatedBundle
