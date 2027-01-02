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
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Gauge.Stabilizer
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The stabilizer of a connection acting on the connections of class `H^s`

Let `P` be a principal `G`-bundle over a connected compact manifold `M`, with an `Ad`-invariant norm
on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P`. The stabilizer `Z_Θ` of `Θ`
in the gauge group acts linearly on the space `H^s(T*M ⊗ ad P)` of one-forms of class `H^s`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer`). This
file defines this representation and shows that it acts by uniformly bounded operators, so that `0`
has arbitrarily small open neighbourhoods invariant under `Z_Θ`, and that, without any assumption on
the norm of `𝔤`, the operator of `u ∈ Z_Θ` depends smoothly on the value `u(x₀)` at a point `x₀` of
`P`.

## Main definitions

* `TauCeti.AssociatedBundle.sobolevStabilizerRepresentation`: the representation of the stabilizer
  of `Θ` on `H^s(T*M ⊗ ad P)`.

## Main results

* `TauCeti.AssociatedBundle.ker_linearCombination_adjointContinuousLinearMap_le_sobolevMapCLM`:
  every linear relation between the operators `Ad(u(x₀))` holds between the actions of the `u` on
  `H^s(T*M ⊗ ad P)`.
* `TauCeti.AssociatedBundle.exists_forall_apply_adjointContinuousLinearMap_eq_sobolevMapCLM`: the
  operator of `u` on `H^s(T*M ⊗ ad P)` is a fixed linear image of `Ad(u(x₀))`.
* `TauCeti.AssociatedBundle.contMDiff_sobolevMapCLM_gaugeActionOneForm`: the operators depend
  smoothly on `u(x₀)`, in the operator norm.
* `TauCeti.AssociatedBundle.exists_forall_norm_sobolevGaugeTransform_le`: the stabilizer of `Θ` acts
  on `H^s(T*M ⊗ ad P)` by uniformly bounded operators.
* `TauCeti.AssociatedBundle.exists_isOpen_forall_sobolevGaugeTransform_mem_subset`: `0` has
  arbitrarily small open neighbourhoods in `H^s(T*M ⊗ ad P)` invariant under the stabilizer of `Θ`.
* `TauCeti.AssociatedBundle.isBounded_range_sobolevStabilizerRepresentation`: the operators of the
  representation form a bounded set.
* `hasDerivAt_sobolevGaugeTransform_mulInvariantExp_ofContMDiffSection_of_parallel`, in the
  namespace `TauCeti.AssociatedBundle`: for a parallel section `ξ` of `ad(P)`, the action of
  `exp(t ξ)` on each smooth one-form has the velocity `sobolevInfinitesimalAction ξ`, that is,
  `a ↦ -[a, ξ]`, at `t = 0`.

## Implementation notes

The group `G` need not be compact and `Z_Θ` carries no topology here, so invariant neighbourhoods do
not come from a compactness argument. Instead, elements of `Z_Θ` are parallel, so in suitable frames
an element `u` acts on `ad P` through `Ad(u(x₀))`, for a fixed point `x₀` of `P`
(`TauCeti.AssociatedBundle.exists_forall_gaugeAction_mk_eq`). Hence every linear relation between
the operators `Ad(u(x₀))` on `𝔤` holds between the actions of the `u` on `H^s(T*M ⊗ ad P)`: the
action of `u` is the image of `Ad(u(x₀))` under a fixed linear map from the finite-dimensional space
`End(𝔤)`
(`TauCeti.AssociatedBundle.ker_linearCombination_adjointContinuousLinearMap_le_sobolevMapCLM`). As
the `Ad(u(x₀))` are isometries, the actions are bounded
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

include hΘ in
/-- **Linear relations between the operators `Ad(u(x₀))` hold on `H^s`.** Every linear relation
between the adjoint operators `Ad(u(x₀))` on the Lie algebra, for `u` in the stabilizer of `Θ` and a
point `x₀` of `P`, holds between the operators by which the `u` act on `ad(P)`-valued one-forms of
class `H^s`. -/
theorem ker_linearCombination_adjointContinuousLinearMap_le_sobolevMapCLM
    (x₀ : ManifoldTotalSpace G P) :
    LinearMap.ker (Finsupp.linearCombination ℝ fun u : gaugeStabilizer Θ ↦
        -- `GroupLieAlgebra IG G` is the model space `EG`; the ascription gives the operators the
        -- operator norm of `EG`.
        show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG)
          (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀)) ≤
      LinearMap.ker (Finsupp.linearCombination ℝ fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
        (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s) := by
  intro c hc
  refine linearCombination_sobolevMapCLM_gaugeActionOneForm_eq_zero hΘ B s x₀ fun v ↦ ?_
  obtain ⟨v, rfl⟩ := AdjointModule.of.surjective v
  -- Evaluate the relation between the operators `Ad(u(x₀))` at `v`, in the adjoint module.
  let ev : (EG →L[ℝ] EG) →ₗ[ℝ] AdjointModule IG G :=
    (AdjointModule.of (I := IG) (G := G)).toLinearEquiv.toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℝ EG (E' := EG) v).toLinearMap
  have hev (g : G) : ev (Lie.adjointContinuousLinearMap (I := IG) g) = g • AdjointModule.of v :=
    -- `ev` applies the operator at `v` and reads the value through `AdjointModule.of`; the rewrite
    -- lemmas for `LinearMap.comp` and `ContinuousLinearMap.apply` do not fire here, since `Ad(g)`
    -- acts on `GroupLieAlgebra IG G` while `ev` takes operators of `EG`.
    (AdjointModule.smul_of g v).symm
  have h := Finsupp.apply_linearCombination ℝ ev (fun u : gaugeStabilizer Θ ↦
    show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG)
      (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀)) c
  rw [LinearMap.mem_ker.1 hc, map_zero] at h
  exact (congrArg (fun F ↦ Finsupp.linearCombination ℝ F c) (funext fun u ↦ (hev _).symm)).trans
    h.symm

include hΘ in
/-- **The action of the stabilizer on `H^s` is a linear image of the adjoint action**: the operator
by which `u` in the stabilizer of `Θ` acts on `H^s(T*M ⊗ ad P)` is the image of `Ad(u(x₀))` under a
continuous linear map on `End(𝔤)`, for a point `x₀` of `P`. -/
theorem exists_forall_apply_adjointContinuousLinearMap_eq_sobolevMapCLM
    (x₀ : ManifoldTotalSpace G P) :
    ∃ L : (EG →L[ℝ] EG) →L[ℝ] B.sobolevSpace s →L[ℝ] B.sobolevSpace s,
      ∀ u : gaugeStabilizer Θ, L (Lie.adjointContinuousLinearMap (I := IG)
        (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀)) =
          B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G)
            (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s :=
  exists_forall_apply_eq_of_ker_linearCombination_le
    (ker_linearCombination_adjointContinuousLinearMap_le_sobolevMapCLM hΘ B s x₀)

include hΘ in
/-- **The action of the stabilizer on `H^s` is smooth.** Let `f` be a map from a manifold to the
stabilizer of `Θ` whose value `f(·)(x₀)` in `G` at a point `x₀` of `P` is of class `C^n`, for
`n ≤ ∞`. Then the operators by which `f` acts on `H^s(T*M ⊗ ad P)` are of class `C^n` in the
parameter, for the operator norm. -/
theorem contMDiff_sobolevMapCLM_gaugeActionOneForm
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] {HK : Type*} [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    {n : ℕ∞} {f : K → gaugeStabilizer Θ}
    {x₀ : ManifoldTotalSpace G P} (hf : ContMDiff IK IG n fun k ↦
      ((f k : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀) :
    ContMDiff IK 𝓘(ℝ, B.sobolevSpace s →L[ℝ] B.sobolevSpace s) n fun k ↦
      B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G)
        (f k : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s := by
  obtain ⟨L, hL⟩ := exists_forall_apply_adjointContinuousLinearMap_eq_sobolevMapCLM hΘ B s x₀
  simp only [← hL]
  exact (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := EG →L[ℝ] EG)
    (F := B.sobolevSpace s →L[ℝ] B.sobolevSpace s) L).comp
      ((Lie.contMDiff_adjointContinuousLinearMap.of_le (mod_cast le_top)).comp hf)

/-- **The stabilizer of a connection acts on `H^s` by uniformly bounded operators**, over a
connected base and for an `Ad`-invariant norm on the Lie algebra. -/
theorem exists_forall_norm_sobolevGaugeTransform_le [IsIsometricSMul G (AdjointModule IG G)] :
    ∃ C, ∀ u ∈ gaugeStabilizer Θ, ∀ a, ‖sobolevGaugeTransform hΘ B s u a‖ ≤ C * ‖a‖ := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with _ | ⟨⟨x₀⟩⟩
  · refine ⟨1, fun u _ a ↦ ?_⟩
    rw [show u = 1 from Subtype.ext (funext isEmptyElim), sobolevGaugeTransform_one, one_mul]
  -- The operators `Ad(g)` are isometries of the adjoint module. `GroupLieAlgebra IG G` unfolds to
  -- the model space `EG`: the ascription gives `Ad(g)` the operator norm of `EG`, the binder `v`
  -- ranges over `EG`, and `AdjointModule.norm_of` identifies the adjoint-module norm with the norm
  -- of `EG`, so the bound is closed by unification across this definitional equality.
  have hρ (g : G) : ‖show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (v : GroupLieAlgebra IG G) ↦ by
      have h := (dist_smul g (AdjointModule.of (I := IG) (G := G) v) 0).le
      rw [smul_zero, dist_zero_right, dist_zero_right, AdjointModule.smul_of] at h
      exact ((AdjointModule.norm_of _).symm.trans_le h).trans_eq
        ((AdjointModule.norm_of _).trans (one_mul _).symm)
  obtain ⟨C, hC⟩ := exists_forall_norm_apply_le_mul_of_ker_linearCombination_le
    (ker_linearCombination_adjointContinuousLinearMap_le_sobolevMapCLM hΘ B s x₀)
  -- As the `Ad(g)` have norm at most one, `|C|` bounds every action.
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
  obtain ⟨W, ⟨hWo, -, hW0, hW⟩, hWU⟩ :=
    ((sobolevStabilizerRepresentation hΘ B s).nhds_basis_isOpen_convex_mapsTo
      (isBounded_range_sobolevStabilizerRepresentation hΘ B s) fun _ ↦ map_zero _).mem_iff.1 hU
  exact ⟨W, hWo, hW0, fun u hu a ha ↦
    sobolevStabilizerRepresentation_apply hΘ B s ⟨u, hu⟩ a ▸ hW ⟨u, hu⟩ ha, hWU⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [PreconnectedSpace M] in
/-- **The infinitesimal action of the stabilizer on `H^s`.** Let `ξ` be a parallel section of
`ad(P)`, an element of the Lie algebra of the stabilizer of `Θ`, and let `dim M < 2 s`. The curve
`t ↦ exp(t ξ)` in the stabilizer acts on every smooth one-form with the velocity `a ↦ -[a, ξ]` at
`0`. -/
theorem hasDerivAt_sobolevGaugeTransform_mulInvariantExp_ofContMDiffSection_of_parallel
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {s : ℝ}
    (hs : finrank ℝ E < 2 * s) {ξ : adTensorialForms G P 𝓘(ℝ, E) IG 0}
    (hξ : adCovariantDeriv hβ hΘ ξ = 0) (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ sobolevGaugeTransform hΘ B s
        (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (t • ξ).property)⟩ :
          gaugeGroup G P 𝓘(ℝ, E) IG)
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)))
      (sobolevInfinitesimalAction B hs ξ
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))) 0 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have h := hasDerivAt_ofContMDiffSection_expGaugeTransform_smul hβ hΘ B hs (-ξ) η
  rw [LinearMap.map_neg,
    ← sobolevInfinitesimalAction_ofContMDiffSection_of_parallel hβ hΘ B hs hξ] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  beta_reduce
  -- The gauge function `exp(-t ξ)` is the inverse of `exp(t ξ)`.
  have hu : (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (t • -ξ).property)⟩ :
      gaugeGroup G P 𝓘(ℝ, E) IG)⁻¹ =
        ⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (t • ξ).property)⟩ := by
    rw [inv_eq_iff_eq_inv]
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [smul_neg, Submodule.coe_neg, Pi.neg_apply, neg_apply, Subgroup.coe_inv,
      Pi.inv_apply]
    exact mulInvariantExp_neg (I := IG) (G := G) ((t • ξ).val.val x 0)
  rw [sobolevGaugeTransform_ofContMDiffSection]
  refine congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (Subtype.ext (add_left_cancel (a := Θ) ?_))
  rw [add_coe_expGaugeTransform_eq_inv_smul, hu, coe_gaugeTransform, add_sub_cancel]

end TauCeti.AssociatedBundle
