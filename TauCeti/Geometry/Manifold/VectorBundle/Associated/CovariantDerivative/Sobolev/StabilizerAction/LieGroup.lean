/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieGroup
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Gauge.Velocity
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.StabilizerAction
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Geometry.Lie.Adjoint.Smooth

/-!
# Lie groups acting through the stabilizer of a connection on Sobolev spaces

Let `P` be a principal `G`-bundle over a connected compact manifold `M`, and let `Θ` be a smooth
connection form on `P`. An element `u` of the stabilizer `Z_Θ` of `Θ` in the gauge group acts on the
connections `Θ + a` of class `H^s` by a continuous linear map of the space `H^s(T*M ⊗ ad P)` of
one-forms of class `H^s`
(`TauCeti.AssociatedBundle.sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer`). This
file shows that the action is smooth for the operator norm: the operator of `u` is a fixed linear
image of `Ad(u(x₀))`, for a point `x₀` of `P`, so it depends smoothly on `u(x₀)`.

Hence a Lie group `K` with a homomorphism `j : K → Z_Θ` whose evaluation at `x₀` is smooth acts on
`H^s(T*M ⊗ ad P)` by operators that depend smoothly on `k ∈ K`. For `ξ` in the Lie algebra of `K`,
the operators of the one-parameter group `exp(t ξ)` have the derivative `a ↦ -[a, ξ_P]` at `t = 0`,
where `ξ_P` is the parallel section of `ad P` given by `ξ`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap`).

## Main results

All are in the namespace `TauCeti.AssociatedBundle`.

* `exists_forall_apply_adjointContinuousLinearMap_eq_sobolevMapCLM`: the operator of `u` is a fixed
  linear image of `Ad(u(x₀))`.
* `contMDiff_sobolevMapCLM_gaugeActionOneForm`: the operators depend smoothly on `u(x₀)`.
* `hasDerivAt_sobolevMapCLM_gaugeActionOneForm_mulInvariantExp`: the derivative of the operators of
  `exp(t ξ)`, in the operator norm.
* `hasDerivAt_sobolevGaugeTransform_mulInvariantExp`: the velocity of `exp(t ξ)` at a connection of
  class `H^s`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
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
  (B : SquareChartPartition ι 𝓘(ℝ, E) ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x))

section Smooth

variable (s : ℝ)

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
            (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s := by
  let A (u : gaugeStabilizer Θ) : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG)
    (((u : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀)
  refine exists_forall_apply_eq_of_ker_linearCombination_le (𝕜 := ℝ) (f := A)
    (T := fun u : gaugeStabilizer Θ ↦ B.sobolevMapCLM B
      (gaugeActionOneForm (AdjointModule IG G) (u : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s)
    fun c hc ↦ linearCombination_sobolevMapCLM_gaugeActionOneForm_eq_zero hΘ B s x₀ fun v ↦ ?_
  -- Evaluate the relation between the operators `Ad(u(x₀))` at the vector `v`.
  let ev : (EG →L[ℝ] EG) →ₗ[ℝ] AdjointModule IG G :=
    (AdjointModule.of (I := IG) (G := G)).toLinearEquiv.toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℝ EG (show EG from AdjointModule.of.symm v)).toLinearMap
  have h := Finsupp.apply_linearCombination ℝ ev A c
  rw [LinearMap.mem_ker.1 hc, map_zero] at h
  refine (congrArg (fun g ↦ Finsupp.linearCombination ℝ g c) (funext fun u ↦ ?_)).trans h.symm
  exact (congrArg _ (AdjointModule.of.apply_symm_apply v)).symm.trans (AdjointModule.smul_of _ _)

variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] {HK : Type*} [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]

include hΘ in
/-- **The action of the stabilizer on `H^s` is smooth.** Let `f` be a map from a manifold to the
stabilizer of `Θ` whose value `f(·)(x₀)` in `G` at a point `x₀` of `P` is smooth. Then the operators
by which `f` acts on `H^s(T*M ⊗ ad P)` depend smoothly on the parameter, for the operator norm. -/
theorem contMDiff_sobolevMapCLM_gaugeActionOneForm {f : K → gaugeStabilizer Θ}
    {x₀ : ManifoldTotalSpace G P} (hf : ContMDiff IK IG ∞ fun k ↦
      ((f k : gaugeGroup G P 𝓘(ℝ, E) IG) : ManifoldTotalSpace G P → G) x₀) :
    ContMDiff IK 𝓘(ℝ, B.sobolevSpace s →L[ℝ] B.sobolevSpace s) ∞ fun k ↦
      B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G)
        (f k : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s := by
  obtain ⟨L, hL⟩ := exists_forall_apply_adjointContinuousLinearMap_eq_sobolevMapCLM hΘ B s x₀
  simp only [← hL]
  exact (ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := EG →L[ℝ] EG)
    (F := B.sobolevSpace s →L[ℝ] B.sobolevSpace s) L).comp
      (Lie.contMDiff_adjointContinuousLinearMap.comp hf)

end Smooth

section Velocity

variable [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {s : ℝ}
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [T2Space K]
  {j : K →* gaugeStabilizer Θ} {x₀ : ManifoldTotalSpace G P}
  (hj : ContMDiff IK IG ∞ ((evalGaugeStabilizer Θ x₀).comp j))

/-- The derivative of a family of continuous linear maps, evaluated at a vector. -/
private theorem hasDerivAt_clm_apply_const {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : ℝ → X →L[ℝ] Y} {c' : X →L[ℝ] Y} {t : ℝ} (h : HasDerivAt c c' t) (x : X) :
    HasDerivAt (fun r ↦ c r x) (c' x) t := by
  simpa using h.clm_apply (hasDerivAt_const t x)

/-- On smooth one-forms, `exp ξ` acts as the gauge transformation by the exponential of the parallel
section of `ξ`. -/
private theorem sobolevGaugeTransform_mulInvariantExp (s : ℝ) (ξ : GroupLieAlgebra IK K)
    (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    sobolevGaugeTransform hΘ B s (j (mulInvariantExp ξ))
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection
        (expGaugeTransform hΘ (-(hΘ.gaugeStabilizerLieMap hβ hj ξ).val) η)) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  set ζ := (hΘ.gaugeStabilizerLieMap hβ hj ξ).val
  -- The gauge function `exp(-ζ)` is the inverse of `j(exp ξ) = exp ζ`.
  have hu : (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (-ζ).property)⟩ :
      gaugeGroup G P 𝓘(ℝ, E) IG)⁻¹ = j (mulInvariantExp ξ) := by
    rw [hΘ.coe_apply_mulInvariantExp hβ hj, inv_eq_iff_eq_inv]
    refine Subtype.ext (funext fun x ↦ ?_)
    exact mulInvariantExp_neg (I := IG) (G := G) (ζ.val.val x 0)
  rw [sobolevGaugeTransform_ofContMDiffSection]
  refine congrArg (fun η ↦ B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))
    (Subtype.ext (add_left_cancel (a := Θ) ?_))
  rw [add_coe_expGaugeTransform_eq_inv_smul, hu, coe_gaugeTransform, add_sub_cancel]

/-- The velocity of `t ↦ exp(t ξ)` at a smooth one-form. -/
private theorem hasDerivAt_sobolevGaugeTransform_ofContMDiffSection (hs : finrank ℝ E < 2 * s)
    (ξ : GroupLieAlgebra IK K) (η : adTensorialForms G P 𝓘(ℝ, E) IG 1) :
    HasDerivAt (fun t : ℝ ↦ sobolevGaugeTransform hΘ B s (j (mulInvariantExp (t • ξ)))
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)))
      (sobolevInfinitesimalAction B hs (hΘ.gaugeStabilizerLieMap hβ hj ξ).val
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η))) 0 := by
  have h := hasDerivAt_ofContMDiffSection_expGaugeTransform_smul hβ hΘ B hs
    (-(hΘ.gaugeStabilizerLieMap hβ hj ξ).val) η
  rw [LinearMap.map_neg, ← sobolevInfinitesimalAction_ofContMDiffSection_of_parallel hβ hΘ B hs
    (LinearMap.mem_ker.1 (hΘ.gaugeStabilizerLieMap hβ hj ξ).property)] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [sobolevGaugeTransform_mulInvariantExp hΘ B hβ hj, map_smul, Submodule.coe_smul, smul_neg]

/-- **The derivative of a Lie group acting through the stabilizer**, in the operator norm. Let
`dim M < 2 s`, and let `ξ` be in the Lie algebra of `K`. The operators by which `exp(t ξ)` acts on
`H^s(T*M ⊗ ad P)` have the derivative `a ↦ -[a, ξ_P]` at `t = 0`, where `ξ_P` is the parallel
section of `ξ`. -/
theorem hasDerivAt_sobolevMapCLM_gaugeActionOneForm_mulInvariantExp (hs : finrank ℝ E < 2 * s)
    (ξ : GroupLieAlgebra IK K) :
    HasDerivAt (fun t : ℝ ↦ B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G)
        (j (mulInvariantExp (t • ξ)) : gaugeGroup G P 𝓘(ℝ, E) IG)).contMDiff s)
      (sobolevInfinitesimalAction B hs (hΘ.gaugeStabilizerLieMap hβ hj ξ).val) 0 := by
  have : CompleteSpace EK := FiniteDimensional.completeSpace ℝ EK
  -- The operators are differentiable in `t`.
  have hsmooth := contMDiff_sobolevMapCLM_gaugeActionOneForm hΘ B s (x₀ := x₀)
    (f := fun t : ℝ ↦ j (mulInvariantExp (t • ξ))) (IK := 𝓘(ℝ, ℝ)) <| by
      simpa only [MonoidHom.coe_comp, Function.comp_def, evalGaugeStabilizer_apply] using
        hj.comp (contMDiff_mulInvariantExp_smul ξ)
  have h := ((contMDiff_iff_contDiff.1 hsmooth).differentiable (by simp) 0).hasDerivAt
  -- Their derivative agrees with the stated operator on the smooth one-forms, which are dense.
  refine h.congr_deriv (DFunLike.coe_injective ((B.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun σ ↦ ?_)))
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective σ
  have hη := hasDerivAt_sobolevGaugeTransform_ofContMDiffSection hΘ B hβ hj hs ξ η
  simp only [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s
    (SetLike.coe_mem _)] at hη
  exact (hasDerivAt_clm_apply_const h _).unique hη

/-- **The velocity of a Lie group acting through the stabilizer.** Let `dim M < 2 s`. For `ξ` in the
Lie algebra of `K` and every `a` in `H^s(T*M ⊗ ad P)`, the curve `t ↦ exp(t ξ) • a` has the velocity
`-[a, ξ_P]` at `t = 0`, where `ξ_P` is the parallel section of `ξ`. -/
theorem hasDerivAt_sobolevGaugeTransform_mulInvariantExp (hs : finrank ℝ E < 2 * s)
    (ξ : GroupLieAlgebra IK K) (a : B.sobolevSpace s) :
    HasDerivAt (fun t : ℝ ↦ sobolevGaugeTransform hΘ B s (j (mulInvariantExp (t • ξ))) a)
      (sobolevInfinitesimalAction B hs (hΘ.gaugeStabilizerLieMap hβ hj ξ).val a) 0 := by
  simp only [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s
    (SetLike.coe_mem _)]
  exact hasDerivAt_clm_apply_const
    (hasDerivAt_sobolevMapCLM_gaugeActionOneForm_mulInvariantExp hΘ B hβ hj hs ξ) a

end Velocity

end TauCeti.AssociatedBundle
