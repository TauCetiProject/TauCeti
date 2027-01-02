/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AffineExponential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Coulomb.Slice
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Lie.Algebra
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SobolevCoefficient

/-!
# The nonlinear Coulomb slice at a principal connection of Sobolev class

Let `P → M` be a principal `G`-bundle over a compact manifold, `Θ` a smooth connection form on `P`,
and `dim M < 2 s`. Connections of class `H^s` on `P` are the `Θ + a` for
`a ∈ H^s(T*M ⊗ ad P)`. The exponential of an infinitesimal gauge transformation
`ξ ∈ H^(s + 1)(ad P)` acts on them by `Θ + a ↦ Θ + exp(ξ) · a`, where `a ↦ exp(ξ) · a` is the
time-one flow of `a ↦ d_{Θ + a} ξ = d_Θ ξ + [a, ξ]` (`CovariantDerivative.sobolevGaugeExp`).

This file identifies this action on smooth data. For a smooth section `ξ` of `ad P` and a smooth
`ad P`-valued one-form `η`,

`Θ + exp(ξ) · η = Φ_{exp ξ}^* (Θ + η)`

is the pullback of the connection form `Θ + η` by the gauge transformation `exp ξ`
(`TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform`). This holds for
`M` modelled on any finite-dimensional real inner product space, without a metric on `M`. In the
frame of a local section of `P`, both sides are given by the power series of the exponential of the
affine vector field `a ↦ dξ + [a, ξ]` on `𝔤`. For the left action `u • φ = Φ_{u⁻¹}^* φ` of the gauge
group on forms, this pullback is `(exp ξ)⁻¹ • (Θ + η)`: the action of `exp ξ` on connections defined
here is the left action of the inverse gauge function
(`TauCeti.AssociatedBundle.add_coe_expGaugeTransform_eq_inv_smul`).

It then specializes the slice theorem for metric connections to principal connections. Here `M` is
modelled on `ℝⁿ` and carries a Riemannian metric. If the inner product of `𝔤` is `Ad`-invariant and
`N` is a closed complement of the infinitesimal stabilizer `ker d_{Θ + a₀}` in `H^(s + 1)(ad P)`,
then

`N × ker d_{Θ + a₀}* → H^s(T*M ⊗ ad P)`, `(ξ, b) ↦ exp(ξ) · (a₀ + b)`,

is a local analytic diffeomorphism at `(0, 0)`, and every connection close to `Θ + a₀` is moved into
the slice `Θ + a₀ + ker d_{Θ + a₀}*` by `exp ξ` for a unique small `ξ ∈ N`.

## Main definitions

* `TauCeti.AssociatedBundle.expGaugeTransform`: the tensorial one-form `Φ_{exp ξ}^* (Θ + η) - Θ`.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform`: on smooth
  data, the Sobolev exponential is the action of gauge transformations on connections.
* `TauCeti.AssociatedBundle.add_coe_expGaugeTransform_eq_inv_smul`: the transform by `exp ξ` is the
  gauge-group action of `(exp ξ)⁻¹`.
* `TauCeti.AssociatedBundle.expGaugeTransform_apply`: the transform by `exp ξ` in closed form, as
  the time-one flow of an affine vector field.
* `TauCeti.AssociatedBundle.expGaugeTransform_eq_gaugePullback_of_mem_gaugeStabilizer`: if `exp ξ`
  fixes `Θ`, the transform by `exp ξ` is the linear map `Φ_{exp ξ}^*`.
* `smoothFormalAdjoint_expGaugeTransform_eq_zero_iff_of_mem_gaugeStabilizer`, in the namespace
  `TauCeti.AssociatedBundle`: the transform by such an `exp ξ` preserves the Coulomb condition.
* `TauCeti.AssociatedBundle.exists_openPartialHomeomorph_sobolevGaugeExp`: the slice.
* `TauCeti.AssociatedBundle.exists_contDiffAt_sobolevGaugeExp_sub_mem_ker`: Coulomb gauge.
* `TauCeti.AssociatedBundle.hasFDerivAt_sobolevGaugeExp_ofContMDiffSection`: the derivative of
  `(ξ, a) ↦ exp(ξ) · a` at `(0, η₀)` for a smooth `η₀` is `(ρ, b) ↦ d_{Θ + η₀} ρ + b`.
* `TauCeti.AssociatedBundle.exists_contDiffAt_sobolevGaugeExp_sub_mem_ker'`: Coulomb gauge, without
  a choice of complement.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the slice `A + ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {M : Type*} [TopologicalSpace M]
  {EG : Type*} [NormedAddCommGroup EG] {HG : Type*} [TopologicalSpace HG]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]

/-- The series of `ContinuousLinearMap.hasSum_affineExp_sub_self` for the affine vector field
`w ↦ b + S ∘ w` on linear maps `V → W`, based at `c + a`, seen through a continuous linear map `J`
that intertwines composition with `S` with a map `q`. -/
private theorem hasSum_map_affineExp_sub {V V' W F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [TopologicalSpace V'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (J : (V →L[ℝ] W) →L[ℝ] V' →L[ℝ] F) (S : W →L[ℝ] W) (q : (V' →L[ℝ] F) → V' →L[ℝ] F)
    (hq : ∀ w, q (J w) = J (ContinuousLinearMap.compL ℝ V W W S w)) (b c a : V →L[ℝ] W) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ •
        q^[k] (J (b + ContinuousLinearMap.compL ℝ V W W S c) + q (J a)))
      (J (ContinuousLinearMap.affineExp (ContinuousLinearMap.compL ℝ V W W S) b (c + a) - c) -
        J a) := by
  set T := ContinuousLinearMap.compL ℝ V W W S
  have h := (ContinuousLinearMap.hasSum_affineExp_sub_self T b (c + a)).mapL J
  rw [← map_sub, sub_sub]
  refine h.congr_fun fun k ↦ ?_
  have hk : J (T^[k] (b + T (c + a))) = q^[k] (J (b + T (c + a))) :=
    Function.Semiconj.iterate_right (f := J) (ga := T) (gb := q) (fun w ↦ (hq w).symm) k _
  rw [map_smul, hk, hq, ← map_add, map_add T, add_assoc]

section GaugeTransform

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB M] [IsManifold IB ∞ M]
  [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge transform of `Θ + η` by `exp ξ`, seen from the connection form `Θ`**: the tensorial
one-form `Φ_{exp ξ}^* (Θ + η) - Θ`, for a section `ξ` of the adjoint bundle and a tensorial one-form
`η`, both given by their equivariant forms on the total space of `P`. For the left action
`u • φ = Φ_{u⁻¹}^* φ` of the gauge group, `Φ_{exp ξ}^* (Θ + η)` is `(exp ξ)⁻¹ • (Θ + η)`
(`TauCeti.AssociatedBundle.add_coe_expGaugeTransform_eq_inv_smul`). -/
def expGaugeTransform (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P IB IG 0)
    (η : adTensorialForms G P IB IG 1) : adTensorialForms G P IB IG 1 :=
  haveI : T2Space G := IG.t2Space_of_lieGroup ∞
  ⟨SmoothForm.mpullback (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
      (ξ.val.val y 0 : GroupLieAlgebra IG G))
      (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) (Θ + η.val) - Θ,
    mem_adTensorialForms.2 (((hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
      ).mpullback_gaugeMap (mulInvariantExp_mem_gaugeGroup
        (mem_adTensorialForms.1 ξ.property))).isAdTensorialForm_sub hΘ)⟩

/-- The one-form underlying `expGaugeTransform hΘ ξ η` is `Φ_{exp ξ}^* (Θ + η) - Θ`. -/
@[simp]
theorem coe_expGaugeTransform (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P IB IG 0)
    (η : adTensorialForms G P IB IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    (expGaugeTransform hΘ ξ η).val =
      SmoothForm.mpullback (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
        (ξ.val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) (Θ + η.val) - Θ :=
  (rfl)

/-- The connection form `Θ + expGaugeTransform hΘ ξ η` is the gauge transform of `Θ + η` by
`exp ξ`. -/
theorem add_coe_expGaugeTransform (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P IB IG 0)
    (η : adTensorialForms G P IB IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    Θ + (expGaugeTransform hΘ ξ η).val =
      SmoothForm.mpullback (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
        (ξ.val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) (Θ + η.val) := by
  rw [coe_expGaugeTransform, add_sub_cancel]

/-- **The transform by `exp ξ` is the gauge-group action of `(exp ξ)⁻¹`.** For the left action
`u • φ = Φ_{u⁻¹}^* φ` of the gauge group on forms, the connection form
`Θ + expGaugeTransform hΘ ξ η = Φ_{exp ξ}^* (Θ + η)` is `(exp ξ)⁻¹ • (Θ + η)`. So the action
`Θ + η ↦ Θ + exp(ξ) · η` on connections is the left action of the inverse of the gauge function
`exp ξ`, not of `exp ξ` itself. -/
theorem add_coe_expGaugeTransform_eq_inv_smul (hΘ : IsConnectionForm Θ)
    (ξ : adTensorialForms G P IB IG 0) (η : adTensorialForms G P IB IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    Θ + (expGaugeTransform hΘ ξ η).val =
      (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ :
        gaugeGroup G P IB IG)⁻¹ • (Θ + η.val) := by
  rw [inv_smul_eq_mpullback]
  exact add_coe_expGaugeTransform hΘ ξ η

/-- The gauge transform of a connection by `exp 0` is the connection itself. -/
@[simp]
theorem expGaugeTransform_zero_left (hΘ : IsConnectionForm Θ) (η : adTensorialForms G P IB IG 1) :
    expGaugeTransform hΘ 0 η = η := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have h1 : (⟨_, mulInvariantExp_mem_gaugeGroup
      (mem_adTensorialForms.1 (0 : adTensorialForms G P IB IG 0).property)⟩ :
        gaugeGroup G P IB IG) = 1 := by
    refine Subtype.ext (funext fun y ↦ ?_)
    have h0 : (0 : adTensorialForms G P IB IG 0).val.val y 0 = 0 := by
      rw [ZeroMemClass.coe_zero, SmoothBundleForm.val_zero_apply]
    rw [OneMemClass.coe_one, Pi.one_apply]
    exact (congrArg (mulInvariantExp (I := IG) (G := G)) h0).trans mulInvariantExp_zero
  refine Subtype.ext (add_left_cancel (a := Θ) ?_)
  rw [add_coe_expGaugeTransform_eq_inv_smul, h1, inv_one, one_smul]

/-- **The transform by `exp ζ` relative to `Θ`, in closed form.** On the total space,
`Φ_{exp ζ}^* (Θ + η) - Θ` is at every vector `v` the image of `η(v)` under the time-one flow of the
affine vector field `a ↦ d_Θ ζ(v) + [a, ζ]`. -/
theorem expGaugeTransform_apply {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hΘ : IsConnectionForm Θ)
    (ζ : adTensorialForms G P IB IG 0) (η : adTensorialForms G P IB IG 1)
    (y : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) y) :
    (expGaugeTransform hΘ ζ η).val.val y ![v] =
      ContinuousLinearMap.affineExp (β.flip (ζ.val.val y 0))
        ((adCovariantDeriv hβ hΘ ζ).val.val y ![v]) (η.val.val y ![v]) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have := FiniteDimensional.completeSpace ℝ EG
  have h := (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 ζ.property) y v
  have h' : (expGaugeTransform hΘ ζ η).val.val y ![v] =
      ContinuousLinearMap.affineExp (β.flip (ζ.val.val y 0)) (mextDeriv ζ.val.val y ![v])
        ((Θ + η.val).val y ![v]) - Θ.val y ![v] := by
    rw [coe_expGaugeTransform, ← h, Submodule.coe_sub, Pi.sub_apply,
      sub_apply]
  rw [h', ContinuousLinearMap.affineExp_eq_add, ContinuousLinearMap.affineExp_eq_add,
    coe_adCovariantDeriv, gaugeCovariantDeriv_val]
  simp only [Submodule.coe_add, Pi.add_apply, add_apply, map_add,
    ContinuousLinearMap.flip_apply]
  abel

/-- **The transform by an element of the stabilizer is linear**: if `exp ξ` fixes `Θ`, then
`Φ_{exp ξ}^* (Θ + η) - Θ = Φ_{exp ξ}^* η`. -/
theorem expGaugeTransform_eq_gaugePullback_of_mem_gaugeStabilizer (hΘ : IsConnectionForm Θ)
    {ξ : adTensorialForms G P IB IG 0} :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    ∀ (_ : (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ :
        gaugeGroup G P IB IG) ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1),
      expGaugeTransform hΘ ξ η = gaugePullback
        ⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ η := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  intro hξ η
  refine Subtype.ext ?_
  rw [coe_expGaugeTransform, coe_gaugePullback, map_add, mem_gaugeStabilizer_iff.1 hξ,
    add_sub_cancel_left]

/-- For a parallel section `ρ`, the transform by `exp ρ` relative to `Θ` is linear, because `exp ρ`
fixes `Θ`. -/
theorem expGaugeTransform_eq_gaugePullback_of_adCovariantDeriv_eq_zero
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) {ρ : adTensorialForms G P IB IG 0}
    (hρ : adCovariantDeriv hβ hΘ ρ = 0) (η : adTensorialForms G P IB IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    expGaugeTransform hΘ ρ η =
      gaugePullback ⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ρ.property)⟩ η :=
  haveI : T2Space G := IG.t2Space_of_lieGroup ∞
  expGaugeTransform_eq_gaugePullback_of_mem_gaugeStabilizer hΘ
    (hΘ.mulInvariantExp_mem_gaugeStabilizer hβ hρ) η

section Coulomb

variable [FiniteDimensional ℝ EB] [T2Space M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- **The transform by an element of the stabilizer preserves the Coulomb condition**: if `exp ξ`
fixes `Θ`, then the transform of `η` by `exp ξ` relative to `Θ` is in the kernel of `d_Θ^*` if and
only if `η` is. -/
theorem smoothFormalAdjoint_expGaugeTransform_eq_zero_iff_of_mem_gaugeStabilizer
    (hΘ : IsConnectionForm Θ) {ξ : adTensorialForms G P IB IG 0} :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∀ (_ : (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ :
        gaugeGroup G P IB IG) ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1),
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ξ η)) = 0 ↔
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) = 0 := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  intro hξ η
  rw [expGaugeTransform_eq_gaugePullback_of_mem_gaugeStabilizer hΘ hξ]
  exact smoothFormalAdjoint_gaugePullback_eq_zero_iff_of_mem_gaugeStabilizer covT hΘ hξ η

/-- For a parallel section `ρ`, the transform by `exp ρ` relative to `Θ` preserves the Coulomb
condition, because `exp ρ` fixes `Θ`. -/
theorem smoothFormalAdjoint_expGaugeTransform_eq_zero_iff_of_adCovariantDeriv_eq_zero
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) {ρ : adTensorialForms G P IB IG 0}
    (hρ : adCovariantDeriv hβ hΘ ρ = 0) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ρ η)) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection η) = 0 :=
  haveI : T2Space G := IG.t2Space_of_lieGroup ∞
  smoothFormalAdjoint_expGaugeTransform_eq_zero_iff_of_mem_gaugeStabilizer covT hΘ
    (hΘ.mulInvariantExp_mem_gaugeStabilizer hβ hρ) η

end Coulomb

end GaugeTransform

section Fibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG]

local notation "I₀" => 𝓘(ℝ, E)

omit [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P] [FiniteDimensional ℝ EG] in
/-- The values of the local potential of `φ` at a vector `X` of the model space, which is the
tangent space of `M` at `x`, in terms of the derivative of the preferred section. -/
private theorem localPotential_apply_model
    (φ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1) (x : M) (X : E) :
    localPotential φ x X = φ.val (preferredSection G P x x)
      ![mfderiv I₀ (𝓘(ℝ, E).prod IG) (preferredSection G P x) x X] :=
  (localPotential_apply φ x X).trans (mpullback_apply_one _ _ x X)

variable (P IG) in
/-- Linear maps from the tangent space of `M` at `x` to the Lie algebra, read as maps to the fibre
of `ad(P)` in the frame `p` of the preferred local section of `P` at `x`: `w ↦ (X ↦ [p, w X])`. -/
private def inFrame [∀ x, Nonempty (P x)] (x : M) : (E →L[ℝ] EG) →L[ℝ]
    (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) :=
  ContinuousLinearMap.postcomp (TangentSpace I₀ x)
    (((AdjointModule.of (I := IG) (G := G)).trans (mkContinuousLinearEquiv ℝ G
      ((trivializationAt G P x).symm x 1)) : GroupLieAlgebra IG G →L[ℝ] AdjointBundle IG G P x))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, E) IG] in
private theorem inFrame_apply [∀ x, Nonempty (P x)] (x : M) (w : E →L[ℝ] EG)
    (X : TangentSpace I₀ x) :
    inFrame P IG x w X = mk G ((trivializationAt G P x).symm x 1)
      (AdjointModule.of (I := IG) (G := G) (w X)) :=
  -- `ContinuousLinearMap.postcomp_apply` does not rewrite here, not even with `simp`: `inFrame`
  -- postcomposes maps out of the type synonym `TangentSpace I₀ x`, while `w` is a map out of `E`,
  -- so the instances in the lemma and in the goal do not match. By definition the left side is
  -- `mkContinuousLinearEquiv ℝ G p (AdjointModule.of (w X))` for the point
  -- `p = (trivializationAt G P x).symm x 1`.
  mkContinuousLinearEquiv_apply _ _

/-- The one-form on `M` of a tensorial one-form `α` is `X ↦ [p, α(ds X)]` at `x`, for the preferred
local section `s` at `x` and `p = s x`. -/
private theorem adTensorialOneFormsEquivSection_apply_eq [∀ x, Nonempty (P x)]
    (α : adTensorialForms G P I₀ IG 1) (x : M) :
    adTensorialOneFormsEquivSection α x = inFrame P IG x (localPotential α.val x) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [adTensorialOneFormsEquivSection_apply_apply, coe_adTensorialFormsEquivAdjointBundleForms,
    adjointBundleForm_apply, inFrame_apply, localPotential_apply, mpullback_apply,
    preferredSection_def]

/-- The action of `ad(P)`-valued one-forms on the section of `ξ` is, in the frame `p`, the bracket
with `ξ(p)`. -/
private theorem oneFormAction_inFrame [FiniteDimensional ℝ E] [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) (x : M) (w : E →L[ℝ] EG) :
    oneFormAction I₀ IG P (AdjointModule IG G) x (inFrame P IG x w)
        (adTensorialZeroFormsEquivSection ξ x) =
      inFrame P IG x (ContinuousLinearMap.compL ℝ E EG EG
        (β.flip (ξ.val.val (preferredSection G P x x) 0)) w) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [adTensorialZeroFormsEquivSection_apply_eq_mk ξ ((trivializationAt G P x).symm x 1)]
  refine (oneFormAction_apply x _ _ X).trans ?_
  rw [inFrame_apply, inFrame_apply, preferredSection_def, ContinuousLinearMap.compL_apply]
  -- `ContinuousLinearMap.comp_apply` does not rewrite `(β.flip z ∘ w) X`, not even with `simp`,
  -- since `X` lies in the type synonym `TangentSpace I₀ x` while `w` is a map out of
  -- `E`. By definition this value is `β (w X) z`.
  exact (infinitesimalAction_mk _ _ _).trans
    (congrArg (mk G _) (AdjointModule.fundamentalLinearMap_of hβ _ _))

variable [IG.Boundaryless]
  {Θ : SmoothForm (𝓘(ℝ, E).prod IG) (ManifoldTotalSpace G P) EG 1}

/-- In the frame `p`, the covariant derivative of the section of `ξ` is `dξ + [Θ, ξ(p)]`. -/
private theorem smoothCovariantDerivative_eq_inFrame [FiniteDimensional ℝ E] [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0) (x : M) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative
        (adTensorialZeroFormsEquivSection ξ) x =
      inFrame P IG x (localPotential (mextDerivₗ (𝓘(ℝ, E).prod IG) 0 ξ.val) x +
        ContinuousLinearMap.compL ℝ E EG EG
          (β.flip (ξ.val.val (preferredSection G P x x) 0)) (localPotential Θ x)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
    adTensorialOneFormsEquivSection_apply_eq, coe_adCovariantDeriv]
  congr 1
  ext1 X
  simp only [localPotential_apply_model, gaugeCovariantDeriv_val, add_apply, mextDerivₗ_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- In the frame `p`, the transform of `Θ + η` by `exp ξ` is the exponential of the affine vector
field `a ↦ dξ + [a, ξ(p)]`. -/
private theorem localPotential_expGaugeTransform
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) (x : M) :
    localPotential (expGaugeTransform hΘ ξ η).val x =
      ContinuousLinearMap.affineExp (ContinuousLinearMap.compL ℝ E EG EG
          (β.flip (ξ.val.val (preferredSection G P x x) 0)))
        (localPotential (mextDerivₗ (𝓘(ℝ, E).prod IG) 0 ξ.val) x)
        (localPotential Θ x + localPotential η.val x) - localPotential Θ x := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  ext1 X
  have h := (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 ξ.property)
      (preferredSection G P x x)
      (mfderiv I₀ (𝓘(ℝ, E).prod IG) (preferredSection G P x) x X)
  have hX := ContinuousLinearMap.map_affineExp (ContinuousLinearMap.apply ℝ EG X)
    (T := ContinuousLinearMap.compL ℝ E EG EG (β.flip (ξ.val.val
      (preferredSection G P x x) 0)))
    (T' := β.flip (ξ.val.val (preferredSection G P x x) 0))
    (fun _ ↦ by simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply])
    (localPotential (mextDerivₗ (𝓘(ℝ, E).prod IG) 0 ξ.val) x)
    (localPotential Θ x + localPotential η.val x)
  simp only [ContinuousLinearMap.apply_apply, add_apply, localPotential_apply_model,
    mextDerivₗ_apply] at hX
  rw [Submodule.coe_add, Pi.add_apply, add_apply] at h
  simp only [sub_apply, localPotential_apply_model, coe_expGaugeTransform, Submodule.coe_sub,
    Pi.sub_apply]
  rw [hX, ← h]

omit [IG.Boundaryless] in
/-- The power series of the exponential of the affine vector field `w ↦ b + [w, ξ(p)]`, carried to
`ad(P)`-valued one-forms at `x` by the frame `p`. -/
private theorem hasSum_inFrame [FiniteDimensional ℝ E] [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) (x : M) (b c a : E →L[ℝ] EG) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ •
      ((fun b ↦ oneFormAction I₀ IG P (AdjointModule IG G) x b
        (adTensorialZeroFormsEquivSection ξ x))^[k]
        (inFrame P IG x (b + ContinuousLinearMap.compL ℝ E EG EG
            (β.flip (ξ.val.val (preferredSection G P x x) 0)) c) +
          oneFormAction I₀ IG P (AdjointModule IG G) x (inFrame P IG x a)
            (adTensorialZeroFormsEquivSection ξ x))))
      (inFrame P IG x (ContinuousLinearMap.affineExp (ContinuousLinearMap.compL ℝ
          E EG EG (β.flip (ξ.val.val (preferredSection G P x x) 0)))
            b (c + a) - c) - inFrame P IG x a) :=
  haveI : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  hasSum_map_affineExp_sub (inFrame P IG x) _ _ (fun w ↦ oneFormAction_inFrame hβ ξ x w) b c a

/-- The difference of `Φ_{exp ξ}^* (Θ + η) - Θ` and `η`, as an `ad(P)`-valued one-form, is given at
every point by the power series of the exponential of the affine vector field `b ↦ ∇ξ + [b, ξ]`. -/
private theorem hasSum_expGaugeTransform [FiniteDimensional ℝ E] (hΘ : IsConnectionForm Θ)
    (ξ : adTensorialForms G P I₀ IG 0) (η : adTensorialForms G P I₀ IG 1) (x : M) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ •
      ((fun b ↦ oneFormAction I₀ IG P (AdjointModule IG G) x b
        (adTensorialZeroFormsEquivSection ξ x))^[k]
        ((covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative
            (adTensorialZeroFormsEquivSection ξ) x +
          oneFormAction I₀ IG P (AdjointModule IG G) x (adTensorialOneFormsEquivSection η x)
            (adTensorialZeroFormsEquivSection ξ x))))
      (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ξ η) x -
        adTensorialOneFormsEquivSection η x) := by
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [smoothCovariantDerivative_eq_inFrame hβ hΘ, adTensorialOneFormsEquivSection_apply_eq,
    adTensorialOneFormsEquivSection_apply_eq, localPotential_expGaugeTransform hβ hΘ]
  exact hasSum_inFrame hβ ξ x _ _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E)
    ((E →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)) {s : ℝ}

/-- **Smooth gauge transformations.** Let `Θ` be a connection form, `ξ` a smooth section of `ad P`
and `η` a smooth one-form with values in `ad P`. Then `exp(ξ) · η`, the exponential of the
infinitesimal gauge transformation `ξ` on the Sobolev space of one-forms
(`CovariantDerivative.sobolevGaugeExp`), is the class of `Φ_{exp ξ}^* (Θ + η) - Θ`: the gauge
transform of the connection `Θ + η` by `exp ξ`, seen from the base connection `Θ`. -/
theorem sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs
        (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ξ η)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  exact CovariantDerivative.sobolevGaugeExp_ofContMDiffSection_eq_of_hasSum
    (covariantDerivative (F := AdjointModule IG G) Θ) A B _ hs _ (hasSum_expGaugeTransform hΘ ξ η)

omit [IG.Boundaryless] in
/-- **The infinitesimal gauge action at a smooth connection.** For a smooth tensorial one-form `η₀`,
the derivative of `(ξ, a) ↦ exp(ξ) · a` at `(0, η₀)` is `(ρ, b) ↦ d_{Θ + η₀} ρ + b`. -/
theorem hasFDerivAt_sobolevGaugeExp_ofContMDiffSection (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ E < 2 * s) (η₀ : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) ⊤
    HasFDerivAt (fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦
        (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs p.1 p.2)
      (((covariantDerivative (F := AdjointModule IG G)
        (Θ + (η₀ : SmoothForm _ _ EG 1))).sobolevCovariantDerivativeCLM A B
          (le_refl (s + 1))).coprod (.id ℝ (B.sobolevSpace s)))
      (0, B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← sobolevCovariantDerivativeAddCLM_eq_sobolevCovariantDerivativeCLM A B B hΘ
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) _
    (fun x X ↦ by rw [adTensorialOneFormsEquivSection_apply_apply, add_sub_cancel_left,
      coe_adTensorialFormsEquivAdjointBundleForms]) (le_refl (s + 1)) hs (lt_add_one s).le le_rfl]
  exact (covariantDerivative (F := AdjointModule IG G) Θ).hasFDerivAt_sobolevGaugeExp_zero
    A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs _

end Fibre

section Slice

variable {n : ℕ} [ChartedSpace (CoordinateSpace n) M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG] [T2Space M]
  [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The nonlinear Coulomb slice at a principal connection of class `H^s`.** Let `Θ` be a smooth
connection form on a principal `G`-bundle `P` over a compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra of `G`, and `a₀ ∈ H^s(T*M ⊗ ad P)` with
`dim M < 2 s`. For a closed complement `N` of the infinitesimal stabilizer `ker d_{Θ + a₀}` in
`H^(s + 1)(ad P)`, the map `(ξ, b) ↦ exp(ξ) · (a₀ + b)` restricts to an analytic diffeomorphism with
analytic inverse from a neighbourhood of `0` in `N × ker d_{Θ + a₀}*` to an open subset of
`H^s(T*M ⊗ ad P)`. Complements `N` exist by
`CovariantDerivative.IsMetricCompatible.exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM`. -/
theorem exists_openPartialHomeomorph_sobolevGaugeExp (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a₀ : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∀ {N : Submodule ℝ (A.sobolevSpace (s + 1))},
      N.IsTopCompl ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevCovariantDerivativeAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
          (le_refl (s + 1)) hs (lt_add_one s).le le_rfl a₀).ker →
      ∃ e : OpenPartialHomeomorph (N × ↥((covariantDerivative (F := AdjointModule IG G)
          Θ).sobolevFormalAdjointAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
            (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀).ker) (B.sobolevSpace s),
        0 ∈ e.source ∧
        (∀ p, e p = (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs p.1.val (a₀ + p.2.val)) ∧
        ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  intro N hN
  exact (isMetricCompatible_covariantDerivative
    hΘ).exists_openPartialHomeomorph_sobolevGaugeExp A B _ hs a₀ hN

/-- **Coulomb gauge relative to a principal connection of class `H^s`.** In the situation of
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_sobolevGaugeExp`, every connection `Θ + a`
close to `Θ + a₀` in `H^s` is moved by some `exp(ξ(a))`, `ξ(a) ∈ N`, into Coulomb gauge relative to
`Θ + a₀`: `d_{Θ + a₀}* (exp(ξ(a)) · a - a₀) = 0`. Here `ξ(a)` depends analytically on `a` at `a₀`,
vanishes at `a₀`, and is the only small solution in `N`. -/
theorem exists_contDiffAt_sobolevGaugeExp_sub_mem_ker (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a₀ : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∀ {N : Submodule ℝ (A.sobolevSpace (s + 1))},
      N.IsTopCompl ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevCovariantDerivativeAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
          (le_refl (s + 1)) hs (lt_add_one s).le le_rfl a₀).ker →
      ∃ ξ : B.sobolevSpace s → N, ξ a₀ = 0 ∧ ContDiffAt ℝ ω ξ a₀ ∧
        (∀ᶠ a in 𝓝 a₀, (covariantDerivative (F := AdjointModule IG G)
          Θ).sobolevFormalAdjointAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
            (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀
            ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
              (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ a).val a - a₀) = 0) ∧
        ∀ᶠ p : N × B.sobolevSpace s in 𝓝 (0, a₀), (covariantDerivative (F := AdjointModule IG G)
          Θ).sobolevFormalAdjointAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
            (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀
            ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
              (oneFormAction I₀ IG P (AdjointModule IG G)) hs p.1.val p.2 - a₀) = 0 →
          p.1 = ξ p.2 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  intro N hN
  exact (isMetricCompatible_covariantDerivative
    hΘ).exists_contDiffAt_sobolevGaugeExp_sub_mem_ker A B _ hs a₀ hN

/-- **Coulomb gauge relative to a principal connection of class `H^s`, for some complement.** Every
connection `Θ + a` close to `Θ + a₀` in `H^s` is moved by some `exp(ξ(a))` into Coulomb gauge
relative to `Θ + a₀`, where `ξ(a) ∈ H^(s + 1)(ad P)` vanishes at `a₀` and depends analytically on
`a` at `a₀`. This is `TauCeti.AssociatedBundle.exists_contDiffAt_sobolevGaugeExp_sub_mem_ker` for a
chosen closed complement of the infinitesimal stabilizer. -/
theorem exists_contDiffAt_sobolevGaugeExp_sub_mem_ker' (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a₀ : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ξ : B.sobolevSpace s → A.sobolevSpace (s + 1), ξ a₀ = 0 ∧ ContDiffAt ℝ ω ξ a₀ ∧
      ∀ᶠ a in 𝓝 a₀, (covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevFormalAdjointAddCLM A B B (oneFormAction I₀ IG P (AdjointModule IG G))
          (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀
          ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs (ξ a) a - a₀) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨N, hN⟩ := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM A B
      (oneFormAction I₀ IG P (AdjointModule IG G)) hs a₀
  obtain ⟨ξ, hξ₀, hξ, hslice, -⟩ := exists_contDiffAt_sobolevGaugeExp_sub_mem_ker A B hΘ hs a₀ hN
  refine ⟨fun a ↦ (ξ a).val, (congrArg Subtype.val hξ₀).trans N.coe_zero, ?_, hslice⟩
  -- The normed structure of `N` is read off from `hξ` by unification, `(_)`: instance search
  -- does not find it here.
  exact @ContDiffAt.continuousLinearMap_comp ℝ (B.sobolevSpace s) N (A.sobolevSpace (s + 1)) _ _ _
    (_) (_) _ _ ξ a₀ ω N.subtypeL hξ

end Slice

end TauCeti.AssociatedBundle
