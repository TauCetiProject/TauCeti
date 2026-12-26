/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.CoulombSlice
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential

/-!
# The nonlinear Coulomb slice at a principal connection of Sobolev class

Let `P → M` be a principal `G`-bundle over a compact Riemannian manifold modelled on `ℝⁿ`, `Θ` a
smooth connection form on `P`, and `n < 2 s`. Connections of class `H^s` on `P` are the `Θ + a` for
`a ∈ H^s(T*M ⊗ ad P)`. The exponential of an infinitesimal gauge transformation
`ξ ∈ H^(s + 1)(ad P)` acts on them by `Θ + a ↦ Θ + exp(ξ) · a`, where `a ↦ exp(ξ) · a` is the
time-one flow of `a ↦ d_{Θ + a} ξ = d_Θ ξ + [a, ξ]` (`CovariantDerivative.sobolevGaugeExp`).

This file identifies this action on smooth data. For a smooth section `ξ` of `ad P` and a smooth
`ad P`-valued one-form `η`,

`Θ + exp(ξ) · η = Φ_{exp ξ}^* (Θ + η)`

is the pullback of the connection form `Θ + η` by the gauge transformation `exp ξ`
(`TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform`). In the frame
of a local section of `P`, both sides are given by the power series of the exponential of the affine
vector field `a ↦ dξ + [a, ξ]` on `𝔤`.

It then specializes the slice theorem for metric connections to principal connections. If the inner
product of `𝔤` is `Ad`-invariant and `N` is a closed complement of the infinitesimal stabilizer
`ker d_{Θ + a₀}` in `H^(s + 1)(ad P)`, then

`N × ker d_{Θ + a₀}* → H^s(T*M ⊗ ad P)`, `(ξ, b) ↦ exp(ξ) · (a₀ + b)`,

is a local analytic diffeomorphism at `(0, 0)`, and every connection close to `Θ + a₀` is moved into
the slice `Θ + a₀ + ker d_{Θ + a₀}*` by `exp ξ` for a unique small `ξ ∈ N`.

## Main definitions

* `TauCeti.AssociatedBundle.expGaugeTransform`: the tensorial one-form `Φ_{exp ξ}^* (Θ + η) - Θ`.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform`: on smooth
  data, the Sobolev exponential is the action of gauge transformations on connections.
* `TauCeti.AssociatedBundle.exists_openPartialHomeomorph_sobolevGaugeExp`: the slice.
* `TauCeti.AssociatedBundle.exists_contDiffAt_sobolevGaugeExp_sub_mem_ker`: Coulomb gauge.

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
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

section Fibre

variable [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]

/-- A one-form on the total space of `P`, pulled back to the tangent space of `M` at `x` along the
preferred local section of `P` at `x`. -/
private def pullbackAt [∀ x, Nonempty (P x)]
    (φ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1) (x : M) :
    CoordinateSpace n →L[ℝ] EG :=
  RoughForm.evalL (F := EG) φ.val (ManifoldTotalSpace.homeomorph G P
      ⟨x, (trivializationAt G P x).symm x 1⟩) ∘L
    mfderiv I₀ (𝓘(ℝ, CoordinateSpace n).prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
      ⟨y, (trivializationAt G P x).symm y 1⟩) x

omit [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P] [FiniteDimensional ℝ EG] in
private theorem pullbackAt_apply [∀ x, Nonempty (P x)]
    (φ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1) (x : M)
    (X : CoordinateSpace n) :
    pullbackAt φ x X = φ.val (ManifoldTotalSpace.homeomorph G P
      ⟨x, (trivializationAt G P x).symm x 1⟩)
      ![mfderiv I₀ (𝓘(ℝ, CoordinateSpace n).prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ⟨y, (trivializationAt G P x).symm y 1⟩) x X] :=
  RoughForm.evalL_apply (F := EG) φ.val _ _

variable (P IG) in
/-- Linear maps from the tangent space of `M` at `x` to the Lie algebra, read as maps to the fibre
of `ad(P)` in the frame `p` of the preferred local section of `P` at `x`: `w ↦ (X ↦ [p, w X])`. -/
private def inFrame [∀ x, Nonempty (P x)] (x : M) : (CoordinateSpace n →L[ℝ] EG) →L[ℝ]
    (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) :=
  ContinuousLinearMap.postcomp (TangentSpace I₀ x)
    (((AdjointModule.of (I := IG) (G := G)).trans (mkContinuousLinearEquiv ℝ G
      ((trivializationAt G P x).symm x 1)) : GroupLieAlgebra IG G →L[ℝ] AdjointBundle IG G P x))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG] in
private theorem inFrame_apply [∀ x, Nonempty (P x)] (x : M) (w : CoordinateSpace n →L[ℝ] EG)
    (X : TangentSpace I₀ x) :
    inFrame P IG x w X = mk G ((trivializationAt G P x).symm x 1)
      (AdjointModule.of (I := IG) (G := G) (w X)) :=
  mkContinuousLinearEquiv_apply _ _

/-- The one-form on `M` of a tensorial one-form `α` is `X ↦ [p, α(ds X)]` at `x`, for the preferred
local section `s` at `x` and `p = s x`. -/
private theorem adTensorialOneFormsEquivSection_apply_eq [∀ x, Nonempty (P x)]
    (α : adTensorialForms G P I₀ IG 1) (x : M) :
    adTensorialOneFormsEquivSection α x = inFrame P IG x (pullbackAt α.val x) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [adTensorialOneFormsEquivSection_apply_apply, coe_adTensorialFormsEquivAdjointBundleForms,
    adjointBundleForm_apply, inFrame_apply]
  have h := pullbackAt_apply α.val x X
  refine congrArg (fun w : EG ↦ mk G _ (AdjointModule.of (I := IG) (G := G) w)) (Eq.trans ?_ h.symm)
  exact congrArg _ (funext fun i ↦ by fin_cases i; rfl)

/-- The action of `ad(P)`-valued one-forms on the section of `ξ` is, in the frame `p`, the bracket
with `ξ(p)`. -/
private theorem oneFormAction_inFrame [∀ x, Nonempty (P x)] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) (x : M) (w : CoordinateSpace n →L[ℝ] EG) :
    oneFormAction I₀ IG P (AdjointModule IG G) x (inFrame P IG x w)
        (adTensorialZeroFormsEquivSection ξ x) =
      inFrame P IG x (ContinuousLinearMap.compL ℝ (CoordinateSpace n) EG EG
        (β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
          ⟨x, (trivializationAt G P x).symm x 1⟩) 0)) w) := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [adTensorialZeroFormsEquivSection_apply_eq_mk ξ ((trivializationAt G P x).symm x 1)]
  refine (oneFormAction_apply x _ _ X).trans ?_
  rw [inFrame_apply, inFrame_apply]
  refine (infinitesimalAction_mk _ _ _).trans (congrArg (mk G _) ?_)
  have halg (a z : GroupLieAlgebra IG G) : ⁅AdjointModule.of (I := IG) (G := G) a,
      AdjointModule.of z⁆ = AdjointModule.of (β a z) := by rw [hβ, AdjointModule.of_lie]
  exact (AdjointModule.fundamentalLinearMap_eq_lie _ _).trans (halg _ _)

variable [IG.Boundaryless]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge transform of `Θ + η` by `exp ξ`, seen from the connection form `Θ`**: the tensorial
one-form `Φ_{exp ξ}^* (Θ + η) - Θ`, for a section `ξ` of the adjoint bundle and a tensorial one-form
`η`, both given by their equivariant forms on the total space of `P`. -/
def expGaugeTransform (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) : adTensorialForms G P I₀ IG 1 :=
  haveI : T2Space G := IG.t2Space_of_lieGroup ∞
  ⟨SmoothForm.mpullback (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
      (ξ.val.val y 0 : GroupLieAlgebra IG G))
      (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) (Θ + η.val) - Θ,
    mem_adTensorialForms.2 (((hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
      ).mpullback_gaugeMap (mulInvariantExp_mem_gaugeGroup
        (mem_adTensorialForms.1 ξ.property))).isAdTensorialForm_sub hΘ)⟩

/-- The connection form `Θ + expGaugeTransform hΘ ξ η` is the gauge transform of `Θ + η` by
`exp ξ`. -/
theorem add_coe_expGaugeTransform (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    Θ + (expGaugeTransform hΘ ξ η).val =
      SmoothForm.mpullback (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G)
        (ξ.val.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp) (Θ + η.val) :=
  add_sub_cancel _ _

/-- In the frame `p`, the covariant derivative of the section of `ξ` is `dξ + [Θ, ξ(p)]`. -/
private theorem smoothCovariantDerivative_eq_inFrame [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0) (x : M) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative
        (adTensorialZeroFormsEquivSection ξ) x =
      inFrame P IG x (pullbackAt (mextDerivₗ (𝓘(ℝ, CoordinateSpace n).prod IG) 0 ξ.val) x +
        ContinuousLinearMap.compL ℝ (CoordinateSpace n) EG EG
          (β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
            ⟨x, (trivializationAt G P x).symm x 1⟩) 0)) (pullbackAt Θ x)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
    adTensorialOneFormsEquivSection_apply_eq, coe_adCovariantDeriv]
  congr 1
  ext1 X
  rw [pullbackAt_apply, gaugeCovariantDeriv_val, add_apply, pullbackAt_apply, mextDerivₗ_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    pullbackAt_apply]

/-- In the frame `p`, the transform of `Θ + η` by `exp ξ` is the exponential of the affine vector
field `a ↦ dξ + [a, ξ(p)]`. -/
private theorem pullbackAt_expGaugeTransform [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΘ : IsConnectionForm Θ) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) (x : M) :
    pullbackAt (expGaugeTransform hΘ ξ η).val x =
      ContinuousLinearMap.affineExp (ContinuousLinearMap.compL ℝ (CoordinateSpace n) EG EG
          (β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
            ⟨x, (trivializationAt G P x).symm x 1⟩) 0)))
        (pullbackAt (mextDerivₗ (𝓘(ℝ, CoordinateSpace n).prod IG) 0 ξ.val) x)
        (pullbackAt Θ x + pullbackAt η.val x) - pullbackAt Θ x := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  ext1 X
  have h := (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
    ).mpullback_gaugeMap_mulInvariantExp_apply hβ (mem_adTensorialForms.1 ξ.property)
      (ManifoldTotalSpace.homeomorph G P ⟨x, (trivializationAt G P x).symm x 1⟩)
      (mfderiv I₀ (𝓘(ℝ, CoordinateSpace n).prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ⟨y, (trivializationAt G P x).symm y 1⟩) x X)
  have hX := ContinuousLinearMap.map_affineExp (ContinuousLinearMap.apply ℝ EG X)
    (T := ContinuousLinearMap.compL ℝ (CoordinateSpace n) EG EG (β.flip (ξ.val.val
      (ManifoldTotalSpace.homeomorph G P ⟨x, (trivializationAt G P x).symm x 1⟩) 0)))
    (T' := β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
      ⟨x, (trivializationAt G P x).symm x 1⟩) 0)) (fun _ ↦ rfl)
    (pullbackAt (mextDerivₗ (𝓘(ℝ, CoordinateSpace n).prod IG) 0 ξ.val) x)
    (pullbackAt Θ x + pullbackAt η.val x)
  simp only [ContinuousLinearMap.apply_apply, add_apply, pullbackAt_apply, mextDerivₗ_apply] at hX
  rw [sub_apply, pullbackAt_apply, pullbackAt_apply, hX]
  exact congrArg (· - _) h

omit [IG.Boundaryless] in
/-- The power series of the exponential of the affine vector field `w ↦ b + [w, ξ(p)]`, carried to
`ad(P)`-valued one-forms at `x` by the frame `p`. -/
private theorem hasSum_inFrame [∀ x, Nonempty (P x)]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (ξ : adTensorialForms G P I₀ IG 0) (x : M) (b c a : CoordinateSpace n →L[ℝ] EG) :
    HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ •
      ((fun b ↦ oneFormAction I₀ IG P (AdjointModule IG G) x b
        (adTensorialZeroFormsEquivSection ξ x))^[k]
        (inFrame P IG x (b + ContinuousLinearMap.compL ℝ (CoordinateSpace n) EG EG
            (β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
              ⟨x, (trivializationAt G P x).symm x 1⟩) 0)) c) +
          oneFormAction I₀ IG P (AdjointModule IG G) x (inFrame P IG x a)
            (adTensorialZeroFormsEquivSection ξ x))))
      (inFrame P IG x (ContinuousLinearMap.affineExp (ContinuousLinearMap.compL ℝ
          (CoordinateSpace n) EG EG (β.flip (ξ.val.val (ManifoldTotalSpace.homeomorph G P
            ⟨x, (trivializationAt G P x).symm x 1⟩) 0))) b (c + a) - c) - inFrame P IG x a) :=
  haveI : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  hasSum_map_affineExp_sub (inFrame P IG x) _ _ (fun w ↦ oneFormAction_inFrame hβ ξ x w) b c a

/-- The difference of `Φ_{exp ξ}^* (Θ + η) - Θ` and `η`, as an `ad(P)`-valued one-form, is given at
every point by the power series of the exponential of the affine vector field `b ↦ ∇ξ + [b, ξ]`. -/
private theorem hasSum_expGaugeTransform (hΘ : IsConnectionForm Θ)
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
    adTensorialOneFormsEquivSection_apply_eq, pullbackAt_expGaugeTransform hβ hΘ]
  exact hasSum_inFrame hβ ξ x _ _ _

variable [T2Space M] [CompactSpace M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

/-- **Smooth gauge transformations.** Let `Θ` be a connection form, `ξ` a smooth section of `ad P`
and `η` a smooth one-form with values in `ad P`. Then `exp(ξ) · η`, the exponential of the
infinitesimal gauge transformation `ξ` on the Sobolev space of one-forms
(`CovariantDerivative.sobolevGaugeExp`), is the class of `Φ_{exp ξ}^* (Θ + η) - Θ`: the gauge
transform of the connection `Θ + η` by `exp ξ`, seen from the base connection `Θ`. -/
theorem sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform (hΘ : IsConnectionForm Θ)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ξ : adTensorialForms G P I₀ IG 0)
    (η : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs
        (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))
        (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection (expGaugeTransform hΘ ξ η)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  exact (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp_ofContMDiffSection A B _
    hs _ (hasSum_expGaugeTransform hΘ ξ η)

end Fibre

section Slice

variable [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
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

end Slice

end TauCeti.AssociatedBundle
