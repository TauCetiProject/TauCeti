/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Tangential

/-!
# The linearized operator of a pseudoholomorphic curve with moving domain

Let `f : S → N` be a pseudoholomorphic curve from a Riemann surface to a manifold with a smooth
almost complex structure `J`. This file relates its linearized operator `D_f`
(`TauCeti.linearizedCauchyRiemannOperator`) to the holomorphic tangent bundle `TS` of the domain.

The differential of `f` is a smooth map `TS → f^*(TN, J)` of complex vector bundles
(`TauCeti.differentialSection`), and `D_f` restricts along it to the Cauchy–Riemann operator of the
holomorphic bundle `TS`: for a section `a` of `TS`,

`D_f (df · a) = df ∘ ∂bar a`

(`TauCeti.linearizedCauchyRiemannOperator_differentialSection`).

The curve can also be deformed by varying the complex structure `j` of the domain. In the direction
`δj` the operator `½ (df + J ∘ df ∘ j)` varies by `df ∘ η` for the `TS`-valued `(0,1)`-form
`η = ½ j ∘ δj`. The linearized operator with moving domain is therefore
`(ξ, η) ↦ D_f ξ + df ∘ η` (`TauCeti.movingDomainLinearization`). By the identity above it vanishes
on the pairs `(df · a, -∂bar a)`, the infinitesimal reparametrizations
(`TauCeti.movingDomainLinearization_differentialSection_neg_dbarSmoothL`).

## Main definitions

* `TauCeti.differentialSection`: `df` as a smooth section of the bundle of real linear maps from
  `TS` to `f^*(TN, J)`.
* `TauCeti.differentialZeroOneSectionsMap`: the map `η ↦ df ∘ η` on smooth `(0,1)`-forms.
* `TauCeti.linearizedCauchyRiemannSmoothL`: `D_f` as a real linear map on smooth sections.
* `TauCeti.movingDomainLinearization`: the linearized operator with moving domain.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), 347–407.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H N S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackMovingDomain : VectorBundle ℝ G (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentMovingDomain : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-! ### The differential as a bundle map -/

/-- The **differential** `df : TS → f^*(TN, J)` of a smooth map `f` from a Riemann surface, as a
smooth real linear bundle map from the holomorphic tangent bundle of `S`. It is complex linear
where `f` is pseudoholomorphic (`TauCeti.differentialSection_I_smul`). -/
def differentialSection :
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun x : S ↦ TangentSpace 𝓘(ℂ, ℂ) x →L[ℝ] (Jf).Fiber x⟯ where
  toFun x := (((Jf).fiberEquiv x).symm :
      ((f : S → N) *ᵖ (TangentSpace I)) x →L[ℝ] (Jf).Fiber x).comp
    ((mfderiv 𝓘(ℝ, ℂ) I f x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (f x)).comp
      (TangentSpace.complexToRealEquiv (E := ℂ) x).toContinuousLinearMap)
  contMDiff_toFun := by
    have hJ (x : S) := J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)
    refine (contMDiff_hom_bundle_iff _).2 ?_
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
        (fun p : TotalSpace ℂ TS ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) p.proj
          (mfderiv 𝓘(ℝ, ℂ) I f p.proj (TangentSpace.complexToRealEquiv p.proj p.snd))) :=
      (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
        ((f.contMDiff.contMDiff_tangentMap (by simp)).comp
          (TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) S ∞)).congr fun p ↦ by
            rw [Function.comp_apply, TangentBundle.restrictScalarsHomeomorph_apply ℝ S p.proj p.snd,
              ← TangentSpace.complexToRealEquiv_apply]
            rfl⟩
    exact ((Jf).contMDiff_totalSpace_fiberEquiv_symm G hJ).comp h

/-- Read in the real bundle `f^*TN`, the bundle map `TauCeti.differentialSection` is the manifold
derivative of `f`. -/
@[simp]
theorem fiberEquiv_differentialSection_apply (x : S) (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    (Jf).fiberEquiv x (differentialSection G f J x v) =
      mfderiv 𝓘(ℝ, ℂ) I f x (TangentSpace.complexToRealEquiv x v) :=
  ((Jf).fiberEquiv x).apply_symm_apply _

variable {f J} in
/-- Where `f` is pseudoholomorphic, its differential `TS → f^*(TN, J)` is complex linear. -/
theorem differentialSection_I_smul {x : S}
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f x) (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    differentialSection G f J x (Complex.I • v) =
      Complex.I • differentialSection G f J x v := by
  apply ((Jf).fiberEquiv x).injective
  -- Multiplication by `i` on `TS` is the almost complex structure of the underlying real manifold.
  have hI : TangentSpace.complexToRealEquiv x (Complex.I • v) =
      ofComplexManifold ℂ S x (TangentSpace.complexToRealEquiv x v) := by
    rw [TangentSpace.complexToRealEquiv_apply, TangentSpace.complexToRealEquiv_apply, map_smul]
    exact (ofComplexManifold_apply_tangentSpace (E := ℂ) x _).symm
  rw [(Jf).fiberEquiv_I_smul, fiberEquiv_differentialSection_apply,
    fiberEquiv_differentialSection_apply, pullbackComplexStructure_apply]
  exact (congrArg _ hI).trans
    (hf.mfderiv_apply_commute (TangentSpace.complexToRealEquiv x v))

/-- The differential of an immersion is injective on the fibres. -/
theorem differentialSection_injective {x : S}
    (hf : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f x)) :
    Function.Injective (differentialSection G f J x) := fun v w h ↦ by
  have h' := congrArg ((Jf).fiberEquiv x) h
  rw [fiberEquiv_differentialSection_apply, fiberEquiv_differentialSection_apply] at h'
  exact (TangentSpace.complexToRealEquiv x).injective (hf h')

section ZeroOne

variable {f J} (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The map `η ↦ df ∘ η` from the smooth `TS`-valued `(0,1)`-forms to the smooth `(0,1)`-forms with
values in `f^*(TN, J)`, for a pseudoholomorphic curve `f`. -/
def differentialZeroOneSectionsMap :
    smoothZeroOneSections ℂ TS →ₗ[ℝ] smoothZeroOneSections G (Jf).Fiber :=
  smoothZeroOneSectionsMap (differentialSection G f J) fun _ v ↦
    differentialSection_I_smul G (hf.isPseudoholomorphicAt _) v

/-- `TauCeti.differentialZeroOneSectionsMap` is the action of the bundle map
`TauCeti.differentialSection` on `(0,1)`-forms. -/
theorem differentialZeroOneSectionsMap_def :
    differentialZeroOneSectionsMap G hf =
      smoothZeroOneSectionsMap (differentialSection G f J) fun _ v ↦
        differentialSection_I_smul G (hf.isPseudoholomorphicAt _) v :=
  (rfl)

@[simp]
theorem differentialZeroOneSectionsMap_apply (η : smoothZeroOneSections ℂ TS) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (differentialZeroOneSectionsMap G hf η).val x v = differentialSection G f J x (η.val x v) := by
  rw [differentialZeroOneSectionsMap_def, smoothZeroOneSectionsMap_apply]

end ZeroOne

/-! ### The linearized operator on tangent sections -/

/-- `∂bar` of a vector field on a Riemann surface at `x` is the conjugate Wirtinger derivative of
its representative in the chart at `x`. -/
private theorem dbarSection_tangentSpace_apply {a : Π x : S, TangentSpace 𝓘(ℂ, ℂ) x} {x : S}
    (ha : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (a y)) x)
    (v : ℂ) :
    TangentSpace.complexToRealEquiv x (dbarSection ℂ ℂ a x v) =
      conjWirtingerDeriv (VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm
        (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) (range 𝓘(ℝ, ℂ)))
        (extChartAt 𝓘(ℝ, ℂ) x x) v := by
  set e := trivializationAt ℂ TS x
  set c := extChartAt 𝓘(ℝ, ℂ) x x
  -- In the chart at `x`, the vector field is given by its coordinates in `e`.
  have hcoord : VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm
      (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) (range 𝓘(ℝ, ℂ)) =ᶠ[𝓝 c]
      (fun y ↦ (e ⟨y, a y⟩).2) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with z hz
    have hy := (extChartAt 𝓘(ℝ, ℂ) x).map_target hz
    have h := VectorField.mpullbackWithin_extChartAt_symm_apply
      (fun y ↦ TangentSpace.complexToRealEquiv y (a y)) hy
    rw [(extChartAt 𝓘(ℝ, ℂ) x).right_inv hz] at h
    rw [h, Function.comp_apply]
    have h' := TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ S x
      ⟨(extChartAt 𝓘(ℝ, ℂ) x).symm z, a _⟩ (by simpa using hy)
    rw [TangentBundle.restrictScalarsHomeomorph_apply,
      ← TangentSpace.complexToRealEquiv_apply] at h'
    exact congrArg Prod.snd h'
  have hv := (ofComplexManifold ℂ S).dbarFunction_apply (fun y ↦ (e ⟨y, a y⟩).2) x v
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm] at hv
  -- The trivialization at `x` is the identity on the fibre over `x`.
  have he (w : ℂ) : TangentSpace.complexToRealEquiv x (e.symmL ℝ x w) = w := by
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have h := Manifold.symmL_trivializationAt_self (𝕜 := ℂ) (I := 𝓘(ℂ, ℂ)) x w
    rw [Trivialization.symmL_apply _ hx] at h
    rw [Trivialization.symmL_apply _ hx]
    exact (TangentSpace.complexToRealEquiv_apply x _).trans h
  have hL (L : ℂ →L[ℝ] ℂ) {w : ℂ} (hw : w = Complex.I • v) :
      (2⁻¹ : ℝ) • (L v + Complex.I • L w) = (2⁻¹ : ℂ) • (L v + Complex.I • L (Complex.I • v)) := by
    rw [hw, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  rw [hcoord.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply,
    dbarSection_eq_symmL_comp_dbarFunction_trivializationAt ha]
  exact (he _).trans (hv.trans (hL _ (ofComplexManifold_apply_tangentSpace (E := ℂ) x v)))

variable [I.Boundaryless]

variable {f J} in
omit [FiniteDimensional ℝ E] in
/-- The linearization of a pseudoholomorphic curve in the direction `df · Y` of a vector field `Y`
is `df` applied to the conjugate Wirtinger derivative of `Y` in the chart at the point. -/
private theorem normalizedManifoldCauchyRiemannLinearization_mfderiv {x : S}
    (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f y)
    {Y : Π x : S, TangentSpace 𝓘(ℝ, ℂ) x}
    (hY : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun y ↦ (Y y : TangentBundle 𝓘(ℝ, ℂ) S)) x) (v : ℂ) :
    normalizedManifoldCauchyRiemannLinearization f J (fun y ↦ mfderiv 𝓘(ℝ, ℂ) I f y (Y y)) x v =
      mfderiv 𝓘(ℝ, ℂ) I f x (conjWirtingerDeriv (VectorField.mpullbackWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (extChartAt 𝓘(ℝ, ℂ) x).symm Y (range 𝓘(ℝ, ℂ))) (extChartAt 𝓘(ℝ, ℂ) x x) v) := by
  refine (normalizedManifoldCauchyRiemannLinearization_apply _ _ _ _ _).trans
    (Eq.trans ?_ (normalizedCauchyRiemannLinearization_writtenInExtChartAt_tangential
      ((f.contMDiff x).of_le (by simp)) hY hf v))
  -- In the charts at `x` and `f x`, the section `df · Y` is the derivative of the coordinate
  -- expression of `f` along that of `Y`.
  have hsym : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  have h := (Manifold.sectionCoord_mfderiv_eventuallyEq (I := 𝓘(ℝ, ℂ)) (J := I)
    ((f.contMDiff x).of_le (by simp)) Y).comp_tendsto hsym
  have h' := eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (I := 𝓘(ℝ, ℂ))
    (f := extChartAt I (f x) ∘ f) (U := Y) (x := x)
  rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at h'
  simp only [fderivWithin_univ] at h'
  have h'' := (h.trans h'.symm).normalizedCauchyRiemannLinearization_eq
    (j := ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (J := J.inChart (f x))
    (u := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f)
  rw [ModelWithCorners.Boundaryless.range_eq_univ]
  exact congrArg (fun L : ℂ →L[ℝ] E ↦ L v) h''

variable {f J} in
/-- **The linearized operator on tangent sections.** Let `f` be pseudoholomorphic near `x`, and let
`a` be a section of the holomorphic tangent bundle of the domain, differentiable at `x`. Then
`D_f (df · a) = df ∘ ∂bar a` at `x`. -/
theorem linearizedCauchyRiemannOperator_differentialSection {x : S}
    (hf : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f y)
    {a : Π x : S, TangentSpace 𝓘(ℂ, ℂ) x}
    (ha : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ y (a y)) x) :
    linearizedCauchyRiemannOperator f J (fun y ↦ differentialSection G f J y (a y)) x =
      (differentialSection G f J x).comp (dbarSection ℂ ℂ a x) := by
  refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
  let Y : Π y : S, TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ TangentSpace.complexToRealEquiv y (a y)
  have hY : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun y ↦ (Y y : TangentBundle 𝓘(ℝ, ℂ) S)) x := by
    refine ((TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) S 1).mdifferentiable
      one_ne_zero _ |>.comp x ha).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    rw [Function.comp_apply, TangentBundle.restrictScalarsHomeomorph_apply,
      ← TangentSpace.complexToRealEquiv_apply]
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply, ContinuousLinearMap.comp_apply,
    fiberEquiv_differentialSection_apply]
  simp only [fiberEquiv_differentialSection_apply]
  exact (normalizedManifoldCauchyRiemannLinearization_mfderiv hf hY v).trans
    (congrArg (mfderiv 𝓘(ℝ, ℂ) I f x) (dbarSection_tangentSpace_apply ha v).symm)

/-! ### The linearized operator with moving domain -/

variable {f J} (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- The linearized operator `D_f` of a pseudoholomorphic curve on smooth sections: the real linear
map `ξ ↦ D_f ξ` from the smooth sections of `f^*(TN, J)` to the smooth `(0,1)`-forms with values in
it. -/
def linearizedCauchyRiemannSmoothL :
    Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯ →ₗ[ℝ] smoothZeroOneSections G (Jf).Fiber :=
  (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf).smoothL
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf)

/-- `TauCeti.linearizedCauchyRiemannSmoothL` is the action of the real Cauchy–Riemann operator
`TauCeti.linearizedCauchyRiemannOperator` on smooth sections. -/
theorem linearizedCauchyRiemannSmoothL_def :
    linearizedCauchyRiemannSmoothL G hf =
      (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf).smoothL
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) :=
  (rfl)

@[simp]
theorem linearizedCauchyRiemannSmoothL_apply (ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯) (x : S) :
    (linearizedCauchyRiemannSmoothL G hf ξ).val x = linearizedCauchyRiemannOperator f J ξ x := by
  rw [linearizedCauchyRiemannSmoothL_def, IsRealCauchyRiemannOperator.smoothL_apply]

/-- **The square of `df`.** On smooth sections, `D_f (df · a) = df ∘ ∂bar a`: the linearized
operator restricts to `∂bar` on the image of the holomorphic tangent bundle of the domain. -/
theorem differentialZeroOneSectionsMap_comp_dbarSmoothL :
    differentialZeroOneSectionsMap G hf ∘ₗ dbarSmoothL ℂ TS =
      linearizedCauchyRiemannSmoothL G hf ∘ₗ
        (differentialSection G f J).clmApplyLinearMap.restrictScalars ℝ := by
  ext a x v
  have h := linearizedCauchyRiemannOperator_differentialSection G (f := f) (J := J) (x := x)
    (.of_forall hf.isPseudoholomorphicAt) ((a.contMDiff x).mdifferentiableAt (by simp))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, differentialZeroOneSectionsMap_apply,
    ContMDiffSection.dbarSmoothL_apply, linearizedCauchyRiemannSmoothL_apply]
  refine (DFunLike.congr_fun h v).symm.trans ?_
  congr 2
  ext y
  simp

/-- **The linearized operator with moving domain** of a pseudoholomorphic curve `f`: the map
`(ξ, η) ↦ D_f ξ + df ∘ η` on pairs of a smooth section `ξ` of `f^*(TN, J)` and a smooth `TS`-valued
`(0,1)`-form `η`. The form `η` stands for a variation of the complex structure of the domain: when
the structure `j` of `S` varies in the direction `δj`, the operator `½ (df + J ∘ df ∘ j)` varies by
`df ∘ η` with `η = ½ j ∘ δj`. -/
abbrev movingDomainLinearization :
    (Cₛ^∞⟮𝓘(ℝ, ℂ); G, (Jf).Fiber⟯ × smoothZeroOneSections ℂ TS) →ₗ[ℝ]
      smoothZeroOneSections G (Jf).Fiber :=
  (linearizedCauchyRiemannSmoothL G hf).coprod (differentialZeroOneSectionsMap G hf)

/-- **Infinitesimal reparametrizations.** The linearized operator with moving domain vanishes on
`(df · a, -∂bar a)` for every smooth vector field `a` on the domain: moving the curve along `a` is
the same as moving the complex structure of the domain against `a`. -/
theorem movingDomainLinearization_differentialSection_neg_dbarSmoothL
    (a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯) :
    movingDomainLinearization G hf
      ((differentialSection G f J).clmApplyLinearMap a, -dbarSmoothL ℂ TS a) = 0 := by
  rw [LinearMap.coprod_apply, map_neg, ← sub_eq_add_neg, sub_eq_zero]
  exact (LinearMap.congr_fun (differentialZeroOneSectionsMap_comp_dbarSmoothL G hf) a).symm

end TauCeti
