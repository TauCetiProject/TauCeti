/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.GloballyGenerated
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# The linearized operator of a holomorphic curve in a complex manifold

Let `N` be a complex manifold, with its almost complex structure `J`, and let `f : S → N` be a
holomorphic map from a Riemann surface. The linearized Cauchy–Riemann operator `D_f` of `f` as a
`J`-holomorphic curve (`TauCeti.linearizedCauchyRiemannOperator`) acts on the sections of
`f^*(TN, J)`, the pullback of the real tangent bundle with `J` as multiplication by `i`. This file
proves that `D_f` is the operator `∂bar` of the holomorphic vector bundle `f^* T N`
(`TauCeti.linearizedCauchyRiemannOperator_pullbackTangentToFiber`). Indeed in a holomorphic chart of
`N` the structure `J` is the constant multiplication by `i`, so the term of the linearization that
differentiates `J` vanishes, and what remains is `∂bar` of the coordinates of the section
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_ofComplexManifold_apply`). The bundles
`f^* T N` and `f^*(TN, J)` have the same fibres but different constructions of their charts; they
are identified by the smooth bundle map `TauCeti.pullbackTangentToFiber`. The holomorphic structure
of `f^* T N` comes from `TauCeti.IsPseudoholomorphic.contMDiffVectorBundle_pullback_tangentSpace`.

It follows that `f` is regular, that is `D_f` is onto, when `H¹(S, f^* T N) = 0`
(`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_dbarSmoothL_surjective`). If the holomorphic
vector fields on `N` take every value at the points of the image of `f`, then `f^* T N` is globally
generated, so on a closed surface of genus zero `f` is regular
(`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_evalLinearMap_surjective`), also in the
Sobolev realizations `W^{1,p} → Lᵖ`, `1 < p < ∞`
(`TauCeti.sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalLinearMap_surjective`). On any
Riemann
surface the same condition at one point `f x` makes the evaluation at `x` of the solutions of
`D_f ξ = 0` onto (`TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq`), which is the
transversality of evaluation maps needed to match solutions at the nodes of a nodal curve.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Sections 3.1 and 3.3.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Lemma 10.
-/

public section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

omit [FiniteDimensional ℂ E] in
/-- In coordinates, for the target structure `i`, the normalized linearization is `∂bar` of the
direction. -/
private theorem normalizedCauchyRiemannLinearization_eq {J : E → E →L[ℝ] E} {u ξ : ℂ → E} {x : ℂ}
    (hJ : J =ᶠ[𝓝 (u x)] fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ E) (v : ℂ) :
    normalizedCauchyRiemannLinearization (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) J u ξ x v =
      (2⁻¹ : ℝ) • (fderiv ℝ ξ x v + Complex.I • fderiv ℝ ξ x (Complex.I • v)) := by
  have hd : fderiv ℝ J (u x) = 0 := by rw [hJ.fderiv_eq, fderiv_const_apply]
  rw [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply, hd,
    hJ.self_of_nhds]
  simp only [ContinuousLinearMap.lsmul_apply, smul_apply, ContinuousLinearMap.id_apply, zero_apply,
    sub_zero, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  rw [add_comm]

omit [FiniteDimensional ℂ E] in
/-- **The linearization at a map into a complex manifold is `∂bar` of coordinates.** At `x` the
normalized linearization of a smooth map `f` into a complex manifold, in the direction of a section
`ξ` along `f`, is `∂bar` of the coordinates of `ξ` in the chart at `f x`: in this chart the complex
structure of the target is multiplication by `i`, whose derivative vanishes. -/
theorem normalizedManifoldCauchyRiemannLinearization_ofComplexManifold_apply
    (f : C^∞⟮𝓘(ℝ, ℂ), S; 𝓘(ℝ, E), N⟯) (ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace 𝓘(ℝ, E))) y)
    (x : S) (v : ℂ) :
    normalizedManifoldCauchyRiemannLinearization f (ofComplexManifold E N) ξ x v =
      (ofComplexManifold ℂ S).dbarFunction
        (Manifold.sectionCoord ℝ (F := E) f ξ (f x)) x v := by
  have hu : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) x f (extChartAt 𝓘(ℝ, ℂ) x x) =
      extChartAt 𝓘(ℝ, E) (f x) (f x) := by simp [writtenInExtChartAt]
  have hJ : (ofComplexManifold E N).inChart (f x) =ᶠ[𝓝 (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) x f
      (extChartAt 𝓘(ℝ, ℂ) x x))] fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ E := by
    rw [hu]
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (f x)] with z hz
    exact inChart_ofComplexManifold hz
  rw [normalizedManifoldCauchyRiemannLinearization_apply]
  refine (normalizedCauchyRiemannLinearization_eq hJ v).trans ?_
  have h := (ofComplexManifold ℂ S).dbarFunction_apply
    (Manifold.sectionCoord ℝ (F := E) f ξ (f x)) x v
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm] at h
  refine Eq.trans ?_ h.symm
  -- The two sides evaluate the same derivative at `i v`, read in `ℂ` and in the tangent space.
  have hL (L : ℂ →L[ℝ] E) {w : ℂ} (hw : w = Complex.I • v) :
      (2⁻¹ : ℝ) • (L v + Complex.I • L (Complex.I • v)) = (2⁻¹ : ℝ) • (L v + Complex.I • L w) := by
    rw [hw]
  exact hL _ (ofComplexManifold_apply_tangentSpace (E := ℂ) x v)

/-- The pullback `f^* T N` of the holomorphic tangent bundle along a holomorphic curve `f` is a
holomorphic vector bundle of class `C^n` for every `n`, including `n = ω`. -/
theorem IsPseudoholomorphic.contMDiffVectorBundle_pullback_tangentSpace
    {f : C^∞⟮𝓘(ℝ, ℂ), S; 𝓘(ℝ, E), N⟯} {n : ℕ∞ω}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (ofComplexManifold E N) f) :
    ContMDiffVectorBundle n E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℂ) := by
  have : IsManifold 𝓘(ℂ, E) (n + 1) N := .of_ne_zero _ (by simp) ‹IsManifold 𝓘(ℂ, E) ∞ N›
  have := TangentBundle.contMDiffVectorBundle (I := 𝓘(ℂ, E)) (M := N) (n := n)
  exact Bundle.Pullback.contMDiffVectorBundle hf.contMDiff_ofComplexManifold

section Pullback

variable (f : C^∞⟮𝓘(ℝ, ℂ), S; 𝓘(ℝ, E), N⟯)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- The holomorphic tangent bundle of the target, pulled back along `f`. -/
local notation "fT" => ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E)))

/-- The complex structure `x ↦ J (f x)` on the pullback of the real tangent bundle of `N`. -/
local notation "Jf" => (pullbackComplexStructure (ofComplexManifold E N) f)

local instance instVectorBundleRealPullbackTangent : VectorBundle ℝ E fT :=
  VectorBundle.restrictScalars ℝ ℂ E fT

local instance instVectorBundleRealPullbackFiber : VectorBundle ℝ G (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-- For a smooth map `f` from a Riemann surface into a complex manifold `N`, the **identification of
the two complex pullbacks** of the tangent bundle: from the pullback `f^*(T N)` of the holomorphic
tangent bundle to the bundle `f^*(TN, J)` of the real tangent bundle with the almost complex
structure `J` of `N`. On fibres it is the identity of the real tangent space
(`TauCeti.fiberEquiv_pullbackTangentToFiber_apply`). -/
def pullbackTangentToFiber :
    Cₛ^∞⟮𝓘(ℝ, ℂ); E →L[ℝ] G, fun x : S ↦ (fT) x →L[ℝ] (Jf).Fiber x⟯ where
  toFun x := (((Jf).fiberEquiv x).symm :
      ((f : S → N) *ᵖ (TangentSpace 𝓘(ℝ, E))) x →L[ℝ] (Jf).Fiber x).comp
    (TangentSpace.complexToRealEquiv (E := E) (f x)).toContinuousLinearMap
  contMDiff_toFun := by
    have hJ (x : S) := (ofComplexManifold E N).contMDiffAt_pullbackComplexStructure (f.contMDiff x)
    refine (contMDiff_hom_bundle_iff _).2 ?_
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
        (fun p : TotalSpace E fT ↦
          TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace 𝓘(ℝ, E))) p.proj
            (TangentSpace.complexToRealEquiv (f p.proj) p.snd)) :=
      (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
        ((TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) N ∞).comp
          (Bundle.Pullback.contMDiff_lift f f.contMDiff)).congr fun p ↦
            (congrArg (TotalSpace.mk' E (f p.proj))
              (TangentSpace.complexToRealEquiv_apply (f p.proj) p.snd)).trans
              (TangentBundle.restrictScalarsHomeomorph_apply ℝ N (f p.proj) p.snd).symm⟩
    exact ((Jf).contMDiff_totalSpace_fiberEquiv_symm G hJ).comp h

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- Read in the real tangent space, `TauCeti.pullbackTangentToFiber` is the identity. -/
@[simp]
theorem fiberEquiv_pullbackTangentToFiber_apply (x : S) (v : (fT) x) :
    (Jf).fiberEquiv x (pullbackTangentToFiber f G x v) =
      TangentSpace.complexToRealEquiv (E := E) (f x) v :=
  ((Jf).fiberEquiv x).apply_symm_apply _

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- `TauCeti.pullbackTangentToFiber` is complex linear: multiplication by `i` on the holomorphic
tangent bundle is the almost complex structure of the underlying real manifold. -/
theorem pullbackTangentToFiber_I_smul (x : S) (v : (fT) x) :
    pullbackTangentToFiber f G x (Complex.I • v) =
      Complex.I • pullbackTangentToFiber f G x v := by
  apply ((Jf).fiberEquiv x).injective
  have hI (w : TangentSpace 𝓘(ℂ, E) (f x)) : TangentSpace.complexToRealEquiv (f x) (Complex.I • w) =
      ofComplexManifold E N (f x) (TangentSpace.complexToRealEquiv (f x) w) := by
    rw [TangentSpace.complexToRealEquiv_apply, TangentSpace.complexToRealEquiv_apply, map_smul]
    exact (ofComplexManifold_apply_tangentSpace (E := E) (f x) _).symm
  rw [(Jf).fiberEquiv_I_smul, fiberEquiv_pullbackTangentToFiber_apply,
    fiberEquiv_pullbackTangentToFiber_apply, pullbackComplexStructure_apply]
  exact hI v

omit [IsManifold 𝓘(ℂ) ∞ S] in
/-- `TauCeti.pullbackTangentToFiber` is bijective on every fibre. -/
theorem pullbackTangentToFiber_bijective (x : S) :
    Function.Bijective (pullbackTangentToFiber f G x) :=
  ((TangentSpace.complexToRealEquiv (E := E) (f x)).toEquiv.trans
    ((Jf).fiberEquiv x).symm.toEquiv).bijective

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ) ∞ S] in
/-- In the preferred trivializations at `x` and `f x`, the pullback of the holomorphic tangent
bundle and the real tangent bundle have the same coordinates. -/
private theorem trivializationAt_pullback_tangentSpace_snd {x y : S}
    (hy : f y ∈ (chartAt E (f x)).source) (u : (fT) y) :
    (trivializationAt E fT x ⟨y, u⟩).2 =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x)).continuousLinearMapAt ℝ (f y)
        (TangentSpace.complexToRealEquiv (E := E) (f y) u) := by
  have hy' : f y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  refine Eq.trans ?_ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x)
    ).continuousLinearMapAt_apply_of_mem ℝ hy' (TangentSpace.complexToRealEquiv (f y) u)).symm
  have h := TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ N (f x) ⟨f y, u⟩ hy
  have h' : TangentBundle.restrictScalarsHomeomorph ℝ N ⟨f y, u⟩ =
      ⟨f y, TangentSpace.complexToRealEquiv (E := E) (f y) u⟩ :=
    (TangentBundle.restrictScalarsHomeomorph_apply ℝ N (f y) u).trans
      (congrArg (TotalSpace.mk' E (f y)) (TangentSpace.complexToRealEquiv_apply (f y) u).symm)
  rw [h'] at h
  -- The trivialization of a pullback at `x` is by definition that of the bundle at `f x`.
  exact (congrArg Prod.snd h).symm

variable [ContMDiffVectorBundle 1 E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℂ)]

/-- **The linearized operator of a holomorphic curve is `∂bar`.** Let `f` be a holomorphic map from
a Riemann surface into a complex manifold `N`, so that the pullback `f^*(T N)` of the holomorphic
tangent bundle is a holomorphic vector bundle. For a section `σ` of `f^*(T N)` differentiable at
`x`, the linearized operator `D_f` at `x` takes `σ` to `∂bar σ`, both read in the bundle
`f^*(TN, J)` through `TauCeti.pullbackTangentToFiber`. -/
theorem linearizedCauchyRiemannOperator_pullbackTangentToFiber {σ : Π x : S, (fT) x} {x : S}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := fT) y (σ y)) x) :
    linearizedCauchyRiemannOperator f (ofComplexManifold E N)
        (fun y ↦ pullbackTangentToFiber f G y (σ y)) x =
      (pullbackTangentToFiber f G x).comp (dbarSection ℂ E σ x) := by
  refine ContinuousLinearMap.ext fun v ↦ ((Jf).fiberEquiv x).injective ?_
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply, ContinuousLinearMap.comp_apply,
    fiberEquiv_pullbackTangentToFiber_apply]
  simp only [fiberEquiv_pullbackTangentToFiber_apply]
  refine (normalizedManifoldCauchyRiemannLinearization_ofComplexManifold_apply f _ x v).trans ?_
  set e := trivializationAt E fT x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hcoord : Manifold.sectionCoord ℝ (F := E) f
      (fun y ↦ TangentSpace.complexToRealEquiv (E := E) (f y) (σ y)) (f x) =ᶠ[𝓝 x]
        fun y ↦ (e ⟨y, σ y⟩).2 := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds E (f x))] with y hy
    rw [Manifold.sectionCoord_apply]
    exact (trivializationAt_pullback_tangentSpace_snd f hy (σ y)).symm
  -- The trivialization at `x` is the identity on the fibre over `x`.
  have he (w : E) : TangentSpace.complexToRealEquiv (E := E) (f x) (e.symmL ℝ x w) = w := by
    have h := trivializationAt_pullback_tangentSpace_snd f (mem_chart_source E (f x))
      (e.symmL ℝ x w)
    rw [Manifold.continuousLinearMapAt_trivializationAt_self, e.symmL_apply hx,
      e.apply_mk_symm hx] at h
    rw [e.symmL_apply hx]
    exact h.symm
  rw [hcoord.dbarFunction_eq, dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ]
  exact (he _).symm

end Pullback

/-! ### Regularity from holomorphic vector fields on the target -/

section Surjective

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space S] {f : C^∞⟮𝓘(ℝ, ℂ), S; 𝓘(ℝ, E), N⟯}

local instance instVectorBundleRealPullbackTangentSurjective :
    VectorBundle ℝ E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) :=
  VectorBundle.restrictScalars ℝ ℂ E _

local instance instVectorBundleRealPullbackFiberSurjective :
    VectorBundle ℝ G (pullbackComplexStructure (ofComplexManifold E N) f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- If every smooth `(0,1)`-form with values in the pullback `f^*(T N)` of the holomorphic tangent
bundle along a holomorphic curve `f` is `∂bar` of a smooth section, then the linearized operator
`D_f` is onto on smooth sections. In terms of cohomology, `H¹(S, f^* T N) = 0` implies that `f` is
regular. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_dbarSmoothL_surjective [SigmaCompactSpace S]
    [ContMDiffVectorBundle ∞ E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℂ)]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (ofComplexManifold E N) f)
    (h : Function.Surjective (dbarSmoothL E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))))) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hf) := by
  have : ContMDiffVectorBundle ∞ E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ ‹_›
  rw [dbarSmoothL_def] at h
  rw [linearizedCauchyRiemannSmoothL_def]
  exact IsRealCauchyRiemannOperator.smoothL_surjective_of_bundleMap (pullbackTangentToFiber f G)
    (pullbackTangentToFiber_I_smul f G) _ _ _ _
    (fun x ↦ (pullbackTangentToFiber_bijective f G x).2) (fun σ x v ↦ DFunLike.congr_fun
      (linearizedCauchyRiemannOperator_pullbackTangentToFiber f G
        ((σ.contMDiff x).mdifferentiableAt (by simp))) v) h

omit [T2Space S] in
/-- **Evaluation of the kernel of the linearized operator.** Let `f` be a holomorphic curve in a
complex manifold `N`. If the global holomorphic vector fields on `N` take every value at `f x`, then
the smooth solutions `ξ` of `D_f ξ = 0` take every value at `x`: along `f`, holomorphic vector
fields on `N` are solutions. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) (ofComplexManifold E N) f) {x : S}
    (hN : Function.Surjective (ContMDiffSection.evalLinearMap 𝓘(ℂ, E) E ∞
      (TangentSpace 𝓘(ℂ, E) : N → Type _) (f x)))
    (v : (pullbackComplexStructure (ofComplexManifold E N) f).Fiber x) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf), ξ x = v := by
  have : ContMDiffVectorBundle ∞ E ((f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℂ) :=
    hf.contMDiffVectorBundle_pullback_tangentSpace
  obtain ⟨w, rfl⟩ := (pullbackTangentToFiber_bijective f G x).2 v
  obtain ⟨X, hX⟩ := hN w
  rw [ContMDiffSection.evalLinearMap_apply] at hX
  -- The section `y ↦ X (f y)` of `f^* T N` is holomorphic, hence smooth and killed by `∂bar`.
  let σ : Cₛ^∞⟮𝓘(ℂ); E, (f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))⟯ :=
    X.pullback ⟨f, hf.contMDiff_ofComplexManifold⟩
  have hσ (y : S) : MDifferentiableAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) y (σ y)) y :=
    (σ.contMDiff y).mdifferentiableAt (by simp)
  let σℝ : Cₛ^∞⟮𝓘(ℝ, ℂ); E, (f : S → N) *ᵖ (TangentSpace 𝓘(ℂ, E))⟯ := ⟨σ.restrictScalars ℝ, by
    simpa only [modelWithCornersSelf_restrictScalars] using (σ.restrictScalars ℝ).contMDiff⟩
  have hσℝ : ⇑σℝ = σ := σ.coe_restrictScalars
  refine ⟨(pullbackTangentToFiber f G).clmApplyLinearMap σℝ, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    ext y u
    have hzero : dbarSection ℂ E σℝ y = 0 := hσℝ ▸ (hσ y).dbarSection_eq_zero
    have hφ : ⇑((pullbackTangentToFiber f G).clmApplyLinearMap σℝ) =
        fun y ↦ pullbackTangentToFiber f G y (σℝ y) := funext fun y ↦ by
      rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply]
    rw [linearizedCauchyRiemannSmoothL_apply, hφ,
      linearizedCauchyRiemannOperator_pullbackTangentToFiber f G
        ((σℝ.contMDiff y).mdifferentiableAt (by simp)), hzero]
    simp
  · rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply]
    exact congrArg (pullbackTangentToFiber f G x)
      ((congrFun hσℝ x).trans ((X.pullback_apply _ x).trans hX))

end Surjective

section GenusZero

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {f : C^∞⟮𝓘(ℝ, ℂ), M; 𝓘(ℝ, E), N⟯}

/-- **Regularity of genus-zero curves from holomorphic vector fields.** Let `f` be a holomorphic
curve from a compact connected Riemann surface `M` with `χ(M) > 0` into a complex manifold `N`. If
at every point of the image of `f` the global holomorphic vector fields on `N` take every value,
then the linearized operator `D_f` is onto on smooth sections: `f` is regular. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_evalLinearMap_surjective
    (hχ : 0 < eulerChar M)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold E N) f)
    (hN : ∀ x, Function.Surjective (ContMDiffSection.evalLinearMap 𝓘(ℂ, E) E ∞
      (TangentSpace 𝓘(ℂ, E) : N → Type _) (f x))) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hf) := by
  have : ContMDiffVectorBundle ∞ E ((f : M → N) *ᵖ (TangentSpace 𝓘(ℂ, E))) 𝓘(ℂ) :=
    hf.contMDiffVectorBundle_pullback_tangentSpace
  refine linearizedCauchyRiemannSmoothL_surjective_of_dbarSmoothL_surjective G hf
    (dbarSmoothL_surjective_of_evalLinearMap_surjective hχ fun x v ↦ ?_)
  -- Pull back a holomorphic vector field on `N` with the value `v` at `f x`.
  obtain ⟨X, hX⟩ := hN x v
  exact ⟨X.pullback ⟨f, hf.contMDiff_ofComplexManifold⟩,
    (ContMDiffSection.evalLinearMap_apply x _).trans ((X.pullback_apply _ x).trans
      ((ContMDiffSection.evalLinearMap_apply (f x) X).symm.trans hX))⟩

/-- **Regularity of genus-zero curves from holomorphic vector fields, on Sobolev sections.** Let `f`
be a holomorphic curve from a compact connected Riemann surface `M` with `χ(M) > 0` into a complex
manifold `N`. If at every point of the image of `f` the global holomorphic vector fields on `N` take
every value, then for `1 < p < ∞` the linearized operator
`D_f : W^{1,p}(M, f^* T N) → Lᵖ(M, Λ^{0,1} ⊗ f^* T N)` is onto. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalLinearMap_surjective
    (hχ : 0 < eulerChar M)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold E N) f)
    (hN : ∀ x, Function.Surjective (ContMDiffSection.evalLinearMap 𝓘(ℂ, E) E ∞
      (TangentSpace 𝓘(ℂ, E) : N → Type _) (f x)))
    (A : FiniteBundleAtlas ℂ M G (pullbackComplexStructure (ofComplexManifold E N) f).Fiber)
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f (ofComplexManifold E N) G
        hf).sobolevL A (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f
          (ofComplexManifold E N) G hf) volume p) := by
  rw [← IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ hp hp_top,
    ← linearizedCauchyRiemannSmoothL_def]
  exact linearizedCauchyRiemannSmoothL_surjective_of_evalLinearMap_surjective G hχ hf hN

end GenusZero

end TauCeti
