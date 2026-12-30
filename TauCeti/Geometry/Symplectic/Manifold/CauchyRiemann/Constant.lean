/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.GloballyGenerated
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# Constant pseudoholomorphic curves are regular in genus zero

Let `(N, J)` be an almost complex manifold and `f : S → N` the constant curve with value `t` on a
Riemann surface `S`. A section of `f^*TN` is a map `ξ : S → T_t N`, and the linearized operator of
`f` is

`D_f ξ = ½ (dξ + J_t ∘ dξ ∘ i)`

(`TauCeti.normalizedManifoldCauchyRiemannLinearization_const_apply`): the term of the linearization
which differentiates `J` contains `df = 0`. So `D_f` is the operator `∂bar` on functions with values
in the complex vector space `(T_t N, J_t)`, for every `J`, integrable or not. Two consequences
follow.

* The constant maps `S → T_t N` solve `D_f ξ = 0`, so the solutions take every value at every point
  (`TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_forall_eq`).
* If `S` is closed and connected of genus zero, then `∂bar` is onto on vector-valued functions
  (`TauCeti.dbarSmoothL_trivial_surjective_of_eulerChar_pos`), so constant curves are regular:
  `D_f` is onto on smooth sections
  (`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_forall_eq`) and as an operator
  `W^{1,p} → Lᵖ`, `1 < p < ∞`
  (`TauCeti.sobolevL_linearizedCauchyRiemannOperator_surjective_of_forall_eq`). In genus `g > 0`
  this fails for `dim N > 0`: the index is `m (2 - 2 g)`, with `m = dim_ℂ T_t N`, while the kernel
  contains the constants, of real dimension `2 m`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the linearized operator).
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  (J : SmoothAlmostComplexStructure I N)

/-- In coordinates, the normalized linearization at a constant map with value `a` is the
`(0,1)`-part of the differential of the direction, for the complex structure `J a`: the term with
the derivative of `J` contains the derivative of the map, which vanishes. -/
private theorem normalizedCauchyRiemannLinearization_const {K : E → E →L[ℝ] E} {a : E}
    (hK : ∀ e, K a (K a e) = -e) (ζ : ℂ → E) (z v : ℂ) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) K (fun _ ↦ a) ζ z v =
      (2⁻¹ : ℝ) • (fderiv ℝ ζ z v + K a (fderiv ℝ ζ z (Complex.I • v))) := by
  rw [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    fderiv_fun_const]
  simp only [_root_.zero_apply, map_zero, sub_zero, map_sub, hK, sub_neg_eq_add,
    lsmul_apply]
  rw [add_comm]

/-- **The linearization at a constant curve.** At the constant curve with value `t` a direction is a
map `ξ : S → T_t N`, and the normalized linearization is `ξ ↦ ½ (dξ + J_t ∘ dξ ∘ i)`, the
`(0,1)`-part of `dξ` for the complex structure `J_t` of `T_t N`. No derivative of `J` enters, so
`J` need not be integrable. -/
theorem normalizedManifoldCauchyRiemannLinearization_const_apply [IsManifold 𝓘(ℂ) ∞ S] (t : N)
    (ξ : S → TangentSpace I t) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI ζ : S → E := ξ
    letI T : E →L[ℝ] E := J.toEndomorphism t
    normalizedManifoldCauchyRiemannLinearization
        (ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) J ξ x v =
      (2⁻¹ : ℝ) • (mvfderiv 𝓘(ℝ, ℂ) ζ x v +
        T (mvfderiv 𝓘(ℝ, ℂ) ζ x (ofComplexManifold ℂ S x v))) := by
  let ζ : S → E := ξ
  let T : E →L[ℝ] E := J.toEndomorphism t
  have hJt : J.inChart t (extChartAt I t t) = T := J.inChart_extChartAt_self t
  have hT (e : E) : J.inChart t (extChartAt I t t) (J.inChart t (extChartAt I t t) e) = -e := by
    rw [hJt]
    -- `T` is `J.toEndomorphism t` with `T_t N` read as the model space `E`, which it is by
    -- definition. `rw` does not see through this identification, so `J² = -1` is applied as a term.
    exact DFunLike.congr_fun (J.square_neg t) e
  have hcoord : Manifold.sectionCoord ℝ (F := E) (V := (TangentSpace I : N → Type _))
      (fun _ : S ↦ t) ξ t = ζ := Manifold.sectionCoord_const_self t ξ
  have hd : mvfderiv 𝓘(ℝ, ℂ) ζ x =
      fderiv ℝ (ζ ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) :=
    mvfderiv_eq_fderiv_comp_extChartAt_symm
  have key := normalizedCauchyRiemannLinearization_const hT
    (Manifold.sectionCoord ℝ (F := E) (V := (TangentSpace I : N → Type _)) (fun _ : S ↦ t) ξ t ∘
      (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) v
  rw [hJt] at key
  -- The reading of the constant map in the chart at `t` is constant, and the two sides evaluate the
  -- same derivative at `i v`, read in `ℂ` and in the tangent space.
  have hL (L : ℂ →L[ℝ] E) (v : ℂ) {w : ℂ} (hw : w = Complex.I • v) :
      (2⁻¹ : ℝ) • (L v + T (L (Complex.I • v))) = (2⁻¹ : ℝ) • (L v + T (L w)) := by rw [hw]
  exact (normalizedManifoldCauchyRiemannLinearization_apply _ J ξ x v).trans <|
    key.trans <| by
      rw [hcoord, ← hd]
      exact (hL _ v (ofComplexManifold_apply_tangentSpace (E := ℂ) x v))

/-! ### The linearized operator is `∂bar` on functions -/

section Frame

variable [FiniteDimensional ℝ E] (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] (t : N)

/-- The complex structure `J_t` on the pullback of the tangent bundle along the constant curve. -/
local notation "Jt" => (pullbackComplexStructure J (ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯))

local instance instVectorBundleRealPullbackConst : VectorBundle ℝ G (Jt).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G (Jt).Fiber

/-- A complex linear isomorphism from the model fibre `G` to `(T_t N, J_t)`, read as a real linear
map to `T_t N`. -/
private def constantFrame : G ≃L[ℝ] TangentSpace I t :=
  (((trivializationAt G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber t
    ).continuousLinearEquivAt ℂ t (FiberBundle.mem_baseSet_trivializationAt' t)
      ).symm.restrictScalars' ℝ).trans
    ((J.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv t)

private theorem constantFrame_I_smul (w : G) :
    constantFrame J G t (Complex.I • w) = J.toEndomorphism t (constantFrame J G t w) := by
  simp [constantFrame]

/-- The complex bundle map from the trivial bundle with fibre `G` to the pullback of `(TN, J)`
along the constant curve with value `t`, given by a complex linear isomorphism `G ≃ T_t N`. -/
private def constantBundleMap :
    Cₛ^∞⟮𝓘(ℝ, ℂ); G →L[ℝ] G, fun x : S ↦ Trivial S G x →L[ℝ] (Jt).Fiber x⟯ where
  toFun x := (((Jt).fiberEquiv x).symm :
      (((ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : S → N) *ᵖ (TangentSpace I)) x →L[ℝ]
        (Jt).Fiber x).comp (constantFrame J G t : G →L[ℝ] TangentSpace I t)
  contMDiff_toFun := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) I ∞ (ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :=
      ContMDiffMap.contMDiff _
    have hA : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] E)) ∞ (fun x : S ↦
        TotalSpace.mk' (G →L[ℝ] E) (E := fun x : S ↦ Trivial S G x →L[ℝ]
          (((ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : S → N) *ᵖ (TangentSpace I)) x) x
            (constantFrame J G t : G →L[ℝ] TangentSpace I t)) := by
      have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, E)) ∞
          (fun q : S × G ↦ TotalSpace.mk' E (E := (TangentSpace I : N → Type _)) t
            (constantFrame J G t q.2)) := fun q ↦ by
        refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩
        -- `L` is the frame with `T_t N` read as the model space `E`, which it is by definition, so
        -- that smoothness of a continuous linear map between normed spaces applies. The closing
        -- step compares `L` with `constantFrame` through this identification, so it is a term.
        let L : G →L[ℝ] E := (constantFrame J G t : G →L[ℝ] TangentSpace I t)
        refine (L.contMDiff.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
          (.of_forall fun p ↦ ?_)
        exact ((trivializationAt E (TangentSpace I) t).continuousLinearMapAt_apply_of_mem ℝ
          (FiberBundle.mem_baseSet_trivializationAt' t) _).symm.trans
            (Manifold.continuousLinearMapAt_trivializationAt_self t _)
      exact (Bundle.Pullback.contMDiff_hom_trivial_section_iff (F := E) (IB := I)
        (E := (TangentSpace I : N → Type _))
        (ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) hc
          fun _ ↦ (constantFrame J G t : G →L[ℝ] TangentSpace I t)).2 h
    exact fun x ↦ (((Jt).contMDiff_hom_fiberEquiv_symm G
      fun x ↦ J.contMDiffAt_pullbackComplexStructure (hc x)) x).clm_bundle_comp
        (V₁ := Trivial S G) (hA x)

private theorem fiberEquiv_constantBundleMap_apply (x : S) (w : G) :
    (Jt).fiberEquiv x (constantBundleMap (S := S) J G t x w) = constantFrame J G t w :=
  ((Jt).fiberEquiv x).apply_symm_apply _

private theorem constantBundleMap_I_smul (x : S) (w : Trivial S G x) :
    constantBundleMap (S := S) J G t x (Complex.I • w) =
      Complex.I • constantBundleMap (S := S) J G t x w := by
  apply ((Jt).fiberEquiv x).injective
  rw [(Jt).fiberEquiv_I_smul, fiberEquiv_constantBundleMap_apply,
    fiberEquiv_constantBundleMap_apply, pullbackComplexStructure_apply]
  exact constantFrame_I_smul J G t w

private theorem constantBundleMap_surjective (x : S) :
    Function.Surjective (constantBundleMap (S := S) J G t x) :=
  ((Jt).fiberEquiv x).symm.surjective.comp (constantFrame J G t).surjective

/-- In the frame `constantBundleMap`, the linearized operator at a constant curve is `∂bar` on
functions. -/
private theorem linearizedCauchyRiemannOperator_constantBundleMap [IsManifold 𝓘(ℂ) ∞ S]
    {s : S → G} {x : S} (hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) s x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearizedCauchyRiemannOperator (ContMDiffMap.const t : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) J
        (fun y ↦ constantBundleMap (S := S) J G t y (s y)) x v =
      constantBundleMap (S := S) J G t x ((ofComplexManifold ℂ S).dbarFunction s x v) := by
  let L : G →L[ℝ] E := (constantFrame J G t : G →L[ℝ] TangentSpace I t)
  let T : E →L[ℝ] E := J.toEndomorphism t
  have hd (w : TangentSpace 𝓘(ℝ, ℂ) x) : mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ L (s y)) x w =
      L (mvfderiv 𝓘(ℝ, ℂ) s x w) := L.mvfderiv_comp_apply hs w
  apply ((Jt).fiberEquiv x).injective
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply, fiberEquiv_constantBundleMap_apply]
  simp only [fiberEquiv_constantBundleMap_apply]
  refine (normalizedManifoldCauchyRiemannLinearization_const_apply J t _ x v).trans ?_
  rw [SmoothAlmostComplexStructure.dbarFunction_apply, map_smul, map_add, constantFrame_I_smul]
  -- The goal is stated in `T_t N` with `constantFrame J G t` and `J.toEndomorphism t`, while `hd`
  -- is an equation in the model space `E` with `L` and `T`, which are these maps with `T_t N` read
  -- as `E` by definition. `rw [hd]` does not find its left side up to this identification, so the
  -- two derivatives are replaced by a term.
  exact congrArg (fun e : E ↦ (2⁻¹ : ℝ) • e)
    (congrArg₂ (fun a b : E ↦ a + T b) (hd v) (hd _))

end Frame

/-! ### Regularity and evaluation of the kernel -/

section Regular

variable [FiniteDimensional ℝ E] [I.Boundaryless] (G : Type*) [NormedAddCommGroup G]
  [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] {J}

local instance instVectorBundleRealPullbackConstant (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    VectorBundle ℝ G (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

/-- **Evaluation of the kernel at a constant curve.** Let `f` be a constant curve in an almost
complex manifold, on any Riemann surface. The smooth solutions of `D_f ξ = 0` take every value at
every point: the constant sections are solutions. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_forall_eq
    [IsManifold 𝓘(ℂ) ∞ S] {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {t : N} (hft : ∀ x, f x = t) (x : S)
    (v : (J.pullbackComplexStructure f).Fiber x) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G hf), ξ x = v := by
  obtain rfl : f = ContMDiffMap.const t := ContMDiffMap.ext hft
  obtain ⟨w, rfl⟩ := constantBundleMap_surjective (S := S) J G t x v
  refine ⟨(constantBundleMap (S := S) J G t).clmApplyLinearMap
    (ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) S ∞ w), ?_, ?_⟩
  · refine (mem_ker_linearizedCauchyRiemannSmoothL_iff hf).2 fun y u ↦ ?_
    have hφ : ⇑((constantBundleMap (S := S) J G t).clmApplyLinearMap
        (ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) S ∞ w)) =
          fun y ↦ constantBundleMap (S := S) J G t y w := funext fun y ↦ by
      rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply,
        ContMDiffSection.trivialConst_apply]
    have h0 : (ofComplexManifold ℂ S).dbarFunction (fun _ : S ↦ w) y = 0 := by
      simp
    rw [hφ,
      linearizedCauchyRiemannOperator_constantBundleMap J G t (s := fun _ ↦ w)
        mdifferentiableAt_const, h0]
    simp
  · rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply,
      ContMDiffSection.trivialConst_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {f : C^∞⟮𝓘(ℝ, ℂ), M; I, N⟯}

/-- **Constant curves of genus zero are regular.** For a constant curve `f` from a compact connected
Riemann surface `M` with `χ(M) > 0` into an almost complex manifold, the linearized operator `D_f`
is onto from the smooth sections to the smooth `(0,1)`-forms. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_forall_eq (hχ : 0 < eulerChar M)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ M) J f) {t : N} (hft : ∀ x, f x = t) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G hf) := by
  obtain rfl : f = ContMDiffMap.const t := ContMDiffMap.ext hft
  have h := dbarSmoothL_trivial_surjective_of_eulerChar_pos (F := G) hχ
  rw [dbarSmoothL_def] at h
  rw [linearizedCauchyRiemannSmoothL_def]
  refine IsRealCauchyRiemannOperator.smoothL_surjective_of_bundleMap (constantBundleMap J G t)
    (constantBundleMap_I_smul J G t) _ _ _ _ (constantBundleMap_surjective J G t)
    (fun σ x v ↦ ?_) h
  have hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) (fun y ↦ σ y) x :=
    Trivial.mdifferentiableAt_section_iff.1 ((σ.contMDiff x).mdifferentiableAt (by simp))
  rw [dbarSection_trivial hσ]
  exact linearizedCauchyRiemannOperator_constantBundleMap J G t hσ v

/-- **Constant curves of genus zero are regular, on Sobolev sections.** For a constant curve `f`
from a compact connected Riemann surface `M` with `χ(M) > 0` into an almost complex manifold and
`1 < p < ∞`, the linearized operator `D_f : W^{1,p} → Lᵖ` is onto. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_forall_eq (hχ : 0 < eulerChar M)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ M) J f) {t : N} (hft : ∀ x, f x = t)
    (A : FiniteBundleAtlas ℂ M G (J.pullbackComplexStructure f).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p) := by
  rw [← IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective A _ _ hp hp_top,
    ← linearizedCauchyRiemannSmoothL_def]
  exact linearizedCauchyRiemannSmoothL_surjective_of_forall_eq G hχ hf hft

end Regular

end TauCeti
