/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Period
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Geometry.Lie.Adjoint.Intertwiner
import TauCeti.Geometry.Lie.Functor

/-!
# Horizontal lifts, holonomy, curvature and covariant derivatives along equivariant maps

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, let `φ : G →* H` be a smooth homomorphism with differential `dφ : 𝔤 → 𝔥`, and let `f : P → Q`
be a smooth fibrewise map equivariant along `φ`. Let `A` and `A'` be connection forms on `P` and
`Q` with `f^* A' = dφ ∘ A`, for instance the pushforward `A'` of `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm`). Then `f` carries horizontal
vectors to horizontal vectors. For horizontal vectors, lifts, holonomy and periods, any continuous
linear map `D` can replace `dφ` in the pullback equation. Only the holonomy comparison among these
four needs equivariance, and there the orbit equation at `p` for a function `φ : G → H` suffices.
The following comparisons hold.

* When the source group model is complete, `f` carries the horizontal lift of a `C²` path through
  `p` to the horizontal lift through `f(p)`. The holonomy of `A'` based at `f(p)` is then the image
  under `φ` of the holonomy of `A` based at `p`.
* If both group models are complete and `f^* η = L ∘ b` for a continuous linear map `L`, the
  horizontal period of `η` along a `C²` path, based at `f(p)`, is the image under `L` of the
  horizontal period of `b` based at `p`.
* When both group models are complete, `f^* F_{A'} = dφ ∘ F_A`. For finite-dimensional group
  models with boundaryless base and target models, `A'` is flat as soon as `dφ` vanishes on the
  values of `F_A`. This holds if these values are central and `φ` is trivial on the kernel of `Ad`
  (`MonoidHom.groupLieAlgebraMap_eq_zero_of_forall_lie_eq_zero`).
* For finite-dimensional boundaryless group models and `G`-equivariant continuous linear maps
  `N : 𝔤 → 𝔥` and `r : 𝔥 → 𝔤`, the extension `b ↦ N_* b` and the
  restriction `η ↦ r ∘ f^* η` of tensorial forms
  (`TauCeti.PrincipalBundle.extendAdTensorialForms`,
  `TauCeti.PrincipalBundle.restrictAdTensorialForms`) commute with the covariant derivatives
  `d_A` and `d_{A'}`, because `N [A(v), a] = [A'(df v), N a]` and `r [A'(df v), T] = [A(v), r T]`.
  For the exterior derivatives of one-forms the base model is also assumed boundaryless.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_fiberwiseMap_mem_horizontalDistribution`:
  horizontal vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.fiberwiseMap_horizontalLift`: horizontal lifts.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_fiberwiseMap`: holonomies.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalPeriod_fiberwiseMap`: horizontal periods.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeCurvature_fiberwiseMap`: curvatures.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_eq_zero_of_mpullback_fiberwiseMap`:
  flatness.
* `TauCeti.PrincipalBundle.IsConnectionForm.adCovariantDeriv_extendAdTensorialForms`,
  `TauCeti.PrincipalBundle.IsConnectionForm.adCovariantDeriv_restrictAdTensorialForms`,
  `TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_extendAdTensorialForms`,
  `TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_restrictAdTensorialForms`:
  covariant derivatives.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6, Proposition 6.1.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj proj_fiberwiseMap)

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ∀ b, P b → Q b} {φ : G →* H}
  {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}

section Lift

variable [CompleteSpace EG] {γ : ℝ → B} {s t : ℝ}
  {p : ManifoldTotalSpace G P}
  {D : EG →L[ℝ] EH}

omit [CompleteSpace EG] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] in
/-- If `f^* A' = D ∘ A` for a continuous linear map `D`, then `f` carries the horizontal vectors
of `A` to horizontal vectors of `A'`. -/
theorem mfderiv_fiberwiseMap_mem_horizontalDistribution
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x)
    (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) (IB.prod IH) (fiberwiseMap (F := G) (F' := H) f) x v ∈
      horizontalDistribution A' (fiberwiseMap (F := G) (F' := H) f x) := by
  rw [mem_horizontalDistribution, ← SmoothForm.mpullback_apply_one _ hf, hAA',
    SmoothForm.coe_mapCoeff D A]
  refine (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans ?_
  rw [mem_horizontalDistribution.1 hv]
  exact map_zero _

/-- Suppose the source group model is complete and a smooth fibrewise map `f` satisfies
`f^* A' = D ∘ A` for a continuous linear map `D` and connection forms `A` and `A'`.
`f` carries the horizontal lift of a `C²` path through `p` to the horizontal lift through `f(p)`.
Outside the initial fibre both lifts are constant. -/
theorem fiberwiseMap_horizontalLift (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    fiberwiseMap f (horizontalLift A γ s p t) =
      horizontalLift A' γ s (fiberwiseMap (F := G) (F' := H) f p) t := by
  by_cases hp : proj G P p = γ s
  · exact hA.apply_horizontalLift_of_mfderiv_mem (h := id) hA' (hf.mdifferentiable (by simp))
      (proj_fiberwiseMap f) (mfderiv_fiberwiseMap_mem_horizontalDistribution hAA') hγ hp t
  · rw [horizontalLift_of_proj_ne A γ s p hp, horizontalLift_of_proj_ne A' γ s _
      (fun h ↦ hp ((proj_fiberwiseMap f p).symm.trans h))]

/-- **Holonomy along an equivariant map.** Suppose the source group model is complete and a
smooth fibrewise map `f` satisfies `f^* A' = D ∘ A` for a continuous linear map `D` and connection
forms `A` and `A'`. If `f(p · g) = f(p) · φ(g)` for a function `φ : G → H` and every `g`,
then the holonomy of `A'` along a `C²` path based at `f(p)` is the image under `φ` of the holonomy
of `A` based at `p`. -/
theorem holonomy_fiberwiseMap (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    {φ : G → H} (hfφ : ∀ g : G, fiberwiseMap f (op g • p) =
      op (φ g) • fiberwiseMap (F := G) (F' := H) f p)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) :
    holonomy A' γ s t (fiberwiseMap (F := G) (F' := H) f p) = φ (holonomy A γ s t p) := by
  by_cases hts : γ t = γ s
  · exact holonomy_apply_of_horizontalLift_eq (φ := φ) hfφ
      (hA.fiberwiseMap_horizontalLift hA' hAA' hγ t) hts
  · rw [holonomy_eq_one_of_ne hts, holonomy_eq_one_of_ne hts]
    apply (op_smul_eq_op_smul_iff (x := fiberwiseMap (F := G) (F' := H) f p)).mp
    simpa only [op_one, one_smul] using hfφ 1

/-- **Horizontal periods along a smooth fibrewise map.** Suppose both group models are complete
and `f^* A' = D ∘ A` for a continuous linear map `D` and connection forms `A` and `A'`.
Let `b` and `η` be one-forms on `P` and `Q` with `f^* η = L ∘ b` for a continuous linear map
`L : 𝔤 → 𝔥`. The horizontal period of `η` along a `C²` path based at `f(p)` is the image under `L`
of the horizontal period of `b` based at `p`. -/
theorem horizontalPeriod_fiberwiseMap [CompleteSpace EH]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff D A)
    {L : EG →L[ℝ] EH} {b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {η : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hη : SmoothForm.mpullback _ hf η = SmoothForm.mapCoeff L b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    horizontalPeriod A' η γ s t (fiberwiseMap (F := G) (F' := H) f p) =
      L (horizontalPeriod A b γ s t p) := by
  have hlift : horizontalLift A' γ s (fiberwiseMap (F := G) (F' := H) f p) =
      fiberwiseMap f ∘ horizontalLift A γ s p :=
    funext fun τ ↦ (hA.fiberwiseMap_horizontalLift hA' hAA' hγ τ).symm
  rw [horizontalPeriod_def, horizontalPeriod_def, hlift, ← pathIntegral_mpullback _
    (fun _ _ ↦ (hf _).mdifferentiableAt (by simp))
    (fun _ _ ↦ mdifferentiable_horizontalLift A γ s p _), pathIntegral_def, pathIntegral_def,
    ← L.intervalIntegral_comp_comm
      (hA.intervalIntegrable_apply_curveVelocity_horizontalLift (s := s) (p := p) hγ b s t)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [mpullback_apply, ← SmoothForm.mpullback_apply _ hf, hη, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply]

end Lift

section Curvature

variable {β : EG →L[ℝ] EG →L[ℝ] EG} {β' : EH →L[ℝ] EH →L[ℝ] EH}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
/-- **Curvature along an equivariant map.** Let `φ : G → H` be a smooth homomorphism and let
`f^* A' = dφ ∘ A`. Then `f^* F_{A'} = dφ ∘ F_A`. -/
theorem mpullback_gaugeCurvature_fiberwiseMap [CompleteSpace EG] [CompleteSpace EH]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A) :
    SmoothForm.mpullback _ hf (gaugeCurvature β' A') =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)
        (gaugeCurvature β A) := by
  rw [mpullback_gaugeCurvature, hAA']
  -- `dφ` preserves brackets, so the curvature of `dφ ∘ A` is `dφ ∘ F_A`.
  refine (mapCoeff_gaugeCurvature (𝔨 := EG) (𝔩 := EH) β β' _ (fun a b ↦ ?_) A).symm
  exact (congrArg _ (hβ a b)).trans
    ((ContMDiffMonoidMorphism.groupLieAlgebraMap_lie
      (⟨φ, hφ⟩ : ContMDiffMonoidMorphism IG IH ∞ G H) a b).trans (hβ' _ _).symm)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **The pushforward of a connection is flat as soon as `dφ` kills the curvature.** Let
`f : P → Q` be equivariant along a smooth homomorphism `φ : G → H`, and let `A'` be a connection
form on `Q` with `f^* A' = dφ ∘ A`. The curvature of `A'` is determined by its pullback
`f^* F_{A'} = dφ ∘ F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeCurvature_fiberwiseMap`), so
`F_{A'} = 0` if `dφ ∘ F_A = 0`. -/
theorem gaugeCurvature_eq_zero_of_mpullback_fiberwiseMap [FiniteDimensional ℝ EG]
    [FiniteDimensional ℝ EH] [IB.Boundaryless] [IH.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆)
    (hφ : ContMDiff IG IH ∞ φ) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hF : ∀ x v, φ.groupLieAlgebraMap IG IH ((gaugeCurvature β A).val x v) = 0) :
    gaugeCurvature β' A' = 0 := by
  refine (hA'.isAdTensorialForm_gaugeCurvature hβ').eq_of_mpullback_fiberwiseMap_eq .zero hf ?_
  rw [mpullback_gaugeCurvature_fiberwiseMap hβ hβ' hφ hAA', map_zero]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  rw [SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
  exact (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans (hF x v)

end Curvature

section CovariantDerivative

variable [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {β' : EH →L[ℝ] EH →L[ℝ] EH} {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH] in
/-- The values of `f^* A'` are the images under `dφ` of the values of `A`. -/
private theorem mpullback_apply_eq
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback _ hf A').val x v = φ.groupLieAlgebraMap IG IH (A.val x v) := by
  rw [hAA', SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
  exact RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
/-- `N [A(v), a] = [(f^* A')(v), N a]` for a `G`-equivariant linear map `N : 𝔤 → 𝔥`. -/
private theorem apply_bracket_eq_bracket_mpullback
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) (a : EG) :
    N (β (A.val x v) a) = β' ((SmoothForm.mpullback _ hf A').val x v) (N a) := by
  rw [mpullback_apply_eq hAA']
  exact (congrArg N (hβ _ _)).trans
    ((φ.apply_lie_eq_lie_groupLieAlgebraMap_of_adjointContinuousLinearMap hφ N hN _ a).trans
      (hβ' _ _).symm)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
/-- `r [(f^* A')(v), T] = [A(v), r T]` for a `G`-equivariant linear map `r : 𝔥 → 𝔤`. -/
private theorem apply_bracket_mpullback_eq_bracket
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) (T : EH) :
    r (β' ((SmoothForm.mpullback _ hf A').val x v) T) = β (A.val x v) (r T) := by
  rw [mpullback_apply_eq hAA']
  exact (congrArg r (hβ' _ _)).trans
    ((φ.apply_lie_groupLieAlgebraMap_eq_lie_of_adjointContinuousLinearMap hφ r hr _ T).trans
      (hβ _ _).symm)

variable [IG.Boundaryless] [IH.Boundaryless]

/-- **Extension of tensorial forms commutes with the covariant derivatives of sections**:
`d_{A'} (N_* ξ) = N_* (d_A ξ)` when `f^* A' = dφ ∘ A`. -/
theorem adCovariantDeriv_extendAdTensorialForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (ξ : adTensorialForms G P IB IG 0) :
    adCovariantDeriv hβ' hA' (extendAdTensorialForms 0 hf hfφ hN ξ) =
      extendAdTensorialForms 1 hf hfφ hN (adCovariantDeriv hβ hA ξ) :=
  adTensorialForms_ext_of_mpullback_fiberwiseMap hf <| by
    rw [mpullback_extendAdTensorialForms, coe_adCovariantDeriv, coe_adCovariantDeriv,
      mpullback_gaugeCovariantDeriv, mpullback_extendAdTensorialForms,
      mapCoeff_gaugeCovariantDeriv_of_forall_apply
        (apply_bracket_eq_bracket_mpullback hβ hβ' hφ hAA' hN)]

/-- **Restriction of tensorial forms commutes with the covariant derivatives of sections**:
`d_A (r ∘ f^* ζ) = r ∘ f^* (d_{A'} ζ)` when `f^* A' = dφ ∘ A`. -/
theorem adCovariantDeriv_restrictAdTensorialForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (ζ : adTensorialForms H Q IB IH 0) :
    adCovariantDeriv hβ hA (restrictAdTensorialForms 0 hf hfφ hr ζ) =
      restrictAdTensorialForms 1 hf hfφ hr (adCovariantDeriv hβ' hA' ζ) :=
  Subtype.ext <| by
    rw [coe_restrictAdTensorialForms, coe_adCovariantDeriv, coe_adCovariantDeriv,
      coe_restrictAdTensorialForms, mpullback_gaugeCovariantDeriv,
      mapCoeff_gaugeCovariantDeriv_of_forall_apply
        (apply_bracket_mpullback_eq_bracket hβ hβ' hφ hAA' hr)]

variable [IB.Boundaryless]

/-- **Extension of tensorial forms commutes with the covariant exterior derivatives of
one-forms**: `d_{A'} (N_* b) = N_* (d_A b)` when `f^* A' = dφ ∘ A`. -/
theorem adCovariantExtDeriv_extendAdTensorialForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (b : adTensorialForms G P IB IG 1) :
    adCovariantExtDeriv hβ' hA' (extendAdTensorialForms 1 hf hfφ hN b) =
      extendAdTensorialForms 2 hf hfφ hN (adCovariantExtDeriv hβ hA b) :=
  adTensorialForms_ext_of_mpullback_fiberwiseMap hf <| by
    rw [mpullback_extendAdTensorialForms, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv,
      mpullback_gaugeCovariantExtDeriv, mpullback_extendAdTensorialForms,
      mapCoeff_gaugeCovariantExtDeriv_of_forall_apply
        (apply_bracket_eq_bracket_mpullback hβ hβ' hφ hAA' hN)]

/-- **Restriction of tensorial forms commutes with the covariant exterior derivatives of
one-forms**: `d_A (r ∘ f^* η) = r ∘ f^* (d_{A'} η)` when `f^* A' = dφ ∘ A`. -/
theorem adCovariantExtDeriv_restrictAdTensorialForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (η : adTensorialForms H Q IB IH 1) :
    adCovariantExtDeriv hβ hA (restrictAdTensorialForms 1 hf hfφ hr η) =
      restrictAdTensorialForms 2 hf hfφ hr (adCovariantExtDeriv hβ' hA' η) :=
  Subtype.ext <| by
    rw [coe_restrictAdTensorialForms, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv,
      coe_restrictAdTensorialForms, mpullback_gaugeCovariantExtDeriv,
      mapCoeff_gaugeCovariantExtDeriv_of_forall_apply
        (apply_bracket_mpullback_eq_bracket hβ hβ' hφ hAA' hr)]

end CovariantDerivative

end TauCeti.PrincipalBundle.IsConnectionForm
