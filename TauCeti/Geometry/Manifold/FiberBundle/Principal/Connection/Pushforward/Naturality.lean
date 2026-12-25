/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Geometry.Lie.Functor

/-!
# Horizontal lifts, holonomy and curvature along equivariant maps

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, let `φ : G →* H` be a homomorphism with differential `dφ : 𝔤 → 𝔥`, and let `f : P → Q` be a
smooth map of fibres which is equivariant along `φ`. Let `A` and `A'` be connection forms on `P` and
`Q` with `f^* A' = dφ ∘ A`, for instance the pushforward `A'` of `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm`). Then `f` carries horizontal
vectors to horizontal vectors, and consequently:

* it carries the horizontal lift of a path through `p` to the horizontal lift through `f(p)`;
* the holonomy of `A'` along a loop, based at `f(p)`, is the image under `φ` of the holonomy of `A`
  based at `p`;
* `f^* F_{A'} = dφ ∘ F_A`, so `A'` is flat as soon as `dφ` vanishes on the values of `F_A`. This
  happens when the values of `F_A` are central and `φ` is trivial on the kernel of `Ad`
  (`MonoidHom.groupLieAlgebraMap_eq_zero_of_forall_lie_eq_zero`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.fiberwiseMap_horizontalLift`: horizontal lifts.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_fiberwiseMap`: holonomies.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_eq_zero_of_mpullback_fiberwiseMap`:
  flatness.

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

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]
  [CompleteSpace EH] [T2Space H] [BoundarylessManifold IH H] {γ : ℝ → B} {s t : ℝ}
  {p : ManifoldTotalSpace G P}

/-- **An equivariant map carries horizontal lifts to horizontal lifts.** If `f^* A' = dφ ∘ A`, the
image under `f` of the horizontal lift of a `C²` path through `p` is the horizontal lift of the path
through `f(p)`. -/
theorem fiberwiseMap_horizontalLift (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (t : ℝ) :
    fiberwiseMap f (horizontalLift A γ s p t) =
      horizontalLift A' γ s (fiberwiseMap (F := G) (F' := H) f p) t := by
  have hd := hA.mdifferentiable_horizontalLift hγ hp
  have hfd := hf.mdifferentiable (by simp)
  have hhor : IsHorizontalMap 𝓘(ℝ, ℝ) (horizontalDistribution A')
      (fiberwiseMap (F := G) (F' := H) f ∘ horizontalLift A γ s p) :=
    (hA.isHorizontalMap_horizontalLift hγ hp).comp_left (fun _ ↦ hfd _) hd fun _ v hv ↦ by
      rw [mem_horizontalDistribution, ← SmoothForm.mpullback_apply_one _ hf, hAA',
        SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A]
      refine (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans ?_
      rw [mem_horizontalDistribution.1 hv]
      exact map_zero _
  have h := hA'.eq_horizontalLift hγ (hfd.comp hd) hhor
    (fun t ↦ by rw [comp_apply, proj_fiberwiseMap, hA.proj_horizontalLift hγ hp]) s
  rw [comp_apply, hA.horizontalLift_self hγ hp] at h
  exact congrFun h t

/-- **Holonomy along an equivariant map**: if `f` is equivariant along `φ` and `f^* A' = dφ ∘ A`,
the holonomy of `A'` along a `C²` loop, based at `f(p)`, is the image under `φ` of the holonomy of
`A` based at `p`. -/
theorem holonomy_fiberwiseMap (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hp : proj G P p = γ s) (hts : γ t = γ s) :
    holonomy A' γ s t (fiberwiseMap (F := G) (F' := H) f p) = φ (holonomy A γ s t p) := by
  refine holonomy_eq_of_horizontalLift_eq ?_
  rw [← hA.fiberwiseMap_horizontalLift hA' hAA' hγ hp,
    hA.horizontalLift_eq_op_holonomy_smul hγ hp hts,
    ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop), unop_op]

end Lift

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **The pushforward of a connection is flat as soon as `dφ` kills the curvature.** Let
`f : P → Q` be equivariant along a smooth homomorphism `φ : G → H`, and let `A'` be a connection
form on `Q` with `f^* A' = dφ ∘ A`. Then `f^* F_{A'} = dφ ∘ F_A`, and the curvature of `A'` is
determined by its pullback along `f`; so `F_{A'} = 0` if `dφ ∘ F_A = 0`. -/
theorem gaugeCurvature_eq_zero_of_mpullback_fiberwiseMap
    [FiniteDimensional ℝ EG] [IB.Boundaryless] [FiniteDimensional ℝ EH] [IH.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {β' : EH →L[ℝ] EH →L[ℝ] EH} (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆)
    (hφ : ContMDiff IG IH ∞ φ) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A)
    (hF : ∀ x v, φ.groupLieAlgebraMap IG IH ((gaugeCurvature β A).val x v) = 0) :
    gaugeCurvature β' A' = 0 := by
  refine (hA'.isAdTensorialForm_gaugeCurvature hβ').eq_of_mpullback_fiberwiseMap_eq .zero hf ?_
  rw [mpullback_gaugeCurvature, hAA', map_zero]
  -- `dφ` preserves brackets, so the curvature of `dφ ∘ A` is `dφ ∘ F_A`.
  refine (mapCoeff_gaugeCurvature (𝔨 := EG) (𝔩 := EH) β β' _ (fun a b ↦ ?_) A).symm.trans
    (SmoothBundleForm.ext fun x v ↦ ?_)
  · exact (congrArg _ (hβ a b)).trans
      ((ContMDiffMonoidMorphism.groupLieAlgebraMap_lie
        (⟨φ, hφ⟩ : ContMDiffMonoidMorphism IG IH ∞ G H) a b).trans (hβ' _ _).symm)
  · rw [SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
    exact (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans (hF x v)

end TauCeti.PrincipalBundle.IsConnectionForm
