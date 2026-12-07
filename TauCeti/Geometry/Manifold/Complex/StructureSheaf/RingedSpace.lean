/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback

/-!
# The holomorphic locally ringed space of a complex manifold

A charted space on a complex model with corners, equipped with its sheaf of holomorphic
functions `TauCeti.holomorphicStructureSheaf`, is a sheafed space of commutative rings
(`TauCeti.holomorphicStructureSheaf.sheafedSpace`). Its stalks are local rings
(`TauCeti.holomorphicStructureSheaf.instIsLocalRingStalk`), so it is a locally ringed space
(`TauCeti.holomorphicStructureSheaf.locallyRingedSpace`).

For a boundaryless finite-dimensional model, `TauCeti.holomorphicStructureSheaf.smoothSheafIso`
identifies this sheaf with the structure sheaf of Mathlib's `ChartedSpace.locallyRingedSpace`.
The present definitions need no such hypothesis on the model. They are the ringed spaces of
normalizations of nodal curves, whose glued structure sheaves are subsheaves of direct images of
holomorphic structure sheaves.

A complex analytic map `f : X → Y` gives the morphism
`TauCeti.holomorphicStructureSheaf.locallyRingedSpaceHom` of these locally ringed spaces, which is
`f` on points and precomposition with `f` on sections; its stalk maps are the pullbacks of germs
`TauCeti.holomorphicStructureSheaf.stalkPrecomp`, which preserve values and are therefore local.
It is functorial (`TauCeti.holomorphicStructureSheaf.locallyRingedSpaceHom_id`,
`TauCeti.holomorphicStructureSheaf.locallyRingedSpaceHom_comp`), and it pulls constant functions
back to constant functions
(`TauCeti.holomorphicStructureSheaf.locallyRingedSpaceHom_c_app_top_algebraMap`). An analytic open
embedding with analytic local inverses gives an open immersion
(`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom`), because the local
inverses invert its pullbacks of germs
(`TauCeti.holomorphicStructureSheaf.stalkPullback_bijective`). In particular, inclusions of open
subsets give open immersions
(`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom_inclusion`,
`TauCeti.holomorphicStructureSheaf.isOpenImmersion_locallyRingedSpaceHom_subtypeVal`).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Opposite
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- A complex charted space with its sheaf of holomorphic functions. -/
abbrev sheafedSpace : SheafedSpace CommRingCat where
  carrier := TopCat.of X
  presheaf := (holomorphicStructureSheaf I X).presheaf
  IsSheaf := (holomorphicStructureSheaf I X).property

/-- A complex charted space with its sheaf of holomorphic functions, whose stalks are local
rings. -/
abbrev locallyRingedSpace : LocallyRingedSpace where
  toSheafedSpace := sheafedSpace I X
  isLocalRing := instIsLocalRingStalk I X

variable {I X}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The stalk maps of precomposition with an analytic map are the pullbacks of germs. -/
private theorem stalkMap_precomp_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f x)) :
    (PresheafedSpace.Hom.stalkMap
      (⟨TopCat.ofHom ⟨f, hf.continuous⟩, (homOfContMDiff I X f hf).hom⟩ :
        (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
      x).hom s = stalkPrecomp I X f hf x s := by
  obtain ⟨U, hx, g, rfl⟩ := (holomorphicStructureSheaf J Y).presheaf.exists_germ_eq s
  -- The sections of `locallyRingedSpace` are those of the structure sheaf only up to unfolding.
  erw [PresheafedSpace.stalkMap_germ_apply]
  rw [stalkPrecomp_germ, homOfContMDiff_app]
  -- Applying `CommRingCat.ofHom φ` is applying `φ`.
  rfl

/-- **A complex analytic map as a morphism of holomorphic locally ringed spaces.** On points it
is `f`, and on sections it is precomposition with `f`
(`locallyRingedSpaceHom_base_apply`, `locallyRingedSpaceHom_c_app`,
`locallyRingedSpaceHom_c_app_apply`).

The body is exposed because the statement of `stalkMap_locallyRingedSpaceHom_apply` feeds a germ
at `f x` to the stalk map at `(locallyRingedSpaceHom f hf).base x`, which typechecks only when the
points of this morphism are definitionally `f`. -/
@[expose] def locallyRingedSpaceHom (f : X → Y) (hf : ContMDiff I J ω f) :
    locallyRingedSpace I X ⟶ locallyRingedSpace J Y where
  base := TopCat.ofHom ⟨f, hf.continuous⟩
  c := (homOfContMDiff I X f hf).hom
  prop x := by
    -- Pullback of germs is local because the local pullback `stalkPullback` is.
    rw [RingHom.ext (stalkMap_precomp_apply f hf x), ← stalkPullback_eq_stalkPrecomp]
    infer_instance

/-- On points, the morphism attached to an analytic map is the map. -/
@[simp]
theorem locallyRingedSpaceHom_base_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    (locallyRingedSpaceHom f hf).base x = f x :=
  (rfl)

/-- On sections, the morphism attached to an analytic map is precomposition. -/
theorem locallyRingedSpaceHom_c_app (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (locallyRingedSpaceHom f hf).c.app U = CommRingCat.ofHom (precomp I X f hf U) :=
  homOfContMDiff_app I X f hf U

/-- Pointwise, the morphism attached to an analytic map `f` sends a section `s` to `s ∘ f`.

This is not a `simp` lemma: `simp` unfolds the pushforward that types its left-hand side, so the
`simpNF` linter rejects it. -/
theorem locallyRingedSpaceHom_c_app_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (s : (locallyRingedSpace J Y).presheaf.obj U)
    (x : ↥((Opens.map (locallyRingedSpaceHom f hf).base).obj (unop U))) :
    toFun I X (no_index (op ((Opens.map (locallyRingedSpaceHom f hf).base).obj (unop U))))
      ((locallyRingedSpaceHom f hf).c.app U s) x = toFun J Y U s ⟨f x, x.property⟩ :=
  (congrFun (congrArg (toFun I X _) (ConcreteCategory.congr_hom
    (locallyRingedSpaceHom_c_app f hf U) s)) x).trans (precomp_apply I X f hf U s x)

/-- The morphism attached to an analytic map pulls the constant functions back to the constant
functions. -/
theorem locallyRingedSpaceHom_c_app_top_algebraMap (f : X → Y) (hf : ContMDiff I J ω f) (c : ℂ) :
    (locallyRingedSpaceHom f hf).c.app (op ⊤)
        (algebraMap ℂ ((holomorphicStructureSheaf J Y).presheaf.obj (op ⊤)) c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c :=
  holomorphicStructureSheaf.ext fun x ↦
    (locallyRingedSpaceHom_c_app_apply f hf (op ⊤) _ x).trans
      ((algebraMap_apply _ c _).trans (algebraMap_apply _ c _).symm)

/-- On stalks, the morphism attached to an analytic map is pullback of germs. -/
theorem stalkMap_locallyRingedSpaceHom_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f x)) :
    ((locallyRingedSpaceHom f hf).stalkMap x).hom s = stalkPrecomp I X f hf x s :=
  stalkMap_precomp_apply f hf x s

/-- The morphism attached to the identity is the identity. -/
@[simp]
theorem locallyRingedSpaceHom_id :
    locallyRingedSpaceHom (I := I) (J := I) (id : X → X) contMDiff_id = 𝟙 _ := by
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.hext _ _ rfl (heq_of_eq ?_))
  ext U s
  -- The two sides are typed by pushforwards along different but equal maps, so the evaluation
  -- `locallyRingedSpaceHom_c_app_apply` is applied by unification rather than by rewriting.
  exact holomorphicStructureSheaf.ext (locallyRingedSpaceHom_c_app_apply id contMDiff_id (op U) s)

/-- **Analytic open embeddings with analytic local inverses are open immersions.** If `f` is an
analytic open embedding and, at every point `x`, some map `g` that is analytic near `f x` inverts
`f` near `x`, then the morphism attached to `f` is an open immersion of locally ringed spaces. -/
theorem isOpenImmersion_locallyRingedSpaceHom (f : X → Y) (hf : ContMDiff I J ω f)
    (hfo : IsOpenEmbedding f)
    (hinv : ∀ x, ∃ g : Y → X, (∀ᶠ y in 𝓝 (f x), ContMDiffAt J I ω g y) ∧
      ∀ᶠ x' in 𝓝 x, g (f x') = x') :
    LocallyRingedSpace.IsOpenImmersion (locallyRingedSpaceHom f hf) := by
  refine LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hfo (stalk_iso := fun x ↦ ?_)
  obtain ⟨g, hg, hgf⟩ := hinv x
  have hfg : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    filter_upwards [hfo.isOpenMap.image_mem_nhds hgf] with y ⟨x', hx', hy⟩
    rw [← hy, hx']
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑((locallyRingedSpaceHom f hf).stalkMap x).hom = stalkPrecomp I X f hf x :=
    funext (stalkMap_locallyRingedSpaceHom_apply f hf x)
  rw [h, ← stalkPullback_eq_stalkPrecomp]
  exact stalkPullback_bijective _ hg hgf hfg

/-- Near a point of an open subset `U`, the retraction of `X` onto `U` which is the identity on
`U` and sends the rest of `X` to a point `x₀` is holomorphic. It is the local inverse of the
inclusions of `U` in the open immersion instances below. -/
private theorem contMDiffAt_retraction (U : Opens X) [DecidablePred (· ∈ U)] (x₀ : U) {y : X}
    (hy : y ∈ U) : ContMDiffAt I I ω (fun z ↦ if hz : z ∈ U then (⟨z, hz⟩ : U) else x₀) y := by
  -- Near `y`, the retraction read in `X` is the identity of `X`.
  refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff U _ y).mp ?_
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds hy] with y' (hy' : y' ∈ U)
  simp [hy']

/-- **Inclusions of open subsets are open immersions.** For open subsets `U ≤ V` of `X`, the
inclusion `U → V` gives an open immersion of holomorphic locally ringed spaces. -/
instance isOpenImmersion_locallyRingedSpaceHom_inclusion {U V : Opens X} (hUV : U ≤ V) :
    LocallyRingedSpace.IsOpenImmersion (locallyRingedSpaceHom (I := I) (J := I)
      (Opens.inclusion hUV) (contMDiff_inclusion hUV)) := by
  classical
  refine isOpenImmersion_locallyRingedSpaceHom _ _ (Opens.isOpenEmbedding_of_le hUV) fun x ↦
    ⟨fun y ↦ if hy : (y : X) ∈ U then ⟨y, hy⟩ else x, ?_,
      Eventually.of_forall fun x' ↦ by simp [x'.property]⟩
  -- Near a point of `U`, the inverse is the retraction onto `U` after the inclusion `V → X`.
  filter_upwards [(U.isOpen.preimage continuous_subtypeVal).mem_nhds x.property] with y hy
  exact (contMDiffAt_retraction U x hy).comp y contMDiff_subtypeVal.contMDiffAt

/-- **Open subsets are open immersions.** For an open subset `U` of `X`, the inclusion `U → X`
gives an open immersion of holomorphic locally ringed spaces. -/
instance isOpenImmersion_locallyRingedSpaceHom_subtypeVal (U : Opens X) :
    LocallyRingedSpace.IsOpenImmersion (locallyRingedSpaceHom (I := I) (J := I)
      (Subtype.val : U → X) contMDiff_subtypeVal) := by
  classical
  refine isOpenImmersion_locallyRingedSpaceHom _ _ U.isOpenEmbedding' fun x ↦
    ⟨fun y ↦ if hy : y ∈ U then ⟨y, hy⟩ else x, ?_,
      Eventually.of_forall fun x' ↦ by simp [x'.property]⟩
  -- Near a point of `U`, the inverse is the retraction onto `U`.
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact contMDiffAt_retraction U x hy

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- The morphism attached to a composite is the composite of the morphisms.

This is not a `simp` lemma: `simp` does not match its left-hand side, so the `simpNF` linter
rejects it. -/
theorem locallyRingedSpaceHom_comp (f : X → Y) (hf : ContMDiff I J ω f) (g : Y → Z)
    (hg : ContMDiff J K ω g) :
    locallyRingedSpaceHom (g ∘ f) (hg.comp hf) =
      locallyRingedSpaceHom f hf ≫ locallyRingedSpaceHom g hg := by
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.hext _ _ rfl (heq_of_eq ?_))
  ext U s
  -- As for `locallyRingedSpaceHom_id`, the evaluations are applied by unification; the sections
  -- of the composite are pulled back along `g` and then along `f`.
  exact holomorphicStructureSheaf.ext fun x ↦
    (locallyRingedSpaceHom_c_app_apply (g ∘ f) (hg.comp hf) (op U) s x).trans
      ((locallyRingedSpaceHom_c_app_apply f hf
        (op ((Opens.map (locallyRingedSpaceHom g hg).base).obj U))
        ((locallyRingedSpaceHom g hg).c.app (op U) s) x).trans
        (locallyRingedSpaceHom_c_app_apply g hg (op U) s _)).symm

end TauCeti.holomorphicStructureSheaf
