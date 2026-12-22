/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Presentation
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.CategoryTheory.Sites.Shrink
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal

/-!
# Quotients of schemes by étale equivalence relations

Let `s, t : R ⟶ U` be a pre-relation of schemes. The fppf quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t` has values in `Type (u + 1)`, while an
algebraic space is a presheaf with values in `Type u`. The big fppf site has cofinal `u`-small
covers, so the sections of the quotient sheaf are `u`-small, and shrinking them gives a sheaf
`quotientSpace s t` with values in `Type u`, the quotient `U/R`, with a projection
`quotientSpace.π s t : h_U ⟶ U/R`. The projection is fppf locally surjective, it is universal
among the `R`-invariant morphisms from `h_U` to an fppf sheaf, and for an equivalence relation its
kernel pair is `h_R`.

Let `s, t` be an étale equivalence relation. A morphism `h_T ⟶ U/R` lifts to `U` over the members of
an fppf covering of `T`, where the base change of the projection is a base change of `s`. Being
étale and being surjective descend along fppf coverings, so the projection is an étale atlas as soon
as it is representable by schemes. Hence `U/R` is an algebraic space if and only if its diagonal is
representable by schemes (`quotientSpace.isAlgebraicSpace_iff`).

The diagonal of `U/R` is representable fppf locally: its base change along `h_{U × U} ⟶ U/R × U/R`
is `(t, s) : R ⟶ U × U`, so for `x, y : h_T ⟶ U/R` there is an fppf covering of `T` over whose
members the locus where `x` and `y` agree is a scheme. Its structure morphism is a monomorphism, and
it is locally of finite type and locally quasi-finite, since these hold for `(t, s)`
(`quotientSpace.exists_cover_isPullback_diag`).

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace s t`: the fppf quotient `U/R` as a presheaf of
  `Type u` on schemes.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpaceIso s t`: its comparison with `quotientSheaf s t`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.π`, `quotientSpace.desc`: the projection, and the
  factorisation of invariant morphisms through it.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isoOfIsKernelPair`: a sheaf `F` with a locally
  surjective morphism `h_U ⟶ F` with kernel pair `h_R` is `U/R`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isoOfEtaleAtlas`: a sheaf `F` with an étale atlas
  `h_U ⟶ F` is `U/(U ×_F U)`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.isSheaf_quotientSpace`: `U/R` is an fppf sheaf.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isKernelPair_π`: the kernel pair of the
  projection is `h_R`, for an equivalence relation.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`: a representable, fppf locally
  surjective morphism `h_U ⟶ F` whose kernel pair is given by an étale equivalence relation is an
  étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.exists_cover_isPullback_diag`: the diagonal of
  `U/R` is fppf locally representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isAlgebraicSpace_iff`: `U/R` is an algebraic
  space if and only if its diagonal is representable by schemes.

## References

* [Stacks Project, Lemma 65.10.4](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Theorem 65.10.5](https://stacks.math.columbia.edu/tag/02WW)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-! ### Morphisms to an fppf sheaf given by a locally surjective morphism from a scheme -/

section LocallySurjective

variable {F : SchemePresheaf.{u}} {R U : Scheme.{u}} {s t : R ⟶ U} {a : yoneda.obj U ⟶ F}

/-- Let `a : h_U ⟶ F` be fppf locally surjective. For two morphisms `x, y : h_T ⟶ F` there is an
fppf covering of `T` over whose members both lift to `U`. -/
theorem exists_fppfCover_yoneda_map_comp_eq [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ v w : 𝒰.X i ⟶ U,
      yoneda.map v ≫ a = yoneda.map (𝒰.f i) ≫ x ∧ yoneda.map w ≫ a = yoneda.map (𝒰.f i) ≫ y := by
  -- Instance search does not find these for the infimum of the two unbundled properties.
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsMultiplicative := .inf
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation)
    (Scheme.fppfTopology.intersection_covering
      (Presheaf.imageSieve_mem Scheme.fppfTopology a (yonedaEquiv x))
      (Presheaf.imageSieve_mem Scheme.fppfTopology a (yonedaEquiv y)))
  -- A point `v` of `U` with image the restriction of `z` gives a lift of `h_T' ⟶ h_T ⟶ F`.
  have key {T' : Scheme.{u}} {f : T' ⟶ T} {z : yoneda.obj T ⟶ F} {v : T' ⟶ U}
      (hv : a.app (op T') v = F.map f.op (yonedaEquiv z)) :
      yoneda.map v ≫ a = yoneda.map f ≫ z :=
    yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      ((congrArg _ (yonedaEquiv_yoneda_map v)).trans (hv.trans (yonedaEquiv_naturality _ _))))
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h𝒰 _ _ ⟨i⟩
  exact ⟨v, w, key hv, key hw⟩

/-- **Étale atlases from étale equivalence relations.** Let `a : h_U ⟶ F` be an fppf locally
surjective morphism of presheaves that is representable by schemes, and whose kernel pair is
`h_R` for an étale equivalence relation `s, t : R ⟶ U`. Then `a` is an étale atlas. -/
theorem EtaleAtlas.of_isKernelPair [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (h : EtaleEquivRel s t) (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    (hr : yoneda.relativelyRepresentable a) : EtaleAtlas a := by
  have key (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [IsZariskiLocalAtTarget P]
      [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hP : P s)
      {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) : P (hr.snd g) := by
    obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_yoneda_map_comp_eq (a := a) g g
    refine MorphismProperty.of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦ ?_
    obtain ⟨v, -, hv, -⟩ := h𝒰 i
    -- Over a member of the cover, the base change of `a` is a base change of `s`.
    have h₁ := ((IsPullback.of_hasPullback s v).map yoneda).paste_horiz hk
    have h₂ := ((IsPullback.of_hasPullback (hr.snd g) (𝒰.f i)).map yoneda).paste_horiz
      (hr.isPullback' g)
    rw [← hv] at h₂
    let e := yoneda.preimageIso (h₂.isoIsPullback _ _ h₁)
    have he : e.hom ≫ pullback.snd s v = pullback.snd (hr.snd g) (𝒰.f i) :=
      yoneda.map_injective (by simp [e])
    rw [← he, P.cancel_left_of_respectsIso]
    exact P.pullback_snd _ _ hP
  -- Mathlib's fpqc-to-fppf descent instance is stated for a bundled `MorphismProperty`, which
  -- instance search does not unify with `@Etale` and `@Surjective`.
  let P : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtTarget P := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  let P' : MorphismProperty Scheme.{u} := @Surjective
  have : P'.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  have hs : Surjective s := ⟨fun x ↦ ⟨h.refl x, by rw [← Scheme.Hom.comp_apply, h.refl_s]; rfl⟩⟩
  exact .of_snd hr (fun T g ↦ key P h.etale_s g) fun T g ↦ key P' hs g

/-- **The diagonal is fppf locally representable.** Let `a : h_U ⟶ F` be an fppf locally surjective
morphism of presheaves whose kernel pair is `h_R` for an étale equivalence relation
`s, t : R ⟶ U`. Then for `x, y : h_T ⟶ F` there is an fppf covering of `T` over whose members the
base change of the diagonal of `F` along `(x, y)` is a morphism of schemes. This morphism is a
monomorphism, in particular separated, and it is locally of finite type and locally
quasi-finite. -/
theorem exists_cover_isPullback_diag [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (h : EtaleEquivRel s t) (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ F),
      IsPullback q (yoneda.map p) (diag F) (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p := by
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_yoneda_map_comp_eq (a := a) x y
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨v, w, hv, hw⟩ := h𝒰 i
  -- `(t, s)` is a monomorphism, and it is locally of finite type and locally quasi-finite because
  -- its composite with the first projection is the étale morphism `t`.
  have := h.jointlyMono₂
  have := h.etale_t
  have : LocallyOfFiniteType (prod.lift t s ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  have : LocallyOfFiniteType (prod.lift t s) := locallyOfFiniteType_of_comp _ prod.fst
  have : LocallyQuasiFinite (prod.lift t s ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  have : LocallyQuasiFinite (prod.lift t s) := .of_comp _ prod.fst
  -- The diagonal pulls back to `(t, s) : R ⟶ U × U`, and then along `(v, w)`.
  have hP : IsLimit (BinaryFan.mk (yoneda.map (prod.fst : U ⨯ U ⟶ U)) (yoneda.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit yoneda _ _ (prodIsProd U U)
  have h₁ := ((IsPullback.of_hasPullback (prod.lift t s) (prod.lift v w)).map yoneda).paste_horiz
    (hk.isPullback_diag hP (j := yoneda.map (prod.lift t s))
      (by rw [← Functor.map_comp, prod.lift_fst]) (by rw [← Functor.map_comp, prod.lift_snd]))
  have h₂ : yoneda.map (prod.lift v w) ≫ prod.lift (yoneda.map prod.fst ≫ a)
      (yoneda.map prod.snd ≫ a) = yoneda.map (𝒰.f i) ≫ prod.lift x y := by
    rw [prod.comp_lift, prod.comp_lift, ← hv, ← hw, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, prod.lift_fst, prod.lift_snd]
  exact ⟨_, _, _, h₂ ▸ h₁, inferInstance, inferInstance, inferInstance⟩

end LocallySurjective

/-! ### The quotient of a scheme by a pre-relation -/

section PreRelation

variable {R U : Scheme.{u}} (s t : R ⟶ U)

/-- The sections of the quotient sheaf `U/R` over every scheme form a `u`-small type. -/
instance small_quotientSheaf_obj : FunctorToTypes.Small.{u} (quotientSheaf s t).obj := by
  have : Presheaf.IsLocallySurjective Scheme.fppfTopology.{u}
      (TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t).hom :=
    TauCeti.CategoryTheory.quotientSheaf.isLocallySurjective_π.{u + 1}
  have (T : Scheme.{u}ᵒᵖ) :
      Small.{u} ((Scheme.fppfTopology.{u}.uliftYoneda.{u + 1}.obj U).obj.obj T) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} (T.unop ⟶ U)))
  exact fun T ↦ GrothendieckTopology.HasCofinalSmallCovers.small_obj.{u} Scheme.fppfTopology
    (TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t).hom
    ((isSheaf_iff_isSheaf_of_type _ _).1 (quotientSheaf s t).property).isSeparated T

/-- The quotient `U/R` of a pre-relation `s, t : R ⟶ U` of schemes for the fppf topology, as a
presheaf of `Type u` on schemes: the quotient sheaf `quotientSheaf s t` with its sections shrunk to
`Type u`. -/
noncomputable def quotientSpace : SchemePresheaf.{u} :=
  FunctorToTypes.shrink.{u} (quotientSheaf s t).obj

/-- The quotient `U/R` is an fppf sheaf. -/
theorem isSheaf_quotientSpace : Presheaf.IsSheaf Scheme.fppfTopology (quotientSpace s t) :=
  (Presheaf.isSheaf_shrink_iff _).2 (quotientSheaf s t).property

/-- The restriction maps of `U/R` are those of `quotientSheaf s t`, transported along
`equivShrink`. -/
private theorem quotientSpace_map_apply {T T' : Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    (x : (quotientSpace s t).obj T) :
    (quotientSpace s t).map f x =
      equivShrink _ ((quotientSheaf s t).obj.map f ((equivShrink _).symm x)) :=
  rfl

/-- The quotient sheaf of `Type (u + 1)` is the universe lift of `quotientSpace s t`. -/
noncomputable def quotientSpaceIso :
    quotientSheaf s t ≅ uliftSheaf (isSheaf_quotientSpace s t) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun T ↦ ((equivShrink ((quotientSheaf s t).obj.obj T)).trans Equiv.ulift.symm).toIso)
    fun f ↦ by
      ext x
      refine ULift.ext ?_
      exact (congrArg (fun y ↦ equivShrink _ ((quotientSheaf s t).obj.map f y))
        ((equivShrink _).symm_apply_apply x).symm).trans (quotientSpace_map_apply s t f _).symm)

/-- The projection `h_U ⟶ U/R` onto the quotient, sending a point of `U` to its class. -/
noncomputable def quotientSpace.π : yoneda.obj U ⟶ quotientSpace s t :=
  ((fullyFaithfulSheafCompose Scheme.fppfTopology fullyFaithfulULiftFunctor.{u + 1, u}).preimage
    (X := Scheme.fppfTopology.yoneda.obj U) (Y := ⟨_, isSheaf_quotientSpace s t⟩)
    (TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t ≫
      (quotientSpaceIso s t).hom)).hom

/-- The comparison `quotientSpaceIso` carries the projection onto the quotient sheaf to the
projection onto `quotientSpace s t`. -/
@[reassoc (attr := simp)]
theorem π_quotientSpaceIso_hom :
    TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t ≫
      (quotientSpaceIso s t).hom = atlasSheafHom (isSheaf_quotientSpace s t)
        (quotientSpace.π s t) :=
  ((fullyFaithfulSheafCompose Scheme.fppfTopology
    fullyFaithfulULiftFunctor.{u + 1, u}).map_preimage _).symm

/-- The projection `h_U ⟶ U/R` is fppf locally surjective. -/
instance quotientSpace.isLocallySurjective_π :
    Presheaf.IsLocallySurjective Scheme.fppfTopology (quotientSpace.π s t) :=
  have : Sheaf.IsLocallySurjective
      (TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t) :=
    TauCeti.CategoryTheory.quotientSheaf.isLocallySurjective_π.{u + 1}
  (isLocallySurjective_atlasSheafHom_iff (isSheaf_quotientSpace s t) _).1
    (by rw [← π_quotientSpaceIso_hom]; infer_instance)

variable {s t}

/-- **The kernel pair of the projection is the relation** (Stacks, Lemma 65.10.4 (0265)): for an
equivalence relation `(t, s)` on `U`, the square `h_R ⇉ h_U ⟶ U/R` is a kernel pair. -/
theorem quotientSpace.isKernelPair_π (h : IsEquivalenceRelation t s) :
    IsKernelPair (quotientSpace.π s t) (yoneda.map t) (yoneda.map s) := by
  have h₁ : IsKernelPair (atlasSheafHom (isSheaf_quotientSpace s t) (quotientSpace.π s t))
      (Scheme.fppfTopology.uliftYoneda.{u + 1}.map t)
      (Scheme.fppfTopology.uliftYoneda.{u + 1}.map s) := by
    rw [← π_quotientSpaceIso_hom]
    exact (TauCeti.CategoryTheory.quotientSheaf.kernelPair.{u + 1} h).comp_of_mono
  exact (isKernelPair_atlasSheafHom_iff _ _ _ _).1 h₁

/-- The projection onto `U/R` coequalises `h_R ⇉ h_U`. -/
@[reassoc]
theorem quotientSpace.condition :
    yoneda.map t ≫ quotientSpace.π s t = yoneda.map s ≫ quotientSpace.π s t := by
  let G := sheafCompose Scheme.fppfTopology.{u} uliftFunctor.{u + 1, u}
  have h := TauCeti.CategoryTheory.quotientSheaf.condition_assoc.{u + 1} Scheme.fppfTopology s t
    (quotientSpaceIso s t).hom
  rw [π_quotientSpaceIso_hom, uliftYoneda_map_atlasSheafHom, uliftYoneda_map_atlasSheafHom] at h
  exact congrArg (·.hom) (G.map_injective h)

variable {F : SchemePresheaf.{u}} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)

/-- A morphism `φ : h_U ⟶ F` to an fppf sheaf which agrees on `t r` and `s r` for every point `r`
of `R` factors through the quotient `U/R`. -/
noncomputable def quotientSpace.desc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) : quotientSpace s t ⟶ F :=
  ((fullyFaithfulSheafCompose Scheme.fppfTopology fullyFaithfulULiftFunctor.{u + 1, u}).preimage
    (X := ⟨_, isSheaf_quotientSpace s t⟩) (Y := ⟨F, hF⟩)
    ((quotientSpaceIso s t).inv ≫ TauCeti.CategoryTheory.quotientSheaf.desc (atlasSheafHom hF φ)
      (by rw [uliftYoneda_map_atlasSheafHom, uliftYoneda_map_atlasSheafHom, hφ]))).hom

/-- The factorisation through the quotient, composed with the projection, is the original
morphism. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_desc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    quotientSpace.π s t ≫ quotientSpace.desc hF φ hφ = φ := by
  let e := fullyFaithfulSheafCompose Scheme.fppfTopology fullyFaithfulULiftFunctor.{u + 1, u}
  let Q : Sheaf Scheme.fppfTopology (Type u) := ⟨_, isSheaf_quotientSpace s t⟩
  -- `quotientSpace.π` and `quotientSpace.desc` are the underlying morphisms of preimages under `e`.
  let p : Scheme.fppfTopology.yoneda.obj U ⟶ Q := ObjectProperty.homMk (quotientSpace.π s t)
  let d : Q ⟶ ⟨F, hF⟩ := ObjectProperty.homMk (quotientSpace.desc hF φ hφ)
  have hπ : p = e.preimage (TauCeti.CategoryTheory.quotientSheaf.π.{u + 1} Scheme.fppfTopology s t ≫
        (quotientSpaceIso s t).hom) :=
    rfl
  have hd : d = e.preimage ((quotientSpaceIso s t).inv ≫ TauCeti.CategoryTheory.quotientSheaf.desc
        (atlasSheafHom hF φ)
        (by rw [uliftYoneda_map_atlasSheafHom, uliftYoneda_map_atlasSheafHom, hφ])) :=
    rfl
  have h : (sheafCompose Scheme.fppfTopology uliftFunctor.{u + 1, u}).map (p ≫ d) =
      atlasSheafHom hF φ := by
    rw [hπ, hd, Functor.map_comp, e.map_preimage, e.map_preimage]
    -- `rw [Category.assoc]` fails here: the source `uliftYoneda.obj U` of `quotientSheaf.π` is
    -- `(sheafCompose _ _).obj (yoneda.obj U)` only after unfolding, so these steps are terms.
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc _ _)).trans
      (TauCeti.CategoryTheory.quotientSheaf.π_desc _ _))
  simpa [p, d] using congrArg (·.hom) (e.map_injective h)

include hF in
/-- Two morphisms from the quotient `U/R` to an fppf sheaf agree if they agree after composition
with the projection. -/
theorem quotientSpace.hom_ext {f g : quotientSpace s t ⟶ F}
    (h : quotientSpace.π s t ≫ f = quotientSpace.π s t ≫ g) : f = g := by
  let Q : Sheaf Scheme.fppfTopology (Type u) := ⟨_, isSheaf_quotientSpace s t⟩
  let p : Scheme.fppfTopology.yoneda.obj U ⟶ Q := ObjectProperty.homMk (quotientSpace.π s t)
  have : Sheaf.IsLocallySurjective p := quotientSpace.isLocallySurjective_π s t
  let f' : Q ⟶ ⟨F, hF⟩ := ObjectProperty.homMk f
  let g' : Q ⟶ ⟨F, hF⟩ := ObjectProperty.homMk g
  have : p ≫ f' = p ≫ g' := ObjectProperty.hom_ext _ h
  exact congrArg (·.hom) ((cancel_epi p).1 this)

/-- **Recognition of the quotient.** An fppf sheaf `F` with an fppf locally surjective morphism
`a : h_U ⟶ F` whose kernel pair is `h_R` is the quotient `U/R`. -/
noncomputable def quotientSpace.isoOfIsKernelPair (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) : quotientSpace s t ≅ F :=
  have : IsIso (quotientSpace.desc hF a hk.w) := by
    let S := sheafCompose Scheme.fppfTopology.{u} uliftFunctor.{u + 1, u}
    let f : (⟨_, isSheaf_quotientSpace s t⟩ : Sheaf Scheme.fppfTopology _) ⟶ ⟨F, hF⟩ :=
      ObjectProperty.homMk (quotientSpace.desc hF a hk.w)
    have := (isLocallySurjective_atlasSheafHom_iff hF a).2 ‹_›
    have := TauCeti.CategoryTheory.quotientSheaf.isIso_desc_of_isKernelPair _
      ((isKernelPair_atlasSheafHom_iff hF a t s).2 hk)
    have hf : S.map f = (quotientSpaceIso s t).inv ≫ TauCeti.CategoryTheory.quotientSheaf.desc
        (atlasSheafHom hF a) ((isKernelPair_atlasSheafHom_iff hF a t s).2 hk).w :=
      (fullyFaithfulSheafCompose Scheme.fppfTopology
        fullyFaithfulULiftFunctor.{u + 1, u}).map_preimage _
    have : IsIso (S.map f) := hf ▸ inferInstance
    have : IsIso f := isIso_of_fully_faithful S f
    have := (sheafToPresheaf _ _).map_isIso f
    simpa [f] using this
  asIso (quotientSpace.desc hF a hk.w)

/-- The projection `h_U ⟶ U/R` followed by `quotientSpace.isoOfIsKernelPair hF a hk` is `a`. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_isoOfIsKernelPair_hom (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    quotientSpace.π s t ≫ (quotientSpace.isoOfIsKernelPair hF a hk).hom = a :=
  quotientSpace.π_desc hF a hk.w

/-- The morphism `a` followed by the inverse of `quotientSpace.isoOfIsKernelPair hF a hk` is the
projection `h_U ⟶ U/R`. -/
@[reassoc (attr := simp)]
theorem quotientSpace.comp_isoOfIsKernelPair_inv (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    a ≫ (quotientSpace.isoOfIsKernelPair hF a hk).inv = quotientSpace.π s t :=
  (Iso.comp_inv_eq _).2 (quotientSpace.π_isoOfIsKernelPair_hom hF a hk).symm

end PreRelation

/-! ### Quotients by étale equivalence relations -/

section EtaleEquivRel

variable {R U : Scheme.{u}} {s t : R ⟶ U}

/-- **The diagonal of `U/R` is fppf locally representable.** For an étale equivalence relation
`s, t : R ⟶ U` and `x, y : h_T ⟶ U/R`, there is an fppf covering of `T` over whose members the base
change of the diagonal of `U/R` along `(x, y)` is a morphism of schemes. This morphism is a
monomorphism, in particular separated, and it is locally of finite type and locally
quasi-finite. -/
theorem quotientSpace.exists_cover_isPullback_diag (h : EtaleEquivRel s t) {T : Scheme.{u}}
    (x y : yoneda.obj T ⟶ quotientSpace s t) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ quotientSpace s t),
      IsPullback q (yoneda.map p) (diag (quotientSpace s t))
          (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p :=
  Spaces.exists_cover_isPullback_diag h (isKernelPair_π h.isEquivalenceRelation) x y

/-- For an étale equivalence relation `s, t : R ⟶ U` such that `U/R` has representable diagonal, the
projection `h_U ⟶ U/R` is an étale atlas. -/
theorem quotientSpace.etaleAtlas_π (h : EtaleEquivRel s t)
    (hd : RepresentableDiagonal (quotientSpace s t)) : EtaleAtlas (quotientSpace.π s t) :=
  .of_isKernelPair h (isKernelPair_π h.isEquivalenceRelation) (hd.relativelyRepresentable _)

/-- **Quotients by étale equivalence relations.** For an étale equivalence relation `s, t : R ⟶ U`
on a scheme, the quotient `U/R` is an algebraic space if and only if its diagonal is representable
by schemes. The projection is then an étale atlas (`quotientSpace.etaleAtlas_π`). -/
theorem quotientSpace.isAlgebraicSpace_iff (h : EtaleEquivRel s t) :
    IsAlgebraicSpace (quotientSpace s t) ↔ RepresentableDiagonal (quotientSpace s t) :=
  ⟨fun hF ↦ hF.representableDiagonal, fun hd ↦
    ⟨isSheaf_quotientSpace s t, hd, U, quotientSpace.π s t, quotientSpace.etaleAtlas_π h hd⟩⟩

end EtaleEquivRel

/-! ### Presentations -/

section Atlas

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- **Presentation of a space with an étale atlas** (Stacks, Lemma 65.9.1 (0262)). An fppf sheaf `F`
with an étale atlas `a : h_U ⟶ F` is the quotient of `U` by the étale equivalence relation
`U ×_F U ⇉ U`. This is the form of `spacePresentation` with values in `Type u`. -/
noncomputable def quotientSpace.isoOfEtaleAtlas (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    quotientSpace (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) ≅ F :=
  have := ha.isLocallySurjective hF
  isoOfIsKernelPair hF a (ha.relativelyRepresentable.isPullback' a)

/-- The projection `h_U ⟶ U/(U ×_F U)` followed by `quotientSpace.isoOfEtaleAtlas hF ha` is the
atlas. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_isoOfEtaleAtlas_hom (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    quotientSpace.π (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) ≫
      (quotientSpace.isoOfEtaleAtlas hF ha).hom = a :=
  have := ha.isLocallySurjective hF
  π_isoOfIsKernelPair_hom hF a (ha.relativelyRepresentable.isPullback' a)

/-- The atlas followed by the inverse of `quotientSpace.isoOfEtaleAtlas hF ha` is the projection
`h_U ⟶ U/(U ×_F U)`. -/
@[reassoc (attr := simp)]
theorem quotientSpace.comp_isoOfEtaleAtlas_inv (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    a ≫ (quotientSpace.isoOfEtaleAtlas hF ha).inv =
      quotientSpace.π (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) :=
  (Iso.comp_inv_eq _).2 (quotientSpace.π_isoOfEtaleAtlas_hom hF ha).symm

end Atlas

end TauCeti.AlgebraicGeometry.Spaces
