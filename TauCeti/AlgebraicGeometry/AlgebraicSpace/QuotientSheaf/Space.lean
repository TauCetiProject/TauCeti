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
as it is representable by schemes (`TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`).
Hence `U/R` is an algebraic space if and only if its diagonal is representable by schemes
(`quotientSpace.isAlgebraicSpace_iff`).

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

/-- The quotient sheaf of `Type (u + 1)` is the universe lift of `quotientSpace s t`. -/
noncomputable def quotientSpaceIso :
    quotientSheaf s t ≅ uliftSheaf (isSheaf_quotientSpace s t) :=
  (Sheaf.shrinkULiftIso (quotientSheaf s t)).symm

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
  have := h.etale_t
  Spaces.exists_cover_isPullback_diag (isKernelPair_π h.isEquivalenceRelation) x y

/-- For an étale equivalence relation `s, t : R ⟶ U` such that `U/R` has representable diagonal, the
projection `h_U ⟶ U/R` is an étale atlas. -/
theorem quotientSpace.etaleAtlas_π (h : EtaleEquivRel s t)
    (hd : RepresentableDiagonal (quotientSpace s t)) : EtaleAtlas (quotientSpace.π s t) :=
  have := h.etale_s
  .of_isKernelPair (isKernelPair_π h.isEquivalenceRelation) (hd.relativelyRepresentable _)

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
