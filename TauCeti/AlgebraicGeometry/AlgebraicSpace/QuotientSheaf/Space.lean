/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# Quotients of schemes by étale equivalence relations

Let `s, t : R ⟶ U` be a pre-relation of schemes. An algebraic space is a presheaf with values in
`Type u`, and so is the underlying presheaf `quotientSpace s t` of the quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`. It is the quotient `U/R`, with a projection
`quotientSpace.π s t : h_U ⟶ U/R`, where `h_U` is `yoneda.obj U`. The projection is fppf locally
surjective, it is universal among the `R`-invariant morphisms from `h_U` to an fppf sheaf, and for
an equivalence relation its kernel pair is `h_R`.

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
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.π`, `quotientSpace.desc`: the projection, and the
  factorisation of invariant morphisms through it.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.sheafIso`: the identification of `U/R` with the
  quotient sheaf `TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isoOfQuotientSheafIso`: an isomorphism of the
  quotient sheaf with the representable sheaf of `M`, as an isomorphism `U/R ≅ h_M`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isoOfIsKernelPair`: a sheaf `F` with a locally
  surjective morphism `h_U ⟶ F` with kernel pair `h_R` is `U/R`.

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

/-- The quotient `U/R` of a pre-relation `s, t : R ⟶ U` of schemes for the fppf topology, as a
presheaf of `Type u` on schemes: the underlying presheaf of the quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`. -/
noncomputable def quotientSpace : SchemePresheaf.{u} :=
  (quotientSheaf s t).obj

/-- `quotientSpace s t` is the underlying presheaf of the quotient sheaf. -/
theorem quotientSpace_def : quotientSpace s t = (quotientSheaf s t).obj :=
  (rfl)

/-- The quotient `U/R` is an fppf sheaf. -/
theorem isSheaf_quotientSpace : Presheaf.IsSheaf Scheme.fppfTopology (quotientSpace s t) :=
  (quotientSheaf s t).property

/-- The fppf sheaf `quotientSpace s t` is the quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`. Constructions on quotient sheaves
transport to `quotientSpace s t` along this isomorphism, which is compatible with the projections
(`quotientSpace.π_sheafIso_hom`) and with the factorisations of invariant morphisms
(`quotientSpace.sheafIso_inv_desc`). -/
noncomputable def quotientSpace.sheafIso :
    (⟨quotientSpace s t, isSheaf_quotientSpace s t⟩ : Sheaf Scheme.fppfTopology (Type u)) ≅
      quotientSheaf s t :=
  Iso.refl _

/-- The projection `h_U ⟶ U/R` onto the quotient, sending a point of `U` to its class. -/
noncomputable def quotientSpace.π : yoneda.obj U ⟶ quotientSpace s t :=
  ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app U ≫
    TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t).hom

/-- `quotientSpace.π s t` is the underlying morphism of presheaves of the projection onto the
quotient sheaf, precomposed with the comparison of `h_U` with its version for `uliftYoneda`. -/
private theorem quotientSpace.π_eq :
    quotientSpace.π s t =
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app U ≫
        TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t).hom :=
  rfl

/-- The projection `h_U ⟶ U/R` followed by the underlying morphism of presheaves of a morphism `f`
of sheaves out of the quotient sheaf is the underlying morphism of a composite of morphisms of
sheaves. -/
private theorem quotientSpace.π_comp_hom {G : Sheaf Scheme.fppfTopology (Type u)}
    (f : TauCeti.CategoryTheory.quotientSheaf.{0} Scheme.fppfTopology s t ⟶ G) :
    quotientSpace.π s t ≫ (f.hom : quotientSpace s t ⟶ G.obj) =
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app U ≫
        TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t ≫ f).hom :=
  rfl

/-- The map `h_V ⟶ h_U` induced by `i : V ⟶ U` followed by the projection onto `U/R` is the
underlying morphism of the corresponding composite with the projection onto the quotient sheaf. -/
private theorem quotientSpace.map_comp_π {V : Scheme.{u}} (i : V ⟶ U) :
    yoneda.map i ≫ quotientSpace.π s t =
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app V ≫
        Scheme.fppfTopology.uliftYoneda.{0}.map i ≫
          TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t).hom := by
  rw [← NatTrans.naturality_assoc, ObjectProperty.FullSubcategory.comp_hom,
    GrothendieckTopology.yoneda_map_hom, quotientSpace.π_eq]
  -- The sides now differ only in writing `quotientSpace s t` or `(quotientSheaf _ s t).obj`, its
  -- definition, for the middle object of the last composition.
  rfl

/-- The projection `h_U ⟶ U/R`, as a morphism of sheaves, followed by `quotientSpace.sheafIso` is
the projection onto the quotient sheaf, precomposed with the comparison of `h_U` with its version
for `uliftYoneda`. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_sheafIso_hom :
    (ObjectProperty.homMk (quotientSpace.π s t) : Scheme.fppfTopology.yoneda.obj U ⟶
        ⟨quotientSpace s t, isSheaf_quotientSpace s t⟩) ≫ (quotientSpace.sheafIso s t).hom =
      (GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app U ≫
        TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t :=
  (rfl)

/-- The projection `h_U ⟶ U/R` is fppf locally surjective. -/
instance quotientSpace.isLocallySurjective_π :
    Presheaf.IsLocallySurjective Scheme.fppfTopology (quotientSpace.π s t) :=
  have : Sheaf.IsLocallySurjective
      (TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t) :=
    TauCeti.CategoryTheory.quotientSheaf.isLocallySurjective_π.{0}
  quotientSpace.π_eq s t ▸ Sheaf.isLocallySurjective_comp _ _

variable {s t}

/-- **The kernel pair of the projection is the relation** (Stacks, Lemma 65.10.4 (0265)): for an
equivalence relation `(t, s)` on `U`, the square `h_R ⇉ h_U ⟶ U/R` is a kernel pair. -/
theorem quotientSpace.isKernelPair_π (h : IsEquivalenceRelation t s) :
    IsKernelPair (quotientSpace.π s t) (yoneda.map t) (yoneda.map s) := by
  let e := GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology
  have h' : IsKernelPair
      ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).inv.app U ≫
        TauCeti.CategoryTheory.quotientSheaf.π.{0} Scheme.fppfTopology s t)
      (Scheme.fppfTopology.yoneda.map t) (Scheme.fppfTopology.yoneda.map s) :=
    (TauCeti.CategoryTheory.quotientSheaf.kernelPair.{0} h).of_iso (e.app R) (e.app U) (e.app U)
      (Iso.refl _) (e.hom.naturality t) (e.hom.naturality s) (by simp) (by simp)
  have hk := h'.map (sheafToPresheaf _ _)
  simp only [ObjectProperty.ι_map, GrothendieckTopology.yoneda_map_hom,
    ← quotientSpace.π_eq] at hk
  -- `quotientSpace s t` is by definition the image under `sheafToPresheaf` of the quotient sheaf.
  exact hk

/-- The projection onto `U/R` coequalises `h_R ⇉ h_U`. -/
@[reassoc]
theorem quotientSpace.condition :
    yoneda.map t ≫ quotientSpace.π s t = yoneda.map s ≫ quotientSpace.π s t := by
  rw [quotientSpace.map_comp_π, quotientSpace.map_comp_π,
    TauCeti.CategoryTheory.quotientSheaf.condition]

/-- An isomorphism of the quotient sheaf `quotientSheaf s t` with the representable sheaf of a
scheme `M`, for instance `quotientSheaf.kernelPairIso` or `quotientSheaf.torsorIso`, as an
isomorphism `U/R ≅ h_M` of presheaves. -/
noncomputable def quotientSpace.isoOfQuotientSheafIso {M : Scheme.{u}}
    (e : quotientSheaf s t ≅ Scheme.fppfTopology.uliftYoneda.{0}.obj M) :
    quotientSpace s t ≅ yoneda.obj M :=
  (sheafToPresheaf _ _).mapIso
    (e ≪≫ (GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).app M)

/-- If the projection onto the quotient sheaf followed by `e` is induced by `q : U ⟶ M`, then so is
the projection `h_U ⟶ U/R` followed by `quotientSpace.isoOfQuotientSheafIso e`. -/
theorem quotientSpace.π_isoOfQuotientSheafIso_hom {M : Scheme.{u}}
    (e : quotientSheaf s t ≅ Scheme.fppfTopology.uliftYoneda.{0}.obj M) {q : U ⟶ M}
    (he : TauCeti.CategoryTheory.quotientSheaf.π Scheme.fppfTopology s t ≫ e.hom =
      Scheme.fppfTopology.uliftYoneda.{0}.map q) :
    quotientSpace.π s t ≫ (quotientSpace.isoOfQuotientSheafIso e).hom = yoneda.map q := by
  -- By definition the isomorphism is the underlying morphism of presheaves of the composite.
  refine (quotientSpace.π_comp_hom s t (e.hom ≫
    (GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app M)).trans ?_
  rw [reassoc_of% he, NatTrans.naturality, Iso.inv_hom_id_app_assoc,
    GrothendieckTopology.yoneda_map_hom]

variable {F : SchemePresheaf.{u}} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)

/-- A morphism `φ : h_U ⟶ F` to an fppf sheaf which agrees on `t r` and `s r` for every point `r`
of `R` gives an `R`-invariant morphism of sheaves out of the version of `h_U` for `uliftYoneda`, as
needed for `TauCeti.CategoryTheory.quotientSheaf.desc`. -/
theorem quotientSpace.uliftYoneda_condition (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    Scheme.fppfTopology.uliftYoneda.{0}.map t ≫
        (GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app U ≫
          (ObjectProperty.homMk φ : Scheme.fppfTopology.yoneda.obj U ⟶ ⟨F, hF⟩) =
      Scheme.fppfTopology.uliftYoneda.{0}.map s ≫
        (GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app U ≫
          (ObjectProperty.homMk φ : Scheme.fppfTopology.yoneda.obj U ⟶ ⟨F, hF⟩) := by
  rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  refine congrArg _ (ObjectProperty.hom_ext _ ?_)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, GrothendieckTopology.yoneda_map_hom,
    ObjectProperty.homMk_hom] using hφ

/-- A morphism `φ : h_U ⟶ F` to an fppf sheaf which agrees on `t r` and `s r` for every point `r`
of `R` factors through the quotient `U/R`. -/
noncomputable def quotientSpace.desc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) : quotientSpace s t ⟶ F :=
  (TauCeti.CategoryTheory.quotientSheaf.desc (F := ⟨F, hF⟩)
    ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app U ≫
      ObjectProperty.homMk φ) (quotientSpace.uliftYoneda_condition hF φ hφ)).hom

/-- `quotientSpace.desc` is the underlying morphism of presheaves of a morphism of sheaves out of
the quotient sheaf. -/
private theorem quotientSpace.desc_eq (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    quotientSpace.desc hF φ hφ =
      (TauCeti.CategoryTheory.quotientSheaf.desc (F := ⟨F, hF⟩)
        ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app U ≫
          ObjectProperty.homMk φ) (quotientSpace.uliftYoneda_condition hF φ hφ)).hom :=
  rfl

/-- The inverse of `quotientSpace.sheafIso` followed by `quotientSpace.desc`, as a morphism of
sheaves, is the factorisation through the quotient sheaf. -/
@[reassoc (attr := simp)]
theorem quotientSpace.sheafIso_inv_desc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    (quotientSpace.sheafIso s t).inv ≫ (ObjectProperty.homMk (quotientSpace.desc hF φ hφ) :
        (⟨quotientSpace s t, isSheaf_quotientSpace s t⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶
          ⟨F, hF⟩) =
      TauCeti.CategoryTheory.quotientSheaf.desc
        ((GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology).hom.app U ≫
          (ObjectProperty.homMk φ : Scheme.fppfTopology.yoneda.obj U ⟶ ⟨F, hF⟩))
        (quotientSpace.uliftYoneda_condition hF φ hφ) :=
  (rfl)

/-- The factorisation through the quotient, composed with the projection, is the original
morphism. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_desc (φ : yoneda.obj U ⟶ F)
    (hφ : yoneda.map t ≫ φ = yoneda.map s ≫ φ) :
    quotientSpace.π s t ≫ quotientSpace.desc hF φ hφ = φ := by
  rw [quotientSpace.desc_eq, quotientSpace.π_comp_hom, TauCeti.CategoryTheory.quotientSheaf.π_desc,
    Iso.inv_hom_id_app_assoc, ObjectProperty.homMk_hom]

include hF in
/-- Two morphisms from the quotient `U/R` to an fppf sheaf agree if they agree after composition
with the projection. -/
theorem quotientSpace.hom_ext {f g : quotientSpace s t ⟶ F}
    (h : quotientSpace.π s t ≫ f = quotientSpace.π s t ≫ g) : f = g := by
  -- `f` and `g` are the underlying morphisms of morphisms of sheaves out of the quotient sheaf.
  obtain ⟨f', rfl⟩ : ∃ f' : TauCeti.CategoryTheory.quotientSheaf.{0} Scheme.fppfTopology s t ⟶
      ⟨F, hF⟩, f'.hom = f := ⟨ObjectProperty.homMk f, ObjectProperty.homMk_hom _⟩
  obtain ⟨g', rfl⟩ : ∃ g' : TauCeti.CategoryTheory.quotientSheaf.{0} Scheme.fppfTopology s t ⟶
      ⟨F, hF⟩, g'.hom = g := ⟨ObjectProperty.homMk g, ObjectProperty.homMk_hom _⟩
  rw [quotientSpace.π_comp_hom, quotientSpace.π_comp_hom] at h
  exact congrArg (·.hom) (TauCeti.CategoryTheory.quotientSheaf.hom_ext
    ((cancel_epi _).1 (ObjectProperty.hom_ext _ h)))

/-- **Recognition of the quotient.** An fppf sheaf `F` with an fppf locally surjective morphism
`a : h_U ⟶ F` whose kernel pair is `h_R` is the quotient `U/R`. -/
noncomputable def quotientSpace.isoOfIsKernelPair (a : yoneda.obj U ⟶ F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) : quotientSpace s t ≅ F :=
  have : IsIso (quotientSpace.desc hF a hk.w) := by
    let e := GrothendieckTopology.uliftYonedaIsoYoneda.{0, u} Scheme.fppfTopology
    let a' : Scheme.fppfTopology.yoneda.obj U ⟶ ⟨F, hF⟩ := ObjectProperty.homMk a
    have : Sheaf.IsLocallySurjective a' := by
      simpa only [a', ObjectProperty.homMk_hom]
    have hk' : IsKernelPair a' (Scheme.fppfTopology.yoneda.map t)
        (Scheme.fppfTopology.yoneda.map s) :=
      IsPullback.of_map (sheafToPresheaf _ _)
        (ObjectProperty.hom_ext _ (by
          simpa only [a', ObjectProperty.FullSubcategory.comp_hom,
            GrothendieckTopology.yoneda_map_hom, ObjectProperty.homMk_hom] using hk.w))
        (by simpa only [a', ObjectProperty.ι_map, GrothendieckTopology.yoneda_map_hom,
          ObjectProperty.homMk_hom] using hk)
    have := TauCeti.CategoryTheory.quotientSheaf.isIso_desc_of_isKernelPair (e.hom.app U ≫ a')
      (hk'.of_iso (e.app R).symm (e.app U).symm (e.app U).symm (Iso.refl _)
        (e.inv.naturality t) (e.inv.naturality s) (by simp) (by simp))
    rw [quotientSpace.desc_eq]
    -- The underlying morphism of an isomorphism of sheaves is its image under `sheafToPresheaf`
    -- (`ObjectProperty.ι_map`), and `quotientSpace s t` is defined as the image of the
    -- quotient sheaf.
    exact (sheafToPresheaf _ _).map_isIso _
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

end TauCeti.AlgebraicGeometry.Spaces
