/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.OverPoints

/-!
# The points functor of an LRS-scheme

For a commutative ring `R`, an LRS-scheme `X` over `Spec R` defines a presheaf on the affine site
`(CommAlgCat R)ᵒᵖ`: its value at an `R`-algebra `A` is the type of morphisms `Spec A ⟶ X` over
`Spec R`. This file packages these presheaves into the LRS points functor and records its basic
properties. It is a comparison: the native functor-of-points definitions do not depend on it,
though some native results do, such as the restriction of étale charts in
`TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.EtaleChart.Intersection`.

## Main declarations

* `TauCeti.CommAlgCat.pointsFunctor`: the functor sending an LRS-scheme `X` over `Spec R` to the
  presheaf `A ↦ (Spec A ⟶ X)` on `(CommAlgCat R)ᵒᵖ`.
* `TauCeti.CommAlgCat.pointsFunctorUliftIso`: lifting its values to `Type (u + 1)` gives the
  underlying presheaf of Tau Ceti's fppf sheaf of points `TauCeti.CommAlgCat.pointsSheaf`.
* `TauCeti.CommAlgCat.fullyFaithfulPointsFunctor`, `TauCeti.CommAlgCat.pointsFunctor_full`,
  `TauCeti.CommAlgCat.pointsFunctor_faithful`: an LRS-scheme over `Spec R` is determined by its
  points functor, and natural transformations of points functors come from morphisms.
* `TauCeti.CommAlgCat.pointsFunctor_preservesLimits`: the points functor preserves limits.
* `TauCeti.CommAlgCat.algebraPointsFunctor`: the points functor with values in functors on
  `CommAlgCat R` instead of its double opposite. It is full and faithful, by instance search.
* `CategoryTheory.Iso.isoOfPointsIso`: the isomorphism of two schemes that represent the same
  functor on commutative `R`-algebras.
* `TauCeti.CommAlgCat.isoPointsFunctorOfEquiv`: a functor on `CommAlgCat R` whose values are
  identified, naturally, with the morphisms `Spec A ⟶ X` over `Spec R` is the points functor of `X`.
* `TauCeti.CommAlgCat.pointsFunctorAlgSpecIso`: the points functor of `Spec B` is the functor
  represented by `B`, naturally in `B`; pointwise this is
  `TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom`.
* `TauCeti.CommAlgCat.pointsFunctor_obj_hopfSpec`: for a commutative Hopf algebra `H`, the points
  functor of `Spec H` is `TauCeti.CommHopfAlgCat.schemePointsPresheaf H`, which
  `TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf` identifies with the presheaf of
  convolution points `TauCeti.HopfAlgebra.pointsPresheaf H`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §3](https://arxiv.org/abs/math/0011121)
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace TauCeti.CommAlgCat

universe w w' u

variable (R : Type u) [CommRing R]

/-- **The LRS points functor.** An LRS-scheme `X` over `Spec R` is sent to the presheaf on the
affine site `(CommAlgCat R)ᵒᵖ` whose value at an `R`-algebra `A` is the type of morphisms
`Spec A ⟶ X` over `Spec R`. It is the Yoneda embedding of `Over (Spec R)` followed by restriction
along Mathlib's relative spectrum functor `algSpec`.

The body is exposed so that the points of `X` can be computed as morphisms into `X`. -/
@[expose] noncomputable def pointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (algSpec (CommRingCat.of R)).op

variable {R}

/-- The `A`-valued points of `X` are the morphisms `Spec A ⟶ X` over `Spec R`. -/
@[simp]
theorem pointsFunctor_obj_obj (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((pointsFunctor R).obj X).obj A = ((algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :=
  (rfl)

/-- Changing the value algebra along `φ` restricts a point along the corresponding morphism of
affine schemes. -/
@[simp]
theorem pointsFunctor_obj_map_apply (X : Over (Spec (CommRingCat.of R)))
    {A B : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    ((pointsFunctor R).obj X).map φ x = (algSpec (CommRingCat.of R)).map φ.unop ≫ x :=
  (rfl)

/-- A morphism of LRS-schemes over `Spec R` acts on points by postcomposition. -/
@[simp]
theorem pointsFunctor_map_app_apply {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    ((pointsFunctor R).map f).app A x = x ≫ f :=
  (rfl)

/-- Lifting the values of the points functor of `X` to `Type (u + 1)` gives the underlying presheaf
of the fppf sheaf of points `pointsSheaf X`. Both are restrictions of the functor represented by
`X`, so the isomorphism is the identity. -/
noncomputable def pointsFunctorUliftIso (X : Over (Spec (CommRingCat.of R))) :
    (pointsFunctor R).obj X ⋙ uliftFunctor.{u + 1} ≅ (pointsSheaf X).obj :=
  Iso.refl _

/-- The components of `pointsFunctorUliftIso` are the identity. -/
@[simp]
theorem pointsFunctorUliftIso_hom_app (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : (pointsFunctorUliftIso X).hom.app A = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `pointsFunctorUliftIso` are the identity. -/
@[simp]
theorem pointsFunctorUliftIso_inv_app (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : (pointsFunctorUliftIso X).inv.app A = 𝟙 _ :=
  (rfl)

variable (R)

/-- **LRS-schemes are determined by their points functors.** The LRS points functor is fully
faithful: a natural transformation between points functors comes from a unique morphism over
`Spec R`. After lifting values to `Type (u + 1)` it is the fully faithful functor to fppf sheaves
`pointsSheafFunctor`, and lifting values is faithful. -/
noncomputable def fullyFaithfulPointsFunctor : (pointsFunctor R).FullyFaithful :=
  have : ((Functor.whiskeringRight (CommAlgCat.{u} R)ᵒᵖᵒᵖ _ _).obj uliftFunctor.{u + 1}).Faithful :=
    (fullyFaithfulULiftFunctor.whiskeringRight _).faithful
  Functor.FullyFaithful.ofCompFaithful
    (G := (Functor.whiskeringRight (CommAlgCat.{u} R)ᵒᵖᵒᵖ _ _).obj uliftFunctor.{u + 1})
    ((fullyFaithfulPointsSheafFunctor R).comp (fullyFaithfulSheafToPresheaf _ _))

/-- Natural transformations between LRS points functors come from morphisms over `Spec R`. -/
instance pointsFunctor_full : (pointsFunctor R).Full :=
  (fullyFaithfulPointsFunctor R).full

/-- Morphisms of LRS-schemes over `Spec R` are determined by their action on points. -/
instance pointsFunctor_faithful : (pointsFunctor R).Faithful :=
  (fullyFaithfulPointsFunctor R).faithful

/-- The LRS points functor with values in functors on commutative `R`-algebras: the functor
`pointsFunctor`, restricted along the equivalence of `CommAlgCat R` with its double opposite. The
value at `X` and `A` is the type of morphisms `Spec A ⟶ X` over `Spec R`. -/
noncomputable abbrev algebraPointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ CommAlgCat.{u} R ⥤ Type u :=
  pointsFunctor R ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp _)

section OfEquiv

variable {R} (X : Over (Spec (CommRingCat.of R))) {F : CommAlgCat.{u} R ⥤ Type u}
  (e : ∀ A : CommAlgCat.{u} R, F.obj A ≃ {f : Spec (.of A) ⟶ X.left //
    f ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A))})
  (he : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj A),
    (e B (F.map φ x)).val = Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ (e A x).val)

/-- **Recognizing a points functor.** Let `F` be a functor on commutative `R`-algebras and `X` a
scheme over `Spec R`. Bijections `e A` between `F.obj A` and the morphisms `Spec A ⟶ X` over
`Spec R` that are natural in `A` give an isomorphism of `F` with the points functor of `X`. -/
noncomputable def isoPointsFunctorOfEquiv : F ≅ opOp _ ⋙ (pointsFunctor R).obj X :=
  NatIso.ofComponents
    (fun A ↦ ((e A).trans (SchemePointTopology.overHomEquiv A X).symm).toIso)
    -- By definition `pointsFunctor` acts on `φ` by composition with `Spec.map φ`, and `Equiv.toIso`
    -- and composition in `Type` are those of functions. So on underlying morphisms of schemes the
    -- two sides are the points of `F.map φ x` and of `x`, the latter composed with `Spec.map φ`.
    fun φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Over.OverMorphism.ext <|
      (SchemePointTopology.overHomEquiv_symm_apply_left (X := X) _).trans <| (he φ x).trans <|
        congrArg (_ ≫ ·) (SchemePointTopology.overHomEquiv_symm_apply_left (e _ x)).symm

/-- The morphism of schemes underlying the point attached to `x` is `e A x`. -/
@[simp]
theorem isoPointsFunctorOfEquiv_hom_app_left {A : CommAlgCat.{u} R} (x : F.obj A) :
    dsimp% Over.Hom.left ((isoPointsFunctorOfEquiv X e he).hom.app A x) = (e A x).val :=
  SchemePointTopology.overHomEquiv_symm_apply_left (e A x)

/-- The element of `F.obj A` attached to a point of `X` is given by the inverse of `e A`. -/
@[simp]
theorem isoPointsFunctorOfEquiv_inv_app {A : CommAlgCat.{u} R}
    (x : (algSpec (.of R)).obj (.op A) ⟶ X) :
    dsimp% (isoPointsFunctorOfEquiv X e he).inv.app A x = (e A).symm ⟨x.left, Over.w x⟩ :=
  congrArg (e A).symm <| Subtype.ext (a1 := SchemePointTopology.overHomEquiv A X x)
    (SchemePointTopology.overHomEquiv_apply_val x)

end OfEquiv

/-- **The points functor preserves limits.** Limits in `Over (Spec R)` are sent to pointwise
limits of presheaves: evaluated at an `R`-algebra `A`, the points functor is the corepresentable
functor of `Spec A`, which preserves all limits. -/
instance pointsFunctor_preservesLimits : PreservesLimitsOfSize.{w', w} (pointsFunctor R) := by
  apply preservesLimits_of_evaluation
  intro A
  -- `pointsFunctor R` is `yoneda ⋙ (whiskeringLeft _ _ _).obj (algSpec _).op`, so evaluating it
  -- at `A` is, by definition, the corepresentable functor `coyoneda.obj (op (Spec A))`.
  change PreservesLimitsOfSize (coyoneda.obj (op ((algSpec (CommRingCat.of R)).obj A.unop)))
  infer_instance

/-- **Points of a relative spectrum.** The points functor of `Spec B` over `Spec R` is the functor
`h_B` represented by `B`, naturally in `B`: points `Spec A ⟶ Spec B` over `Spec R` are
`R`-algebra homomorphisms `B ⟶ A`, as `algSpec` is fully faithful. -/
noncomputable def pointsFunctorAlgSpecIso :
    algSpec (CommRingCat.of R) ⋙ pointsFunctor R ≅ yoneda :=
  Functor.isoWhiskerLeft (algSpec (CommRingCat.of R))
      (Functor.isoWhiskerRight uliftYonedaIsoYoneda.{u}.symm _) ≪≫
    (algSpec.fullyFaithful (R := CommRingCat.of R)).compUliftYonedaCompWhiskeringLeft ≪≫
    uliftYonedaIsoYoneda.{u}

variable {R}

/-- Pointwise, `pointsFunctorAlgSpecIso` sends a point `Spec A ⟶ Spec B` over `Spec R` to its
algebra homomorphism `B →ₐ[R] A`, computed by `algSpecHomEquivAlgHom`. -/
theorem pointsFunctorAlgSpecIso_hom_app_app_apply (A B : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ (algSpec (CommRingCat.of R)).obj (op B)) :
    ((pointsFunctorAlgSpecIso R).hom.app (op B)).app (op (op A)) x =
      (_root_.CommAlgCat.ofHom
        (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R) B A x)).op := by
  apply (algSpec.fullyFaithful (R := CommRingCat.of R)).map_injective
  rw [AlgebraicGeometry.algSpec_map_algSpecHomEquivAlgHom]
  -- The components of `uliftYonedaIsoYoneda` are `Equiv.ulift` and those of
  -- `compUliftYonedaCompWhiskeringLeft` are `homEquiv.symm` conjugated by `Equiv.ulift`, so the
  -- `ULift` wrappers cancel and the left-hand side is definitionally `preimage x`.
  exact (algSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage x

/-- Pointwise, the inverse of `pointsFunctorAlgSpecIso` applies `algSpec`. -/
theorem pointsFunctorAlgSpecIso_inv_app_app_apply (A B : CommAlgCat.{u} R) (φ : op A ⟶ op B) :
    ((pointsFunctorAlgSpecIso R).inv.app (op B)).app (op (op A)) φ =
      (algSpec (CommRingCat.of R)).map φ :=
  -- As for the hom lemma: the `ULift` wrappers of `uliftYonedaIsoYoneda` and
  -- `compUliftYonedaCompWhiskeringLeft` cancel, leaving `homEquiv φ = (algSpec _).map φ`.
  (rfl)

/-- **Points of an affine group scheme.** For a commutative Hopf `R`-algebra `H`, the points
functor of `Spec H` over `Spec R` is the presheaf `CommHopfAlgCat.schemePointsPresheaf H`, which
`CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf` identifies with the presheaf of convolution
points `HopfAlgebra.pointsPresheaf H`. -/
theorem pointsFunctor_obj_hopfSpec (H : _root_.CommHopfAlgCat.{u} R) :
    (pointsFunctor R).obj ((hopfSpec (CommRingCat.of R)).obj (op H)).X =
      CommHopfAlgCat.schemePointsPresheaf H :=
  (rfl)

end TauCeti.CommAlgCat

namespace CategoryTheory.Iso

open TauCeti.CommAlgCat

universe u

variable {R : Type u} [CommRing R] {X Y Z : Over (Spec (CommRingCat.of R))}
  {F : CommAlgCat.{u} R ⥤ Type u}

/-- **Schemes with the same functor of points are isomorphic.** If the schemes `X` and `Y` over
`Spec R` both represent the functor `F` on commutative `R`-algebras, by the isomorphisms `e` and
`e'`, then this is the isomorphism that is compatible with `e` and `e'`. -/
noncomputable def isoOfPointsIso (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) : X ≅ Y :=
  (algebraPointsFunctor R).preimageIso (e.symm ≪≫ e')

/-- On functors of points, `isoOfPointsIso e e'` is the composite of the inverse of `e` with
`e'`. This is not a `simp` lemma, since `simp` unfolds `algebraPointsFunctor`. -/
theorem algebraPointsFunctor_map_isoOfPointsIso_hom (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) :
    (algebraPointsFunctor R).map (isoOfPointsIso e e').hom = e.inv ≫ e'.hom :=
  (algebraPointsFunctor R).map_preimage _

/-- The isomorphism `isoOfPointsIso e e'` sends the point of `X` given by an element of `F` to the
point of `Y` given by the same element. -/
@[simp]
theorem hom_app_comp_isoOfPointsIso_hom (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) {A : CommAlgCat.{u} R} (x : F.obj A) :
    dsimp% e.hom.app A x ≫ (isoOfPointsIso e e').hom = e'.hom.app A x :=
  -- The functor of points acts on morphisms by composition.
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((e.hom ≫= algebraPointsFunctor_map_isoOfPointsIso_hom e e').trans
      (e.hom_inv_id_assoc e'.hom)) A) x

/-- If `X` represents the functor `F` by the isomorphism `e`, then a morphism from `X` is determined
by its effect on the points of `X` given by the elements of `F`. In particular,
`isoOfPointsIso e e'` is the only isomorphism that satisfies `hom_app_comp_isoOfPointsIso_hom`. -/
theorem hom_ext_of_pointsIso (e : F ≅ (algebraPointsFunctor R).obj X) {f g : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R) (x : F.obj A),
      dsimp% e.hom.app A x ≫ f = dsimp% e.hom.app A x ≫ g) : f = g :=
  (algebraPointsFunctor R).map_injective <| (cancel_epi e.hom).1 <|
    -- The functor of points acts on morphisms by composition.
    NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ (h A)

@[simp]
theorem isoOfPointsIso_refl (e : F ≅ (algebraPointsFunctor R).obj X) :
    isoOfPointsIso e e = Iso.refl X :=
  Iso.ext <| (algebraPointsFunctor R).map_injective <| by
    rw [algebraPointsFunctor_map_isoOfPointsIso_hom, Iso.inv_hom_id, Iso.refl_hom,
      (algebraPointsFunctor R).map_id]

@[simp]
theorem isoOfPointsIso_trans (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) (e'' : F ≅ (algebraPointsFunctor R).obj Z) :
    isoOfPointsIso e e' ≪≫ isoOfPointsIso e' e'' = isoOfPointsIso e e'' :=
  Iso.ext <| (algebraPointsFunctor R).map_injective <| by
    simp only [Iso.trans_hom, (algebraPointsFunctor R).map_comp,
      algebraPointsFunctor_map_isoOfPointsIso_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The composition law `isoOfPointsIso_trans` for the underlying morphisms. -/
@[reassoc (attr := simp)]
theorem isoOfPointsIso_hom_comp_hom (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) (e'' : F ≅ (algebraPointsFunctor R).obj Z) :
    (isoOfPointsIso e e').hom ≫ (isoOfPointsIso e' e'').hom = (isoOfPointsIso e e'').hom :=
  congrArg Iso.hom (isoOfPointsIso_trans e e' e'')

/-- The composition law `isoOfPointsIso_trans` for the inverses. -/
@[reassoc (attr := simp)]
theorem isoOfPointsIso_inv_comp_inv (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) (e'' : F ≅ (algebraPointsFunctor R).obj Z) :
    (isoOfPointsIso e' e'').inv ≫ (isoOfPointsIso e e').inv = (isoOfPointsIso e e'').inv :=
  congrArg Iso.inv (isoOfPointsIso_trans e e' e'')

@[simp]
theorem isoOfPointsIso_symm (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) :
    (isoOfPointsIso e e').symm = isoOfPointsIso e' e :=
  Iso.ext <| Iso.inv_ext <|
    congrArg Iso.hom ((isoOfPointsIso_trans e e' e).trans (isoOfPointsIso_refl e))

/-- The inverse of `isoOfPointsIso e e'` sends the point of `Y` given by an element of `F` to the
point of `X` given by the same element. -/
@[simp]
theorem hom_app_comp_isoOfPointsIso_inv (e : F ≅ (algebraPointsFunctor R).obj X)
    (e' : F ≅ (algebraPointsFunctor R).obj Y) {A : CommAlgCat.{u} R} (x : F.obj A) :
    dsimp% e'.hom.app A x ≫ (isoOfPointsIso e e').inv = e.hom.app A x := by
  rw [← Iso.symm_hom, isoOfPointsIso_symm]
  exact hom_app_comp_isoOfPointsIso_hom e' e x

end CategoryTheory.Iso
