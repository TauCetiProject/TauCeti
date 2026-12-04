/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The points functor of an LRS-scheme

For a commutative ring `R`, an LRS-scheme `X` over `Spec R` defines a presheaf on the affine site
`(CommAlgCat R)ᵒᵖ`: its value at an `R`-algebra `A` is the type of morphisms `Spec A ⟶ X` over
`Spec R`. This file packages these presheaves into the LRS points functor and records its basic
properties. It is a comparison: the native functor-of-points theory does not use it.

## Main declarations

* `TauCeti.CommAlgCat.pointsFunctor`: the functor sending an LRS-scheme `X` over `Spec R` to the
  presheaf `A ↦ (Spec A ⟶ X)` on `(CommAlgCat R)ᵒᵖ`.
* `TauCeti.CommAlgCat.pointsFunctorUliftIso`: lifting its values to `Type (u + 1)` gives the
  underlying presheaf of Tau Ceti's fppf sheaf of points `TauCeti.CommAlgCat.pointsSheaf`.
* `TauCeti.CommAlgCat.fullyFaithfulPointsFunctor`, `TauCeti.CommAlgCat.pointsFunctor_full`,
  `TauCeti.CommAlgCat.pointsFunctor_faithful`: an LRS-scheme over `Spec R` is determined by its
  points functor, and natural transformations of points functors come from morphisms.
* `TauCeti.CommAlgCat.pointsFunctor_preservesLimits`: the points functor preserves limits.
* `TauCeti.CommAlgCat.pointsFunctorAlgSpecIso`: the points functor of `Spec B` is the functor
  represented by `B`, naturally in `B`; pointwise this is
  `TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom`.
* `TauCeti.CommAlgCat.pointsFunctorHopfIso`: for a commutative Hopf algebra `H`, the points
  functor of `Spec H` is the presheaf of convolution points `TauCeti.HopfAlgebra.pointsPresheaf`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §3](https://arxiv.org/abs/math/0011121)
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj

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

/-- **The points functor preserves limits.** Limits in `Over (Spec R)` are sent to pointwise
limits of presheaves, since the Yoneda embedding preserves limits and restriction along `algSpec`
is computed pointwise. -/
instance pointsFunctor_preservesLimits [UnivLE.{w, u}] :
    PreservesLimitsOfSize.{w', w} (pointsFunctor R) := by
  unfold pointsFunctor
  infer_instance

/-- **Points of a relative spectrum.** The points functor of `Spec B` over `Spec R` is the functor
`h_B` represented by `B`, naturally in `B`: points `Spec A ⟶ Spec B` over `Spec R` are
`R`-algebra homomorphisms `B ⟶ A`, as `algSpec` is fully faithful. -/
noncomputable def pointsFunctorAlgSpecIso :
    algSpec (CommRingCat.of R) ⋙ pointsFunctor R ≅ yoneda :=
  NatIso.ofComponents (fun B ↦ NatIso.ofComponents
    (fun A ↦ ((algSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv
      (X := A.unop) (Y := B)).symm.toIso)
    (fun φ ↦ by
      ext x
      exact ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage_comp _ _).trans
        (congrArg (· ≫ _) ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage_map _))))
    (fun ψ ↦ by
      ext A x
      exact ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage_comp _ _).trans
        (congrArg (_ ≫ ·) ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage_map _)))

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
  exact (algSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage x

/-- Pointwise, the inverse of `pointsFunctorAlgSpecIso` applies `algSpec`. -/
theorem pointsFunctorAlgSpecIso_inv_app_app_apply (A B : CommAlgCat.{u} R) (φ : op A ⟶ op B) :
    ((pointsFunctorAlgSpecIso R).inv.app (op B)).app (op (op A)) φ =
      (algSpec (CommRingCat.of R)).map φ :=
  (rfl)

/-- **Points of an affine group scheme.** For a commutative Hopf `R`-algebra `H`, the points
functor of the affine group scheme `Spec H` over `Spec R` is the presheaf of convolution points
of `H`: a point `Spec A ⟶ Spec H` over `Spec R` corresponds to an algebra homomorphism
`H →ₐ[R] A` (Mathlib's `Spec.mapMulEquiv`). -/
noncomputable def pointsFunctorHopfIso (H : _root_.CommHopfAlgCat.{u} R) :
    (pointsFunctor R).obj ((hopfSpec (CommRingCat.of R)).obj (op H)).X ≅
      HopfAlgebra.pointsPresheaf H :=
  (CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf H).symm

/-- `pointsFunctorHopfIso` sends a point of `Spec H` to its convolution point. -/
theorem pointsFunctorHopfIso_hom_app_apply (H : _root_.CommHopfAlgCat.{u} R)
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (p : (Spec (CommRingCat.of A.unop.unop)).asOver (Spec (CommRingCat.of R)) ⟶
      ((hopfSpec (CommRingCat.of R)).obj (op H)).X) :
    (pointsFunctorHopfIso H).hom.app A p = Spec.mapMulEquiv.symm p :=
  CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf_inv_app_apply H A p

/-- The inverse of `pointsFunctorHopfIso` sends a convolution point to its point of `Spec H`. -/
theorem pointsFunctorHopfIso_inv_app_apply (H : _root_.CommHopfAlgCat.{u} R)
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (p : WithConv (H →ₐ[R] A.unop.unop)) :
    (pointsFunctorHopfIso H).inv.app A p = Spec.mapMulEquiv p :=
  CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf_hom_app_apply H A p

end TauCeti.CommAlgCat
