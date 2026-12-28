/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Pullback.KFlat
import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedFunctor
import TauCeti.CategoryTheory.Shift.Adjunction

/-!
# The derived pullback of complexes of module sheaves

For a morphism of schemes `f : X ⟶ Y`, pullback of module sheaves `f^*` is only right exact, so it
does not descend to derived categories termwise. Its left derived functor on the unbounded
derived categories, `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)`, is `AlgebraicGeometry.Scheme.Hom.derivedPullback`.
It is the left derived functor of `f^*` on homotopy categories with respect to quasi-isomorphisms,
with comparison `AlgebraicGeometry.Scheme.Hom.derivedPullbackCounit`, and it is computed by K-flat
resolutions: on a K-flat complex `P`, `Lf^* P ≅ f^* P`
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackKFlatIso`, an instance of
`CategoryTheory.Functor.leftDerivedKFlatIso`), naturally in maps of K-flat complexes
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackKFlatIso_hom_naturality`). It exists because `f^*`
sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms
(`AlgebraicGeometry.Scheme.Modules.quasiIso_mapHomologicalComplex_pullback_of_isKFlat`) and K-flat
complexes form a left derivability structure on complexes of `𝒪_Y`-modules, so the general results
for such functors apply
(`CategoryTheory.Functor.hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat`). It is an
absolute left derived functor: `Lf^* ⋙ G` is a left derived functor of `f^* ⋙ G` for every functor
`G` (`AlgebraicGeometry.Scheme.Hom.isLeftDerivedFunctor_derivedPullback_comp`).

The derived pullback is left adjoint to the total direct image:
`Lf^* ⊣ Rf_*` (`AlgebraicGeometry.Scheme.Hom.derivedPullbackTotalDirectImageAdjunction`). It is
obtained from the adjunction `f^* ⊣ f_*` on homotopy categories by Mathlib's
`CategoryTheory.Adjunction.derived`, which applies because both derived functors are absolute.
Its unit and counit are induced by those of `f^* ⊣ f_*`. Consequently `Lf^*` is a triangulated
functor, its comparison with termwise pullback commutes with shifts, and along the identity of `X`
it is the identity functor (`AlgebraicGeometry.Scheme.Hom.derivedPullbackIdIso`), compatibly with
shifts (`AlgebraicGeometry.Scheme.Hom.derivedPullbackIdIso_hom_commShift`).

No hypothesis on `f` is needed, and the complexes are unbounded with arbitrary terms.

## References

* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ), the derived pullback
  of unbounded complexes via K-flat resolutions, and
  [Section 20.28](https://stacks.math.columbia.edu/tag/079V) for its adjunction with `Rf_*`.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, in *Foundations of Grothendieck
  duality for diagrams of schemes*, Lecture Notes in Math. 1960, Springer (2009), §3.1–3.2.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]

omit [HasDerivedCategory Y.Modules] in
/-- Pullback on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
with respect to quasi-isomorphisms. -/
instance hasLeftDerivedFunctor_pullback_mapHomotopyCategory :
    ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) :=
  (pullback f).hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat f)

/-- The derived pullback `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` along a morphism of schemes `f : X ⟶ Y`: the
left derived functor of the pullback of module sheaves, on unbounded complexes. -/
def derivedPullback : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerived Qh
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ))

/-- The comparison `Lf^* K ⟶ f^* K` of the derived pullback with termwise pullback, natural in
complexes `K` up to homotopy. -/
def derivedPullbackCounit :
    Qh ⋙ f.derivedPullback ⟶ (pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  ((pullback f).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerivedCounit Qh
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ))

instance : f.derivedPullback.IsLeftDerivedFunctor f.derivedPullbackCounit
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) := by
  dsimp only [derivedPullback, derivedPullbackCounit]
  infer_instance

/-- **The derived pullback is absolute.** For every functor `G` out of `D(𝒪_X)`, the composite
`Lf^* ⋙ G` is a left derived functor of the pullback on homotopy categories followed by
`DerivedCategory.Qh ⋙ G`. -/
theorem isLeftDerivedFunctor_derivedPullback_comp {E : Type*} [Category* E]
    (G : DerivedCategory X.Modules ⥤ E) :
    (f.derivedPullback ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight f.derivedPullbackCounit G)
      (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_comp_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat f) _ G

/-- On a K-flat complex `P`, the comparison `Lf^* P ⟶ f^* P` is an isomorphism. -/
instance isIso_derivedPullbackCounit_app_quotient_obj (P : CochainComplex Y.Modules ℤ)
    [P.IsKFlat] :
    IsIso (f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj P)) :=
  Functor.isIso_app_quotient_obj_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat f) _ P

/-- On a K-flat complex `P`, the derived pullback is the termwise pullback: `Lf^* P ≅ f^* P`. -/
def derivedPullbackKFlatIso (P : CochainComplex Y.Modules ℤ) [P.IsKFlat] :
    f.derivedPullback.obj (Q.obj P) ≅ Q.obj (((pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  Functor.leftDerivedKFlatIso (quasiIso_mapHomologicalComplex_pullback_of_isKFlat f)
    f.derivedPullbackCounit P

/-- The forward morphism of `derivedPullbackKFlatIso` is the comparison `Lf^* P ⟶ f^* P`, between
the identifications of `DerivedCategory.Q` with the quotient functor followed by
`DerivedCategory.Qh`. -/
@[simp]
lemma derivedPullbackKFlatIso_hom (P : CochainComplex Y.Modules ℤ) [P.IsKFlat] :
    (f.derivedPullbackKFlatIso P).hom =
      f.derivedPullback.map ((quotientCompQhIso _).inv.app P) ≫
        f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj P) ≫
        Qh.map (((pullback f).mapHomotopyCategoryFactors (.up ℤ)).inv.app P) ≫
        (quotientCompQhIso _).hom.app (((pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  Functor.leftDerivedKFlatIso_hom _ _ P

/-- The inverse morphism of `derivedPullbackKFlatIso` is the inverse of the comparison
`Lf^* P ⟶ f^* P`, between the identifications of `DerivedCategory.Q` with the quotient functor
followed by `DerivedCategory.Qh`. -/
@[simp]
lemma derivedPullbackKFlatIso_inv (P : CochainComplex Y.Modules ℤ) [P.IsKFlat] :
    (f.derivedPullbackKFlatIso P).inv =
      (quotientCompQhIso _).inv.app (((pullback f).mapHomologicalComplex (.up ℤ)).obj P) ≫
        Qh.map (((pullback f).mapHomotopyCategoryFactors (.up ℤ)).hom.app P) ≫
        inv (f.derivedPullbackCounit.app ((HomotopyCategory.quotient _ _).obj P)) ≫
        f.derivedPullback.map ((quotientCompQhIso _).hom.app P) :=
  Functor.leftDerivedKFlatIso_inv _ _ P

/-- The isomorphisms `Lf^* P ≅ f^* P` on K-flat complexes are natural: for a morphism
`φ : P ⟶ P'` of K-flat complexes, `Lf^*` acts on `Q.map φ` as `f^*` acts termwise on `φ`. -/
@[reassoc]
lemma derivedPullbackKFlatIso_hom_naturality {P P' : CochainComplex Y.Modules ℤ} [P.IsKFlat]
    [P'.IsKFlat] (φ : P ⟶ P') :
    f.derivedPullback.map (Q.map φ) ≫ (f.derivedPullbackKFlatIso P').hom =
      (f.derivedPullbackKFlatIso P).hom ≫
        Q.map (((pullback f).mapHomologicalComplex (.up ℤ)).map φ) :=
  Functor.leftDerivedKFlatIso_hom_naturality _ _ φ

/-- **The derived pullback is left adjoint to the total direct image**: `Lf^* ⊣ Rf_*` on the
unbounded derived categories of module sheaves, for every morphism of schemes `f`. It is induced
by the adjunction `f^* ⊣ f_*` on homotopy categories. -/
def derivedPullbackTotalDirectImageAdjunction : f.derivedPullback ⊣ f.totalDirectImage :=
  have := f.isLeftDerivedFunctor_derivedPullback_comp f.totalDirectImage
  ((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).derived
    (HomotopyCategory.quasiIso _ _) (HomotopyCategory.quasiIso _ _) f.derivedPullbackCounit
    (pushforward f).rightDerivedFunctorUnith

/-- The unit of `Lf^* ⊣ Rf_*` is induced by the unit of `f^* ⊣ f_*`: on the class of a complex `K`,
the unit followed by `Rf_*` of the comparison `Lf^* K ⟶ f^* K` is the unit `K ⟶ f_* f^* K`
followed by the comparison `f_* f^* K ⟶ Rf_* f^* K`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackTotalDirectImageAdjunction_unit_fac_app
    (K : HomotopyCategory Y.Modules (.up ℤ)) :
    f.derivedPullbackTotalDirectImageAdjunction.unit.app (Qh.obj K) ≫
        f.totalDirectImage.map (f.derivedPullbackCounit.app K) =
      Qh.map (((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (pushforward f).rightDerivedFunctorUnith.app
          (((pullback f).mapHomotopyCategory (.up ℤ)).obj K) := by
  simp [derivedPullbackTotalDirectImageAdjunction]

/-- The counit of `Lf^* ⊣ Rf_*` is induced by the counit of `f^* ⊣ f_*`: on the class of a
complex `L`, `Lf^*` of the comparison `f_* L ⟶ Rf_* L` followed by the counit is the comparison
`Lf^* f_* L ⟶ f^* f_* L` followed by the counit `f^* f_* L ⟶ L`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackTotalDirectImageAdjunction_counit_fac_app
    (L : HomotopyCategory X.Modules (.up ℤ)) :
    f.derivedPullback.map ((pushforward f).rightDerivedFunctorUnith.app L) ≫
        f.derivedPullbackTotalDirectImageAdjunction.counit.app (Qh.obj L) =
      f.derivedPullbackCounit.app (((pushforward f).mapHomotopyCategory (.up ℤ)).obj L) ≫
        Qh.map (((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).counit.app L) := by
  simp [derivedPullbackTotalDirectImageAdjunction]

instance : f.derivedPullback.CommShift ℤ :=
  f.derivedPullbackTotalDirectImageAdjunction.leftAdjointCommShift ℤ

instance : f.derivedPullbackTotalDirectImageAdjunction.CommShift ℤ :=
  f.derivedPullbackTotalDirectImageAdjunction.commShift_of_rightAdjoint ℤ

instance : f.derivedPullback.IsTriangulated :=
  f.derivedPullbackTotalDirectImageAdjunction.isTriangulated_leftAdjoint

/-- The comparison `Lf^* K ⟶ f^* K` of the derived pullback with termwise pullback commutes with
shifts. -/
instance : NatTrans.CommShift f.derivedPullbackCounit ℤ := by
  -- Transposed along `Lf^* ⊣ Rf_*`, the comparison is the unit of `f^* ⊣ f_*` followed by the
  -- comparison `f_* ⟶ Rf_*`, and all of these transformations commute with shifts.
  have e : f.derivedPullbackCounit =
      Functor.whiskerRight (Qh.leftUnitor.inv ≫ Functor.whiskerRight
          ((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).unit Qh ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft
          ((pullback f).mapHomotopyCategory (.up ℤ)) (pushforward f).rightDerivedFunctorUnith ≫
        (Functor.associator _ _ _).inv) f.derivedPullback ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ f.derivedPullbackTotalDirectImageAdjunction.counit ≫
      (Functor.rightUnitor _).hom := by
    ext K
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_inv_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_hom_app, Category.id_comp, Category.comp_id]
    rw [← f.derivedPullbackTotalDirectImageAdjunction_unit_fac_app K]
    simp only [Functor.id_obj, Functor.comp_obj, Functor.map_comp, Category.assoc,
      Category.comp_id, Adjunction.counit_naturality, Adjunction.left_triangle_components_assoc]
  rw [e]
  infer_instance

variable (X) in
/-- The derived pullback along the identity of `X` is the identity functor of `D(𝒪_X)`, as the left
adjoint of the total direct image along the identity. -/
def derivedPullbackIdIso : derivedPullback (𝟙 X) ≅ 𝟭 (DerivedCategory X.Modules) :=
  (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (totalDirectImageIdIso X).symm)

/-- The unit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*` followed by `R(𝟙 X)_*` of `derivedPullbackIdIso` is the
identification `K ≅ R(𝟙 X)_* K` of `totalDirectImageIdIso`. -/
@[reassoc (attr := simp)]
lemma unit_derivedPullbackIdIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).unit.app K ≫
        (totalDirectImage (𝟙 X)).map ((derivedPullbackIdIso X).hom.app K) =
      (totalDirectImageIdIso X).inv.app K := by
  simp [derivedPullbackIdIso]

/-- `derivedPullbackIdIso` on `R(𝟙 X)_* K`, followed by the identification `R(𝟙 X)_* K ≅ K` of
`totalDirectImageIdIso`, is the counit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackIdIso_hom_app_counit (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).hom.app ((totalDirectImage (𝟙 X)).obj K) ≫
        (totalDirectImageIdIso X).hom.app K =
      (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).counit.app K := by
  simpa [derivedPullbackIdIso] using
    (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointUniq_hom_app_counit
      (Adjunction.id.ofNatIsoRight (totalDirectImageIdIso X).symm) K

/-- The component of `derivedPullbackIdIso` at `K` is `L(𝟙 X)^*` of the identification
`K ≅ R(𝟙 X)_* K` of `totalDirectImageIdIso`, followed by the counit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*`. -/
lemma derivedPullbackIdIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).hom.app K =
      (derivedPullback (𝟙 X)).map ((totalDirectImageIdIso X).inv.app K) ≫
        (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).counit.app K := by
  rw [← derivedPullbackIdIso_hom_app_counit, ← Category.assoc,
    (derivedPullbackIdIso X).hom.naturality]
  simp

/-- The component of the inverse of `derivedPullbackIdIso` at `K` is the unit of
`L(𝟙 X)^* ⊣ R(𝟙 X)_*`, followed by the identification `R(𝟙 X)_* L(𝟙 X)^* K ≅ L(𝟙 X)^* K` of
`totalDirectImageIdIso`. -/
lemma derivedPullbackIdIso_inv_app (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).inv.app K =
      (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).unit.app K ≫
        (totalDirectImageIdIso X).hom.app ((derivedPullback (𝟙 X)).obj K) := by
  have h := (totalDirectImageIdIso X).hom.naturality ((derivedPullbackIdIso X).hom.app K)
  dsimp at h
  rw [← cancel_mono ((derivedPullbackIdIso X).hom.app K), Iso.inv_hom_id_app, Category.assoc,
    ← h]
  exact ((unit_derivedPullbackIdIso_hom_app_assoc K _).trans
    ((totalDirectImageIdIso X).inv_hom_id_app K)).symm

variable (X) in
/-- The identification of the derived pullback along `𝟙 X` with the identity functor commutes with
shifts. -/
instance derivedPullbackIdIso_hom_commShift :
    NatTrans.CommShift (derivedPullbackIdIso X).hom ℤ := by
  -- Compare with Mathlib's identity comparison of a left adjoint, whose shift compatibility is
  -- known.
  have e : (derivedPullbackIdIso X).hom =
      ((derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointIdIso
        (totalDirectImageIdIso X)).hom := by
    ext K
    rw [derivedPullbackIdIso_hom_app, Adjunction.leftAdjointIdIso_hom_app]
  rw [e]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
