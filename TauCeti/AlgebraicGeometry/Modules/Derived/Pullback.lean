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
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift
import Mathlib.CategoryTheory.Triangulated.Adjunction
import TauCeti.Algebra.Homology.HomotopyCategory.Functor
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedFunctor
import TauCeti.CategoryTheory.Functor.Derived.RightDerived.Composition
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

Along a composite `f ≫ g`, `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso`), compatibly with the comparisons with
termwise pullback (`AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso_hom_app_fac`). This does
not use that pullback preserves all K-flat complexes, only that every complex has a K-flat
resolution whose pullback is K-flat
(`AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKFlat_mapHomologicalComplex_pullback`), and
this suffices to show that `Lg^* ⋙ Lf^*` is a left derived functor of `(f ≫ g)^*`. By uniqueness
of right adjoints, `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`
(`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIso`), compatibly with the counits
(`AlgebraicGeometry.Scheme.Hom.derivedPullback_map_totalDirectImageCompIso_hom_app_counit`) and
with the identification of termwise pushforwards
(`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIso_hom_app_fac`). Both identifications commute
with shifts (`AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso_hom_commShift`,
`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIso_hom_commShift`), and
`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIsoOfEq` is the variant for a morphism that
factors as `f ≫ g` (`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIsoOfEq_hom_app_fac`).

The derived pullback is right t-exact: it sends objects with no cohomology in degrees `> n` to
such objects (`AlgebraicGeometry.Scheme.Hom.rightTExact_derivedPullback`), because such an object
has a K-flat resolution vanishing in degrees `> n`. Along an open immersion `j`, the derived
pullback is derived restriction (`AlgebraicGeometry.Scheme.Hom.derivedPullbackIsoDerivedRestrict`):
restriction is exact, so derived restriction is also a left derived functor of `j^*`, with
comparison the isomorphism `AlgebraicGeometry.Scheme.Hom.derivedRestrictFactorshPullback`. Both
identifications commute with shifts
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackIsoDerivedRestrict_hom_commShift`,
`AlgebraicGeometry.Scheme.Hom.derivedRestrictFactorshPullback_hom_commShift`).

No hypothesis on `f` is needed, and the complexes are unbounded with arbitrary terms.

## References

* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ), the derived pullback
  of unbounded complexes via K-flat resolutions, and
  [Section 20.28](https://stacks.math.columbia.edu/tag/079V) for its adjunction with `Rf_*` and
  for the composition of total direct images, deduced there from the composition of derived
  pullbacks by uniqueness of adjoints.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, in *Foundations of Grothendieck
  duality for diagrams of schemes*, Lecture Notes in Math. 1960, Springer (2009), §3.1–3.2.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' w'' u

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
  (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointIdIso (totalDirectImageIdIso X)

/-- The component of `derivedPullbackIdIso` at `K` is `L(𝟙 X)^*` of the identification
`K ≅ R(𝟙 X)_* K` of `totalDirectImageIdIso`, followed by the counit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*`. -/
lemma derivedPullbackIdIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).hom.app K =
      (derivedPullback (𝟙 X)).map ((totalDirectImageIdIso X).inv.app K) ≫
        (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).counit.app K :=
  Adjunction.leftAdjointIdIso_hom_app _ _ K

/-- The component of the inverse of `derivedPullbackIdIso` at `K` is the unit of
`L(𝟙 X)^* ⊣ R(𝟙 X)_*`, followed by the identification `R(𝟙 X)_* L(𝟙 X)^* K ≅ L(𝟙 X)^* K` of
`totalDirectImageIdIso`. -/
lemma derivedPullbackIdIso_inv_app (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).inv.app K =
      (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).unit.app K ≫
        (totalDirectImageIdIso X).hom.app ((derivedPullback (𝟙 X)).obj K) :=
  Adjunction.leftAdjointIdIso_inv_app _ _ K

/-- The unit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*` followed by `R(𝟙 X)_*` of `derivedPullbackIdIso` is the
identification `K ≅ R(𝟙 X)_* K` of `totalDirectImageIdIso`. -/
@[reassoc (attr := simp)]
lemma unit_derivedPullbackIdIso_hom_app (K : DerivedCategory X.Modules) :
    (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).unit.app K ≫
        (totalDirectImage (𝟙 X)).map ((derivedPullbackIdIso X).hom.app K) =
      (totalDirectImageIdIso X).inv.app K := by
  simp [derivedPullbackIdIso_hom_app]

/-- `derivedPullbackIdIso` on `R(𝟙 X)_* K`, followed by the identification `R(𝟙 X)_* K ≅ K` of
`totalDirectImageIdIso`, is the counit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*`. -/
@[reassoc (attr := simp)]
lemma derivedPullbackIdIso_hom_app_counit (K : DerivedCategory X.Modules) :
    (derivedPullbackIdIso X).hom.app ((totalDirectImage (𝟙 X)).obj K) ≫
        (totalDirectImageIdIso X).hom.app K =
      (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).counit.app K := by
  have h := (derivedPullbackIdIso X).hom.naturality ((totalDirectImageIdIso X).hom.app K)
  dsimp at h
  rw [← h, derivedPullbackIdIso_hom_app, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

variable (X) in
/-- The identification of the derived pullback along `𝟙 X` with the identity functor commutes with
shifts. -/
instance derivedPullbackIdIso_hom_commShift :
    NatTrans.CommShift (derivedPullbackIdIso X).hom ℤ :=
  (derivedPullbackTotalDirectImageAdjunction (𝟙 X)).leftAdjointIdIso_hom_commShift
    (totalDirectImageIdIso X) ℤ

/-- **Derived pullback is right t-exact** for the canonical t-structures: if `E ∈ D(𝒪_Y)` has no
cohomology in degrees `> n`, neither has `Lf^* E`. -/
instance rightTExact_derivedPullback :
    f.derivedPullback.RightTExact TStructure.t TStructure.t := .mk _ _ _ fun E _ ↦ by
  -- `Lf^* E` is the termwise pullback of a K-flat resolution of `E` vanishing in degrees `> 0`.
  obtain ⟨K, hK, ⟨e⟩⟩ := E.exists_iso_Q_obj_of_isLE 0
  -- `Y.Modules` is by definition the category of sheaves of modules over `Y.sheaf`, so the
  -- resolution is the one for sheaves of modules on a site, applied to `K` viewed there.
  let K' : CochainComplex (_root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) ℤ :=
    K
  have : K'.IsStrictlyLE 0 := hK
  obtain ⟨P, π, hπ, -, hP, hP₀⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE K' 0
  let P' : CochainComplex Y.Modules ℤ := P
  let π' : P' ⟶ K := π
  have : P'.IsKFlat := hP
  have : P'.IsStrictlyLE 0 := hP₀
  have : QuasiIso π' := hπ
  have : CochainComplex.IsStrictlyLE (((pullback f).mapHomologicalComplex (.up ℤ)).obj P') 0 :=
    (CochainComplex.isStrictlyLE_iff _ 0).2 fun i hi ↦
      (pullback f).map_isZero (P'.isZero_of_isStrictlyLE 0 i hi)
  exact TStructure.t.isLE_of_iso ((f.derivedPullbackKFlatIso P').symm ≪≫
    f.derivedPullback.mapIso (asIso (Q.map π') ≪≫ e.symm)) 0

section Comp

variable {Z : Scheme.{u}} (g : Y ⟶ Z) [HasDerivedCategory.{w''} Z.Modules]

/-- The comparison `Lf^* Lg^* K ⟶ (f ≫ g)^* K`: the comparison for `g`, then the comparison for `f`
at `g^* K`, then the identification `f^* g^* K ≅ (f ≫ g)^* K` of termwise pullbacks. -/
private def derivedPullbackCompCounit :
    Qh ⋙ g.derivedPullback ⋙ f.derivedPullback ⟶
      (pullback (f ≫ g)).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight g.derivedPullbackCounit f.derivedPullback ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((pullback g).mapHomotopyCategory (.up ℤ)) f.derivedPullbackCounit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (pullbackComp f g) (.up ℤ)).hom Qh

private lemma derivedPullbackCompCounit_app (K : HomotopyCategory Z.Modules (.up ℤ)) :
    (derivedPullbackCompCounit f g).app K =
      f.derivedPullback.map (g.derivedPullbackCounit.app K) ≫
        f.derivedPullbackCounit.app (((pullback g).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (pullbackComp f g) (.up ℤ)).hom.app K) := by
  simp [derivedPullbackCompCounit]

/-- The composite `Lg^* ⋙ Lf^*` is a left derived functor of pullback along `f ≫ g`: every K-flat
complex receives a quasi-isomorphism from a K-flat resolution `R` whose pullback `g^* R` is again
K-flat, and on such an `R` both comparisons are invertible. -/
private lemma isLeftDerivedFunctor_derivedPullbackComp :
    (g.derivedPullback ⋙ f.derivedPullback).IsLeftDerivedFunctor (derivedPullbackCompCounit f g)
      (HomotopyCategory.quasiIso Z.Modules (.up ℤ)) := by
  refine (pullback (f ≫ g)).isLeftDerivedFunctor_of_isIso_app_quotient_obj_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat (f ≫ g)) _ fun P _ ↦ ?_
  obtain ⟨R, π, hπ, hR, _⟩ := exists_quasiIso_isKFlat_mapHomologicalComplex_pullback g P
  refine ⟨R, π, hπ, hR, ?_⟩
  -- The class of `R` is sent by `g^*` to the class of the K-flat complex `g^* R`.
  have : IsIso (f.derivedPullbackCounit.app (((pullback g).mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quotient _ _).obj R))) :=
    f.isIso_derivedPullbackCounit_app_quotient_obj (((pullback g).mapHomologicalComplex _).obj R)
  rw [derivedPullbackCompCounit_app]
  infer_instance

/-- **Derived pullback along a composite.** For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z`,
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` on unbounded derived categories, compatibly with the comparisons with
termwise pullback (`AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso_hom_app_fac`). No hypothesis
on `f` or `g` is needed: K-flat resolutions built from free module sheaves on opens have K-flat
pullbacks, so `Lg^*` sends enough K-flat complexes to K-flat complexes. -/
def derivedPullbackCompIso : (f ≫ g).derivedPullback ≅ g.derivedPullback ⋙ f.derivedPullback :=
  have := isLeftDerivedFunctor_derivedPullbackComp f g
  Functor.leftDerivedUnique _ _ (f ≫ g).derivedPullbackCounit (derivedPullbackCompCounit f g)
    (HomotopyCategory.quasiIso Z.Modules (.up ℤ))

/-- The identification `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` is compatible with the comparisons with termwise
pullback: on the class of a complex `K`, followed by the comparisons `Lf^* Lg^* K ⟶ f^* g^* K` and
`f^* g^* K ≅ (f ≫ g)^* K`, it is the comparison `L(f ≫ g)^* K ⟶ (f ≫ g)^* K`. -/
@[reassoc]
lemma derivedPullbackCompIso_hom_app_fac (K : HomotopyCategory Z.Modules (.up ℤ)) :
    (derivedPullbackCompIso f g).hom.app (Qh.obj K) ≫
        f.derivedPullback.map (g.derivedPullbackCounit.app K) ≫
        f.derivedPullbackCounit.app (((pullback g).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (pullbackComp f g) (.up ℤ)).hom.app K) =
      (f ≫ g).derivedPullbackCounit.app K := by
  have := isLeftDerivedFunctor_derivedPullbackComp f g
  simpa [derivedPullbackCompIso, derivedPullbackCompCounit_app] using
    Functor.leftDerivedNatTrans_app _ _ (f ≫ g).derivedPullbackCounit
      (derivedPullbackCompCounit f g) (HomotopyCategory.quasiIso Z.Modules (.up ℤ)) (𝟙 _) K

/-- **Total direct image along a composite.** For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z`,
`R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` on unbounded derived categories. It is the identification of right
adjoints induced by `AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso`. -/
def totalDirectImageCompIso : (f ≫ g).totalDirectImage ≅ f.totalDirectImage ⋙ g.totalDirectImage :=
  (f ≫ g).derivedPullbackTotalDirectImageAdjunction.rightAdjointUniq
    ((g.derivedPullbackTotalDirectImageAdjunction.comp
      f.derivedPullbackTotalDirectImageAdjunction).ofNatIsoLeft (derivedPullbackCompIso f g).symm)

/-- The identification `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` is compatible with the counits of the derived
adjunctions: under it and `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, the counit of `L(f ≫ g)^* ⊣ R(f ≫ g)_*` is the
counit of `Lg^* ⊣ Rg_*` followed by the counit of `Lf^* ⊣ Rf_*`. -/
@[reassoc]
lemma derivedPullback_map_totalDirectImageCompIso_hom_app_counit (K : DerivedCategory X.Modules) :
    (f ≫ g).derivedPullback.map ((totalDirectImageCompIso f g).hom.app K) ≫
        (derivedPullbackCompIso f g).hom.app _ ≫
        f.derivedPullback.map
          (g.derivedPullbackTotalDirectImageAdjunction.counit.app (f.totalDirectImage.obj K)) ≫
        f.derivedPullbackTotalDirectImageAdjunction.counit.app K =
      (f ≫ g).derivedPullbackTotalDirectImageAdjunction.counit.app K := by
  simpa [totalDirectImageCompIso] using Adjunction.rightAdjointUniq_hom_app_counit
    (f ≫ g).derivedPullbackTotalDirectImageAdjunction
    ((g.derivedPullbackTotalDirectImageAdjunction.comp
      f.derivedPullbackTotalDirectImageAdjunction).ofNatIsoLeft (derivedPullbackCompIso f g).symm) K

omit [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
  [HasDerivedCategory Z.Modules] in
/-- On homotopy categories, the identification `(f ≫ g)_* K ≅ g_* f_* K` is the unit for `g`, then
`g_*` of the unit for `f`, then `g_* f_*` of the identification `f^* g^* ≅ (f ≫ g)^*` and of the
counit for `f ≫ g`. -/
private lemma mapHomotopyCategoryCompIso_pushforwardComp_inv_app
    (K : HomotopyCategory X.Modules (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (pushforwardComp f g) (.up ℤ)).inv.app K =
      ((pullbackPushforwardAdjunction g).mapHomotopyCategory (.up ℤ)).unit.app _ ≫
        ((pushforward g).mapHomotopyCategory (.up ℤ)).map
          (((pullbackPushforwardAdjunction f).mapHomotopyCategory (.up ℤ)).unit.app _ ≫
            ((pushforward f).mapHomotopyCategory (.up ℤ)).map
              ((Functor.mapHomotopyCategoryCompIso (pullbackComp f g) (.up ℤ)).hom.app _ ≫
                ((pullbackPushforwardAdjunction (f ≫ g)).mapHomotopyCategory (.up ℤ)).counit.app
                  K)) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h := NatTrans.congr_app (Scheme.Modules.conjugateEquiv_pullbackComp_hom f g)
  simp only [conjugateEquiv_apply_app, Adjunction.comp_unit_app, Functor.comp_map] at h
  simp only [Functor.mapHomotopyCategoryCompIso_inv_app_quotient_obj]
  simp only [Functor.mapHomotopyCategory_obj, Functor.comp_obj, Functor.id_obj,
    Adjunction.mapHomotopyCategory_unit_app,
    Functor.mapHomotopyCategoryCompIso_hom_app_quotient_obj,
    Adjunction.mapHomotopyCategory_counit_app, Functor.map_comp, Functor.mapHomotopyCategory_map]
  simp only [← Functor.map_comp]
  congr 1
  ext n : 1
  simp only [Functor.mapHomologicalComplex_obj_X, Functor.comp_obj,
    Functor.mapHomologicalComplexCompIso_inv_app_f, Functor.map_comp, HomologicalComplex.comp_f,
    Adjunction.mapHomologicalComplex_unit_app_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Adjunction.mapHomologicalComplex_counit_app_f]
  exact (h (K.X n)).symm

/-- The identification `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` is induced by the identification of termwise
pushforwards: on the class of a complex `K`, the comparison `(f ≫ g)_* K ⟶ R(f ≫ g)_* K` followed
by it is the identification `(f ≫ g)_* K ≅ g_* f_* K`, then the comparison
`g_* f_* K ⟶ Rg_* f_* K`, then `Rg_*` of the comparison `f_* K ⟶ Rf_* K`. -/
@[reassoc]
lemma totalDirectImageCompIso_hom_app_fac (K : HomotopyCategory X.Modules (.up ℤ)) :
    (pushforward (f ≫ g)).rightDerivedFunctorUnith.app K ≫
        (totalDirectImageCompIso f g).hom.app (Qh.obj K) =
      Qh.map ((Functor.mapHomotopyCategoryCompIso (pushforwardComp f g) (.up ℤ)).inv.app K) ≫
        (pushforward g).rightDerivedFunctorUnith.app
          (((pushforward f).mapHomotopyCategory (.up ℤ)).obj K) ≫
        g.totalDirectImage.map ((pushforward f).rightDerivedFunctorUnith.app K) := by
  -- Transpose along `L(f ≫ g)^* ⊣ Rf_* ⋙ Rg_*`, then use the descriptions of the derived units and
  -- counits by the termwise ones, and `derivedPullbackCompIso_hom_app_fac`.
  simp only [totalDirectImageCompIso, Adjunction.rightAdjointUniq, conjugateIsoEquiv_apply_hom,
    Iso.refl_hom, conjugateEquiv_apply_app, NatTrans.id_app]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hn := (((derivedPullbackTotalDirectImageAdjunction g).comp
    (derivedPullbackTotalDirectImageAdjunction f)).ofNatIsoLeft
      (derivedPullbackCompIso f g).symm).unit_naturality
        ((pushforward (f ≫ g)).rightDerivedFunctorUnith.app K)
  rw [← reassoc_of% hn]
  simp only [Functor.comp_map, ← Functor.map_comp, Functor.comp_obj,
    derivedPullbackTotalDirectImageAdjunction_counit_fac_app]
  simp only [Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app, Functor.whiskerRight_app,
    Category.assoc, Functor.comp_map, ← Functor.map_comp, Iso.symm_hom]
  rw [← derivedPullbackCompIso_hom_app_fac f g]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Adjunction.comp_unit_app, Functor.map_comp]
  rw [← Functor.map_comp_assoc (totalDirectImage g)
    ((derivedPullbackTotalDirectImageAdjunction f).unit.app _)]
  -- The objects agree only up to unfolding `Functor.comp_obj`, hence `erw`.
  erw [(derivedPullbackTotalDirectImageAdjunction f).unit_naturality]
  rw [Functor.map_comp_assoc, derivedPullbackTotalDirectImageAdjunction_unit_fac_app_assoc,
    ← Functor.map_comp_assoc (totalDirectImage g)
    ((derivedPullbackTotalDirectImageAdjunction f).unit.app _)]
  erw [derivedPullbackTotalDirectImageAdjunction_unit_fac_app]
  have nf {N N' : HomotopyCategory X.Modules (.up ℤ)} (c : N ⟶ N') :=
    (pushforward f).rightDerivedFunctorUnith.naturality c
  have ng {N N' : HomotopyCategory Y.Modules (.up ℤ)} (c : N ⟶ N') :=
    (pushforward g).rightDerivedFunctorUnith.naturality c
  dsimp only [Functor.comp_obj, Functor.comp_map] at nf ng
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (totalDirectImage g)
      ((pushforward f).rightDerivedFunctorUnith.app _),
    ← nf, Functor.map_comp_assoc,
    ← Functor.map_comp (totalDirectImage g) ((pushforward f).rightDerivedFunctorUnith.app _),
    ← nf, Functor.map_comp, ← reassoc_of% (ng _), ← reassoc_of% (ng _), ← reassoc_of% (ng _),
    mapHomotopyCategoryCompIso_pushforwardComp_inv_app]
  simp only [Functor.map_comp, Category.assoc]
  -- The two sides differ only in how `Functor.mapHomotopyCategory` presents objects on classes of
  -- complexes, which agree definitionally.
  rfl

/-- The identification `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` commutes with shifts. -/
instance totalDirectImageCompIso_hom_commShift :
    NatTrans.CommShift (totalDirectImageCompIso f g).hom ℤ := by
  -- It is Mathlib's comparison morphism for a composite of right derived functors.
  rw [Functor.eq_natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryCompIso (pushforwardComp f g) (.up ℤ)) Qh Qh Qh
    (HomotopyCategory.quasiIso X.Modules (.up ℤ)) (pushforward f).rightDerivedFunctorUnith
    (pushforward g).rightDerivedFunctorUnith (pushforward (f ≫ g)).rightDerivedFunctorUnith _
    (totalDirectImageCompIso_hom_app_fac f g)]
  infer_instance

/-- `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` is the conjugate of `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*`. -/
private lemma derivedPullbackCompIso_hom_eq_conjugateEquiv_symm :
    (derivedPullbackCompIso f g).hom =
      (conjugateEquiv ((derivedPullbackTotalDirectImageAdjunction g).comp
        (derivedPullbackTotalDirectImageAdjunction f))
          (derivedPullbackTotalDirectImageAdjunction (f ≫ g))).symm
        (totalDirectImageCompIso f g).inv := by
  rw [Equiv.eq_symm_apply]
  ext K
  simp [totalDirectImageCompIso, Adjunction.rightAdjointUniq]

/-- The identification `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` commutes with shifts. -/
instance derivedPullbackCompIso_hom_commShift :
    NatTrans.CommShift (derivedPullbackCompIso f g).hom ℤ := by
  rw [derivedPullbackCompIso_hom_eq_conjugateEquiv_symm]
  infer_instance

/-- The total direct image along a morphism `h` that factors as `f ≫ g` is the composite of the
total direct images along `f` and `g`: `Rh_* ≅ Rf_* ⋙ Rg_*`. It is
`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIso` after identifying the pushforwards along `h`
and along `f ≫ g`. -/
def totalDirectImageCompIsoOfEq {h : X ⟶ Z} (w : f ≫ g = h) :
    h.totalDirectImage ≅ f.totalDirectImage ⋙ g.totalDirectImage :=
  NatIso.rightDerivedFunctor (pushforwardCongr w).symm ≪≫ totalDirectImageCompIso f g

/-- The identification `Rh_* ≅ Rf_* ⋙ Rg_*` for `f ≫ g = h` is
`AlgebraicGeometry.Scheme.Hom.totalDirectImageCompIso` after the identification of pushforward
along `h` with pushforward along `f ≫ g`: on the class of a complex `K`, the comparison
`h_* K ⟶ Rh_* K` followed by it is the identification `h_* K ≅ (f ≫ g)_* K`, then the comparison
`(f ≫ g)_* K ⟶ R(f ≫ g)_* K`, then `R(f ≫ g)_* K ≅ Rg_* Rf_* K`. -/
@[reassoc]
lemma totalDirectImageCompIsoOfEq_hom_app_fac {h : X ⟶ Z} (w : f ≫ g = h)
    (K : HomotopyCategory X.Modules (.up ℤ)) :
    (pushforward h).rightDerivedFunctorUnith.app K ≫
        (totalDirectImageCompIsoOfEq f g w).hom.app (Qh.obj K) =
      Qh.map ((NatIso.mapHomotopyCategory (pushforwardCongr w).symm (.up ℤ)).hom.app K) ≫
        (pushforward (f ≫ g)).rightDerivedFunctorUnith.app K ≫
        (totalDirectImageCompIso f g).hom.app (Qh.obj K) := by
  simp only [totalDirectImageCompIsoOfEq, Iso.trans_hom, NatTrans.comp_app]
  rw [NatIso.comp_rightDerivedFunctor_hom_app_assoc]

end Comp

section OpenImmersion

variable (j : X ⟶ Y) [IsOpenImmersion j]

/-- The isomorphism `K|_X ≅ j^* K` of derived restriction along an open immersion `j` with termwise
pullback, natural in complexes `K` up to homotopy: derived restriction is computed termwise, and
restriction is identified with pullback by `Scheme.Modules.restrictFunctorIsoPullback`. -/
def derivedRestrictFactorshPullback :
    Qh ⋙ j.derivedRestrict ≅ (pullback j).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  (Modules.restrictFunctor j).mapDerivedCategoryFactorsh ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomotopyCategory (restrictFunctorIsoPullback j) (.up ℤ)) Qh

/-- On a complex `K`, the identification `K|_X ≅ j^* K` is the comparison of derived restriction
with termwise restriction, followed by the identification of restriction with pullback. -/
@[reassoc]
lemma derivedRestrictFactorshPullback_hom_app (K : HomotopyCategory Y.Modules (.up ℤ)) :
    (derivedRestrictFactorshPullback j).hom.app K =
      (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app K ≫
        Qh.map ((NatIso.mapHomotopyCategory (restrictFunctorIsoPullback j) (.up ℤ)).hom.app K) := by
  simp [derivedRestrictFactorshPullback]

/-- On a complex `K`, the inverse of the identification `K|_X ≅ j^* K` is the identification of
pullback with restriction, followed by the comparison of termwise restriction with derived
restriction. -/
@[reassoc]
lemma derivedRestrictFactorshPullback_inv_app (K : HomotopyCategory Y.Modules (.up ℤ)) :
    (derivedRestrictFactorshPullback j).inv.app K =
      Qh.map ((NatIso.mapHomotopyCategory (restrictFunctorIsoPullback j) (.up ℤ)).inv.app K) ≫
        (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.inv.app K := by
  simp [derivedRestrictFactorshPullback]

/-- The identification `K|_X ≅ j^* K` commutes with shifts. -/
instance derivedRestrictFactorshPullback_hom_commShift :
    NatTrans.CommShift (derivedRestrictFactorshPullback j).hom ℤ := by
  have : NatTrans.CommShift
      (NatIso.mapHomotopyCategory (restrictFunctorIsoPullback j) (.up ℤ)).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift
      (NatTrans.mapHomotopyCategory (restrictFunctorIsoPullback j).hom (.up ℤ)) ℤ)
  dsimp only [derivedRestrictFactorshPullback, Iso.trans_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- Derived restriction along an open immersion `j` is a left derived functor of pullback along
`j`, because restriction is exact. -/
instance isLeftDerivedFunctor_derivedRestrict :
    j.derivedRestrict.IsLeftDerivedFunctor (derivedRestrictFactorshPullback j).hom
      (HomotopyCategory.quasiIso Y.Modules (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ _

/-- **Derived pullback along an open immersion is derived restriction.** For an open immersion
`j : X ⟶ Y`, `Lj^* K ≅ K|_X`, naturally in `K ∈ D(𝒪_Y)`, compatibly with the comparisons of both
functors with termwise pullback (`derivedPullbackIsoDerivedRestrict_hom_app_fac`). -/
def derivedPullbackIsoDerivedRestrict : j.derivedPullback ≅ j.derivedRestrict :=
  Functor.leftDerivedUnique _ _ j.derivedPullbackCounit (derivedRestrictFactorshPullback j).hom
    (HomotopyCategory.quasiIso Y.Modules (.up ℤ))

/-- On the class of a complex `K`, the isomorphism `Lj^* K ≅ K|_X` followed by the identification
of `K|_X` with the termwise pullback `j^* K` is the comparison `Lj^* K ⟶ j^* K`. -/
@[reassoc]
lemma derivedPullbackIsoDerivedRestrict_hom_app_fac (K : HomotopyCategory Y.Modules (.up ℤ)) :
    (derivedPullbackIsoDerivedRestrict j).hom.app (Qh.obj K) ≫
        (derivedRestrictFactorshPullback j).hom.app K = j.derivedPullbackCounit.app K := by
  simp [derivedPullbackIsoDerivedRestrict]

/-- The identification `Lj^* ≅ (-)|_X` commutes with shifts. -/
instance derivedPullbackIsoDerivedRestrict_hom_commShift :
    NatTrans.CommShift (derivedPullbackIsoDerivedRestrict j).hom ℤ := by
  -- On complexes, it is the comparison `Lj^* ⟶ j^*` followed by the inverse of `K|_X ≅ j^* K`,
  -- and both commute with shifts.
  have e : Functor.whiskerLeft Qh (derivedPullbackIsoDerivedRestrict j).hom =
      j.derivedPullbackCounit ≫ (derivedRestrictFactorshPullback j).inv := by
    ext K
    simp [← derivedPullbackIsoDerivedRestrict_hom_app_fac]
  have : NatTrans.CommShift (Functor.whiskerLeft Qh (derivedPullbackIsoDerivedRestrict j).hom) ℤ :=
    by rw [e]; infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft Qh

end OpenImmersion

end AlgebraicGeometry.Scheme.Hom
