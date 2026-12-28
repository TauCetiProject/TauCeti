/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Equivalence.FullSubcategory
import TauCeti.CategoryTheory.Equivalence.Trans
import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

/-!
# The derived category of an affine scheme

For a commutative ring `A`, this file proves that `M ↦ M~` induces an equivalence
`DQCoh.affineEquiv A : D(A) ≌ D_QCoh(𝒪_{Spec A})`
([Stacks, Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0)), whose quasi-inverse is
derived global sections `derivedModuleSpecΓFunctor A`, the right derived functor of global sections
on unbounded complexes.

* `isIso_tildeDerivedAdjunction_unit`: the unit of the derived adjunction
  `tildeDerivedAdjunction A : (M ↦ M~) ⊣ RΓ(Spec A, -)` is an isomorphism, so that
  `D(A) ⥤ D(𝒪_{Spec A})` is fully faithful (`fullyFaithfulMapDerivedCategoryTildeFunctor`).
* `isIso_tildeDerivedAdjunction_counit_app`: its counit is an isomorphism on `D_QCoh(𝒪_{Spec A})`,
  and the essential image of `D(A) ⥤ D(𝒪_{Spec A})` is `D_QCoh(𝒪_{Spec A})`
  (`DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff`).
* `DQCoh.affineEquiv`: the derived adjunction restricted to `D_QCoh(𝒪_{Spec A})` is an equivalence.
  Its functor is induced by `M ↦ M~` (`DQCoh.affineEquivFunctorIso`), termwise on complexes
  (`DQCoh.affineEquivFunctorFactors`), its quasi-inverse is `RΓ(Spec A, -)`
  (`DQCoh.affineEquivInverseIso`), and its unit and counit are those of the derived adjunction
  (`DQCoh.affineEquiv_unitIso_hom_app`, `DQCoh.affineEquiv_counitIso_hom_app_hom`).
* The equivalence is compatible with the standard `t`-structures. Its functor `M ↦ M~` is exact, so
  it commutes with cohomology and, being faithful, preserves and reflects complexes with cohomology
  in degrees `≤ n` or `≥ n` (`Functor.isLE_mapDerivedCategory_obj_iff`,
  `Functor.isGE_mapDerivedCategory_obj_iff`). Since the functor induced by an exact functor is
  `t`-exact (`Functor.tExact_mapDerivedCategory`), so is its factorization through
  `D_QCoh(𝒪_{Spec A})` (`ObjectProperty.tExact_lift`): the functor of `DQCoh.affineEquiv` is a
  `t`-exact triangulated functor for the standard `t`-structure `DQCoh.tStructure (Spec A)` of
  `D_QCoh(𝒪_{Spec A})` (`DQCoh.affineEquiv_functor_tExact`). Dually, on `D_QCoh(𝒪_{Spec A})`
  derived global sections satisfy `Hⁿ(RΓ(Spec A, K)) ≅ Γ(Spec A, Hⁿ(K))`
  (`DQCoh.homologyDerivedModuleSpecΓIso`) and are `t`-exact
  (`DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff`, `DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff`).

* `DQCoh.exists_iso_Q_obj_of_isAffine`: on an affine scheme, every object of `D_QCoh` is
  represented by a complex with quasi-coherent terms, which may be taken to vanish in degrees `> n`
  when the object has cohomology in degrees `≤ n` (`DQCoh.exists_iso_Q_obj_of_isAffine_of_isLE`).

* `DQCoh.affineEquivOfIsAffine`: for an affine scheme `X`, which need not be of the form `Spec A`,
  the equivalence `D(Γ(X, ⊤)) ≌ D_QCoh(𝒪_X)`, composed of `DQCoh.affineEquiv` and derived
  restriction along `X ≅ Spec Γ(X, ⊤)`, which keeps `D_QCoh` in both directions
  (`DQCoh.inverseImage_derivedRestrict_of_isIso`). It is triangulated, and both directions are
  `t`-exact (`DQCoh.affineEquivOfIsAffine_functor_tExact`,
  `DQCoh.affineEquivOfIsAffine_inverse_tExact`). Its functor is induced by `M ↦ M~` followed by
  restriction (`DQCoh.affineEquivOfIsAffineFunctorIso`), its quasi-inverse is restriction followed
  by derived global sections (`DQCoh.affineEquivOfIsAffineInverseIso`). On objects these are
  equalities (`DQCoh.affineEquivOfIsAffine_functor_obj_obj`,
  `DQCoh.affineEquivOfIsAffine_inverse_obj`); the identifications describe both on morphisms
  (`DQCoh.affineEquivOfIsAffine_functor_map_hom`, `DQCoh.affineEquivOfIsAffine_inverse_map`). The
  component of the first is the restriction to `X` of the component for `DQCoh.affineEquiv`,
  followed by `Functor.mapDerivedCategoryCompIso`
  (`DQCoh.affineEquivOfIsAffineFunctorIso_hom_app`); the component of the second at `K` is the
  component for `DQCoh.affineEquiv` at the restriction of `K` to `Spec Γ(X, ⊤)`
  (`DQCoh.affineEquivOfIsAffineInverseIso_hom_app`). Its unit and counit are those of the derived
  adjunction and of the restriction equivalence (`DQCoh.affineEquivOfIsAffine_unitIso_hom_app`,
  `DQCoh.affineEquivOfIsAffine_counitIso_hom_app_hom`). It sends `Γ(X, ⊤)` in degree `n` to `𝒪_X` in
  degree `n` (`DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso`), through the comparison of
  `Γ(X, ⊤)~` with the structure sheaf (`DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso_hom`).

The input is the computation of global sections of K-injective complexes with quasi-coherent
cohomology in `TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections`, which rests on the
vanishing of the cohomology of quasi-coherent sheaves on affine schemes.

## References

* [Stacks: Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0), the derived category of an
  affine scheme.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' u

section AffineEquiv

open CochainComplex HomologicalComplex ZeroObject

variable {A : CommRingCat.{u}}

variable [HasDerivedCategory.{w} (Spec A).Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- **The unit of the derived adjunction is an isomorphism**: for every complex `M` of `A`-modules,
`M ⟶ RΓ(Spec A, M~)` is an isomorphism in `D(A)`. -/
instance isIso_tildeDerivedAdjunction_unit_app (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((tildeDerivedAdjunction A).unit.app M) := by
  suffices h : ∀ K : HomotopyCategory (ModuleCat.{u} A) (.up ℤ),
      IsIso ((tildeDerivedAdjunction A).unit.app (Qh.obj K)) from
    (NatTrans.isIso_app_iff_of_iso _ (Qh.objObjPreimageIso M)).1 (h _)
  intro K
  -- the unit of `M ↦ M~ ⊣ Γ` is an isomorphism, also on complexes
  have h₁ : IsIso (Qh.map ((tilde.adjunction.mapHomotopyCategory (.up ℤ)).unit.app K)) := by
    -- every object of the homotopy category is the class of its underlying complex
    rw [show K = (HomotopyCategory.quotient _ _).obj K.as from rfl,
      Adjunction.mapHomotopyCategory_unit_app]
    have (i : ℤ) :
        IsIso (((tilde.adjunction.mapHomologicalComplex (.up ℤ)).unit.app K.as).f i) := by
      rw [Adjunction.mapHomologicalComplex_unit_app_f]
      infer_instance
    have := HomologicalComplex.Hom.isIso_of_components
      ((tilde.adjunction.mapHomologicalComplex (.up ℤ)).unit.app K.as)
    infer_instance
  -- global sections of `M~` compute derived global sections
  have h₂ : IsIso ((moduleSpecΓFunctor (R := A)).rightDerivedFunctorUnith.app
      ((tilde.functor A).mapHomotopyCategory (.up ℤ) |>.obj K)) :=
    (moduleSpecΓFunctor (R := A)).isIso_rightDerivedFunctorUnith_app_of_quasiIso_map
      (P := ((tilde.functor A).mapHomologicalComplex _).obj K.as) fun f ↦
        TauCeti.AlgebraicGeometry.Scheme.Modules.quasiIso_map_moduleSpecΓFunctor_of_tilde K.as f
  have : IsIso ((tildeDerivedAdjunction A).unit.app (Qh.obj K) ≫ (derivedModuleSpecΓFunctor A).map
      ((tilde.functor A).mapDerivedCategoryFactorsh.hom.app K)) := by
    rw [tildeDerivedAdjunction_unit_fac_app]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedModuleSpecΓFunctor A).map
    ((tilde.functor A).mapDerivedCategoryFactorsh.hom.app K))

/-- **Derived global sections are conservative on `D_QCoh(𝒪_{Spec A})`**: an object of
`D_QCoh(𝒪_{Spec A})` whose derived global sections vanish is zero. -/
private lemma isZero_of_isZero_derivedModuleSpecΓFunctor_obj {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (h : IsZero ((derivedModuleSpecΓFunctor A).obj K)) : IsZero K := by
  -- `K` is represented by its K-injective replacement `J`
  let J := ((kInjectiveReplacement _).obj K).as
  let eK : Q.obj J ≅ K := ((quotientCompQhIso _).app J).symm ≪≫
    (asIso (kInjectiveReplacementAdjunction _).counit).app K
  have hJ (i : ℤ) : (J.homology i).IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent _).prop_of_iso
      ((homologyFunctor _ i).mapIso eK.symm ≪≫ (homologyFunctorFactors _ i).app J)
      (DQCoh.mem_iff.1 hK i)
  -- the global sections of `J` are acyclic, hence so is `J`
  have hΓ : IsZero (Q.obj (((moduleSpecΓFunctor (R := A)).mapHomologicalComplex _).obj J)) :=
    h.of_iso ((Functor.rightDerivedFunctorObjIso _ J).symm ≪≫
      (derivedModuleSpecΓFunctor A).mapIso eK)
  have hJ' (m : ℤ) : J.ExactAt m := by
    refine TauCeti.AlgebraicGeometry.Scheme.Modules.exactAt_of_exactAt_map_sectionsFunctor hJ m ?_
    rw [← exactAt_map_moduleSpecΓFunctor_iff, HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((homologyFunctor _ m).map_isZero hΓ).of_iso ((homologyFunctorFactors _ m).app _).symm
  -- an acyclic complex is zero in the derived category
  have : QuasiIso (0 : J ⟶ 0) := (quasiIso_iff _).2 fun m ↦
    (quasiIsoAt_iff_exactAt' _ m
      (ExactAt.of_isZero ((HomologicalComplex.eval _ _ m).map_isZero (isZero_zero _)))).2 (hJ' m)
  exact (Q.map_isZero (isZero_zero _)).of_iso (asIso (Q.map (0 : J ⟶ 0))) |>.of_iso eK.symm

/-- The unit `𝟭 ⟶ RΓ(Spec A, (-)~)` of the derived adjunction is an isomorphism. -/
instance isIso_tildeDerivedAdjunction_unit : IsIso (tildeDerivedAdjunction A).unit :=
  NatIso.isIso_of_isIso_app _

variable (A) in
/-- **`D(A)` embeds into `D(𝒪_{Spec A})`**: the functor `D(A) ⥤ D(𝒪_{Spec A})` induced by
`M ↦ M~` is fully faithful. -/
noncomputable def fullyFaithfulMapDerivedCategoryTildeFunctor :
    (tilde.functor A).mapDerivedCategory.FullyFaithful :=
  (tildeDerivedAdjunction A).fullyFaithfulLOfIsIsoUnit

instance : (tilde.functor A).mapDerivedCategory.Full :=
  (fullyFaithfulMapDerivedCategoryTildeFunctor A).full

instance : (tilde.functor A).mapDerivedCategory.Faithful :=
  (fullyFaithfulMapDerivedCategoryTildeFunctor A).faithful

/-- **The counit of the derived adjunction is an isomorphism on `D_QCoh`**: for `K` in
`D_QCoh(𝒪_{Spec A})`, the map `RΓ(Spec A, K)~ ⟶ K` is an isomorphism. -/
theorem isIso_tildeDerivedAdjunction_counit_app {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) : IsIso ((tildeDerivedAdjunction A).counit.app K) := by
  -- derived global sections invert the counit, by the triangle identity
  have : IsIso ((derivedModuleSpecΓFunctor A).map ((tildeDerivedAdjunction A).counit.app K)) :=
    by infer_instance
  -- the cone of the counit lies in `D_QCoh` and has vanishing derived global sections
  obtain ⟨Z, g, h, hT⟩ :=
    Pretriangulated.distinguished_cocone_triangle ((tildeDerivedAdjunction A).counit.app K)
  have hZ : DQCoh (Spec A) Z := (DQCoh (Spec A)).ext_of_isTriangulatedClosed₃ _ hT
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A _) hK
  have hRZ : IsZero ((derivedModuleSpecΓFunctor A).obj Z) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      ((derivedModuleSpecΓFunctor A).map_distinguished _ hT)).2 this
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_isZero_derivedModuleSpecΓFunctor_obj hZ hRZ)

/-- The essential image of `D(A) ⥤ D(𝒪_{Spec A})`, induced by `M ↦ M~`, is `D_QCoh(𝒪_{Spec A})`. -/
theorem DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff
    (K : DerivedCategory (Spec A).Modules) :
    (tilde.functor A).mapDerivedCategory.essImage K ↔ DQCoh (Spec A) K :=
  ⟨fun ⟨_, ⟨e⟩⟩ ↦ (DQCoh (Spec A)).prop_of_iso e (DQCoh.mapDerivedCategory_tildeFunctor_obj A _),
    fun hK ↦ (tildeDerivedAdjunction A).isIso_counit_app_iff_mem_essImage.1
      (isIso_tildeDerivedAdjunction_counit_app hK)⟩

variable (A) in
/-- The derived adjunction `M ↦ M~ ⊣ RΓ(Spec A, -)`, restricted to `D_QCoh(𝒪_{Spec A})`, into which
`M ↦ M~` sends `D(A)`. -/
private noncomputable def tildeDerivedAdjunctionDQCoh :
    (DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
        (DQCoh.mapDerivedCategory_tildeFunctor_obj A) ⊣
      (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A :=
  (tildeDerivedAdjunction A).restrictFullyFaithful (Functor.FullyFaithful.id _)
    (DQCoh (Spec A)).fullyFaithfulι
    (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm) (Functor.rightUnitor _).symm

/-- The unit of the restricted derived adjunction is that of the derived adjunction, hence an
isomorphism. -/
private instance (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((tildeDerivedAdjunctionDQCoh A).unit.app M) := by
  have : IsIso ((𝟭 _).map ((tildeDerivedAdjunctionDQCoh A).unit.app M)) := by
    unfold tildeDerivedAdjunctionDQCoh
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    infer_instance
  simpa only [Functor.id_map] using this

/-- The counit of the restricted derived adjunction is that of the derived adjunction on
`D_QCoh(𝒪_{Spec A})`, hence an isomorphism. -/
private instance (K : (DQCoh (Spec A)).FullSubcategory) :
    IsIso ((tildeDerivedAdjunctionDQCoh A).counit.app K) := by
  have : IsIso ((tildeDerivedAdjunction A).counit.app ((DQCoh (Spec A)).ι.obj K)) :=
    isIso_tildeDerivedAdjunction_counit_app K.property
  have : IsIso ((DQCoh (Spec A)).ι.map ((tildeDerivedAdjunctionDQCoh A).counit.app K)) := by
    unfold tildeDerivedAdjunctionDQCoh
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    infer_instance
  exact (DQCoh (Spec A)).fullyFaithfulι.isIso_of_isIso_map _

variable (A) in
/-- **The derived category of an affine scheme**
([Stacks, Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0)). For a commutative ring `A`,
the functor induced by `M ↦ M~` is an equivalence `D(A) ≌ D_QCoh(𝒪_{Spec A})` between the
unbounded derived category of `A`-modules and the complexes of `𝒪_{Spec A}`-modules with
quasi-coherent cohomology. Its quasi-inverse is derived global sections `RΓ(Spec A, -)`; it is the
derived adjunction `tildeDerivedAdjunction A`, restricted to `D_QCoh(𝒪_{Spec A})`. -/
noncomputable def DQCoh.affineEquiv :
    DerivedCategory (ModuleCat.{u} A) ≌ (DQCoh (Spec A)).FullSubcategory :=
  (tildeDerivedAdjunctionDQCoh A).toEquivalence

/-- The functor of `DQCoh.affineEquiv` is `M ↦ M~` on derived categories. -/
@[simp]
lemma DQCoh.affineEquiv_functor_obj_obj (M : DerivedCategory (ModuleCat.{u} A)) :
    ((DQCoh.affineEquiv A).functor.obj M).obj = (tilde.functor A).mapDerivedCategory.obj M :=
  (rfl)

/-- The quasi-inverse of `DQCoh.affineEquiv` is derived global sections. -/
@[simp]
lemma DQCoh.affineEquiv_inverse_obj (K : (DQCoh (Spec A)).FullSubcategory) :
    (DQCoh.affineEquiv A).inverse.obj K = (derivedModuleSpecΓFunctor A).obj K.obj :=
  (rfl)

variable (A) in
/-- The functor of the affine equivalence, followed by the inclusion of `D_QCoh(𝒪_{Spec A})` into
`D(𝒪_{Spec A})`, is naturally the functor induced by `M ↦ M~` on derived categories. -/
noncomputable def DQCoh.affineEquivFunctorIso :
    (DQCoh.affineEquiv A).functor ⋙ (DQCoh (Spec A)).ι ≅ (tilde.functor A).mapDerivedCategory :=
  (DQCoh (Spec A)).liftCompιIso _ _

variable (A) in
/-- The inverse of the affine equivalence is naturally derived global sections, restricted to
complexes with quasi-coherent cohomology. -/
noncomputable def DQCoh.affineEquivInverseIso :
    (DQCoh.affineEquiv A).inverse ≅ (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A :=
  Iso.refl _

/-- On morphisms, the functor of `DQCoh.affineEquiv` is the functor induced by `M ↦ M~`, under the
identification `DQCoh.affineEquivFunctorIso`. -/
lemma DQCoh.affineEquiv_functor_map_hom {M N : DerivedCategory (ModuleCat.{u} A)} (f : M ⟶ N) :
    ((DQCoh.affineEquiv A).functor.map f).hom =
      (DQCoh.affineEquivFunctorIso A).hom.app M ≫ (tilde.functor A).mapDerivedCategory.map f ≫
        (DQCoh.affineEquivFunctorIso A).inv.app N :=
  (NatIso.naturality_2 (DQCoh.affineEquivFunctorIso A) f).symm

/-- On morphisms, the quasi-inverse of `DQCoh.affineEquiv` is derived global sections, under the
identification `DQCoh.affineEquivInverseIso`. -/
lemma DQCoh.affineEquiv_inverse_map {K L : (DQCoh (Spec A)).FullSubcategory} (f : K ⟶ L) :
    (DQCoh.affineEquiv A).inverse.map f =
      (DQCoh.affineEquivInverseIso A).hom.app K ≫ (derivedModuleSpecΓFunctor A).map f.hom ≫
        (DQCoh.affineEquivInverseIso A).inv.app L :=
  (NatIso.naturality_2 (DQCoh.affineEquivInverseIso A) f).symm

/-- The unit of `DQCoh.affineEquiv` is the unit of the derived adjunction
`tildeDerivedAdjunction A`, under the identifications of its functor and of its quasi-inverse. -/
@[reassoc]
lemma DQCoh.affineEquiv_unitIso_hom_app (M : DerivedCategory (ModuleCat.{u} A)) :
    (DQCoh.affineEquiv A).unitIso.hom.app M ≫
        (DQCoh.affineEquivInverseIso A).hom.app ((DQCoh.affineEquiv A).functor.obj M) ≫
        (derivedModuleSpecΓFunctor A).map ((DQCoh.affineEquivFunctorIso A).hom.app M) =
      (tildeDerivedAdjunction A).unit.app M := by
  -- `DQCoh.affineEquiv` is by definition the equivalence of the restricted adjunction, and its
  -- comparisons are by definition those along which the derived adjunction is restricted
  have h : (DQCoh.affineEquiv A).unitIso.hom.app M =
      (tildeDerivedAdjunction A).unit.app M ≫
        (derivedModuleSpecΓFunctor A).map (𝟙 _ ≫ (DQCoh.affineEquivFunctorIso A).inv.app M) ≫
        (DQCoh.affineEquivInverseIso A).inv.app ((DQCoh.affineEquiv A).functor.obj M) :=
    (tildeDerivedAdjunction A).map_restrictFullyFaithful_unit_app (Functor.FullyFaithful.id _)
      (DQCoh (Spec A)).fullyFaithfulι
      (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm)
      (Functor.rightUnitor _).symm M
  rw [h, Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The counit of `DQCoh.affineEquiv` is the counit of the derived adjunction
`tildeDerivedAdjunction A`, under the identifications of its functor and of its quasi-inverse. -/
@[reassoc]
lemma DQCoh.affineEquiv_counitIso_hom_app_hom (K : (DQCoh (Spec A)).FullSubcategory) :
    ((DQCoh.affineEquiv A).counitIso.hom.app K).hom =
      (DQCoh.affineEquivFunctorIso A).hom.app ((DQCoh.affineEquiv A).inverse.obj K) ≫
        (tilde.functor A).mapDerivedCategory.map ((DQCoh.affineEquivInverseIso A).hom.app K) ≫
        (tildeDerivedAdjunction A).counit.app K.obj := by
  -- as for the unit, the comparisons are by definition those of the restricted adjunction
  have h : ((DQCoh.affineEquiv A).counitIso.hom.app K).hom =
      ((DQCoh.affineEquivFunctorIso A).hom.app ((DQCoh.affineEquiv A).inverse.obj K) ≫ 𝟙 _) ≫
        (tilde.functor A).mapDerivedCategory.map ((DQCoh.affineEquivInverseIso A).hom.app K) ≫
        (tildeDerivedAdjunction A).counit.app K.obj :=
    (tildeDerivedAdjunction A).map_restrictFullyFaithful_counit_app (Functor.FullyFaithful.id _)
      (DQCoh (Spec A)).fullyFaithfulι
      (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm)
      (Functor.rightUnitor _).symm K
  rw [h, Category.comp_id]

variable (A) in
/-- On complexes, the equivalence `DQCoh.affineEquiv A` followed by the inclusion of
`D_QCoh(𝒪_{Spec A})` into `D(𝒪_{Spec A})` is `M ↦ M~` applied termwise: the comparison
`Functor.mapDerivedCategoryFactors` of the derived functor of `M ↦ M~`. -/
noncomputable def DQCoh.affineEquivFunctorFactors :
    DerivedCategory.Q ⋙ (DQCoh.affineEquiv A).functor ⋙ (DQCoh (Spec A)).ι ≅
      (tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft DerivedCategory.Q (DQCoh.affineEquivFunctorIso A) ≪≫
    (tilde.functor A).mapDerivedCategoryFactors

/-- `DQCoh.affineEquivFunctorFactors` is `DQCoh.affineEquivFunctorIso` on the class of a complex,
followed by `Functor.mapDerivedCategoryFactors`. -/
@[simp]
lemma DQCoh.affineEquivFunctorFactors_hom_app (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (DQCoh.affineEquivFunctorFactors A).hom.app K =
      (DQCoh.affineEquivFunctorIso A).hom.app (DerivedCategory.Q.obj K) ≫
        (tilde.functor A).mapDerivedCategoryFactors.hom.app K :=
  (rfl)

/-- **Derived global sections commute with cohomology on `D_QCoh`.** For a complex `K` of
`𝒪_{Spec A}`-modules with quasi-coherent cohomology, `Hⁿ(RΓ(Spec A, K)) ≅ Γ(Spec A, Hⁿ(K))`,
naturally in `K`. It comes from the counit isomorphism `RΓ(Spec A, K)~ ≅ K`, the commutation
`Hⁿ(M~) ≅ Hⁿ(M)~` of the exact functor `M ↦ M~` with cohomology, and `Γ(Spec A, N~) ≅ N`. -/
noncomputable def DQCoh.homologyDerivedModuleSpecΓIso (n : ℤ) :
    (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A ⋙ homologyFunctor (ModuleCat.{u} A) n ≅
      (DQCoh (Spec A)).ι ⋙ homologyFunctor (Spec A).Modules n ⋙ moduleSpecΓFunctor :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (asIso tilde.adjunction.unit) ≪≫
    Functor.isoWhiskerLeft ((DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A)
      (Functor.isoWhiskerRight ((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).symm
        moduleSpecΓFunctor) ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A ⋙
          (tilde.functor A).mapDerivedCategory) (G := (DQCoh (Spec A)).ι)
        (fun K ↦ have := isIso_tildeDerivedAdjunction_counit_app K.property
          asIso ((tildeDerivedAdjunction A).counit.app K.obj))
        fun f ↦ (tildeDerivedAdjunction A).counit.naturality f.hom)
      (homologyFunctor (Spec A).Modules n ⋙ moduleSpecΓFunctor)

/-- The component of `DQCoh.homologyDerivedModuleSpecΓIso` at `K`: the unit
`Hⁿ(RΓ K) ⟶ Γ(Hⁿ(RΓ K)~)`, followed by global sections of `Hⁿ(RΓ K)~ ≅ Hⁿ(RΓ(K)~)` and of the
map induced on `Hⁿ` by the counit `RΓ(K)~ ⟶ K`. -/
lemma DQCoh.homologyDerivedModuleSpecΓIso_hom_app (n : ℤ) (K : (DQCoh (Spec A)).FullSubcategory) :
    (DQCoh.homologyDerivedModuleSpecΓIso n).hom.app K =
      tilde.adjunction.unit.app _ ≫
        moduleSpecΓFunctor.map
          (((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).inv.app
            ((derivedModuleSpecΓFunctor A).obj K.obj)) ≫
        moduleSpecΓFunctor.map ((homologyFunctor (Spec A).Modules n).map
          ((tildeDerivedAdjunction A).counit.app K.obj)) := by
  simp [DQCoh.homologyDerivedModuleSpecΓIso]

/-- **Derived global sections on `D_QCoh` are `t`-exact**: for a complex `K` of
`𝒪_{Spec A}`-modules with quasi-coherent cohomology, `RΓ(Spec A, K)` has cohomology concentrated
in degrees `≤ n` if and only if `K` does. -/
@[simp]
lemma DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (n : ℤ) :
    ((derivedModuleSpecΓFunctor A).obj K).IsLE n ↔ K.IsLE n := by
  have := isIso_tildeDerivedAdjunction_counit_app hK
  let e : (tilde.functor A).mapDerivedCategory.obj ((derivedModuleSpecΓFunctor A).obj K) ≅ K :=
    asIso ((tildeDerivedAdjunction A).counit.app K)
  rw [← (tilde.functor A).isLE_mapDerivedCategory_obj_iff]
  exact ⟨fun _ ↦ TStructure.t.isLE_of_iso e n, fun _ ↦ TStructure.t.isLE_of_iso e.symm n⟩

/-- **Derived global sections on `D_QCoh` are `t`-exact**: for a complex `K` of
`𝒪_{Spec A}`-modules with quasi-coherent cohomology, `RΓ(Spec A, K)` has cohomology concentrated
in degrees `≥ n` if and only if `K` does. -/
@[simp]
lemma DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (n : ℤ) :
    ((derivedModuleSpecΓFunctor A).obj K).IsGE n ↔ K.IsGE n := by
  have := isIso_tildeDerivedAdjunction_counit_app hK
  let e : (tilde.functor A).mapDerivedCategory.obj ((derivedModuleSpecΓFunctor A).obj K) ≅ K :=
    asIso ((tildeDerivedAdjunction A).counit.app K)
  rw [← (tilde.functor A).isGE_mapDerivedCategory_obj_iff]
  exact ⟨fun _ ↦ TStructure.t.isGE_of_iso e n, fun _ ↦ TStructure.t.isGE_of_iso e.symm n⟩

variable (A) in
/-- The functor of `DQCoh.affineEquiv`, induced by `M ↦ M~`, commutes with shifts: it is the
functor `D(A) ⥤ D(𝒪_{Spec A})` induced by `M ↦ M~`, with values in `D_QCoh(𝒪_{Spec A})`. -/
noncomputable instance DQCoh.commShiftAffineEquivFunctor :
    (DQCoh.affineEquiv A).functor.CommShift ℤ :=
  inferInstanceAs (((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).CommShift ℤ)

/-- The identification `DQCoh.affineEquivFunctorIso` of the functor of `DQCoh.affineEquiv` with
the functor `D(A) ⥤ D(𝒪_{Spec A})` induced by `M ↦ M~` is compatible with the shifts. -/
instance DQCoh.affineEquivFunctorIso_hom_commShift :
    NatTrans.CommShift (DQCoh.affineEquivFunctorIso A).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((DQCoh (Spec A)).liftCompιIso
    (tilde.functor A).mapDerivedCategory (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).hom ℤ)

variable (A) in
/-- The functor of `DQCoh.affineEquiv`, induced by `M ↦ M~`, is a triangulated functor. -/
instance DQCoh.affineEquiv_functor_isTriangulated : (DQCoh.affineEquiv A).functor.IsTriangulated :=
  inferInstanceAs ((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).IsTriangulated

variable (A) in
/-- **The affine equivalence is `t`-exact**: the functor of `DQCoh.affineEquiv A`, induced by
`M ↦ M~`, is `t`-exact for the standard `t`-structure of `D(A)` and the standard `t`-structure
`DQCoh.tStructure (Spec A)` of `D_QCoh(𝒪_{Spec A})`, because `M ↦ M~` is exact. -/
instance DQCoh.affineEquiv_functor_tExact :
    (DQCoh.affineEquiv A).functor.TExact TStructure.t (DQCoh.tStructure (Spec A)) :=
  inferInstanceAs (((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).TExact TStructure.t (DQCoh.tStructure (Spec A)))

end AffineEquiv

section AffineScheme

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- On an affine scheme, every derived object with quasi-coherent cohomology can be represented
by a complex with quasi-coherent terms. -/
theorem DQCoh.exists_iso_Q_obj_of_isAffine [IsAffine X] {K : DerivedCategory X.Modules}
    (hK : DQCoh X K) :
    ∃ P : CochainComplex X.Modules ℤ, (∀ n, (P.X n).IsQuasicoherent) ∧ Nonempty (Q.obj P ≅ K) := by
  let A := Γ(X, ⊤)
  let := IsGrothendieckAbelian.hasDerivedCategory (ModuleCat.{u} A)
  let := IsGrothendieckAbelian.hasDerivedCategory (Spec A).Modules
  let e := X.isoSpec
  obtain ⟨M, ⟨i⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff
    (e.inv.derivedRestrict.obj K)).mpr (DQCoh.restrict e.inv hK)
  let P := Q.objPreimage M
  let F := tilde.functor A ⋙ Scheme.Modules.restrictFunctor e.hom
  let F' := (tilde.functor A).mapDerivedCategory ⋙ e.hom.derivedRestrict
  refine ⟨(F.mapHomologicalComplex (.up ℤ)).obj P, fun n ↦ ?_, ⟨?_⟩⟩
  · exact inferInstanceAs
      (((Scheme.Modules.restrictFunctor e.hom).obj ((tilde.functor A).obj (P.X n))).IsQuasicoherent)
  · exact (F.mapDerivedCategoryFactors.app P).symm ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm.app (Q.obj P) ≪≫
      F'.mapIso (Q.objObjPreimageIso M) ≪≫ e.hom.derivedRestrict.mapIso i ≪≫
      (Scheme.Modules.derivedRestrictEquivalence e).counitIso.app K

/-- On an affine scheme, every derived object with quasi-coherent cohomology in degrees `≤ n` can be
represented by a complex with quasi-coherent terms vanishing in degrees `> n`: the truncation
`τ^{≤ n}` of a complex with quasi-coherent terms has quasi-coherent terms, its term in degree `n`
being a kernel. -/
theorem DQCoh.exists_iso_Q_obj_of_isAffine_of_isLE [IsAffine X] {K : DerivedCategory X.Modules}
    (hK : DQCoh X K) (n : ℤ) [K.IsLE n] :
    ∃ P : CochainComplex X.Modules ℤ, (∀ i, (P.X i).IsQuasicoherent) ∧ P.IsStrictlyLE n ∧
      Nonempty (Q.obj P ≅ K) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := DQCoh.exists_iso_Q_obj_of_isAffine hK
  have : P.IsLE n := by
    rw [← isLE_Q_obj_iff]
    exact TStructure.t.isLE_of_iso e.symm n
  refine ⟨P.truncLE n, fun i ↦ ?_, inferInstance, ⟨asIso (Q.map (P.ιTruncLE n)) ≪≫ e⟩⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact (Scheme.Modules.isQuasicoherent X).prop_of_iso (P.truncLEXIso n i hi).symm (hP i)
  · exact (Scheme.Modules.isQuasicoherent X).prop_of_iso (P.truncLEXIsoCycles i).symm
      ((Scheme.Modules.isQuasicoherent X).prop_of_isLimit_kernelFork
        (P.cyclesIsKernel i (i + 1) (by simp)) (hP i) (hP (i + 1)))
  · exact (Scheme.Modules.isQuasicoherent X).prop_of_isZero
      ((P.truncLE n).isZero_of_isStrictlyLE n i hi)

variable (X) [IsAffine X] [HasDerivedCategory.{w'} (ModuleCat.{u} Γ(X, ⊤))]

/-- **The derived category of an affine scheme.** For an affine scheme `X`, the equivalence
`D(Γ(X, ⊤)) ≌ D_QCoh(𝒪_X)`: the equivalence `DQCoh.affineEquiv` for `Spec Γ(X, ⊤)` followed by
derived restriction along the isomorphism `X ≅ Spec Γ(X, ⊤)`. Its functor is induced by
`M ↦ M~` followed by restriction along that isomorphism (`DQCoh.affineEquivOfIsAffineFunctorIso`),
its quasi-inverse is restriction followed by derived global sections
(`DQCoh.affineEquivOfIsAffineInverseIso`), and it sends `Γ(X, ⊤)` in degree `n` to `𝒪_X`
in degree `n` (`DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso`). It is exposed so that the
components of these comparisons can be stated in terms of those for `DQCoh.affineEquiv`. -/
@[expose]
noncomputable def DQCoh.affineEquivOfIsAffine :
    DerivedCategory (ModuleCat.{u} Γ(X, ⊤)) ≌ (DQCoh X).FullSubcategory :=
  (DQCoh.affineEquiv Γ(X, ⊤)).trans
    ((Scheme.Modules.derivedRestrictEquivalence X.isoSpec).congrFullSubcategory
      (DQCoh.inverseImage_derivedRestrict_of_isIso X.isoSpec.hom))

/-- The functor of `DQCoh.affineEquivOfIsAffine` is `M ↦ M~` on derived categories, the functor of
`DQCoh.affineEquiv`, followed by derived restriction along `X ≅ Spec Γ(X, ⊤)`. -/
@[simp]
lemma DQCoh.affineEquivOfIsAffine_functor_obj_obj (M : DerivedCategory (ModuleCat.{u} Γ(X, ⊤))) :
    ((DQCoh.affineEquivOfIsAffine X).functor.obj M).obj =
      X.isoSpec.hom.derivedRestrict.obj ((tilde.functor Γ(X, ⊤)).mapDerivedCategory.obj M) :=
  (rfl)

/-- The quasi-inverse of `DQCoh.affineEquivOfIsAffine` is derived restriction along
`Spec Γ(X, ⊤) ≅ X` followed by derived global sections, the quasi-inverse of
`DQCoh.affineEquiv`. -/
@[simp]
lemma DQCoh.affineEquivOfIsAffine_inverse_obj (K : (DQCoh X).FullSubcategory) :
    (DQCoh.affineEquivOfIsAffine X).inverse.obj K =
      (derivedModuleSpecΓFunctor Γ(X, ⊤)).obj (X.isoSpec.inv.derivedRestrict.obj K.obj) :=
  (rfl)

/-- The functor of `DQCoh.affineEquivOfIsAffine`, followed by the inclusion of `D_QCoh(𝒪_X)` into
`D(𝒪_X)`, is the functor induced by `M ↦ M~` followed by restriction along the isomorphism
`X ≅ Spec Γ(X, ⊤)`. -/
noncomputable def DQCoh.affineEquivOfIsAffineFunctorIso :
    (DQCoh.affineEquivOfIsAffine X).functor ⋙ (DQCoh X).ι ≅
      (tilde.functor Γ(X, ⊤) ⋙ Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategory :=
  Functor.associator (DQCoh.affineEquiv Γ(X, ⊤)).functor _ (DQCoh X).ι ≪≫
    Functor.isoWhiskerLeft (DQCoh.affineEquiv Γ(X, ⊤)).functor ((DQCoh X).liftCompιIso _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DQCoh.affineEquivFunctorIso Γ(X, ⊤)) X.isoSpec.hom.derivedRestrict ≪≫
    Functor.mapDerivedCategoryCompIso _ _

/-- The inverse of the affine equivalence is derived restriction along `X.isoSpec.inv`
followed by derived global sections on the spectrum. -/
noncomputable def DQCoh.affineEquivOfIsAffineInverseIso :
    (DQCoh.affineEquivOfIsAffine X).inverse ≅
      (DQCoh X).ι ⋙ X.isoSpec.inv.derivedRestrict ⋙ derivedModuleSpecΓFunctor Γ(X, ⊤) :=
  Functor.isoWhiskerLeft _ (DQCoh.affineEquivInverseIso Γ(X, ⊤)) ≪≫
    (Functor.associator _ (DQCoh (Spec Γ(X, ⊤))).ι _).symm ≪≫
    Functor.isoWhiskerRight ((DQCoh (Spec Γ(X, ⊤))).liftCompιIso
      ((DQCoh X).ι ⋙ X.isoSpec.inv.derivedRestrict) _) _ ≪≫
    Functor.associator _ _ _

/-- The functor of `DQCoh.affineEquivOfIsAffine` commutes with shifts: the inclusion of
`D_QCoh(𝒪_X)` is fully faithful, so the shift structure is that of the functor induced by
`M ↦ M~` and restriction, along `DQCoh.affineEquivOfIsAffineFunctorIso`. -/
noncomputable instance DQCoh.commShiftAffineEquivOfIsAffineFunctor :
    (DQCoh.affineEquivOfIsAffine X).functor.CommShift ℤ :=
  .ofComp (DQCoh.affineEquivOfIsAffineFunctorIso X) ℤ

/-- The identification with derived tilde followed by restriction is compatible with shifts. -/
instance DQCoh.affineEquivOfIsAffineFunctorIso_hom_commShift :
    NatTrans.CommShift (DQCoh.affineEquivOfIsAffineFunctorIso X).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The functor of `DQCoh.affineEquivOfIsAffine` is triangulated. -/
instance DQCoh.affineEquivOfIsAffine_functor_isTriangulated :
    (DQCoh.affineEquivOfIsAffine X).functor.IsTriangulated := by
  rw [Functor.isTriangulated_iff_comp_right (DQCoh.affineEquivOfIsAffineFunctorIso X)]
  infer_instance

/-- The quasi-inverse of `DQCoh.affineEquivOfIsAffine` commutes with shifts, by the structure
adjoint to that of the functor. -/
noncomputable instance DQCoh.commShiftAffineEquivOfIsAffineInverse :
    (DQCoh.affineEquivOfIsAffine X).inverse.CommShift ℤ :=
  (DQCoh.affineEquivOfIsAffine X).commShiftInverse ℤ

/-- The unit and counit of `DQCoh.affineEquivOfIsAffine` commute with shifts. -/
instance DQCoh.affineEquivOfIsAffine_commShift : (DQCoh.affineEquivOfIsAffine X).CommShift ℤ :=
  (DQCoh.affineEquivOfIsAffine X).commShift_of_functor ℤ

/-- Both directions of `DQCoh.affineEquivOfIsAffine` preserve distinguished triangles. -/
instance DQCoh.affineEquivOfIsAffine_isTriangulated :
    (DQCoh.affineEquivOfIsAffine X).IsTriangulated :=
  Equivalence.IsTriangulated.mk' _ inferInstance

/-- The component of `DQCoh.affineEquivOfIsAffineFunctorIso` at `M`: the restriction to `X` of the
identification for `DQCoh.affineEquiv`, followed by the comparison for a composite functor. -/
@[reassoc]
lemma DQCoh.affineEquivOfIsAffineFunctorIso_hom_app
    (M : DerivedCategory (ModuleCat.{u} Γ(X, ⊤))) :
    (DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app M =
      X.isoSpec.hom.derivedRestrict.map ((DQCoh.affineEquivFunctorIso Γ(X, ⊤)).hom.app M) ≫
        (Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
          (Scheme.Modules.restrictFunctor X.isoSpec.hom)).hom.app M := by
  -- The associators and `ObjectProperty.liftCompιIso` have identity components.
  have h : (DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app M = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      X.isoSpec.hom.derivedRestrict.map ((DQCoh.affineEquivFunctorIso Γ(X, ⊤)).hom.app M) ≫
        (Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
          (Scheme.Modules.restrictFunctor X.isoSpec.hom)).hom.app M := rfl
  simpa only [Category.id_comp] using h

/-- The component of `DQCoh.affineEquivOfIsAffineInverseIso` at `K`: the identification for
`DQCoh.affineEquiv` at the restriction of `K` to `Spec Γ(X, ⊤)`. -/
@[reassoc]
lemma DQCoh.affineEquivOfIsAffineInverseIso_hom_app (K : (DQCoh X).FullSubcategory) :
    (DQCoh.affineEquivOfIsAffineInverseIso X).hom.app K =
      (DQCoh.affineEquivInverseIso Γ(X, ⊤)).hom.app
        ⟨X.isoSpec.inv.derivedRestrict.obj K.obj, DQCoh.restrict X.isoSpec.inv K.property⟩ := by
  let K' : (DQCoh (Spec Γ(X, ⊤))).FullSubcategory :=
    ⟨X.isoSpec.inv.derivedRestrict.obj K.obj, DQCoh.restrict X.isoSpec.inv K.property⟩
  let a : (DQCoh.affineEquiv Γ(X, ⊤)).inverse.obj K' ⟶
      (derivedModuleSpecΓFunctor Γ(X, ⊤)).obj K'.obj :=
    (DQCoh.affineEquivInverseIso Γ(X, ⊤)).hom.app K'
  -- As above, the other factors of the comparison are identities.
  have h : (DQCoh.affineEquivOfIsAffineInverseIso X).hom.app K =
      a ≫ 𝟙 _ ≫ (derivedModuleSpecΓFunctor Γ(X, ⊤)).map (𝟙 K'.obj) ≫ 𝟙 _ := rfl
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using h

variable {X} in
/-- On morphisms, the functor of `DQCoh.affineEquivOfIsAffine` is the functor induced by `M ↦ M~`
followed by restriction along `X ≅ Spec Γ(X, ⊤)`, under the identification
`DQCoh.affineEquivOfIsAffineFunctorIso`. -/
lemma DQCoh.affineEquivOfIsAffine_functor_map_hom
    {M N : DerivedCategory (ModuleCat.{u} Γ(X, ⊤))} (f : M ⟶ N) :
    ((DQCoh.affineEquivOfIsAffine X).functor.map f).hom =
      (DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app M ≫
        (tilde.functor Γ(X, ⊤) ⋙
          Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategory.map f ≫
        (DQCoh.affineEquivOfIsAffineFunctorIso X).inv.app N :=
  (NatIso.naturality_2 (DQCoh.affineEquivOfIsAffineFunctorIso X) f).symm

variable {X} in
/-- On morphisms, the quasi-inverse of `DQCoh.affineEquivOfIsAffine` is restriction along
`Spec Γ(X, ⊤) ≅ X` followed by derived global sections, under the identification
`DQCoh.affineEquivOfIsAffineInverseIso`. -/
lemma DQCoh.affineEquivOfIsAffine_inverse_map {K L : (DQCoh X).FullSubcategory} (f : K ⟶ L) :
    (DQCoh.affineEquivOfIsAffine X).inverse.map f =
      (DQCoh.affineEquivOfIsAffineInverseIso X).hom.app K ≫
        (derivedModuleSpecΓFunctor Γ(X, ⊤)).map (X.isoSpec.inv.derivedRestrict.map f.hom) ≫
        (DQCoh.affineEquivOfIsAffineInverseIso X).inv.app L :=
  (NatIso.naturality_2 (DQCoh.affineEquivOfIsAffineInverseIso X) f).symm

/-- The unit of `DQCoh.affineEquivOfIsAffine`, under the identifications of its functor and of its
quasi-inverse, is the unit of the derived adjunction `tildeDerivedAdjunction` followed by derived
global sections of the comparison of `M~` with its restriction to `X` and back. -/
@[reassoc]
lemma DQCoh.affineEquivOfIsAffine_unitIso_hom_app (M : DerivedCategory (ModuleCat.{u} Γ(X, ⊤))) :
    (DQCoh.affineEquivOfIsAffine X).unitIso.hom.app M ≫
        (DQCoh.affineEquivOfIsAffineInverseIso X).hom.app
          ((DQCoh.affineEquivOfIsAffine X).functor.obj M) ≫
        (derivedModuleSpecΓFunctor Γ(X, ⊤)).map (X.isoSpec.inv.derivedRestrict.map
          ((DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app M)) =
      (tildeDerivedAdjunction Γ(X, ⊤)).unit.app M ≫ (derivedModuleSpecΓFunctor Γ(X, ⊤)).map
        ((Scheme.Modules.derivedRestrictEquivalence X.isoSpec).unitIso.hom.app
            ((tilde.functor Γ(X, ⊤)).mapDerivedCategory.obj M) ≫
          X.isoSpec.inv.derivedRestrict.map
            ((Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
              (Scheme.Modules.restrictFunctor X.isoSpec.hom)).hom.app M)) := by
  let E := Scheme.Modules.derivedRestrictEquivalence X.isoSpec
  have hE := DQCoh.inverseImage_derivedRestrict_of_isIso X.isoSpec.hom
  let E' := E.congrFullSubcategory hE
  let f := E'.unitIso.hom.app ((DQCoh.affineEquiv Γ(X, ⊤)).functor.obj M)
  let φ := (DQCoh.affineEquivFunctorIso Γ(X, ⊤)).hom.app M
  let γ := (Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
    (Scheme.Modules.restrictFunctor X.isoSpec.hom)).hom.app M
  have hf₀ : f.hom = E.unitIso.hom.app ((DQCoh.affineEquiv Γ(X, ⊤)).functor.obj M).obj :=
    E.congrFullSubcategory_unitIso_hom_app_hom hE _
  have hf : f.hom ≫ X.isoSpec.inv.derivedRestrict.map (X.isoSpec.hom.derivedRestrict.map φ ≫ γ) =
      φ ≫ E.unitIso.hom.app _ ≫ X.isoSpec.inv.derivedRestrict.map γ :=
    (congrArg₂ (· ≫ ·) hf₀ (X.isoSpec.inv.derivedRestrict.map_comp _ γ)).trans
      (E.unitIso.hom.naturality_assoc φ (X.isoSpec.inv.derivedRestrict.map γ)).symm
  have key : ((DQCoh.affineEquiv Γ(X, ⊤)).unitIso.hom.app M ≫
      (DQCoh.affineEquiv Γ(X, ⊤)).inverse.map f) ≫
        (DQCoh.affineEquivInverseIso Γ(X, ⊤)).hom.app _ ≫
          (derivedModuleSpecΓFunctor Γ(X, ⊤)).map
            (X.isoSpec.inv.derivedRestrict.map (X.isoSpec.hom.derivedRestrict.map φ ≫ γ)) =
      (tildeDerivedAdjunction Γ(X, ⊤)).unit.app M ≫ (derivedModuleSpecΓFunctor Γ(X, ⊤)).map
        (E.unitIso.hom.app _ ≫ X.isoSpec.inv.derivedRestrict.map γ) := by
    rw [← DQCoh.affineEquiv_unitIso_hom_app, Category.assoc,
      (DQCoh.affineEquivInverseIso Γ(X, ⊤)).hom.naturality_assoc f]
    simp only [Category.assoc]
    exact congrArg (fun g ↦ _ ≫ _ ≫ g)
      (((derivedModuleSpecΓFunctor Γ(X, ⊤)).map_comp _ _).symm.trans
        ((congrArg _ hf).trans ((derivedModuleSpecΓFunctor Γ(X, ⊤)).map_comp _ _)))
  -- `DQCoh.affineEquivOfIsAffine X` is the composite of `DQCoh.affineEquiv` and `E'` by definition.
  have hunit : (DQCoh.affineEquivOfIsAffine X).unitIso.hom.app M =
      (DQCoh.affineEquiv Γ(X, ⊤)).unitIso.hom.app M ≫
        (DQCoh.affineEquiv Γ(X, ⊤)).inverse.map f :=
    Equivalence.trans_unit_app (DQCoh.affineEquiv Γ(X, ⊤)) E' M
  rw [DQCoh.affineEquivOfIsAffineInverseIso_hom_app,
    DQCoh.affineEquivOfIsAffineFunctorIso_hom_app, hunit]
  exact key

/-- The counit of `DQCoh.affineEquivOfIsAffine`, under the identifications of its functor and of its
quasi-inverse, is the restriction to `X` of the counit of the derived adjunction
`tildeDerivedAdjunction`, followed by the comparison of `K` with its restriction to
`Spec Γ(X, ⊤)` and back. -/
@[reassoc]
lemma DQCoh.affineEquivOfIsAffine_counitIso_hom_app_hom (K : (DQCoh X).FullSubcategory) :
    ((DQCoh.affineEquivOfIsAffine X).counitIso.hom.app K).hom =
      (DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app
          ((DQCoh.affineEquivOfIsAffine X).inverse.obj K) ≫
        (Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
          (Scheme.Modules.restrictFunctor X.isoSpec.hom)).inv.app _ ≫
        X.isoSpec.hom.derivedRestrict.map
          ((tilde.functor Γ(X, ⊤)).mapDerivedCategory.map
              ((DQCoh.affineEquivOfIsAffineInverseIso X).hom.app K) ≫
            (tildeDerivedAdjunction Γ(X, ⊤)).counit.app (X.isoSpec.inv.derivedRestrict.obj K.obj)) ≫
        (Scheme.Modules.derivedRestrictEquivalence X.isoSpec).counitIso.hom.app
          K.obj := by
  let E := Scheme.Modules.derivedRestrictEquivalence X.isoSpec
  have hE := DQCoh.inverseImage_derivedRestrict_of_isIso X.isoSpec.hom
  let E' := E.congrFullSubcategory hE
  let K' : (DQCoh (Spec Γ(X, ⊤))).FullSubcategory :=
    ⟨X.isoSpec.inv.derivedRestrict.obj K.obj, DQCoh.restrict X.isoSpec.inv K.property⟩
  -- The terms below are restated with the objects written as derived restrictions, which are those
  -- of `E` and `E'` by definition, so that the rewriting rules for associativity apply.
  let ε : X.isoSpec.hom.derivedRestrict.obj K'.obj ⟶ K.obj := E.counitIso.hom.app K.obj
  let ψ : (tilde.functor Γ(X, ⊤)).mapDerivedCategory.obj ((DQCoh.affineEquiv Γ(X, ⊤)).inverse.obj
      K') ⟶ K'.obj :=
    (tilde.functor Γ(X, ⊤)).mapDerivedCategory.map
        ((DQCoh.affineEquivInverseIso Γ(X, ⊤)).hom.app K') ≫
      (tildeDerivedAdjunction Γ(X, ⊤)).counit.app K'.obj
  let φ := (DQCoh.affineEquivFunctorIso Γ(X, ⊤)).hom.app
    ((DQCoh.affineEquiv Γ(X, ⊤)).inverse.obj K')
  let γ := (Functor.mapDerivedCategoryCompIso (tilde.functor Γ(X, ⊤))
    (Scheme.Modules.restrictFunctor X.isoSpec.hom)).app ((DQCoh.affineEquiv Γ(X, ⊤)).inverse.obj K')
  have hcounit : ((DQCoh.affineEquivOfIsAffine X).counitIso.hom.app K).hom =
      X.isoSpec.hom.derivedRestrict.map
          ((DQCoh.affineEquiv Γ(X, ⊤)).counitIso.hom.app K').hom ≫ ε := by
    dsimp only [ε]
    rw [← E.congrFullSubcategory_counitIso_hom_app_hom hE K]
    -- `DQCoh.affineEquivOfIsAffine X` is the composite of `DQCoh.affineEquiv` and `E'` by
    -- definition.
    exact congrArg (·.hom) (Equivalence.trans_counit_app (DQCoh.affineEquiv Γ(X, ⊤)) E' K)
  have hψ : ((DQCoh.affineEquiv Γ(X, ⊤)).counitIso.hom.app K').hom = φ ≫ ψ :=
    DQCoh.affineEquiv_counitIso_hom_app_hom K'
  rw [hcounit, hψ, DQCoh.affineEquivOfIsAffineInverseIso_hom_app,
    DQCoh.affineEquivOfIsAffineFunctorIso_hom_app]
  change _ = (X.isoSpec.hom.derivedRestrict.map φ ≫ γ.hom) ≫ γ.inv ≫
    X.isoSpec.hom.derivedRestrict.map ψ ≫ ε
  rw [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc]

/-- The functor of `DQCoh.affineEquivOfIsAffine` is `t`-exact for the standard `t`-structures. -/
instance DQCoh.affineEquivOfIsAffine_functor_tExact :
    (DQCoh.affineEquivOfIsAffine X).functor.TExact TStructure.t (DQCoh.tStructure X) where
  rightTExact := .mk _ _ _ fun M _ ↦ by
    have := (tilde.functor Γ(X, ⊤) ⋙
      Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategory.isLE_obj
        TStructure.t TStructure.t M 0
    exact ((DQCoh X).tStructure_isLE_iff _ _ 0).2
      (TStructure.t.isLE_of_iso ((DQCoh.affineEquivOfIsAffineFunctorIso X).app M).symm 0)
  leftTExact := .mk _ _ _ fun M _ ↦ by
    have := (tilde.functor Γ(X, ⊤) ⋙
      Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategory.isGE_obj
        TStructure.t TStructure.t M 0
    exact ((DQCoh X).tStructure_isGE_iff _ _ 0).2
      (TStructure.t.isGE_of_iso ((DQCoh.affineEquivOfIsAffineFunctorIso X).app M).symm 0)

/-- The quasi-inverse of `DQCoh.affineEquivOfIsAffine` is `t`-exact for the standard
`t`-structures: restriction along `Spec Γ(X, ⊤) ≅ X` is exact, and derived global sections are
`t`-exact on `D_QCoh(𝒪_{Spec Γ(X, ⊤)})`. -/
instance DQCoh.affineEquivOfIsAffine_inverse_tExact :
    (DQCoh.affineEquivOfIsAffine X).inverse.TExact (DQCoh.tStructure X) TStructure.t where
  rightTExact := .mk _ _ _ fun K hK ↦ by
    have := ((DQCoh X).tStructure_isLE_iff _ K 0).1 hK
    rw [DQCoh.affineEquivOfIsAffine_inverse_obj]
    exact (DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff (DQCoh.restrict X.isoSpec.inv K.property)
      0).2 (X.isoSpec.inv.derivedRestrict.isLE_obj TStructure.t TStructure.t K.obj 0)
  leftTExact := .mk _ _ _ fun K hK ↦ by
    have := ((DQCoh X).tStructure_isGE_iff _ K 0).1 hK
    rw [DQCoh.affineEquivOfIsAffine_inverse_obj]
    exact (DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff (DQCoh.restrict X.isoSpec.inv K.property)
      0).2 (X.isoSpec.inv.derivedRestrict.isGE_obj TStructure.t TStructure.t K.obj 0)

/-- `DQCoh.affineEquivOfIsAffine` sends the ring `Γ(X, ⊤)` placed in degree `n` to the structure
sheaf `𝒪_X` placed in degree `n`. -/
noncomputable def DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso (n : ℤ) :
    ((DQCoh.affineEquivOfIsAffine X).functor.obj
      ((singleFunctor (ModuleCat.{u} Γ(X, ⊤)) n).obj (ModuleCat.of Γ(X, ⊤) Γ(X, ⊤)))).obj ≅
      (singleFunctor X.Modules n).obj (SheafOfModules.unit X.ringCatSheaf) :=
  (DQCoh.affineEquivOfIsAffineFunctorIso X).app _ ≪≫
    ((tilde.functor Γ(X, ⊤) ⋙
      Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategorySingleFunctor n).app _ ≪≫
    (singleFunctor X.Modules n).mapIso
      ((Scheme.Modules.restrictFunctor X.isoSpec.hom).mapIso tildeSelf ≪≫
        Scheme.Modules.restrictUnitIso X.isoSpec.hom)

/-- The isomorphism `DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso` is the identification
`DQCoh.affineEquivOfIsAffineFunctorIso` of the functor, followed by the commutation of `M ↦ M~` and
restriction with modules placed in degree `n`, and by the identifications of `Γ(X, ⊤)~` with the
structure sheaf of `Spec Γ(X, ⊤)` and of the restriction of that sheaf with `𝒪_X`. -/
@[reassoc]
lemma DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso_hom (n : ℤ) :
    (DQCoh.affineEquivOfIsAffineFunctorObjSingleUnitIso X n).hom =
      (DQCoh.affineEquivOfIsAffineFunctorIso X).hom.app _ ≫
        ((tilde.functor Γ(X, ⊤) ⋙
          Scheme.Modules.restrictFunctor X.isoSpec.hom).mapDerivedCategorySingleFunctor n).hom.app
            (ModuleCat.of Γ(X, ⊤) Γ(X, ⊤)) ≫
        (singleFunctor X.Modules n).map
          ((Scheme.Modules.restrictFunctor X.isoSpec.hom).map tildeSelf.hom ≫
            (Scheme.Modules.restrictUnitIso X.isoSpec.hom).hom) :=
  (rfl)

end AffineScheme

end TauCeti.AlgebraicGeometry.Coherent
