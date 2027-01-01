/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda

/-!
# Flat cohomology with finite locally free commutative coefficients

Let `R` be a commutative ring and `G` a commutative finite locally free group scheme over `R`,
with coordinate Hopf algebra `H_G`. This file defines the fppf cohomology groups
`Hⁿ_fppf(A, G)` of commutative `R`-algebras `A`, on Tau Ceti's affine fppf site
`TauCeti.CommAlgCat.fppfTopology R`, in three steps.

* The **points** `G(A)` form an abelian group: the convolution group of `R`-algebra maps
  `H_G → A`, written additively. It is commutative because `H_G` is cocommutative. The sum of
  `φ` and `ψ` sends `h` to `∑ φ(h₍₁₎) ψ(h₍₂₎)`, the zero point is the counit followed by the
  structure map, and the negative of `φ` is `φ` composed with the antipode.
* The **coefficient sheaf** of `G` is the sheafification of the presheaf `Spec A ↦ G(A)` after
  lifting its values to abelian groups of the universe `u + 1`; sheafification of presheaves of
  abelian groups of the universe `u` on this large site is not available. Since the points
  presheaf is already an fppf sheaf (`TauCeti.HopfAlgebra.pointsPresheaf_isSheaf`), the
  sheafification does not change it: `coefficientSheafIso` identifies its sections over `Spec A`
  with the universe lift of `G(A)`, naturally in `A`.
* **Flat cohomology** `Hⁿ_fppf(A, G)` is the `n`-th `Ext` group, in abelian fppf sheaves, from the
  sheafified free abelian sheaf on the (universe-lifted) representable presheaf of `Spec A` to the
  coefficient sheaf. This is the model of Mathlib's `CategoryTheory.Sheaf.cohomologyPresheafFunctor`
  for universe-lifted coefficients. An `R`-algebra map `A → A'` acts through the induced map of
  free sheaves, giving restriction `Hⁿ_fppf(A, G) → Hⁿ_fppf(A', G)`.

All three constructions are functorial in `G`. In degree zero, `flatCohomologyZeroAddEquiv`
identifies `H⁰_fppf(A, G)` with `G(A)`, naturally in `A` and in `G`.

## Main declarations

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.pointsAddFunctor`: the abelian group `G(A)`,
  functorially in `A`, with `pointsAddMap` its functoriality in `G`;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.pointsAddPresheaf`, the universe-lifted
  points presheaf, and `pointsAddPresheaf_isSheaf`: it is an fppf sheaf;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coefficientSheaf`, with
  `coefficientSheafIso` describing its sections and `coefficientSheafMap` its functoriality;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomology`, with `flatCohomologyMap`
  its functoriality in `G` and `flatCohomologyZeroAddEquiv` its degree-zero identification.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024),
  §5.2.5.
* J. S. Milne, *Étale cohomology*, Chapter III.
-/

public section

open CategoryTheory Opposite WithConv

universe w u

namespace TauCeti

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]

/-! ### The abelian group of points -/

section Points

variable (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

/-- The abelian group of points `A ↦ G(A)` of a commutative finite locally free group `G` over
`R`, as a functor on commutative `R`-algebras: the convolution group of `R`-algebra maps from the
coordinate Hopf algebra of `G` to `A`, written additively. It is commutative because the
coordinate Hopf algebra is cocommutative. An algebra map acts by post-composition.

The body is exposed so that elements of `(pointsAddFunctor G).obj A` can be read as algebra maps
out of the coordinate Hopf algebra, as for `TauCeti.HopfAlgebra.pointsFunctor`. -/
@[expose]
noncomputable def pointsAddFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (WithConv (coordinateHopfAlgebra R G →ₐ[R] A)))
  map f := AddCommGrpCat.ofHom (AlgHom.mapValue f.hom).toAdditive
  map_id A := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp [AlgHom.mapValue_comp]

variable {G}

/-- An algebra map acts on points by post-composition. -/
-- Not `@[simp]`: `simp` unfolds the abbreviation `coordinateHopfAlgebra` in the type of `h`, so
-- the left-hand side is not in simp-normal form; use it by name.
lemma pointsAddFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : (pointsAddFunctor G).obj A) (h : coordinateHopfAlgebra R G) :
    (Additive.toMul ((pointsAddFunctor G).map f x)).ofConv h =
      f.hom ((Additive.toMul x).ofConv h) := by
  -- By definition, `(pointsAddFunctor G).map f` is `AlgHom.mapValue f.hom`, written additively.
  change (AlgHom.mapValue f.hom (Additive.toMul x)).ofConv h = _
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  -- The two sides differ only in the presentation of the algebra structure of the coordinate
  -- Hopf algebra, through the full subcategory or through `CommHopfAlgCat`.
  rfl

/-- The sum of two points `φ` and `ψ` is their convolution: it sends `h` to
`∑ φ(h₍₁₎) ψ(h₍₂₎)`, where `Δ h = ∑ h₍₁₎ ⊗ h₍₂₎`. -/
lemma pointsAddFunctor_add_apply {A : CommAlgCat.{u} R} (x y : (pointsAddFunctor G).obj A)
    (h : coordinateHopfAlgebra R G) :
    (Additive.toMul (x + y)).ofConv h =
      Algebra.TensorProduct.lift (Additive.toMul x).ofConv (Additive.toMul y).ofConv
        (fun _ _ ↦ .all ..) (Coalgebra.comul h) :=
  AlgHom.convMul_apply (Additive.toMul x) (Additive.toMul y) h

/-- The zero point is the counit followed by the structure map of the value algebra. -/
-- Not `@[simp]`: `simp` unfolds the abbreviation `coordinateHopfAlgebra` in the type of `h`, so
-- the left-hand side is not in simp-normal form; use it by name.
lemma pointsAddFunctor_zero_apply {A : CommAlgCat.{u} R} (h : coordinateHopfAlgebra R G) :
    (Additive.toMul (0 : (pointsAddFunctor G).obj A)).ofConv h =
      algebraMap R A (Coalgebra.counit h) :=
  (rfl)

/-- The negative of a point is the point composed with the antipode. -/
-- Not `@[simp]`: `simp` unfolds the abbreviation `coordinateHopfAlgebra` in the type of `h`, so
-- the left-hand side is not in simp-normal form; use it by name.
lemma pointsAddFunctor_neg_apply {A : CommAlgCat.{u} R} (x : (pointsAddFunctor G).obj A)
    (h : coordinateHopfAlgebra R G) :
    (Additive.toMul (-x)).ofConv h = (Additive.toMul x).ofConv (HopfAlgebra.antipode R h) :=
  WithConv.algHom_inv_apply (Additive.toMul x) h

/-- The underlying type-valued functor of `pointsAddFunctor G` is the functor of points of the
coordinate Hopf algebra of `G`, with its group structure forgotten. -/
noncomputable def pointsAddFunctorCompForgetIso :
    pointsAddFunctor G ⋙ forget AddCommGrpCat.{u} ≅
      HopfAlgebra.pointsFunctor (R := R) (H := (coordinateHopfAlgebra R G).obj) ⋙
        forget GrpCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Additive.toMul.toIso) fun _ ↦ (rfl)

variable (G) in
/-- The presheaf of points `Spec A ↦ G(A)` on the affine fppf site of `R`, with values lifted to
abelian groups of the universe `u + 1`. This is the presheaf that `coefficientSheaf G` sheafifies.

It is an abbreviation, like `TauCeti.HopfAlgebra.pointsPresheaf`, so that it can be used
interchangeably with the composite of functors it names. -/
noncomputable abbrev pointsAddPresheaf :
    (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  unopUnop (CommAlgCat.{u} R) ⋙ pointsAddFunctor G ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

variable (G) in
/-- **The points of `G` form an fppf sheaf.** The presheaf `Spec A ↦ G(A)` on the affine fppf site,
with values lifted to abelian groups of the universe `u + 1`, satisfies the sheaf condition: its
underlying type-valued presheaf is the universe lift of the representable points presheaf. -/
theorem pointsAddPresheaf_isSheaf :
    Presheaf.IsSheaf (CommAlgCat.fppfTopology R) (pointsAddPresheaf G) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u + 1}) ?_
  have hpoints := (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft
    (unopUnop (CommAlgCat.{u} R)) pointsAddFunctorCompForgetIso)).2
      (HopfAlgebra.pointsPresheaf_isSheaf (coordinateHopfAlgebra R G).obj)
  rw [isSheaf_iff_isSheaf_of_type] at hpoints ⊢
  -- Forgetting the universe-lifted group structure is lifting the underlying type.
  exact (Presieve.isSheaf_comp_uliftFunctor_iff _).2 hpoints

/-- A homomorphism `f : G ⟶ G'` of commutative finite locally free groups induces a natural
additive map `G(A) → G'(A)`: precomposition with the coordinate Hopf algebra map
`H_{G'} → H_G` of `f`. -/
noncomputable def pointsAddMap {G G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (f : G ⟶ G') : pointsAddFunctor G ⟶ pointsAddFunctor G' where
  app A := AddCommGrpCat.ofHom (BialgHom.mapDomain (A := A)
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map f.op).hom.hom).toAdditive
  naturality _ _ χ := by
    ext x
    exact congrArg Additive.ofMul
      (BialgHom.mapDomain_mapValue_apply _ χ.hom (Additive.toMul x))

/-- `pointsAddMap f` precomposes a point with the coordinate Hopf algebra map of `f`. -/
-- Not `@[simp]`: `simp` unfolds the abbreviation `coordinateHopfAlgebra` in the type of `h`, so
-- the left-hand side is not in simp-normal form; use it by name.
lemma pointsAddMap_app_apply
    {G G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    {A : CommAlgCat.{u} R} (x : (pointsAddFunctor G).obj A) (h : coordinateHopfAlgebra R G') :
    (Additive.toMul ((pointsAddMap f).app A x)).ofConv h =
      (Additive.toMul x).ofConv
        (((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse.map f.op).hom.hom h) := by
  -- By definition, `(pointsAddMap f).app A` is `BialgHom.mapDomain`, written additively.
  exact BialgHom.mapDomain_apply_apply _ (Additive.toMul x) h

/-- The identity homomorphism induces the identity on points. -/
@[simp]
lemma pointsAddMap_id (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    pointsAddMap (𝟙 G) = 𝟙 (pointsAddFunctor G) := by
  ext A x
  apply Additive.toMul.injective
  apply WithConv.ofConv_injective
  ext h
  -- Precomposition with the identity Hopf algebra map is the identity on points.
  rw [pointsAddMap_app_apply]
  simp

/-- The map on points induced by a composite is the composite of the induced maps. -/
@[simp]
lemma pointsAddMap_comp
    {G G' G'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (g : G' ⟶ G'') :
    pointsAddMap (f ≫ g) = pointsAddMap f ≫ pointsAddMap g := by
  ext A x
  apply Additive.toMul.injective
  apply WithConv.ofConv_injective
  ext h
  -- Precomposition with a composite Hopf algebra map is precomposition with each factor.
  simp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  rw [pointsAddMap_app_apply, pointsAddMap_app_apply, pointsAddMap_app_apply]
  simp

end Points

/-! ### The coefficient sheaf -/

section CoefficientSheaf

variable (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

/-- The coefficient sheaf of `G` on the affine fppf site of `R`: the presheaf of points
`Spec A ↦ G(A)`, lifted to abelian groups of the universe `u + 1` and sheafified. The points
presheaf is already an fppf sheaf (`pointsAddPresheaf_isSheaf`), so the sheafification does not
change it; `coefficientSheafIso` records this.

The body is exposed so that its underlying presheaf can be compared with the points presheaf
through the unit of sheafification. -/
@[expose]
noncomputable def coefficientSheaf : Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1}).obj (pointsAddPresheaf G)

/-- **The sections of the coefficient sheaf are the points.** The presheaf underlying
`coefficientSheaf G` is the universe-lifted points presheaf: its sections over `Spec A` are the
universe lift of `G(A)`, naturally in `A`. The inverse is the unit of sheafification. -/
noncomputable def coefficientSheafIso :
    (coefficientSheaf G).obj ≅ pointsAddPresheaf G :=
  (isoSheafify (CommAlgCat.fppfTopology R) (pointsAddPresheaf_isSheaf G)).symm

/-- The inverse of `coefficientSheafIso` is the unit of sheafification. -/
@[simp]
lemma coefficientSheafIso_inv :
    (coefficientSheafIso G).inv = toSheafify (CommAlgCat.fppfTopology R) (pointsAddPresheaf G) :=
  (rfl)

variable {G}

/-- A homomorphism `f : G ⟶ G'` induces a morphism of coefficient sheaves, the sheafification of
the map of universe-lifted points presheaves induced by `pointsAddMap f`. -/
noncomputable def coefficientSheafMap
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G') :
    coefficientSheaf G ⟶ coefficientSheaf G' :=
  (presheafToSheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1}).map
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
      (Functor.whiskerRight (pointsAddMap f) AddCommGrpCat.uliftFunctor.{u + 1, u}))

/-- Under `coefficientSheafIso`, the morphism of coefficient sheaves induced by `f` is the map of
universe-lifted points induced by `pointsAddMap f`. -/
@[reassoc]
lemma coefficientSheafMap_hom_comp_coefficientSheafIso_hom
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G') :
    (coefficientSheafMap f).hom ≫ (coefficientSheafIso G').hom =
      (coefficientSheafIso G).hom ≫ Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R))
        (Functor.whiskerRight (pointsAddMap f) AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, coefficientSheafIso_inv,
    coefficientSheafIso_inv]
  exact (toSheafify_naturality _ _).symm

/-- Pointwise form of `coefficientSheafMap_hom_comp_coefficientSheafIso_hom`: on sections over
`Spec A`, the morphism of coefficient sheaves induced by `f` is `pointsAddMap f`. -/
lemma coefficientSheafIso_hom_app_coefficientSheafMap
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (A : CommAlgCat.{u} R) (s : (coefficientSheaf G).obj.obj (op (op A))) :
    (coefficientSheafIso G').hom.app (op (op A)) ((coefficientSheafMap f).hom.app (op (op A)) s) =
      ULift.up ((pointsAddMap f).app A ((coefficientSheafIso G).hom.app (op (op A)) s).down) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (coefficientSheafMap_hom_comp_coefficientSheafIso_hom f) (op (op A))) s

variable (G) in
/-- The identity homomorphism induces the identity of the coefficient sheaf. -/
@[simp]
lemma coefficientSheafMap_id : coefficientSheafMap (𝟙 G) = 𝟙 (coefficientSheaf G) := by
  simp only [coefficientSheafMap, pointsAddMap_id, Functor.whiskerRight_id',
    Functor.whiskerLeft_id']
  exact (presheafToSheaf _ _).map_id _

/-- The morphism of coefficient sheaves induced by a composite is the composite of the induced
morphisms. -/
@[simp]
lemma coefficientSheafMap_comp
    {G' G'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (g : G' ⟶ G'') :
    coefficientSheafMap (f ≫ g) = coefficientSheafMap f ≫ coefficientSheafMap g := by
  simp only [coefficientSheafMap, pointsAddMap_comp, Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp]
  exact (presheafToSheaf _ _).map_comp _ _

end CoefficientSheaf

/-! ### Flat cohomology -/

section FlatCohomology

open TauCeti.CategoryTheory

variable (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
  [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **Fppf cohomology** `A ↦ Hⁿ_fppf(A, G)` of a commutative finite locally free `R`-group `G`,
as a covariant functor on commutative `R`-algebras. Its value at `A` is the `n`-th `Ext` group,
in abelian fppf sheaves on affine `R`-schemes, from the sheafified free abelian sheaf on the
(universe-lifted) representable presheaf of `Spec A` to `coefficientSheaf G`. An algebra map
`A → A'` acts through the induced map of free sheaves. It is the cohomology presheaf
`TauCeti.CategoryTheory.uliftCohomologyPresheaf` of `coefficientSheaf G`, read covariantly.

The body is exposed so that classes in `Hⁿ_fppf(A, G)` can be manipulated as `Ext` classes, as
for Mathlib's `CategoryTheory.Sheaf.cohomologyPresheafFunctor`. -/
@[expose]
noncomputable def flatCohomology (n : ℕ) : CommAlgCat.{u} R ⥤ AddCommGrpCat.{w} :=
  opOp (CommAlgCat.{u} R) ⋙
    uliftCohomologyPresheaf.{w, u + 1} (CommAlgCat.fppfTopology R) (coefficientSheaf G) n

/-- The value of flat cohomology at `A` is `Ext` from the free abelian sheaf on `Spec A` to the
coefficient sheaf. -/
lemma flatCohomology_obj (n : ℕ) (A : CommAlgCat.{u} R) :
    (flatCohomology G n).obj A = AddCommGrpCat.of (Abelian.Ext
      ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).obj (op A))
      (coefficientSheaf G) n) :=
  (rfl)

/-- Restriction along an algebra map `f : A ⟶ B` is precomposition with the induced map of free
abelian sheaves. -/
lemma flatCohomology_map_apply (n : ℕ) {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : (flatCohomology G n).obj A) :
    (flatCohomology G n).map f x =
      (Abelian.Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).map
        f.op)).comp x (zero_add n) :=
  (rfl)

variable {G}

/-- A homomorphism `f : G ⟶ G'` induces maps `Hⁿ_fppf(A, G) → Hⁿ_fppf(A, G')`, natural in `A`:
postcomposition with the induced morphism of coefficient sheaves. -/
noncomputable def flatCohomologyMap
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G') (n : ℕ) :
    flatCohomology G n ⟶ flatCohomology G' n :=
  Functor.whiskerLeft (opOp (CommAlgCat.{u} R))
    ((uliftCohomologyPresheafFunctor.{w, u + 1} (CommAlgCat.fppfTopology R) n).map
      (coefficientSheafMap f))

/-- The map on flat cohomology induced by `f` is postcomposition with the induced morphism of
coefficient sheaves. -/
lemma flatCohomologyMap_app_apply
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G') (n : ℕ)
    (A : CommAlgCat.{u} R) (x : (flatCohomology G n).obj A) :
    (flatCohomologyMap f n).app A x =
      x.comp (Abelian.Ext.mk₀ (coefficientSheafMap f)) (add_zero n) :=
  (rfl)

variable (G) in
/-- The identity homomorphism induces the identity on flat cohomology. -/
@[simp]
lemma flatCohomologyMap_id (n : ℕ) : flatCohomologyMap (𝟙 G) n = 𝟙 (flatCohomology G n) := by
  ext A x
  rw [flatCohomologyMap_app_apply, coefficientSheafMap_id]
  exact Abelian.Ext.comp_mk₀_id x

/-- The map on flat cohomology induced by a composite is the composite of the induced maps. -/
@[simp]
lemma flatCohomologyMap_comp
    {G' G'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (g : G' ⟶ G'') (n : ℕ) :
    flatCohomologyMap (f ≫ g) n = flatCohomologyMap f n ≫ flatCohomologyMap g n := by
  rw [flatCohomologyMap, coefficientSheafMap_comp, Functor.map_comp]
  exact Functor.whiskerLeft_comp _ _ _

variable (G) in
/-- **Degree-zero flat cohomology is the group of points**: `H⁰_fppf(A, G)` is the universe lift
of `G(A)`. Morphisms out of the free abelian sheaf on `Spec A` are the sections over `Spec A` of
the coefficient sheaf, and these are the points by `coefficientSheafIso`. -/
noncomputable def flatCohomologyZeroAddEquiv (A : CommAlgCat.{u} R) :
    (flatCohomology G 0).obj A ≃+ ULift.{u + 1} ((pointsAddFunctor G).obj A) :=
  (extZeroUliftFreeYonedaSheafEquiv (coefficientSheaf G) (op A)).trans
    ((coefficientSheafIso G).app (op (op A))).addCommGroupIsoToAddEquiv

/-- `flatCohomologyZeroAddEquiv` sends a class to the section of the coefficient sheaf it
represents, read as a point. -/
lemma flatCohomologyZeroAddEquiv_apply (A : CommAlgCat.{u} R) (x : (flatCohomology G 0).obj A) :
    flatCohomologyZeroAddEquiv G A x =
      (coefficientSheafIso G).hom.app (op (op A))
        (extZeroUliftFreeYonedaSheafEquiv (coefficientSheaf G) (op A) x) :=
  (rfl)

/-- The degree-zero class of a point `p` is the `Ext` class of the morphism out of the free
abelian sheaf on `Spec A` corresponding to the section `p` of the coefficient sheaf, that is, the
image of `p` under the unit of sheafification. -/
lemma flatCohomologyZeroAddEquiv_symm_apply (A : CommAlgCat.{u} R)
    (p : ULift.{u + 1} ((pointsAddFunctor G).obj A)) :
    (flatCohomologyZeroAddEquiv G A).symm p =
      Abelian.Ext.mk₀ ((uliftFreeYonedaSheafSectionsEquiv _ (op A) (coefficientSheaf G)).symm
        ((coefficientSheafIso G).inv.app (op (op A)) p)) :=
  (AddEquiv.symm_trans_apply _ _ p).trans (extZeroUliftFreeYonedaSheafEquiv_symm_apply _ _ _)

/-- The degree-zero identification is natural in the algebra: restriction along `f : A ⟶ B`
corresponds to the map of points induced by `f`. -/
@[simp]
lemma flatCohomologyZeroAddEquiv_naturality {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : (flatCohomology G 0).obj A) :
    flatCohomologyZeroAddEquiv G B ((flatCohomology G 0).map f x) =
      ULift.up ((pointsAddFunctor G).map f (flatCohomologyZeroAddEquiv G A x).down) := by
  rw [flatCohomologyZeroAddEquiv_apply, flatCohomologyZeroAddEquiv_apply, flatCohomology_map_apply]
  refine (congrArg ((coefficientSheafIso G).hom.app (op (op B)))
    (extZeroUliftFreeYonedaSheafEquiv_naturality_left _ f.op x)).trans ?_
  exact NatTrans.naturality_apply (coefficientSheafIso G).hom f.op.op _

/-- The degree-zero identification is natural in the coefficients: the map induced by
`f : G ⟶ G'` corresponds to `pointsAddMap f`. -/
@[simp]
lemma flatCohomologyZeroAddEquiv_flatCohomologyMap
    {G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (A : CommAlgCat.{u} R) (x : (flatCohomology G 0).obj A) :
    flatCohomologyZeroAddEquiv G' A ((flatCohomologyMap f 0).app A x) =
      ULift.up ((pointsAddMap f).app A (flatCohomologyZeroAddEquiv G A x).down) := by
  rw [flatCohomologyZeroAddEquiv_apply, flatCohomologyZeroAddEquiv_apply,
    flatCohomologyMap_app_apply]
  refine (congrArg ((coefficientSheafIso G').hom.app (op (op A)))
    (extZeroUliftFreeYonedaSheafEquiv_naturality_right (coefficientSheafMap f) (op A) x)).trans ?_
  exact coefficientSheafIso_hom_app_coefficientSheafMap f A _

end FlatCohomology

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
