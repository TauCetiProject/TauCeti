/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Cohomology of sheaves of modules on a scheme

Mathlib defines the cohomology `CategoryTheory.Sheaf.H` of an abelian sheaf on a site as an
`Ext` group from the constant sheaf `ℤ`. This file applies that construction to the underlying
abelian sheaf of an `𝒪_X`-module and packages the result in the scheme-module API.

For a scheme `X` and `M : X.Modules`, the main declarations are:

* `Scheme.Modules.Cohomology M i`, the group `Hⁱ(X, M)`;
* `Scheme.Modules.cohomologyFunctor X i`, functoriality in the coefficient sheaf;
* `Scheme.Modules.cohomologyZeroEquiv`, the canonical equivalence
  `H⁰(X, M) ≃+ Γ(M, ⊤)` with global sections;
* `Scheme.Modules.cohomologyOn M n U`, the cohomology `Hⁿ(U, M)` of an open subset,
  `Scheme.Modules.cohomologyOnRes` its restriction maps,
  `Scheme.Modules.cohomologyOnMap` its functoriality in the coefficient sheaf, bundled as the
  functor `Scheme.Modules.cohomologyOnFunctor X n U`,
  `Scheme.Modules.cohomologyOnZeroEquiv` the identification of `H⁰(U, M)` with `Γ(M, U)`, and
  `Scheme.Modules.cohomologyOnTopIso` the identification of `Hⁿ(⊤, M)` with `Hⁿ(X, M)`;
* `Scheme.Modules.subsingleton_cohomology_of_isEmpty`, the vanishing of all cohomology on the
  empty scheme;
* `Scheme.Modules.subsingleton_cohomology_congr`, invariance of cohomology vanishing under
  isomorphisms of `𝒪_X`-modules.

The construction is stated for every sheaf of modules, which is the natural generality of sheaf
cohomology. In particular it applies to finitely presented sheaves through their underlying
objects, and hence supplies the cohomology `Hⁱ(X, ℱ)` of a coherent sheaf. Finite-dimensionality
for proper schemes, vanishing on curves, and the comparison with Čech cohomology are not treated
in this file.

No formalization is vendored. The definitions reuse Mathlib's `Sheaf.H`, `Sheaf.functorH`,
`Sheaf.H.equiv₀` and `Sheaf.H'`, and the comparison at the terminal open subset is
`TauCeti/CategoryTheory/Sites/SheafCohomology/Terminal.lean`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- Sheafification of presheaves of abelian groups on a scheme, as a named instance of high
priority. Following the named-instance pattern of `TopCat.hasSheafify_addCommGrpCat` and
`TopCat.Sheaf.hasExt_addCommGrpCat` in `TauCeti.Topology.Sheaves.Cohomology.Instances`, its only
argument is the scheme, so the abbreviation `Scheme.Modules.Cohomology` keeps it as it is instead
of abstracting it into an auxiliary proof, and every declaration about the cohomology of a scheme
elaborates the same term. -/
instance (priority := high) hasSheafify_addCommGrpCat (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  inferInstance

/-- Sheaves of abelian groups on a scheme have small `Ext` groups, as a named instance of high
priority, for the reason given at `AlgebraicGeometry.Scheme.hasSheafify_addCommGrpCat`: the kernel
compares two cohomology groups of a scheme syntactically, instead of unfolding the abbreviation
`CategoryTheory.Sheaf.H` to reconcile two proofs of this fact. -/
instance (priority := high) hasExt_sheaf_addCommGrpCat (X : Scheme.{u}) :
    HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  inferInstance

end AlgebraicGeometry.Scheme

namespace TauCeti

namespace AlgebraicGeometry

noncomputable section

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- The `i`th cohomology group `Hⁱ(X, M)` of a sheaf of modules on a scheme.

This is sheaf cohomology on the small Zariski site of `X`, obtained by forgetting the
`𝒪_X`-module structure and applying Mathlib's `CategoryTheory.Sheaf.H`. -/
abbrev Cohomology (M : X.Modules) (i : ℕ) : Type u :=
  CategoryTheory.Sheaf.H.{u}
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) i

/-- Degree-`i` cohomology as an additive functor from sheaves of modules to abelian groups. -/
abbrev cohomologyFunctor (X : Scheme.{u}) (i : ℕ) : X.Modules ⥤ AddCommGrpCat.{u} :=
  _root_.SheafOfModules.toSheaf X.ringCatSheaf ⋙
    CategoryTheory.Sheaf.functorH.{u} _ i

/-- Degreewise scheme-module cohomology preserves addition and zero morphisms. -/
instance (X : Scheme.{u}) (i : ℕ) : (cohomologyFunctor X i).Additive :=
  inferInstanceAs ((_root_.SheafOfModules.toSheaf X.ringCatSheaf ⋙
    CategoryTheory.Sheaf.functorH.{u} _ i).Additive)

/-- A zero module has no cohomology: Mathlib's `CategoryTheory.Sheaf.subsingleton_H_of_isZero`
applied to the underlying abelian sheaf. -/
lemma subsingleton_cohomology_of_isZero {M : X.Modules} (hM : IsZero M) (n : ℕ) :
    Subsingleton (Cohomology M n) :=
  CategoryTheory.Sheaf.subsingleton_H_of_isZero
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map_isZero hM) n

/-- Zeroth cohomology is canonically equivalent to the group of global sections.

Naturality in the coefficient sheaf follows from `CategoryTheory.Sheaf.H.equiv₀_naturality`
and `CategoryTheory.Sheaf.H.equiv₀_symm_naturality`, applied to `isTerminalTop` and the
underlying sheaf morphism. -/
def cohomologyZeroEquiv (M : X.Modules) :
    Cohomology M 0 ≃+ Γ(M, ⊤) :=
  CategoryTheory.Sheaf.H.equiv₀
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) isTerminalTop

/-- The identification of zeroth cohomology with global sections is Mathlib's
`CategoryTheory.Sheaf.H.equiv₀` at the terminal open. -/
lemma cohomologyZeroEquiv_apply {M : X.Modules} (x : Cohomology M 0) :
    cohomologyZeroEquiv M x = CategoryTheory.Sheaf.H.equiv₀
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) isTerminalTop x :=
  (rfl)

/-- The degree-zero cohomology equivalence is natural in the coefficient sheaf. -/
lemma cohomologyZeroEquiv_naturality {M N : X.Modules} (f : M ⟶ N) (x : Cohomology M 0) :
    cohomologyZeroEquiv N ((cohomologyFunctor X 0).map f x) =
      f.app ⊤ (cohomologyZeroEquiv M x) :=
  (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f) x).symm

/-- On an empty scheme every sheaf of modules has trivial cohomology in every degree, as it is the
zero sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_isEmpty [IsEmpty X]
    (M : X.Modules) (i : ℕ) :
    Subsingleton (Cohomology M i) := by
  have hM : IsZero M := by
    rw [IsZero.iff_id_eq_zero]
    refine AlgebraicGeometry.Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    have : IsEmpty U := ⟨fun x ↦ isEmptyElim x.val⟩
    ext s
    exact AlgebraicGeometry.Scheme.Modules.section_ext_of_isEmpty _ _
  exact (AddCommGrpCat.isZero_iff_subsingleton).mp ((cohomologyFunctor X i).map_isZero hM)

/-- An isomorphism of `𝒪_X`-modules induces an additive equivalence on cohomology. -/
def _root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
    {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Cohomology M q ≃+ Cohomology N q :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv

/-- Applying `cohomologyAddEquivOfIso` is the map on cohomology induced by `e.hom`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso_apply
    {M N : X.Modules} (e : M ≅ N) (q : ℕ) (x : Cohomology M q) :
    _root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso e q x =
      (cohomologyFunctor X q).map e.hom x :=
  (rfl)

/-- Applying the inverse of `cohomologyAddEquivOfIso` is the map on cohomology induced by
`e.inv`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso_symm_apply
    {M N : X.Modules} (e : M ≅ N) (q : ℕ) (x : Cohomology N q) :
    (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso e q).symm x =
      (cohomologyFunctor X q).map e.inv x :=
  (rfl)

/-- Isomorphic sheaves of modules have trivial cohomology in the same degrees. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
    {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  Equiv.subsingleton_congr
    (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso e q).toEquiv

section Opens

variable (M : X.Modules)

/-- The cohomology `Hⁿ(U, M)` of an open subset `U` of a scheme `X` with coefficients in a sheaf
of modules `M`, as an abelian group.

This is `CategoryTheory.Sheaf.H'` applied to the underlying abelian sheaf of `M`. At `U = ⊤` it
agrees with `Scheme.Modules.Cohomology`, by `Scheme.Modules.cohomologyOnTopIso`. -/
abbrev cohomologyOn (n : ℕ) (U : Opens X) : AddCommGrpCat.{u} :=
  CategoryTheory.Sheaf.H'.{u} ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n U

/-- Restriction in cohomology along an inclusion of open subsets. -/
abbrev cohomologyOnRes (n : ℕ) {U V : Opens X} (h : U ≤ V) :
    cohomologyOn M n V ⟶ cohomologyOn M n U :=
  (CategoryTheory.Sheaf.cohomologyPresheaf.{u}
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) n).map (homOfLE h).op

lemma cohomologyOnRes_refl (n : ℕ) (U : Opens X) :
    cohomologyOnRes M n (le_refl U) = 𝟙 _ := by
  dsimp only [cohomologyOnRes]
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id]

@[simp, reassoc]
lemma cohomologyOnRes_comp (n : ℕ) {U V W : Opens X} (hUV : U ≤ V) (hVW : V ≤ W) :
    cohomologyOnRes M n hVW ≫ cohomologyOnRes M n hUV =
      cohomologyOnRes M n (hUV.trans hVW) := by
  dsimp only [cohomologyOnRes]
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, homOfLE_comp]

/-- Restricting twice in cohomology is restricting along the composite inclusion. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnRes_comp_apply (n : ℕ)
    {U V W : Opens X} (hUV : U ≤ V) (hVW : V ≤ W) (x : cohomologyOn M n W) :
    cohomologyOnRes M n hUV (cohomologyOnRes M n hVW x) =
      cohomologyOnRes M n (hUV.trans hVW) x := by
  rw [← ConcreteCategory.comp_apply, cohomologyOnRes_comp]

/-- Degree-zero cohomology over an open subset `U` is the group of sections of `M` over `U`. -/
def _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnZeroEquiv (U : Opens X) :
    cohomologyOn M 0 U ≃+ Γ(M, U) :=
  TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) U

/-- The identification of `H⁰(U, M)` with sections is the degree-zero sections equivalence
of the underlying abelian sheaf. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnZeroEquiv_apply (U : Opens X)
    (x : cohomologyOn M 0 U) :
    M.cohomologyOnZeroEquiv U x = TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) U x :=
  (rfl)

/-- The identification of degree-zero cohomology with sections commutes with restriction. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnZeroEquiv_cohomologyOnRes
    {U V : Opens X} (h : U ≤ V) (x : cohomologyOn M 0 V) :
    M.cohomologyOnZeroEquiv U (cohomologyOnRes M 0 h x) =
      M.presheaf.map (homOfLE h).op (M.cohomologyOnZeroEquiv V x) :=
  TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_left _ (homOfLE h) x

/-- The map `Hⁿ(U, M) ⟶ Hⁿ(U, N)` induced by a morphism `f : M ⟶ N` of sheaves of modules. -/
abbrev _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnMap {M N : X.Modules}
    (f : M ⟶ N) (n : ℕ) (U : Opens X) : cohomologyOn M n U ⟶ cohomologyOn N n U :=
  ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f)).app (Opposite.op U)

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_id (n : ℕ) (U : Opens X) :
    Scheme.Modules.cohomologyOnMap (𝟙 M) n U = 𝟙 _ :=
  NatTrans.congr_app ((_root_.SheafOfModules.toSheaf X.ringCatSheaf ⋙
    CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n : X.Modules ⥤ _).map_id M) (Opposite.op U)

@[simp, reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_comp {N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) (U : Opens X) :
    Scheme.Modules.cohomologyOnMap (f ≫ g) n U =
      Scheme.Modules.cohomologyOnMap f n U ≫ Scheme.Modules.cohomologyOnMap g n U :=
  NatTrans.congr_app ((_root_.SheafOfModules.toSheaf X.ringCatSheaf ⋙
    CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n : X.Modules ⥤ _).map_comp f g)
      (Opposite.op U)

variable {M} in
/-- The maps on cohomology induced by a morphism of sheaves commute with restriction. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnMap_cohomologyOnRes {N : X.Modules}
    (f : M ⟶ N) (n : ℕ) {U V : Opens X} (h : U ≤ V) (x : cohomologyOn M n V) :
    Scheme.Modules.cohomologyOnMap f n U (cohomologyOnRes M n h x) =
      cohomologyOnRes N n h (Scheme.Modules.cohomologyOnMap f n V x) :=
  ConcreteCategory.congr_hom (((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f)).naturality (homOfLE h).op) x

variable {M} in
/-- The maps on cohomology induced by a morphism of sheaves commute with restriction, as an equality
of morphisms. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnRes_comp_cohomologyOnMap
    {N : X.Modules} (f : M ⟶ N) (n : ℕ) {U V : Opens X} (h : U ≤ V) :
    cohomologyOnRes M n h ≫ Scheme.Modules.cohomologyOnMap f n U =
      Scheme.Modules.cohomologyOnMap f n V ≫ cohomologyOnRes N n h :=
  ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f)).naturality (homOfLE h).op

variable (X) in
/-- The cohomology `Hⁿ(U, -)` of an open subset `U`, as a functor from sheaves of modules to
abelian groups: its value on `M` is `cohomologyOn M n U` and its value on a morphism `f` is
`Scheme.Modules.cohomologyOnMap f n U`. At `U = ⊤` it is `cohomologyFunctor X n` up to the
isomorphisms `cohomologyOnTopIso`. -/
abbrev cohomologyOnFunctor (n : ℕ) (U : Opens X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  _root_.SheafOfModules.toSheaf X.ringCatSheaf ⋙
    CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n ⋙ (evaluation _ _).obj (Opposite.op U)

/-- The identification of degree-zero cohomology with sections is natural in the coefficient
sheaf. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnZeroEquiv_naturality {N : X.Modules}
    (f : M ⟶ N) (U : Opens X) (x : cohomologyOn M 0 U) :
    N.cohomologyOnZeroEquiv U (Scheme.Modules.cohomologyOnMap f 0 U x) =
      f.app U (M.cohomologyOnZeroEquiv U x) :=
  TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right _ U x

/-- The cohomology of the whole space is the cohomology of the scheme. -/
noncomputable abbrev cohomologyOnTopIso (n : ℕ) :
    cohomologyOn M n ⊤ ≅ AddCommGrpCat.of (Cohomology M n) :=
  ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheafObjIsoH
    n isTerminalTop

/-- The identification of `Hⁿ(⊤, M)` with `Hⁿ(X, M)` is natural in the coefficient sheaf. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
    {N : X.Modules} (f : M ⟶ N) (n : ℕ) (x : cohomologyOn M n ⊤) :
    (cohomologyOnTopIso N n).hom (Scheme.Modules.cohomologyOnMap f n ⊤ x) =
      (cohomologyFunctor X n).map f ((cohomologyOnTopIso M n).hom x) :=
  ConcreteCategory.congr_hom ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n
    isTerminalTop).hom.naturality ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f)) x

end Opens

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
