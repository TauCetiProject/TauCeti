/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.Qh
public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology
public import TauCeti.Algebra.Homology.LinearHomComplex.Homotopy
public import TauCeti.Algebra.Homology.LinearHomComplex.KInjective
public import TauCeti.Algebra.Homology.LinearHomComplex.KProjective

/-!
# The derived Hom complex of unbounded complexes

Let `C` be an `R`-linear abelian category in which every cochain complex, with no boundedness
assumption, has a K-injective replacement. The derived Hom complex
`TauCeti.derivedHom R C : D(C)ᵒᵖ ⥤ D(C) ⥤ D(R)` sends `L` and `M` to the `R`-linear Hom complex
`CochainComplex.linearHomComplex R I J` between their K-injective replacements `I` and `J`,
viewed in the derived category of `R`-modules. It is functorial in both variables because the
replacement functor `TauCeti.kInjectiveReplacement` is, and because the linear Hom complex
descends to homotopy categories (`TauCeti.linearHomComplexHomotopyFunctor`).

Its cohomology computes morphisms in the derived category: for every integer `n` the
`n`-th cohomology of `RHom(L, M)` is the `R`-module of morphisms `L ⟶ M⟦n⟧` in `D(C)`
(`TauCeti.derivedHomHomologyLinearEquiv`), naturally in `L` and in `M`. No boundedness of `L` or
`M` is assumed. The main example is `C = ModuleCat A` for a commutative ring `A` and `R = A`:
module categories have K-injective resolutions (`TauCeti.Algebra.Homology.ModuleCat.KInjective`),
and `derivedHom A (ModuleCat A)` is then the derived Hom `RHom_A(L, M)` in `D(A)`.

The basic computation behind this needs no resolutions: when `L` is itself a K-injective complex,
the `n`-th cohomology of the linear Hom complex from any complex `K` to `L` is the module of
morphisms `K ⟶ L⟦n⟧` in `D(C)` (`TauCeti.linearHomComplexHomologyLinearEquivOfIsKInjective`).
Dually, for a K-projective complex `K` the derived Hom complex `RHom(K, L)` is the linear Hom
complex from `K` to `L` itself (`TauCeti.derivedHomQObjIsoOfIsKProjective`).

## Main definitions

* `TauCeti.derivedHom`: the derived Hom bifunctor.
* `TauCeti.derivedHomHomologyLinearEquiv`: the identification of `Hⁿ RHom(L, M)` with
  `L ⟶ M⟦n⟧`.
* `TauCeti.linearHomComplexHomologyLinearEquivOfIsKInjective`: for a K-injective complex `L`,
  the identification of the `n`-th cohomology of the linear Hom complex from `K` to `L` with
  `K ⟶ L⟦n⟧` in the derived category.
* `TauCeti.derivedHomObjIsoOfQuasiIso`: `RHom(L, -)` computed by the linear Hom complex out of any
  complex with a quasi-isomorphism to the K-injective replacement of `L`.
* `TauCeti.derivedHomPrecompUnit` and `TauCeti.linearHomComplexPostcompUnit`: precomposition and
  postcomposition with the unit of the K-injective replacement, comparing `RHom(X, M)` and
  `Hom^•(X, Y)` with linear Hom complexes into K-injective replacements.
* `TauCeti.derivedHomQObjIso`: `RHom(K, -)` computed by the linear Hom complex out of any
  complex `K` into K-injective replacements, naturally in `K`
  (`TauCeti.derivedHomQObjIso_hom_app_naturality_left`). Its value at `M` is the image of a complex
  by `TauCeti.derivedHomQObjAppIso`.
* `TauCeti.derivedHomQObjIsoOfIsKProjective`: `RHom(K, L)` computed by the linear Hom complex from
  `K` to `L`, for a K-projective complex `K`.

## Main results

* `TauCeti.derivedHomHomologyLinearEquiv_naturality_left` and
  `TauCeti.derivedHomHomologyLinearEquiv_naturality_right`: the identification is natural in
  both variables.
* `TauCeti.derivedHom_map_app_comp_derivedHomObjIsoOfQuasiIso_hom_app`: the computation of
  `RHom(L, -)` by a complex with a quasi-isomorphism to the K-injective replacement of `L` is
  natural in `L`.
* `TauCeti.derivedHomQObjIsoOfIsKProjective_hom_naturality_left` and
  `TauCeti.derivedHomQObjIsoOfIsKProjective_hom_naturality_right`: the comparison of `RHom(K, L)`
  with the linear Hom complex is natural in both variables.
* `TauCeti.derivedHomPrecompUnit_naturality_left`, `TauCeti.derivedHomPrecompUnit_naturality_right`,
  `TauCeti.linearHomComplexPostcompUnit_naturality_left` and
  `TauCeti.linearHomComplexPostcompUnit_naturality_right`: the comparisons with the unit of the
  K-injective replacement are natural in both variables.
* `TauCeti.derivedHomHomologyLinearEquiv_Qh_obj_apply`: a class in `Hⁿ RHom` that matches a class
  in the cohomology of a linear Hom complex after comparing both with the Hom complex into a
  K-injective replacement corresponds to the image under `Qh` of the morphism of that class.
* `TauCeti.derivedHomHomologyLinearEquiv_Q_obj_apply`: on cohomology, this comparison is the functor
  from the homotopy category to the derived category on morphisms `K ⟶ L⟦n⟧`.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 0A5W](https://stacks.math.columbia.edu/tag/0A5W) and
  [Stacks Project, Tag 0A65](https://stacks.math.columbia.edu/tag/0A65).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory CochainComplex.HomComplex Opposite

namespace TauCeti

universe t w' w v u

section IsKInjective

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasDerivedCategory.{t} C]

/-- For a K-injective complex `L`, the `n`-th cohomology of the linear Hom complex
`CochainComplex.linearHomComplex R K L` is the `R`-module of morphisms `K ⟶ L⟦n⟧` in the derived
category. No boundedness of `K` or `L` is assumed. -/
def linearHomComplexHomologyLinearEquivOfIsKInjective (K L : CochainComplex C ℤ) [L.IsKInjective]
    (n : ℤ) :
    (CochainComplex.linearHomComplex R K L).homology n ≃ₗ[R] (Q.obj K ⟶ (Q.obj L)⟦n⟧) :=
  linearHomComplexHomologyLinearEquiv R K L n ≪≫ₗ
    LinearEquiv.ofBijective (Qh.mapLinearMap R) (by
      rw [Functor.coe_mapLinearMap]
      exact CochainComplex.IsKInjective.Qh_map_bijective _ _) ≪≫ₗ
    Linear.homCongr R ((quotientCompQhIso C).app K)
      ((quotientCompQhIso C).app (L⟦n⟧) ≪≫ (Q.commShiftIso n).app L)

/-- The class of a cocycle `x` of degree `n` corresponds to the image under `Q` of the chain map
`K ⟶ L⟦n⟧` defined by `x`, followed by the commutation of `Q` with the shift. -/
@[simp]
theorem linearHomComplexHomologyLinearEquivOfIsKInjective_symm_mk {K L : CochainComplex C ℤ}
    [L.IsKInjective] {n : ℤ} (x : Cocycle K L n) :
    linearHomComplexHomologyLinearEquivOfIsKInjective R K L n
        ((homologyLinearEquiv R K L n).symm (CohomologyClass.mk x)) =
      Q.map (Cocycle.equivHomShift.symm x) ≫ (Q.commShiftIso n).hom.app L := by
  simp only [linearHomComplexHomologyLinearEquivOfIsKInjective, LinearEquiv.trans_apply,
    linearHomComplexHomologyLinearEquiv_symm_mk, LinearEquiv.ofBijective_apply,
    Functor.coe_mapLinearMap, Linear.homCongr_apply, Iso.trans_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [quotientCompQhIso_hom_naturality_assoc, Iso.inv_hom_id_app_assoc]

/-- For a fixed K-injective target, precomposition on the cohomology of the linear Hom
complex agrees with precomposition in the derived category. Neither source complex needs
a K-injective replacement. Adapted from
`kInjectiveDerivedHomAddEquivCohomologyClass_precomp` in
[HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/KInjectiveHom.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/KInjectiveHom.lean). -/
@[simp]
theorem linearHomComplexHomologyLinearEquivOfIsKInjective_homologyMap_precomp
    {K K' L : CochainComplex C ℤ} [L.IsKInjective] (f : K' ⟶ K) {n : ℤ}
    (z : (CochainComplex.linearHomComplex R K L).homology n) :
    linearHomComplexHomologyLinearEquivOfIsKInjective R K' L n
        ((HomologicalComplex.homologyMap (linearHomComplexPrecomp R f L) n).hom z) =
      Q.map f ≫ linearHomComplexHomologyLinearEquivOfIsKInjective R K L n z := by
  simp only [linearHomComplexHomologyLinearEquivOfIsKInjective, LinearEquiv.trans_apply,
    linearHomComplexHomologyLinearEquiv_homologyMap_precomp, LinearEquiv.ofBijective_apply,
    Functor.coe_mapLinearMap, Linear.homCongr_apply, Iso.app_inv, Functor.map_comp,
    Category.assoc, quotientCompQhIso_inv_naturality_assoc]

/-- Transporting the identification along isomorphisms out of the derived-category images of
`K` and of `L⟦n⟧` amounts to transporting the image of a homotopy class under `Qh`. -/
private lemma homCongr_linearHomComplexHomologyLinearEquivOfIsKInjective
    {K L : CochainComplex C ℤ} [L.IsKInjective] {n : ℤ} {X Y : DerivedCategory C}
    (e : Qh.obj ((HomotopyCategory.quotient C _).obj K) ≅ X)
    (e' : Qh.obj ((HomotopyCategory.quotient C _).obj (L⟦n⟧)) ≅ Y)
    (a : (CochainComplex.linearHomComplex R K L).homology n) :
    Linear.homCongr R ((quotientCompQhIso C).symm.app K ≪≫ e)
      (((quotientCompQhIso C).app (L⟦n⟧) ≪≫ (Q.commShiftIso n).app L).symm ≪≫ e')
        (linearHomComplexHomologyLinearEquivOfIsKInjective R K L n a) =
      (e.inv ≫ Qh.map (linearHomComplexHomologyLinearEquiv R K L n a)) ≫ e'.hom := by
  simp [linearHomComplexHomologyLinearEquivOfIsKInjective, Linear.homCongr_apply]

end IsKInjective

variable (R : Type w) [Ring R] (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]
  [HasKInjectiveResolutions C] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- The derived Hom complex `RHom(L, M)` of objects `L` and `M` of the derived category of `C`,
an object of the derived category of `R`-modules. It is the `R`-linear Hom complex between the
K-injective replacements of `L` and `M`. -/
-- Expose the composite so that its values on objects and morphisms have computed types.
@[expose]
def derivedHom :
    (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C ⥤ DerivedCategory (ModuleCat.{v} R) :=
  (kInjectiveReplacement C).op ⋙ linearHomComplexHomotopyFunctor R C ⋙
    (Functor.whiskeringLeft _ _ _).obj (kInjectiveReplacement C) ⋙
      (Functor.whiskeringRight _ _ _).obj Qh

variable {C}

/-- The derived Hom complex is the linear Hom complex between the K-injective replacements. -/
lemma derivedHom_obj_obj (L M : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj M =
      Qh.obj ((HomotopyCategory.quotient _ _).obj (CochainComplex.linearHomComplex R
        ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj M).as)) :=
  (rfl)

/-- The derived Hom complex acts on morphisms of its second variable by postcomposition with the
induced map of K-injective replacements. -/
lemma derivedHom_obj_map (L : DerivedCategory C) {M M' : DerivedCategory C} (g : M ⟶ M') :
    ((derivedHom R C).obj (op L)).map g =
      Qh.map (((linearHomComplexHomotopyFunctor R C).obj
        (op ((kInjectiveReplacement C).obj L))).map ((kInjectiveReplacement C).map g)) :=
  (rfl)

/-- The derived Hom complex acts on morphisms of its first variable by precomposition with the
induced map of K-injective replacements. -/
lemma derivedHom_map_app {L L' : DerivedCategory C} (f : L' ⟶ L) (M : DerivedCategory C) :
    ((derivedHom R C).map f.op).app M =
      Qh.map (((linearHomComplexHomotopyFunctor R C).map
        ((kInjectiveReplacement C).map f).op).app ((kInjectiveReplacement C).obj M)) :=
  (rfl)

/-- The cohomology of the derived Hom complex, identified with the cohomology of the Hom complex
of the K-injective replacements. The identification is the identity; stating its type lets the
composite below be assembled from equivalences whose types match syntactically. -/
private def homologyDerivedHomIso (L M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj M) ≅
      (homologyFunctor (ModuleCat.{v} R) n).obj (Qh.obj ((HomotopyCategory.quotient _ _).obj
        (CochainComplex.linearHomComplex R
          ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj M).as))) :=
  Iso.refl _

private lemma counit_inv_naturality {L L' : DerivedCategory C} (f : L' ⟶ L)
    (f' : ((kInjectiveReplacement C).obj L').as ⟶ ((kInjectiveReplacement C).obj L).as)
    (hf' : (HomotopyCategory.quotient C _).map f' = (kInjectiveReplacement C).map f) :
    ((asIso (kInjectiveReplacementAdjunction C).counit).app L').inv ≫
        Qh.map ((HomotopyCategory.quotient C _).map f') =
      f ≫ ((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv := by
  rw [hf']
  exact ((asIso (kInjectiveReplacementAdjunction C).counit).inv.naturality f).symm

/-- The `n`-th cohomology of the derived Hom complex `RHom(L, M)` is the `R`-module of morphisms
`L ⟶ M⟦n⟧` in the derived category. -/
def derivedHomHomologyLinearEquiv (L M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj M) ≃ₗ[R]
      (L ⟶ M⟦n⟧) :=
  (homologyDerivedHomIso R L M n ≪≫ (homologyQhIso (ModuleCat.{v} R) n).app _).toLinearEquiv ≪≫ₗ
    linearHomComplexHomologyLinearEquivOfIsKInjective R ((kInjectiveReplacement C).obj L).as
      ((kInjectiveReplacement C).obj M).as n ≪≫ₗ
    Linear.homCongr R L.QObjKInjectiveReplacementIso
      (((quotientCompQhIso C).app _ ≪≫ (Q.commShiftIso n).app _).symm ≪≫
        shiftKInjectiveReplacementIso M n)

/-- The identification of `Hⁿ RHom(L, M)` with `L ⟶ M⟦n⟧`, written through the cohomology of the
Hom complex of the K-injective replacements. -/
lemma derivedHomHomologyLinearEquiv_apply (L M : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj M)) :
    derivedHomHomologyLinearEquiv R L M n z =
      (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
        Qh.map (linearHomComplexHomologyLinearEquiv R ((kInjectiveReplacement C).obj L).as
          ((kInjectiveReplacement C).obj M).as n
            (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z))) ≫
        (shiftKInjectiveReplacementIso M n).hom := by
  have h : L.QObjKInjectiveReplacementIso =
      (quotientCompQhIso C).symm.app ((kInjectiveReplacement C).obj L).as ≪≫
        (asIso (kInjectiveReplacementAdjunction C).counit).app L := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, asIso_hom]
    exact L.QObjKInjectiveReplacementIso_hom
  unfold derivedHomHomologyLinearEquiv
  rw [h]
  exact homCongr_linearHomComplexHomologyLinearEquivOfIsKInjective R _ _ _

/-- The identification of the cohomology of `RHom(L, M)` with morphisms `L ⟶ M⟦n⟧` is natural in
`M`: a morphism `g : M ⟶ M'` acts by composition with `g⟦n⟧`. -/
theorem derivedHomHomologyLinearEquiv_naturality_right (L : DerivedCategory C)
    {M M' : DerivedCategory C} (g : M ⟶ M') (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj M)) :
    derivedHomHomologyLinearEquiv R L M' n
        (((homologyFunctor _ n).map (((derivedHom R C).obj (op L)).map g)).hom z) =
      derivedHomHomologyLinearEquiv R L M n z ≫ g⟦n⟧' := by
  obtain ⟨g', hg'⟩ : ∃ g' : ((kInjectiveReplacement C).obj M).as ⟶
      ((kInjectiveReplacement C).obj M').as,
        (HomotopyCategory.quotient C _).map g' = (kInjectiveReplacement C).map g :=
    (HomotopyCategory.quotient C _).map_surjective _
  have hmap : ((derivedHom R C).obj (op L)).map g = Qh.map ((HomotopyCategory.quotient _ _).map
      (linearHomComplexPostcomp R ((kInjectiveReplacement C).obj L).as g')) := by
    rw [derivedHom_obj_map, ← hg']
    rfl
  let I := ((kInjectiveReplacement C).obj L).as
  let J := ((kInjectiveReplacement C).obj M).as
  let J' := ((kInjectiveReplacement C).obj M').as
  let Φ := linearHomComplexPostcomp R I g'
  let e := homologyQhIso (ModuleCat.{v} R) n
  let w := (e.hom.app (CochainComplex.linearHomComplex R I J)).hom z
  have hz : (e.hom.app (CochainComplex.linearHomComplex R I J')).hom
      (((homologyFunctor _ n).map (Qh.map ((HomotopyCategory.quotient _ _).map Φ))).hom z) =
        (HomologicalComplex.homologyMap Φ n).hom w :=
    homologyQhIso_hom_naturality_apply Φ n z
  have hcomp (a : (HomotopyCategory.quotient C _).obj I ⟶
      (HomotopyCategory.quotient C _).obj (J⟦n⟧)) :
      (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
        Qh.map (a ≫ (HomotopyCategory.quotient C _).map (g'⟦n⟧'))) ≫
          (shiftKInjectiveReplacementIso M' n).hom =
      ((((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫ Qh.map a) ≫
        (shiftKInjectiveReplacementIso M n).hom) ≫ g⟦n⟧' := by
    -- The objects `(kInjectiveReplacement C).obj M).as` defeat `rw`, so the associativity
    -- steps are given as terms.
    calc _ = ((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫ Qh.map a ≫
          Qh.map ((HomotopyCategory.quotient C _).map (g'⟦n⟧')) ≫
            (shiftKInjectiveReplacementIso M' n).hom :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((congrArg (· ≫ _) (Qh.map_comp _ _)).trans (Category.assoc _ _ _)))
      _ = _ := (congrArg (fun t ↦ _ ≫ Qh.map a ≫ t)
            (shiftKInjectiveReplacementIso_naturality g g' hg' n)).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  rw [derivedHomHomologyLinearEquiv_apply, derivedHomHomologyLinearEquiv_apply, hmap]
  exact (congrArg (fun t ↦ (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
    Qh.map (linearHomComplexHomologyLinearEquiv R I J' n t)) ≫
      (shiftKInjectiveReplacementIso M' n).hom) hz).trans
    ((congrArg (fun t ↦ (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
      Qh.map t) ≫ (shiftKInjectiveReplacementIso M' n).hom)
        (linearHomComplexHomologyLinearEquiv_homologyMap_postcomp R g' w)).trans
      (hcomp _))

/-- The identification of the cohomology of `RHom(L, M)` with morphisms `L ⟶ M⟦n⟧` is natural in
`L`: a morphism `f : L' ⟶ L` acts by precomposition with `f`. -/
theorem derivedHomHomologyLinearEquiv_naturality_left {L L' : DerivedCategory C} (f : L' ⟶ L)
    (M : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj M)) :
    derivedHomHomologyLinearEquiv R L' M n
        (((homologyFunctor _ n).map (((derivedHom R C).map f.op).app M)).hom z) =
      f ≫ derivedHomHomologyLinearEquiv R L M n z := by
  obtain ⟨f', hf'⟩ : ∃ f' : ((kInjectiveReplacement C).obj L').as ⟶
      ((kInjectiveReplacement C).obj L).as,
        (HomotopyCategory.quotient C _).map f' = (kInjectiveReplacement C).map f :=
    (HomotopyCategory.quotient C _).map_surjective _
  have hmap : ((derivedHom R C).map f.op).app M = Qh.map ((HomotopyCategory.quotient _ _).map
      (linearHomComplexPrecomp R f' ((kInjectiveReplacement C).obj M).as)) := by
    rw [derivedHom_map_app, ← hf']
    rfl
  let I := ((kInjectiveReplacement C).obj L).as
  let I' := ((kInjectiveReplacement C).obj L').as
  let J := ((kInjectiveReplacement C).obj M).as
  let Φ := linearHomComplexPrecomp R f' J
  let e := homologyQhIso (ModuleCat.{v} R) n
  let w := (e.hom.app (CochainComplex.linearHomComplex R I J)).hom z
  have hz : (e.hom.app (CochainComplex.linearHomComplex R I' J)).hom
      (((homologyFunctor _ n).map (Qh.map ((HomotopyCategory.quotient _ _).map Φ))).hom z) =
        (HomologicalComplex.homologyMap Φ n).hom w :=
    homologyQhIso_hom_naturality_apply Φ n z
  have hcomp (a : (HomotopyCategory.quotient C _).obj I ⟶
      (HomotopyCategory.quotient C _).obj (J⟦n⟧)) :
      (((asIso (kInjectiveReplacementAdjunction C).counit).app L').inv ≫
        Qh.map ((HomotopyCategory.quotient C _).map f' ≫ a)) ≫
          (shiftKInjectiveReplacementIso M n).hom =
      f ≫ (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫ Qh.map a) ≫
        (shiftKInjectiveReplacementIso M n).hom :=
    -- The objects `(kInjectiveReplacement C).obj L).as` defeat `rw`, so the associativity
    -- steps are given as terms.
    (congrArg (fun t ↦ (_ ≫ t) ≫ _) (Qh.map_comp _ _)).trans
      ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Qh.map a) (counit_inv_naturality f f' hf')))).trans
          ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)))
  rw [derivedHomHomologyLinearEquiv_apply, derivedHomHomologyLinearEquiv_apply, hmap]
  exact (congrArg (fun t ↦ (((asIso (kInjectiveReplacementAdjunction C).counit).app L').inv ≫
    Qh.map (linearHomComplexHomologyLinearEquiv R I' J n t)) ≫
      (shiftKInjectiveReplacementIso M n).hom) hz).trans
    ((congrArg (fun t ↦ (((asIso (kInjectiveReplacementAdjunction C).counit).app L').inv ≫
      Qh.map t) ≫ (shiftKInjectiveReplacementIso M n).hom)
        (linearHomComplexHomologyLinearEquiv_homologyMap_precomp R f' w)).trans
      (hcomp _))

/-- The derived Hom functor `RHom(L, -)` is computed by the linear Hom complex out of any complex
`P` with a quasi-isomorphism `p` to the K-injective replacement of `L`: precomposition with `p` is
a quasi-isomorphism of Hom complexes into every K-injective complex
(`TauCeti.quasiIso_linearHomComplexPrecomp`). -/
def derivedHomObjIsoOfQuasiIso (L : DerivedCategory C) {P : CochainComplex C ℤ}
    (p : P ⟶ ((kInjectiveReplacement C).obj L).as) [QuasiIso p] :
    (derivedHom R C).obj (op L) ≅ kInjectiveReplacement C ⋙
      (linearHomComplexHomotopyFunctor R C).obj (op ((HomotopyCategory.quotient _ _).obj P)) ⋙
        Qh :=
  have : IsIso (Functor.whiskerLeft (kInjectiveReplacement C) (Functor.whiskerRight
      ((linearHomComplexHomotopyFunctor R C).map ((HomotopyCategory.quotient _ _).map p).op)
        Qh)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app]
    -- The component at `M` is the image under `Qh` of precomposition with `p` on the Hom complex
    -- into the K-injective replacement of `M`, whose class is that replacement itself.
    have h := (isIso_Qh_map_quotient_map_iff_quasiIso _).2
      (quasiIso_linearHomComplexPrecomp R p ((kInjectiveReplacement C).obj M).as)
    rw [← linearHomComplexHomotopyFunctor_map_app] at h
    exact h
  @asIso _ _ _ _ _ this

/-- The component of `derivedHomObjIsoOfQuasiIso` at `M` is the image of precomposition with `p`
on the linear Hom complex into the K-injective replacement of `M`. -/
@[simp]
lemma derivedHomObjIsoOfQuasiIso_hom_app (L : DerivedCategory C) {P : CochainComplex C ℤ}
    (p : P ⟶ ((kInjectiveReplacement C).obj L).as) [QuasiIso p] (M : DerivedCategory C) :
    (derivedHomObjIsoOfQuasiIso R L p).hom.app M = Qh.map ((HomotopyCategory.quotient _ _).map
      (linearHomComplexPrecomp R p ((kInjectiveReplacement C).obj M).as)) := by
  simp only [derivedHomObjIsoOfQuasiIso]
  rw [← linearHomComplexHomotopyFunctor_map_app]
  -- The two sides differ only in writing the K-injective replacement of `M` as the class of its
  -- underlying complex.
  rfl

/-- The isomorphisms `derivedHomObjIsoOfQuasiIso` are natural in `L`. Let `p : P ⟶ I(L)` and
`p' : P' ⟶ I(L')` be quasi-isomorphisms to the K-injective replacements. If a chain map
`q : P' ⟶ P` represents `f : L' ⟶ L` up to homotopy, then `RHom(f, M)` is computed by
precomposition with `q`. -/
@[reassoc]
lemma derivedHom_map_app_comp_derivedHomObjIsoOfQuasiIso_hom_app {L L' : DerivedCategory C}
    (f : L' ⟶ L) {P P' : CochainComplex C ℤ} (p : P ⟶ ((kInjectiveReplacement C).obj L).as)
    [QuasiIso p] (p' : P' ⟶ ((kInjectiveReplacement C).obj L').as) [QuasiIso p'] (q : P' ⟶ P)
    (h : (HomotopyCategory.quotient _ _).map p' ≫ (kInjectiveReplacement C).map f =
      (HomotopyCategory.quotient _ _).map (q ≫ p)) (M : DerivedCategory C) :
    ((derivedHom R C).map f.op).app M ≫ (derivedHomObjIsoOfQuasiIso R L' p').hom.app M =
      (derivedHomObjIsoOfQuasiIso R L p).hom.app M ≫
        Qh.map (((linearHomComplexHomotopyFunctor R C).map
          ((HomotopyCategory.quotient _ _).map q).op).app ((kInjectiveReplacement C).obj M)) := by
  let H {a b : HomotopyCategory C (.up ℤ)} (x : a ⟶ b) :=
    Qh.map (((linearHomComplexHomotopyFunctor R C).map x.op).app ((kInjectiveReplacement C).obj M))
  have H_comp {a b d : HomotopyCategory C (.up ℤ)} (x : a ⟶ b) (y : b ⟶ d) :
      H (x ≫ y) = H y ≫ H x := by
    simp only [H, op_comp, Functor.map_comp, NatTrans.comp_app]
  -- The K-injective replacements of `L`, `L'` and `M` are identified with the classes of their
  -- underlying complexes. These are equal by definition, but not syntactically.
  have hi {L : DerivedCategory C} {P : CochainComplex C ℤ}
      (p : P ⟶ ((kInjectiveReplacement C).obj L).as) [QuasiIso p] :
      (derivedHomObjIsoOfQuasiIso R L p).hom.app M = H ((HomotopyCategory.quotient _ _).map p) :=
    (derivedHomObjIsoOfQuasiIso_hom_app ..).trans
      (congrArg (Qh.map ·) (linearHomComplexHomotopyFunctor_map_app R p _).symm)
  calc
    _ = H ((kInjectiveReplacement C).map f) ≫ H ((HomotopyCategory.quotient _ _).map p') :=
      congrArg₂ (· ≫ ·) (derivedHom_map_app ..) (hi p')
    _ = H ((HomotopyCategory.quotient _ _).map p) ≫ H ((HomotopyCategory.quotient _ _).map q) := by
      rw [← H_comp, ← H_comp, h, Functor.map_comp]
    _ = _ := (hi p).symm =≫ _

section IsKProjective

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

variable [HasKInjectiveResolutions C] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- Precomposition with the unit `X ⟶ I(X)` of the K-injective replacement, as a map from
`RHom(X, M)` to the linear Hom complex `Hom^•(X, I(M))`. It is an isomorphism
(`TauCeti.isIso_derivedHomPrecompUnit`). -/
def derivedHomPrecompUnit (X : HomotopyCategory C (ComplexShape.up ℤ)) (M : DerivedCategory C) :
    ((derivedHom R C).obj (op (Qh.obj X))).obj M ⟶
      Qh.obj (((linearHomComplexHomotopyFunctor R C).obj (op X)).obj
        ((kInjectiveReplacement C).obj M)) :=
  Qh.map (((linearHomComplexHomotopyFunctor R C).map
    ((kInjectiveReplacementAdjunction C).unit.app X).op).app ((kInjectiveReplacement C).obj M))

/-- Postcomposition with the unit `Y ⟶ I(Y)` of the K-injective replacement, as a map from the
linear Hom complex `Hom^•(X, Y)` to `Hom^•(X, I(Y))` in the derived category. It is an isomorphism
when `X` is the class of a K-projective complex (`TauCeti.isIso_linearHomComplexPostcompUnit`). -/
def linearHomComplexPostcompUnit (X Y : HomotopyCategory C (ComplexShape.up ℤ)) :
    Qh.obj (((linearHomComplexHomotopyFunctor R C).obj (op X)).obj Y) ⟶
      Qh.obj (((linearHomComplexHomotopyFunctor R C).obj (op X)).obj
        ((kInjectiveReplacement C).obj (Qh.obj Y))) :=
  Qh.map (((linearHomComplexHomotopyFunctor R C).obj (op X)).map
    ((kInjectiveReplacementAdjunction C).unit.app Y))

/-- Precomposition with the unit `X ⟶ I(X)` identifies `RHom(X, M)` with `Hom^•(X, I(M))`, since
the unit is a quasi-isomorphism and `I(M)` is K-injective. -/
instance isIso_derivedHomPrecompUnit (K : CochainComplex C ℤ) (M : DerivedCategory C) :
    IsIso (derivedHomPrecompUnit R ((HomotopyCategory.quotient C _).obj K) M) := by
  obtain ⟨p, _, hp⟩ :=
    exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app K
  have h : IsIso ((derivedHomObjIsoOfQuasiIso R _ p).hom.app M) := inferInstance
  rw [derivedHomObjIsoOfQuasiIso_hom_app, ← linearHomComplexHomotopyFunctor_map_app] at h
  rw [derivedHomPrecompUnit, ← hp]
  -- `h` writes the K-injective replacement of `M`, an object of the homotopy category, as the class
  -- of its underlying complex. The two are equal by definition, but not syntactically.
  exact h

/-- Postcomposition with the unit `L ⟶ I(L)` identifies `Hom^•(K, L)` with `Hom^•(K, I(L))` in the
derived category for a K-projective complex `K`, since the unit is a quasi-isomorphism. -/
instance isIso_linearHomComplexPostcompUnit (K L : CochainComplex C ℤ) [K.IsKProjective] :
    IsIso (linearHomComplexPostcompUnit R ((HomotopyCategory.quotient C _).obj K)
      ((HomotopyCategory.quotient C _).obj L)) := by
  obtain ⟨p, _, hp⟩ :=
    exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app L
  have h := (isIso_Qh_map_quotient_map_iff_quasiIso _).2 (quasiIso_linearHomComplexPostcomp R K p)
  rw [← linearHomComplexHomotopyFunctor_obj_map] at h
  rw [linearHomComplexPostcompUnit, ← hp]
  -- As above, `h` writes the K-injective replacement of `L` as the class of its underlying complex.
  exact h

/-- Precomposition with the unit of the K-injective replacement is natural in the complex `X`. -/
@[reassoc]
theorem derivedHomPrecompUnit_naturality_left {X X' : HomotopyCategory C (ComplexShape.up ℤ)}
    (f : X ⟶ X') (M : DerivedCategory C) :
    ((derivedHom R C).map (Qh.map f).op).app M ≫ derivedHomPrecompUnit R X M =
      derivedHomPrecompUnit R X' M ≫
        Qh.map (((linearHomComplexHomotopyFunctor R C).map f.op).app _) := by
  rw [derivedHom_map_app, derivedHomPrecompUnit, derivedHomPrecompUnit]
  -- `rw [← Functor.map_comp]` does not apply: the objects are values of `derivedHom`, which are
  -- values of `Qh` only after unfolding `derivedHom`.
  refine ((CommSq.mk ?_).map Qh).w
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, (kInjectiveReplacementAdjunction C).unit_naturality f]

/-- Precomposition with the unit of the K-injective replacement is natural in the object `M` of
the derived category. -/
@[reassoc]
theorem derivedHomPrecompUnit_naturality_right (X : HomotopyCategory C (ComplexShape.up ℤ))
    {M M' : DerivedCategory C} (g : M ⟶ M') :
    derivedHomPrecompUnit R X M ≫ Qh.map (((linearHomComplexHomotopyFunctor R C).obj
        (op X)).map ((kInjectiveReplacement C).map g)) =
      ((derivedHom R C).obj (op (Qh.obj X))).map g ≫ derivedHomPrecompUnit R X M' := by
  rw [derivedHom_obj_map, derivedHomPrecompUnit, derivedHomPrecompUnit]
  -- As in `TauCeti.derivedHomPrecompUnit_naturality_left`, the objects are values of `Qh` only
  -- after unfolding `derivedHom`, so `rw [← Functor.map_comp]` does not apply.
  exact ((CommSq.mk (NatTrans.naturality _ _).symm).map Qh).w

/-- **Derived Hom out of a complex.** For any complex `K`, the object `RHom(K, M)` is the linear Hom
complex from `K` to the K-injective replacement of `M`, naturally in `M`. Only the target is
replaced. -/
def derivedHomQObjIso (K : CochainComplex C ℤ) :
    (derivedHom R C).obj (op (Q.obj K)) ≅ kInjectiveReplacement C ⋙
      (linearHomComplexHomotopyFunctor R C).obj (op ((HomotopyCategory.quotient C _).obj K)) ⋙
        Qh :=
  (derivedHom R C).mapIso ((quotientCompQhIso C).app K).op ≪≫
    NatIso.ofComponents
      (fun M ↦ asIso (derivedHomPrecompUnit R ((HomotopyCategory.quotient C _).obj K) M))
      fun g ↦ (derivedHomPrecompUnit_naturality_right R _ g).symm

/-- The comparison of `RHom(K, M)` with the linear Hom complex from `K` to the K-injective
replacement of `M` is precomposition with the unit of the K-injective replacement, written for the
class of `K` in the homotopy category. -/
lemma derivedHomQObjIso_hom_app (K : CochainComplex C ℤ) (M : DerivedCategory C) :
    (derivedHomQObjIso R K).hom.app M =
      ((derivedHom R C).map ((quotientCompQhIso C).hom.app K).op).app M ≫
        derivedHomPrecompUnit R ((HomotopyCategory.quotient C _).obj K) M :=
  (rfl)

/-- The comparison of `RHom(K, M)` with the linear Hom complex from `K` to the K-injective
replacement of `M` is natural in `K`. -/
@[reassoc]
theorem derivedHomQObjIso_hom_app_naturality_left {K K' : CochainComplex C ℤ} (φ : K ⟶ K')
    (M : DerivedCategory C) :
    ((derivedHom R C).map (Q.map φ).op).app M ≫ (derivedHomQObjIso R K).hom.app M =
      (derivedHomQObjIso R K').hom.app M ≫
        Qh.map (((linearHomComplexHomotopyFunctor R C).map
          ((HomotopyCategory.quotient C _).map φ).op).app ((kInjectiveReplacement C).obj M)) := by
  rw [derivedHomQObjIso_hom_app, derivedHomQObjIso_hom_app, Category.assoc,
    ← derivedHomPrecompUnit_naturality_left, ← NatTrans.comp_app_assoc,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    quotientCompQhIso_hom_naturality]

/-- For any complex `K`, the object `RHom(K, M)` is the image in the derived category of the linear
Hom complex from `K` to the complex underlying the K-injective replacement of `M`. -/
-- The two isomorphisms compose because an object of the homotopy category is by definition the
-- class of its underlying complex, and `linearHomComplexHomotopyFunctor` is by definition the class
-- of the linear Hom complex on classes of complexes (`linearHomComplexHomotopyFunctor_obj_obj`).
def derivedHomQObjAppIso (K : CochainComplex C ℤ) (M : DerivedCategory C) :
    ((derivedHom R C).obj (op (Q.obj K))).obj M ≅
      Q.obj (CochainComplex.linearHomComplex R K ((kInjectiveReplacement C).obj M).as) :=
  (derivedHomQObjIso R K).app M ≪≫ (quotientCompQhIso (ModuleCat.{v} R)).app _

/-- The identification of `RHom(K, M)` with the image of a linear Hom complex is
`TauCeti.derivedHomQObjIso`, followed by the comparison of the two functors from complexes to the
derived category. -/
lemma derivedHomQObjAppIso_hom (K : CochainComplex C ℤ) (M : DerivedCategory C) :
    (derivedHomQObjAppIso R K M).hom =
      (derivedHomQObjIso R K).hom.app M ≫ (quotientCompQhIso (ModuleCat.{v} R)).hom.app
        (CochainComplex.linearHomComplex R K ((kInjectiveReplacement C).obj M).as) :=
  (rfl)

/-- The identification of `RHom(K, M)` with the image of a linear Hom complex is natural in `K`. -/
@[reassoc]
theorem derivedHomQObjAppIso_hom_naturality_left {K K' : CochainComplex C ℤ} (φ : K ⟶ K')
    (M : DerivedCategory C) :
    ((derivedHom R C).map (Q.map φ).op).app M ≫ (derivedHomQObjAppIso R K M).hom =
      (derivedHomQObjAppIso R K' M).hom ≫
        Q.map (linearHomComplexPrecomp R φ ((kInjectiveReplacement C).obj M).as) := by
  have h₁ := CommSq.mk (derivedHomQObjIso_hom_app_naturality_left R φ M).symm
  have h₂ := CommSq.mk (quotientCompQhIso_hom_naturality
    (linearHomComplexPrecomp R φ ((kInjectiveReplacement C).obj M).as)).symm
  have hq := linearHomComplexHomotopyFunctor_map_app R φ ((kInjectiveReplacement C).obj M).as
  -- As in the definition, the replacement of `M` is the class of its underlying complex.
  exact (h₁.horiz_comp (hq ▸ h₂)).w.symm

/-- Postcomposition with the unit of the K-injective replacement is natural in the source `X`. -/
@[reassoc]
theorem linearHomComplexPostcompUnit_naturality_left
    {X X' : HomotopyCategory C (ComplexShape.up ℤ)} (f : X ⟶ X')
    (Y : HomotopyCategory C (ComplexShape.up ℤ)) :
    linearHomComplexPostcompUnit R X' Y ≫
        Qh.map (((linearHomComplexHomotopyFunctor R C).map f.op).app _) =
      Qh.map (((linearHomComplexHomotopyFunctor R C).map f.op).app Y) ≫
        linearHomComplexPostcompUnit R X Y := by
  rw [linearHomComplexPostcompUnit, linearHomComplexPostcompUnit, ← Functor.map_comp,
    ← Functor.map_comp, NatTrans.naturality]

/-- **Derived Hom out of a K-projective complex.** For a K-projective complex `K` and a complex `L`,
the derived Hom complex `RHom(K, L)` is the linear Hom complex `Hom^•(K, L)`: no replacement of `L`
is necessary. The comparison consists of the quasi-isomorphisms given by the K-injective
replacements `K ⟶ I(K)` and `L ⟶ I(L)`. -/
def derivedHomQObjIsoOfIsKProjective (K L : CochainComplex C ℤ) [K.IsKProjective] :
    ((derivedHom R C).obj (op (Q.obj K))).obj (Q.obj L) ≅
      Q.obj (CochainComplex.linearHomComplex R K L) :=
  ((derivedHom R C).mapIso ((quotientCompQhIso C).app K).op).app (Q.obj L) ≪≫
    ((derivedHom R C).obj _).mapIso ((quotientCompQhIso C).app L).symm ≪≫
    asIso (derivedHomPrecompUnit R ((HomotopyCategory.quotient C _).obj K) _) ≪≫
    (asIso (linearHomComplexPostcompUnit R ((HomotopyCategory.quotient C _).obj K)
      ((HomotopyCategory.quotient C _).obj L))).symm ≪≫
    (quotientCompQhIso (ModuleCat.{v} R)).app (CochainComplex.linearHomComplex R K L)

/-- Postcomposition with the unit of the K-injective replacement is natural in the target `Y`. -/
@[reassoc]
theorem linearHomComplexPostcompUnit_naturality_right
    (X : HomotopyCategory C (ComplexShape.up ℤ))
    {Y Y' : HomotopyCategory C (ComplexShape.up ℤ)} (g : Y ⟶ Y') :
    linearHomComplexPostcompUnit R X Y ≫
        Qh.map (((linearHomComplexHomotopyFunctor R C).obj (op X)).map
          ((kInjectiveReplacement C).map (Qh.map g))) =
      Qh.map (((linearHomComplexHomotopyFunctor R C).obj (op X)).map g) ≫
        linearHomComplexPostcompUnit R X Y' := by
  rw [linearHomComplexPostcompUnit, linearHomComplexPostcompUnit, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    (kInjectiveReplacementAdjunction C).unit_naturality g]

/-- The identification of `RHom(K, L)` with `Hom^•(K, L)` is natural in the K-projective complex
`K`. -/
@[reassoc]
theorem derivedHomQObjIsoOfIsKProjective_hom_naturality_left {K K' : CochainComplex C ℤ}
    [K.IsKProjective] [K'.IsKProjective] (φ : K ⟶ K') (L : CochainComplex C ℤ) :
    ((derivedHom R C).map (Q.map φ).op).app (Q.obj L) ≫
        (derivedHomQObjIsoOfIsKProjective R K L).hom =
      (derivedHomQObjIsoOfIsKProjective R K' L).hom ≫ Q.map (linearHomComplexPrecomp R φ L) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  -- The five squares for the five isomorphisms in the definition of the comparison.
  have s₁ : CommSq (((derivedHom R C).map ((quotientCompQhIso C).hom.app K').op).app (Q.obj L))
      (((derivedHom R C).map (Q.map φ).op).app (Q.obj L))
      (((derivedHom R C).map (Qh.map (q.map φ)).op).app (Q.obj L))
      (((derivedHom R C).map ((quotientCompQhIso C).hom.app K).op).app (Q.obj L)) := ⟨by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, quotientCompQhIso_hom_naturality]⟩
  have s₂ : CommSq (((derivedHom R C).obj (op (Qh.obj (q.obj K')))).map
        ((quotientCompQhIso C).inv.app L))
      (((derivedHom R C).map (Qh.map (q.map φ)).op).app (Q.obj L))
      (((derivedHom R C).map (Qh.map (q.map φ)).op).app (Qh.obj (q.obj L)))
      (((derivedHom R C).obj (op (Qh.obj (q.obj K)))).map ((quotientCompQhIso C).inv.app L)) :=
    ⟨((derivedHom R C).map (Qh.map (q.map φ)).op).naturality ((quotientCompQhIso C).inv.app L)⟩
  have s₃ := CommSq.mk (derivedHomPrecompUnit_naturality_left R (q.map φ) (Qh.obj (q.obj L))).symm
  have s₄ := CommSq.horiz_inv (f := asIso (linearHomComplexPostcompUnit R (q.obj K') (q.obj L)))
    (i := asIso (linearHomComplexPostcompUnit R (q.obj K) (q.obj L)))
    (CommSq.mk (linearHomComplexPostcompUnit_naturality_left R (q.map φ) (q.obj L)))
  have s₅ := CommSq.mk (quotientCompQhIso_hom_naturality (linearHomComplexPrecomp R φ L)).symm
  have hq := linearHomComplexHomotopyFunctor_map_app R φ L
  -- The comparison is by definition the composite of the five isomorphisms.
  exact (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp (s₄.horiz_comp (hq ▸ s₅))))).w.symm

/-- The identification of `RHom(K, L)` with `Hom^•(K, L)` is natural in the complex `L`. -/
@[reassoc]
theorem derivedHomQObjIsoOfIsKProjective_hom_naturality_right (K : CochainComplex C ℤ)
    [K.IsKProjective] {L L' : CochainComplex C ℤ} (ψ : L ⟶ L') :
    ((derivedHom R C).obj (op (Q.obj K))).map (Q.map ψ) ≫
        (derivedHomQObjIsoOfIsKProjective R K L').hom =
      (derivedHomQObjIsoOfIsKProjective R K L).hom ≫ Q.map (linearHomComplexPostcomp R K ψ) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let H := (derivedHom R C).obj (op (Qh.obj (q.obj K)))
  -- The five squares for the five isomorphisms in the definition of the comparison.
  have s₁ := CommSq.mk (((derivedHom R C).map ((quotientCompQhIso C).hom.app K).op).naturality
    (Q.map ψ)).symm
  have s₂ : CommSq (H.map ((quotientCompQhIso C).inv.app L)) (H.map (Q.map ψ))
      (H.map (Qh.map (q.map ψ))) (H.map ((quotientCompQhIso C).inv.app L')) := ⟨by
    rw [← Functor.map_comp, ← Functor.map_comp, quotientCompQhIso_inv_naturality]⟩
  have s₃ : CommSq (derivedHomPrecompUnit R (q.obj K) (Qh.obj (q.obj L))) (H.map (Qh.map (q.map ψ)))
      (Qh.map (((linearHomComplexHomotopyFunctor R C).obj (op (q.obj K))).map
        ((kInjectiveReplacement C).map (Qh.map (q.map ψ)))))
      (derivedHomPrecompUnit R (q.obj K) (Qh.obj (q.obj L'))) :=
    ⟨derivedHomPrecompUnit_naturality_right R (q.obj K) (Qh.map (q.map ψ))⟩
  have s₄ := CommSq.horiz_inv (f := asIso (linearHomComplexPostcompUnit R (q.obj K) (q.obj L)))
    (i := asIso (linearHomComplexPostcompUnit R (q.obj K) (q.obj L')))
    (CommSq.mk (linearHomComplexPostcompUnit_naturality_right R (q.obj K) (q.map ψ)))
  have s₅ := CommSq.mk (quotientCompQhIso_hom_naturality (linearHomComplexPostcomp R K ψ)).symm
  have hq := linearHomComplexHomotopyFunctor_obj_map R K ψ
  -- The comparison is by definition the composite of the five isomorphisms.
  exact (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp (s₄.horiz_comp (hq ▸ s₅))))).w.symm

/-- Let `z` be a class in the cohomology of `RHom` and `w` a class in the cohomology of the linear
Hom complex. If their images in the cohomology of the linear Hom complex from `K` to the K-injective
replacement of `L` agree, then `z` corresponds to the image under `Qh` of the morphism that
corresponds to `w`. -/
theorem derivedHomHomologyLinearEquiv_Qh_obj_apply (K L : CochainComplex C ℤ) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj
      (op (Qh.obj ((HomotopyCategory.quotient C _).obj K)))).obj
        (Qh.obj ((HomotopyCategory.quotient C _).obj L))))
    (w : (homologyFunctor (ModuleCat.{v} R) n).obj (Qh.obj ((HomotopyCategory.quotient _ _).obj
      (CochainComplex.linearHomComplex R K L))))
    (h : ((homologyFunctor _ n).map (derivedHomPrecompUnit R ((HomotopyCategory.quotient C _).obj K)
        (Qh.obj ((HomotopyCategory.quotient C _).obj L)))).hom z =
      ((homologyFunctor _ n).map (linearHomComplexPostcompUnit R
        ((HomotopyCategory.quotient C _).obj K) ((HomotopyCategory.quotient C _).obj L))).hom w) :
    derivedHomHomologyLinearEquiv R _ _ n z =
      Qh.map (linearHomComplexHomologyLinearEquiv R K L n
          (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom w)) ≫
        Qh.map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app L) ≫
          (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient C _).obj L) := by
  obtain ⟨p, _, hp⟩ :=
    exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app K
  obtain ⟨r, _, hr⟩ :=
    exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app L
  let J := ((kInjectiveReplacement C).obj (Qh.obj ((HomotopyCategory.quotient C _).obj L))).as
  have h' : (HomologicalComplex.homologyMap (linearHomComplexPrecomp R p J) n).hom
        (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z) =
      (HomologicalComplex.homologyMap (linearHomComplexPostcomp R K r) n).hom
        (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom w) := by
    rw [derivedHomPrecompUnit, linearHomComplexPostcompUnit, ← hp, ← hr,
      linearHomComplexHomotopyFunctor_obj_map] at h
    -- A term, since `z` is a class in the cohomology of a value of `derivedHom`, which is the class
    -- of a linear Hom complex only by unfolding; this blocks `rw` with the naturality lemma. The
    -- term also uses `linearHomComplexHomotopyFunctor_map_app R p J`, which holds by definition:
    -- `rw` with it is blocked, since `h` has the K-injective replacement of `L` in place of the
    -- class of its underlying complex `J`.
    exact (homologyQhIso_hom_naturality_apply _ n z).symm.trans
      ((congrArg ((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom h).trans
        (homologyQhIso_hom_naturality_apply _ n w))
  have hr' : Qh.map ((HomotopyCategory.quotient C _).map r) ≫
      (kInjectiveReplacementAdjunction C).counit.app _ = 𝟙 _ := by
    rw [hr]
    exact (kInjectiveReplacementAdjunction C).left_triangle_components _
  -- The identity is removed by a term: `Category.comp_id` does not rewrite here, since the target
  -- of the commutation isomorphism is `(Qh ⋙ shiftFunctor _ n).obj _`, not `(Qh.obj _)⟦n⟧`.
  have hs := (Qh_map_shift_comp_shiftKInjectiveReplacementIso_hom r _ hr' n).trans <|
    congrArg (_ ≫ ·) <| (congrArg (_ ≫ ·) ((shiftFunctor _ n).map_id _)).trans (Category.comp_id _)
  have h'' := (linearHomComplexHomologyLinearEquiv_homologyMap_precomp R p _).symm.trans
    ((congrArg _ h').trans (linearHomComplexHomologyLinearEquiv_homologyMap_postcomp R r _))
  rw [derivedHomHomologyLinearEquiv_apply, Iso.app_inv, asIso_inv, NatIso.isIso_inv_app,
    IsIso.inv_eq_of_inv_hom_id ((kInjectiveReplacementAdjunction C).left_triangle_components _),
    ← hp, ← hs, ← Qh.map_comp_assoc,
    ← h'']
  -- The objects `((kInjectiveReplacement C).obj _).as` defeat `rw`, so this step is a term.
  exact congrArg (· ≫ _) (Qh.map_comp _ _).symm

/-- **The comparison of `RHom(K, L)` with `Hom^•(K, L)` on cohomology.** For a K-projective complex
`K`, a class in `Hⁿ RHom(K, L)` corresponds to a morphism `K ⟶ L⟦n⟧` in the derived category
(`TauCeti.derivedHomHomologyLinearEquiv`), and its image in `Hⁿ Hom^•(K, L)` corresponds to a
morphism `K ⟶ L⟦n⟧` in the homotopy category (`TauCeti.linearHomComplexHomologyLinearEquiv`). The
first morphism is the image of the second under the localization functor. -/
theorem derivedHomHomologyLinearEquiv_Q_obj_apply (K L : CochainComplex C ℤ) [K.IsKProjective]
    (n : ℤ) (z : (homologyFunctor (ModuleCat.{v} R) n).obj
      (((derivedHom R C).obj (op (Q.obj K))).obj (Q.obj L))) :
    derivedHomHomologyLinearEquiv R (Q.obj K) (Q.obj L) n z =
      (quotientCompQhIso C).inv.app K ≫
        Qh.map (linearHomComplexHomologyLinearEquiv R K L n
          (((homologyFunctorFactors (ModuleCat.{v} R) n).hom.app _).hom
            (((homologyFunctor _ n).map (derivedHomQObjIsoOfIsKProjective R K L).hom).hom z))) ≫
          (quotientCompQhIso C).hom.app (L⟦n⟧) ≫ (Q.commShiftIso n).hom.app L := by
  let X := (HomotopyCategory.quotient C _).obj K
  let Y := (HomotopyCategory.quotient C _).obj L
  let M := CochainComplex.linearHomComplex R K L
  let H := homologyFunctor (ModuleCat.{v} R) n
  let α : Qh.obj X ⟶ Q.obj K := (quotientCompQhIso C).hom.app K
  let β : Q.obj L ⟶ Qh.obj Y := (quotientCompQhIso C).inv.app L
  let β' : Qh.obj Y ⟶ Q.obj L := (quotientCompQhIso C).hom.app L
  -- The first two isomorphisms in the definition of the comparison replace `K` and `L` by their
  -- classes `X` and `Y` in the homotopy category.
  let a := ((derivedHom R C).map α.op).app (Q.obj L)
  let b := ((derivedHom R C).obj (op (Qh.obj X))).map β
  -- The other isomorphisms are the comparisons with the K-injective replacements, whose source and
  -- target are written here as images of complexes.
  let I := ((kInjectiveReplacement C).obj (Qh.obj Y)).as
  let T := Qh.obj ((HomotopyCategory.quotient _ _).obj (CochainComplex.linearHomComplex R K I))
  let c : ((derivedHom R C).obj (op (Qh.obj X))).obj (Qh.obj Y) ⟶ T :=
    derivedHomPrecompUnit R X (Qh.obj Y)
  let d : Qh.obj ((HomotopyCategory.quotient _ _).obj M) ⟶ T := linearHomComplexPostcompUnit R X Y
  have : IsIso d := isIso_linearHomComplexPostcompUnit R K L
  let m := (quotientCompQhIso (ModuleCat.{v} R)).hom.app M
  let z' := (H.map b).hom ((H.map a).hom z)
  let w := (H.map (inv d)).hom ((H.map c).hom z')
  have hz : derivedHomHomologyLinearEquiv R _ _ n z' =
      (α ≫ derivedHomHomologyLinearEquiv R _ _ n z) ≫ β⟦n⟧' :=
    (derivedHomHomologyLinearEquiv_naturality_right R _ β n _).trans
      (congrArg (· ≫ _) (derivedHomHomologyLinearEquiv_naturality_left R α _ n z))
  have hd : H.map (inv d) ≫ H.map d = 𝟙 _ := IsIso.inv_hom_id_map d H
  have hw : (H.map c).hom z' = (H.map d).hom w :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hd) _).symm
  have hiso : (H.map (derivedHomQObjIsoOfIsKProjective R K L).hom).hom z = (H.map m).hom w := by
    -- This is the definition of the comparison as a composite of five isomorphisms.
    have h : (derivedHomQObjIsoOfIsKProjective R K L).hom = a ≫ b ≫ c ≫ inv d ≫ m := (rfl)
    simp only [h, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, w, z']
  have key := hz.symm.trans (derivedHomHomologyLinearEquiv_Qh_obj_apply R K L n z' w hw)
  have hβ : β⟦n⟧' ≫ β'⟦n⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hs := NatTrans.shift_app_comm (quotientCompQhIso C).hom n L
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at hs
  rw [homologyQhIso_hom_app, ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [hiso, ← hs, ← Iso.app_inv, Iso.eq_inv_comp]
  simpa only [Category.assoc, hβ, Category.comp_id, α, β', Iso.app_hom, Functor.comp_obj] using
    congrArg (· ≫ β'⟦n⟧') key

end IsKProjective

end TauCeti
