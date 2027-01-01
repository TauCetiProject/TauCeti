/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Finite
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.EvenDescent
-- The forgetful functor of the coalgebra category returns the map given to ConjLinearSpace.homMk.
-- No public lemma states this, so the proof of it below unfolds homMk.
import all TauCeti.Algebra.Category.ModuleCat.ConjLinearSpace

/-!
# Hamilton modules from odd actions of the real Weil group

The generator `j` acts on a semilinear representation of weight `n` by a conjugate-linear map
with square `(-1) ^ n`. For odd `n` this map and the complex scalars make the space a left
module over the Hamilton quaternions.

* `WeightRep.toConjLinearSpaceFunctor` evaluates an action at `j`. For every weight `n` and
  every real `c` equal to `(-1) ^ n`, it is an equivalence with the complex spaces of any
  dimension that have a conjugate-linear operator of square `c`.
* `WeightRep.toQuaternionicSpaceFunctor` is the case of odd `n` and `c = -1`.
* `WeightRep.oddHamiltonEquivalence` is the equivalence with left Hamilton modules. The
  identification `WeightRep.toHamilton` of vectors describes it on objects, by
  `WeightRep.smul_toHamilton`, and on maps, by `WeightRep.oddHamiltonFunctor_map_toHamilton`.
* `WeightRep.fgOddHamiltonEquivalence` restricts it to finite-dimensional spaces and
  finitely generated modules.

The case of even weight is `WeightRep.evenDescent`.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* The Hamilton action is `TauCeti.QuaternionicSpace.toHamiltonFunctor`.
* The finite restriction and its comparison lemmas follow
  `TauCeti.QuaternionicSpace.fgModuleEquivalence`.
-/

public noncomputable section

open CategoryTheory Quaternion

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep

section Evaluation

variable {n : ℤ} {c : ℝ} (hc : (c : ℂ) = (-1 : ℂ) ^ n)

/-- The action of `j` is a conjugate-linear operator of square `(-1) ^ n` on the original
space. -/
-- The carrier must reduce to X.space in the formula for the operator.
abbrev toConjLinearSpace (X : WeightRep.{u} n) (hc : (c : ℂ) = (-1 : ℂ) ^ n) :
    ConjLinearSpace.{u} c where
  space := X.space
  j := (weightActionEquiv X.space n X.action).val
  j_sq x := by
    rw [hc]
    exact (weightActionEquiv X.space n X.action).property x

/-- Evaluation at `j` preserves the complex space. -/
@[simp] theorem toConjLinearSpace_space (X : WeightRep.{u} n) :
    (X.toConjLinearSpace hc).space = X.space := (rfl)

/-- The operator on the associated space is the action of the generator. -/
-- Not a simp lemma, because simp proves it from weightActionEquiv_apply.
theorem toConjLinearSpace_j (X : WeightRep.{u} n) (x : X.space) :
    (X.toConjLinearSpace hc).j x = X.action.val j x :=
  weightActionEquiv_apply X.action x

/-- Forgetting the action on a representation is faithful. -/
private theorem forget_action_faithful :
    (inducedFunctor (toEquivariant (n := n)) ⋙ EquivariantModuleCat.forget ℂ WeilGroupReal :
      WeightRep.{u} n ⥤ ModuleCat.{u} ℂ).Faithful :=
  ⟨fun {_ _} _ _ h ↦
    InducedCategory.hom_ext ((EquivariantModuleCat.forget ℂ WeilGroupReal).map_injective h)⟩

/-- Forgetting the conjugate-linear operator is faithful. -/
private theorem forget_operator_faithful :
    (inducedFunctor (ConjLinearSpace.toCoalgebra (c := c)) ⋙ Endofunctor.Coalgebra.forget _ :
      ConjLinearSpace.{u} c ⥤ ModuleCat.{u} ℂ).Faithful :=
  ⟨fun {_ _} _ _ h ↦
    InducedCategory.hom_ext ((Endofunctor.Coalgebra.forget _).map_injective h)⟩

/-- The linear map of an equivariant map intertwines the operators of the associated spaces. -/
private theorem ofHom_toConjLinearSpace_j {X Y : WeightRep.{u} n} (f : X ⟶ Y) (x : X.space) :
    (ModuleCat.ofHom f.hom.hom : X.space ⟶ Y.space) ((X.toConjLinearSpace hc).j x) =
      (Y.toConjLinearSpace hc).j ((ModuleCat.ofHom f.hom.hom : X.space ⟶ Y.space) x) := by
  simpa only [weightActionEquiv_apply] using! f.hom.comm j x

/-- Evaluation at `j` preserves the complex space and the linear maps. -/
-- Exposed, because the value formulas use that the object at X is X.toConjLinearSpace hc.
-- The explicit form passes the faithfulness of the functor that forgets the operator.
@[expose] def toConjLinearSpaceFunctor (hc : (c : ℂ) = (-1 : ℂ) ^ n) :
    WeightRep.{u} n ⥤ ConjLinearSpace.{u} c :=
  @Functor.Faithful.div _ _ _ _ _ _
    (inducedFunctor (toEquivariant (n := n)) ⋙ EquivariantModuleCat.forget ℂ WeilGroupReal)
    (inducedFunctor (ConjLinearSpace.toCoalgebra (c := c)) ⋙ Endofunctor.Coalgebra.forget _)
    (by exact forget_operator_faithful)
    (fun X ↦ X.toConjLinearSpace hc)
    (fun X ↦ congrArg Endofunctor.Coalgebra.V (X.toConjLinearSpace hc).toCoalgebra_def)
    (fun {X Y} f ↦ ConjLinearSpace.homMk (X := X.toConjLinearSpace hc)
      (Y := Y.toConjLinearSpace hc) (ModuleCat.ofHom f.hom.hom)
        (by exact ofHom_toConjLinearSpace_j hc f))
    -- Both functors return the linear map of f. This unfolds ConjLinearSpace.homMk.
    (fun {_ _ _} ↦ by exact HEq.rfl)

/-- The functor equips each space with the action of `j`. -/
@[simp] theorem toConjLinearSpaceFunctor_obj (X : WeightRep.{u} n) :
    (toConjLinearSpaceFunctor hc).obj X = X.toConjLinearSpace hc := (rfl)

/-- Evaluation at `j` preserves the underlying linear map. -/
@[simp] theorem hom_toConjLinearSpaceFunctor_map {X Y : WeightRep.{u} n} (f : X ⟶ Y) :
    ConjLinearSpace.hom ((toConjLinearSpaceFunctor hc).map f) = ModuleCat.ofHom f.hom.hom :=
  ConjLinearSpace.hom_homMk (X := X.toConjLinearSpace hc) (Y := Y.toConjLinearSpace hc) _
    (ofHom_toConjLinearSpace_j hc f)

/-- An equivariant map is determined by its linear map, which evaluation at `j` preserves. -/
instance : (toConjLinearSpaceFunctor.{u} hc).Faithful := by
  exact @Functor.Faithful.div_faithful _ _ _ _ _ _ _ forget_action_faithful _
    forget_operator_faithful _ _ _ _

/-- Every conjugate-linear operator of square `(-1) ^ n` extends to an action of weight `n`,
and its intertwiners are equivariant. -/
instance : (toConjLinearSpaceFunctor.{u} hc).IsEquivalence where
  full := ⟨fun {X Y} f ↦ ⟨InducedCategory.homMk (F := toEquivariant (n := n))
    (EquivariantModuleCat.homMk (ConjLinearSpace.hom f).hom
      ((X.action.equivariant_iff_map_j Y.action _).mpr fun x ↦ by
        have h := ConjLinearSpace.comm (X := X.toConjLinearSpace hc)
          (Y := Y.toConjLinearSpace hc) f x
        rw [toConjLinearSpace_j, toConjLinearSpace_j] at h
        exact h)),
    ConjLinearSpace.hom_ext (hom_toConjLinearSpaceFunctor_map hc _)⟩⟩
  essSurj := ⟨fun V ↦ by
    let J : { J : V.space →ₗ⋆[ℂ] V.space // ∀ x, J (J x) = (-1 : ℂ) ^ n • x } :=
      ⟨V.j, fun x ↦ by rw [V.j_sq, hc]⟩
    let X : WeightRep n := ⟨V.space, (weightActionEquiv V.space n).symm J⟩
    refine ⟨X, ⟨ConjLinearSpace.isoMk (X := X.toConjLinearSpace hc) (Iso.refl V.space) ?_⟩⟩
    intro x
    exact (toConjLinearSpace_j hc X x).trans (weightActionEquiv_symm_j J x)⟩

end Evaluation

variable {n : ℤ} (hn : Odd n)

/-- The square of `j` in odd weight, as a real parameter. -/
private theorem ofReal_neg_one_eq_zpow (hn : Odd n) : ((-1 : ℝ) : ℂ) = (-1 : ℂ) ^ n := by
  rw [hn.neg_one_zpow, Complex.ofReal_neg, Complex.ofReal_one]

/-- For odd weight, evaluation at `j` gives a quaternionic structure on the original space. -/
-- An abbreviation, so that the lemmas and the equivalence of toConjLinearSpaceFunctor apply.
abbrev toQuaternionicSpaceFunctor (hn : Odd n) : WeightRep.{u} n ⥤ QuaternionicSpace.{u} :=
  toConjLinearSpaceFunctor (by exact ofReal_neg_one_eq_zpow hn)

/-- The left Hamilton module of a semilinear representation of odd weight. Complex scalars
act as before and the second quaternion generator acts as `j`. -/
def oddHamiltonFunctor (hn : Odd n) : WeightRep.{u} n ⥤ ModuleCat.{u} ℍ :=
  toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor

/-- The functor evaluates at `j` and then extends the operator to a Hamilton action. -/
theorem oddHamiltonFunctor_def :
    oddHamiltonFunctor.{u} hn =
      toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor := (rfl)

/-- Identify the vectors of an odd representation with those of its Hamilton module. -/
def toHamilton (X : WeightRep.{u} n) (hn : Odd n) :
    X.space ≃+ (oddHamiltonFunctor hn).obj X :=
  ((toQuaternionicSpaceFunctor hn).obj X).toHamilton

/-- A quaternion `a + b * j` with complex `a` and `b` acts by `x ↦ a • x + b • (j x)`. -/
theorem smul_toHamilton (X : WeightRep.{u} n) (q : ℍ) (x : X.space) :
    q • X.toHamilton hn x =
      X.toHamilton hn ((⟨q.re, q.imI⟩ : ℂ) • x + (⟨q.imJ, q.imK⟩ : ℂ) • X.action.val j x) := by
  have h := QuaternionicSpace.smul_toHamilton
    (X.toConjLinearSpace (ofReal_neg_one_eq_zpow hn)) q x
  rw [toConjLinearSpace_j] at h
  exact h

/-- An equivariant map and the associated Hamilton-linear map have the same values. -/
@[simp] theorem oddHamiltonFunctor_map_toHamilton {X Y : WeightRep.{u} n} (f : X ⟶ Y)
    (x : X.space) :
    (oddHamiltonFunctor hn).map f (X.toHamilton hn x) = Y.toHamilton hn (f.hom.hom x) := by
  have h := QuaternionicSpace.toHamiltonFunctor_map_toHamilton
    ((toQuaternionicSpaceFunctor hn).map f) x
  rw [hom_toConjLinearSpaceFunctor_map] at h
  exact h

/-- The Hamilton module of a representation of odd weight determines the representation. -/
instance : (oddHamiltonFunctor.{u} hn).IsEquivalence :=
  inferInstanceAs
    (toQuaternionicSpaceFunctor hn ⋙ QuaternionicSpace.toHamiltonFunctor).IsEquivalence

/-- In odd weight, semilinear representations of any dimension are left Hamilton modules. -/
def oddHamiltonEquivalence (hn : Odd n) : WeightRep.{u} n ≌ ModuleCat.{u} ℍ :=
  (oddHamiltonFunctor hn).asEquivalence

/-- The forward functor of the equivalence is the Hamilton module of the action. -/
@[simp] theorem oddHamiltonEquivalence_functor :
    (oddHamiltonEquivalence.{u} hn).functor = oddHamiltonFunctor hn := (rfl)

/-- The Hamilton module is finitely generated exactly when the space is finite-dimensional. -/
@[simp] theorem finite_oddHamiltonFunctor_obj_iff (X : WeightRep.{u} n) :
    Module.Finite ℍ ((oddHamiltonFunctor hn).obj X) ↔ Module.Finite ℂ X.space :=
  QuaternionicSpace.finite_toHamiltonModule_iff ((toQuaternionicSpaceFunctor hn).obj X)

/-- The finitely generated Hamilton modules pull back to the finite-dimensional actions. -/
-- Keep this for explicit restriction. Simp already rewrites oddHamiltonEquivalence.functor.
theorem isFG_inverseImage_oddHamiltonEquivalence :
    (ModuleCat.isFG ℍ).inverseImage (oddHamiltonEquivalence.{u} hn).functor = isFG n := by
  ext X
  rw [ObjectProperty.prop_inverseImage_iff, oddHamiltonEquivalence_functor,
    ModuleCat.isFG_iff, isFG_iff, finite_oddHamiltonFunctor_obj_iff]

/-- In odd weight, semilinear representations on finite-dimensional complex spaces are
finitely generated left Hamilton modules. -/
def fgOddHamiltonEquivalence (hn : Odd n) :
    (isFG.{u} n).FullSubcategory ≌ FGModuleCat.{u} ℍ :=
  (oddHamiltonEquivalence hn).congrFullSubcategory (isFG_inverseImage_oddHamiltonEquivalence hn)

/-- The equivalence, including its unit and counit, is the full subcategory restriction. -/
theorem fgOddHamiltonEquivalence_def :
    fgOddHamiltonEquivalence.{u} hn =
      (oddHamiltonEquivalence hn).congrFullSubcategory
        (isFG_inverseImage_oddHamiltonEquivalence hn) := (rfl)

/-- Forgetting finiteness after the forward functor gives the Hamilton module of the action,
on objects and on maps. -/
@[simp] theorem fgOddHamiltonEquivalence_functor_comp_ι :
    (fgOddHamiltonEquivalence.{u} hn).functor ⋙ (ModuleCat.isFG ℍ).ι =
      (isFG n).ι ⋙ oddHamiltonFunctor hn := (rfl)

/-- Forgetting finiteness after the inverse functor gives the unrestricted inverse,
on objects and on maps. -/
@[simp] theorem fgOddHamiltonEquivalence_inverse_comp_ι :
    (fgOddHamiltonEquivalence.{u} hn).inverse ⋙ (isFG n).ι =
      (ModuleCat.isFG ℍ).ι ⋙ (oddHamiltonEquivalence hn).inverse := (rfl)

end TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep
