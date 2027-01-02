/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Finite
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.EvenDescent

/-!
# Quaternionic structures on pure actions of odd weight

The generator `j` of the real Weil group acts on a representation of weight `n` by a
conjugate-linear operator whose square is `(-1) ^ n`. Conversely, by `weightActionEquiv`, every
such operator extends to a unique action of weight `n`. For any real `c` with `(-1) ^ n = c`,
`WeightRep.conjLinearSpaceEquivalence` packages both constructions as an equivalence between
`WeightRep n` and `TauCeti.ConjLinearSpace c`. Its functors
`WeightRep.toConjLinearSpaceFunctor` and `WeightRep.ofConjLinearSpaceFunctor` keep the complex
space and the underlying linear maps, and its unit and counit are identity maps on vectors.

For odd `n` the square is minus the identity, so the operator is a quaternionic structure.
Composing with `TauCeti.QuaternionicSpace.moduleEquivalence` gives
`WeightRep.hamiltonModuleEquivalence`: in odd weight a representation is the same as a left
module over the Hamilton quaternions, on which `j` acts by the second quaternion generator. On
finite-dimensional objects, `WeightRep.fgHamiltonModuleEquivalence` identifies them with finite
Hamilton modules. This is the odd counterpart of the real descent `WeightRep.evenDescent` in
even weight.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510.
* The Hamilton module correspondence is `TauCeti.QuaternionicSpace.moduleEquivalence` and its
  finite form `TauCeti.QuaternionicSpace.fgModuleEquivalence`.
-/

public noncomputable section

open CategoryTheory Quaternion

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal

namespace WeightRep

variable {n : ℤ} {c : ℝ}

/-- When `(-1) ^ n = c`, the action of `j` on a weight `n` action is a conjugate-linear operator
of square `c` on the original space. -/
-- The carrier and operator must reduce to those of X for the equivariance criterion.
abbrev toConjLinearSpace (X : WeightRep.{u} n) (hc : (-1 : ℝ) ^ n = c) :
    ConjLinearSpace.{u} c where
  space := X.space
  j :=
    { toFun := X.action.val j
      map_add' := map_add _
      map_smul' := fun z x ↦ by
        simpa only [weightActionEquiv_apply] using
          (weightActionEquiv X.space n X.action).val.map_smulₛₗ z x }
  j_sq x := by
    have h := (weightActionEquiv X.space n X.action).property x
    rw [weightActionEquiv_apply, weightActionEquiv_apply] at h
    rw [LinearMap.coe_mk, AddHom.coe_mk, h, ← hc, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one]

/-- The conjugate-linear space of a weight action keeps the complex space. -/
@[simp] theorem toConjLinearSpace_space (X : WeightRep.{u} n) (hc : (-1 : ℝ) ^ n = c) :
    (X.toConjLinearSpace hc).space = X.space := (rfl)

/-- The conjugate-linear operator of a weight action is the action of `j`. -/
@[simp] theorem toConjLinearSpace_j (X : WeightRep.{u} n) (hc : (-1 : ℝ) ^ n = c)
    (x : X.space) : (X.toConjLinearSpace hc).j x = X.action.val j x := (rfl)

/-- When `(-1) ^ n = c`, the action of weight `n` extending a conjugate-linear operator of
square `c`: by `weightActionEquiv` it is the unique one acting at `j` by the operator. -/
-- The carrier must reduce to Y.space in the formula for the action.
abbrev ofConjLinearSpace (Y : ConjLinearSpace.{u} c) (hc : (-1 : ℝ) ^ n = c) :
    WeightRep.{u} n where
  space := Y.space
  action := (weightActionEquiv Y.space n).symm
    ⟨Y.j, fun x ↦ by
      rw [Y.j_sq, (by rw [← hc, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one] :
        ((c : ℝ) : ℂ) = (-1 : ℂ) ^ n)]⟩

/-- The action extending a conjugate-linear operator keeps the complex space. -/
@[simp] theorem ofConjLinearSpace_space (Y : ConjLinearSpace.{u} c) (hc : (-1 : ℝ) ^ n = c) :
    (ofConjLinearSpace Y hc).space = Y.space := (rfl)

variable (hc : (-1 : ℝ) ^ n = c)

/-- Evaluation at `j` keeps the complex space and the linear maps. -/
-- An abbreviation lets statements about its maps see the carriers of its objects.
abbrev toConjLinearSpaceFunctor : WeightRep.{u} n ⥤ ConjLinearSpace.{u} c where
  obj X := X.toConjLinearSpace hc
  map f := ConjLinearSpace.homMk (ModuleCat.ofHom f.hom.hom) (f.hom.comm j)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Evaluation at `j` sends an action to the action of `j` on its space. -/
@[simp] theorem toConjLinearSpaceFunctor_obj (X : WeightRep.{u} n) :
    (toConjLinearSpaceFunctor hc).obj X = X.toConjLinearSpace hc := (rfl)

/-- Evaluation at `j` keeps the underlying linear map. -/
-- Not a simp lemma: simp proves it with ConjLinearSpace.hom_homMk.
theorem toConjLinearSpaceFunctor_map_hom {X Y : WeightRep.{u} n} (f : X ⟶ Y) :
    ConjLinearSpace.hom ((toConjLinearSpaceFunctor hc).map f) = ModuleCat.ofHom f.hom.hom :=
  ConjLinearSpace.hom_homMk _ _

/-- Extending a conjugate-linear operator keeps the complex space and the linear maps. -/
-- An abbreviation lets statements about its maps see the carriers of its objects.
abbrev ofConjLinearSpaceFunctor : ConjLinearSpace.{u} c ⥤ WeightRep.{u} n where
  obj Y := ofConjLinearSpace Y hc
  map {Y Y'} f := InducedCategory.homMk (EquivariantModuleCat.homMk (ConjLinearSpace.hom f).hom
    (((ofConjLinearSpace Y hc).action.equivariant_iff_map_j
      (ofConjLinearSpace Y' hc).action _).mpr fun x ↦ by
        rw [weightActionEquiv_symm_j, weightActionEquiv_symm_j]
        exact ConjLinearSpace.comm f x))

/-- The extension functor sends an operator to the action extending it. -/
@[simp] theorem ofConjLinearSpaceFunctor_obj (Y : ConjLinearSpace.{u} c) :
    (ofConjLinearSpaceFunctor (n := n) hc).obj Y = ofConjLinearSpace Y hc := (rfl)

/-- The extension functor keeps the underlying linear map. -/
-- Not a simp lemma: simp proves it with InducedCategory.homMk_hom.
theorem ofConjLinearSpaceFunctor_map_hom_hom {Y Y' : ConjLinearSpace.{u} c}
    (f : Y ⟶ Y') :
    ((ofConjLinearSpaceFunctor (n := n) hc).map f).hom.hom = (ConjLinearSpace.hom f).hom :=
  (rfl)

/-- The identity of each space intertwines an action with the extension of its operator at
`j`. -/
def conjLinearSpaceUnitIso :
    𝟭 (WeightRep.{u} n) ≅ toConjLinearSpaceFunctor hc ⋙ ofConjLinearSpaceFunctor hc :=
  NatIso.ofComponents (fun X ↦ InducedCategory.isoMk (F := toEquivariant (n := n))
      (EquivariantModuleCat.isoMk (LinearEquiv.refl ℂ _)
        ((X.action.equivariant_iff_map_j (ofConjLinearSpace (X.toConjLinearSpace hc) hc).action
          LinearMap.id).mpr fun x ↦
            (weightActionEquiv_symm_j (n := n) ⟨(X.toConjLinearSpace hc).j, _⟩ x).symm)))
    fun _ ↦ InducedCategory.hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext fun _ ↦ by
      simp))

/-- The unit is the identity on vectors. -/
@[simp] theorem conjLinearSpaceUnitIso_hom_app_hom_hom (X : WeightRep.{u} n) :
    ((conjLinearSpaceUnitIso hc).hom.app X).hom.hom = LinearMap.id := by
  simp [conjLinearSpaceUnitIso]

/-- The inverse of the unit is the identity on vectors. -/
@[simp] theorem conjLinearSpaceUnitIso_inv_app_hom_hom (X : WeightRep.{u} n) :
    ((conjLinearSpaceUnitIso hc).inv.app X).hom.hom = LinearMap.id := by
  simp [conjLinearSpaceUnitIso]

/-- The identity of each space compares the operator at `j` of an extended action with the
original operator. -/
def conjLinearSpaceCounitIso :
    ofConjLinearSpaceFunctor hc ⋙ toConjLinearSpaceFunctor hc ≅ 𝟭 (ConjLinearSpace.{u} c) :=
  NatIso.ofComponents
    (fun Y ↦ ConjLinearSpace.isoMk (Iso.refl Y.space) fun x ↦ weightActionEquiv_symm_j _ x)
    fun _ ↦ by
      ext x
      simp

/-- The counit is the identity on vectors. -/
@[simp] theorem conjLinearSpaceCounitIso_hom_app_hom (Y : ConjLinearSpace.{u} c) :
    ConjLinearSpace.hom ((conjLinearSpaceCounitIso (n := n) hc).hom.app Y) = 𝟙 Y.space := by
  simp [conjLinearSpaceCounitIso]

/-- The inverse of the counit is the identity on vectors. -/
@[simp] theorem conjLinearSpaceCounitIso_inv_app_hom (Y : ConjLinearSpace.{u} c) :
    ConjLinearSpace.hom ((conjLinearSpaceCounitIso (n := n) hc).inv.app Y) = 𝟙 Y.space := by
  have h := congrArg ConjLinearSpace.hom ((conjLinearSpaceCounitIso (n := n) hc).hom_inv_id_app Y)
  rw [ConjLinearSpace.hom_comp, conjLinearSpaceCounitIso_hom_app_hom] at h
  simpa using h

/-- When `(-1) ^ n = c`, evaluation at `j` is an equivalence between pure actions of weight `n`
and complex spaces with a conjugate-linear operator of square `c`. Both functors keep the complex
space and the underlying linear maps, and the unit and counit are identity maps on vectors. -/
-- The unit and counit comparison lemmas below need the functor projections to compute when
-- their types are checked.
@[expose] def conjLinearSpaceEquivalence : WeightRep.{u} n ≌ ConjLinearSpace.{u} c where
  functor := toConjLinearSpaceFunctor hc
  inverse := ofConjLinearSpaceFunctor hc
  unitIso := conjLinearSpaceUnitIso hc
  counitIso := conjLinearSpaceCounitIso hc
  functor_unitIso_comp _ := by
    ext x
    simp

/-- The forward functor is evaluation at `j`. -/
@[simp] theorem conjLinearSpaceEquivalence_functor :
    (conjLinearSpaceEquivalence.{u} hc).functor = toConjLinearSpaceFunctor hc := (rfl)

/-- The inverse functor extends a conjugate-linear operator to an action of weight `n`. -/
@[simp] theorem conjLinearSpaceEquivalence_inverse :
    (conjLinearSpaceEquivalence.{u} hc).inverse = ofConjLinearSpaceFunctor hc := (rfl)

/-- The unit is the identity of the underlying spaces. -/
@[simp] theorem conjLinearSpaceEquivalence_unitIso :
    (conjLinearSpaceEquivalence.{u} hc).unitIso = conjLinearSpaceUnitIso hc := (rfl)

/-- The counit is the identity of the underlying spaces. -/
@[simp] theorem conjLinearSpaceEquivalence_counitIso :
    (conjLinearSpaceEquivalence.{u} hc).counitIso = conjLinearSpaceCounitIso hc := (rfl)

/-- The finite conjugate-linear spaces are those whose extended action is finite-dimensional. -/
theorem isFG_inverseImage_conjLinearSpaceEquivalence_inverse :
    (isFG.{u} n).inverseImage (conjLinearSpaceEquivalence hc).inverse =
      ConjLinearSpace.isFG.{u} c := by
  funext Y
  rw [conjLinearSpaceEquivalence_inverse]
  rw [ObjectProperty.prop_inverseImage_iff, isFG_iff, ConjLinearSpace.isFG_iff]

variable (hn : Odd n)

/-- In odd weight, left modules over the Hamilton quaternions are equivalent to pure actions
of the real Weil group: restrict the scalars to `ℂ` and let `j` act by the second quaternion
generator. -/
def hamiltonModuleEquivalence : ModuleCat.{u} ℍ ≌ WeightRep.{u} n :=
  QuaternionicSpace.moduleEquivalence.trans (conjLinearSpaceEquivalence hn.neg_one_zpow).symm

/-- The full equivalence, including unit and counit, is the Hamilton module correspondence
followed by the inverse of evaluation at `j`. -/
-- Use this expansion explicitly. The functors have their own simplification rules.
theorem hamiltonModuleEquivalence_def :
    hamiltonModuleEquivalence.{u} hn =
      QuaternionicSpace.moduleEquivalence.trans
        (conjLinearSpaceEquivalence hn.neg_one_zpow).symm := (rfl)

/-- The forward functor restricts scalars to `ℂ` and extends the action of the second
quaternion generator to an action of weight `n`. -/
@[simp] theorem hamiltonModuleEquivalence_functor :
    (hamiltonModuleEquivalence.{u} hn).functor =
      restrictHamilton ⋙ ofConjLinearSpaceFunctor hn.neg_one_zpow := by
  rw [hamiltonModuleEquivalence_def, Equivalence.trans_functor, Equivalence.symm_functor,
    QuaternionicSpace.moduleEquivalence_functor, conjLinearSpaceEquivalence_inverse]

/-- The inverse functor evaluates at `j` and passes to the Hamilton module of the resulting
quaternionic structure. -/
@[simp] theorem hamiltonModuleEquivalence_inverse :
    (hamiltonModuleEquivalence.{u} hn).inverse =
      toConjLinearSpaceFunctor hn.neg_one_zpow ⋙ QuaternionicSpace.moduleEquivalence.inverse :=
  (rfl)

/-- In odd weight, finite left Hamilton modules are equivalent to pure actions of the real Weil
group on finite-dimensional complex vector spaces. -/
def fgHamiltonModuleEquivalence :
    FGModuleCat.{u} ℍ ≌ (isFG.{u} n).FullSubcategory :=
  QuaternionicSpace.fgModuleEquivalence.trans
    ((conjLinearSpaceEquivalence hn.neg_one_zpow).symm.congrFullSubcategory
      (isFG_inverseImage_conjLinearSpaceEquivalence_inverse hn.neg_one_zpow))

/-- The finite equivalence, including unit and counit, restricts the finite Hamilton module
correspondence and the inverse of evaluation at `j`. -/
-- Use this expansion explicitly. The functors have their own simplification rules.
theorem fgHamiltonModuleEquivalence_def :
    fgHamiltonModuleEquivalence.{u} hn =
      QuaternionicSpace.fgModuleEquivalence.trans
        ((conjLinearSpaceEquivalence hn.neg_one_zpow).symm.congrFullSubcategory
          (isFG_inverseImage_conjLinearSpaceEquivalence_inverse hn.neg_one_zpow)) := (rfl)

/-- Forgetting finiteness after the finite equivalence gives the unrestricted equivalence,
on objects and on maps. -/
@[simp] theorem fgHamiltonModuleEquivalence_functor_comp_ι :
    (fgHamiltonModuleEquivalence.{u} hn).functor ⋙ (isFG n).ι =
      (ModuleCat.isFG ℍ).ι ⋙ (hamiltonModuleEquivalence hn).functor := by
  rw [hamiltonModuleEquivalence_functor, ← Functor.assoc,
    ← QuaternionicSpace.fgModuleEquivalence_functor_comp_ι, Functor.assoc]
  -- The inclusion after the lift in congrFullSubcategory is the defining composite.
  rfl

/-- Forgetting finiteness after the finite inverse gives the unrestricted inverse, on objects
and on maps. -/
@[simp] theorem fgHamiltonModuleEquivalence_inverse_comp_ι :
    (fgHamiltonModuleEquivalence.{u} hn).inverse ⋙ (ModuleCat.isFG ℍ).ι =
      (isFG n).ι ⋙ (hamiltonModuleEquivalence hn).inverse := by
  rw [fgHamiltonModuleEquivalence_def, hamiltonModuleEquivalence_inverse,
    Equivalence.trans_inverse, Functor.assoc, QuaternionicSpace.fgModuleEquivalence_inverse_comp_ι,
    ← Functor.assoc, ← Functor.assoc]
  -- The inclusion after the lift in congrFullSubcategory is the defining composite.
  rfl

end WeightRep

end TauCeti.ClassFieldTheory.WeilGroupReal
