/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Basic
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Difference modules as modules over skew Laurent operators

For a commutative ring with automorphism `σ`, a difference module with semilinear
operator `Φ` has a left action of `R[Φ, Φ⁻¹; σ]`. The monomial with coefficient `a`
and exponent `j` acts by the `j`-th power of the operator followed by scaling by `a`.
Conversely, restriction to the coefficients recovers the underlying module and the
action of the shift unit recovers the semilinear equivalence.

The first step, `TauCeti.FrobeniusModuleCat.equivariantEquivalence`, identifies difference
modules with equivariant modules for the infinite cyclic group. The comparison in each direction
is the identity on underlying modules. The second step uses
`TauCeti.EquivariantModuleCat.adjunctionModuleSkewMonoidAlgebra`.
Restricting the skew Laurent module back to the
coefficients gives `TauCeti.FrobeniusModuleCat.skewLaurentRestrictScalarsIso`, an isomorphism of
`R`-modules with the underlying module, natural in the difference module.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, §2.1.1.
-/

public noncomputable section

open CategoryTheory Multiplicative SkewMonoidAlgebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : R →+* R)
local notation "Operators" => SkewMonoidAlgebra R (Multiplicative ℤ)

-- Addition in AddAut is composition, so integer multiples act by iterates.
@[instance_reducible]
private def operatorAction (M : Diff) : DistribMulAction (Multiplicative ℤ) M.carrier where
  smul j x := (j.toAdd • M.frobeniusEquiv.toAddEquiv) x
  one_smul x := by
    -- Unfold the action field to use the additive group laws on automorphisms.
    change ((1 : Multiplicative ℤ).toAdd • M.frobeniusEquiv.toAddEquiv) x = x
    rw [toAdd_one, zero_zsmul, AddAut.zero_apply]
  mul_smul j k x := by
    -- The product of exponents becomes their sum in the action field.
    change ((j * k).toAdd • M.frobeniusEquiv.toAddEquiv) x =
      (j.toAdd • M.frobeniusEquiv.toAddEquiv) ((k.toAdd • M.frobeniusEquiv.toAddEquiv) x)
    rw [toAdd_mul, add_zsmul, AddAut.add_apply]
  smul_add _ _ _ := map_add _ _ _
  smul_zero _ := map_zero _

private theorem operatorAction_apply (M : Diff) (j : Multiplicative ℤ) (x : M.carrier) :
    letI := operatorAction M
    j • x = (j.toAdd • M.frobeniusEquiv.toAddEquiv) x := rfl

private theorem operatorAction_generator (M : Diff) (x : M.carrier) :
    letI := operatorAction M
    ofAdd (1 : ℤ) • x = M.frobenius x := by
  let := operatorAction M
  rw [operatorAction_apply M, toAdd_ofAdd, one_zsmul]
  exact M.frobeniusEquiv_apply x

private theorem toEquivariant_smul_distrib (M : Diff) :
    letI := operatorAction M
    SMulDistribClass (Multiplicative ℤ) R M.carrier := by
  let := operatorAction M
  refine ⟨fun j a x ↦ ?_⟩
  have h (p : R × M.carrier) :
      (ofAdd (1 : ℤ) • p).1 • (ofAdd (1 : ℤ) • p).2 =
        ofAdd (1 : ℤ) • (p.1 • p.2) := by
    -- The generator acts diagonally on the pair of a coefficient and a vector.
    simp only [Prod.smul_fst, Prod.smul_snd, operatorAction_generator, LinearMap.map_smulₛₗ,
      RingHom.coe_coe, MulSemiringAction.toRingEquiv_apply_apply]
  have hj := apply_smul_of_apply_ofAdd_one_smul (f := fun p : R × M.carrier ↦ p.1 • p.2) h j (a, x)
  simpa only [Prod.smul_fst, Prod.smul_snd] using hj.symm

private def equivariantObj (M : Diff) : EquivariantModuleCat.{u} R (Multiplicative ℤ) :=
  letI := operatorAction M
  letI := toEquivariant_smul_distrib M
  EquivariantModuleCat.of R (Multiplicative ℤ) M.carrier

private theorem equivariantObj_generator (M : Diff) (x : equivariantObj M) :
    ofAdd (1 : ℤ) • x = M.frobenius x :=
  operatorAction_generator M x

private abbrev toEquivariant : Diff ⥤ EquivariantModuleCat.{u} R (Multiplicative ℤ) where
  obj := equivariantObj
  map {M N} f := EquivariantModuleCat.homMk f.hom.f.hom fun j x ↦ by
    let underlying : equivariantObj M → equivariantObj N := f.hom.f.hom
    have h (m : equivariantObj M) :
        underlying (ofAdd (1 : ℤ) • m) = ofAdd (1 : ℤ) • underlying m := by
      rw [equivariantObj_generator M m, equivariantObj_generator N (underlying m)]
      exact map_frobenius f m
    exact apply_smul_of_apply_ofAdd_one_smul h j x
  map_id _ := EquivariantModuleCat.hom_ext (rfl)
  map_comp _ _ := EquivariantModuleCat.hom_ext (rfl)

private def generatorEquiv (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    ModuleCat.of R X ≃ₛₗ[(σ : R →+* R)] ModuleCat.of R X where
  __ := DistribMulAction.toAddEquiv X (ofAdd (1 : ℤ))
  map_smul' a x := smul_distrib_smul (ofAdd (1 : ℤ)) a x

private instance (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap (σ : R →+* R)
      (ModuleCat.of R X) (ModuleCat.of R X)).symm (generatorEquiv X).toLinearMap) :=
  ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap σ (generatorEquiv X)

private abbrev ofEquivariantObj (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) : Diff where
  -- Keep the carrier definitionally visible for the functor's underlying maps.
  carrier := ModuleCat.of R X
  linearization := (ofFrobenius (ModuleCat.of R X) (generatorEquiv X).toLinearMap).linearization

private theorem ofEquivariantObj_frobenius
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) (x : X) :
    (ofEquivariantObj X).frobenius x = ofAdd (1 : ℤ) • x :=
  DFunLike.congr_fun (frobenius_ofFrobenius (ModuleCat.of R X) (generatorEquiv X).toLinearMap) x

private abbrev ofEquivariant : EquivariantModuleCat.{u} R (Multiplicative ℤ) ⥤ Diff where
  obj := ofEquivariantObj
  map {X Y} f := homMkOfFrobenius (ModuleCat.ofHom f.hom) fun x ↦ by
    have hy := ofEquivariantObj_frobenius Y (f.hom x)
    exact (congrArg f.hom (ofEquivariantObj_frobenius X x)).trans
      ((f.comm (ofAdd (1 : ℤ)) x).trans hy.symm)
  map_id _ := hom_ext (by simp)
  map_comp _ _ := hom_ext (by simp)

private def equivariantUnit (M : Diff) :
    M ≅ ofEquivariantObj (equivariantObj M) := by
  refine isoMkOfFrobenius ?_ ?_
  · -- Both objects package the same module, so the comparison uses its identity.
    change M.carrier ≅ M.carrier
    exact Iso.refl _
  · intro x
    exact ((ofEquivariantObj_frobenius (equivariantObj M) x).trans
      (equivariantObj_generator M x)).symm

private theorem equivariantUnit_hom_apply (M : Diff) (x : M.carrier) :
    (equivariantUnit M).hom.hom.f x = x := by
  unfold equivariantUnit
  rw [isoMkOfFrobenius_hom_hom_f]
  rfl

private def equivariantCounit (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    equivariantObj (ofEquivariantObj X) ≅ X := by
  refine EquivariantModuleCat.isoMk ?_ ?_
  · -- Both modules have the same carrier and scalar action by construction.
    change X ≃ₗ[R] X
    exact LinearEquiv.refl _ _
  · intro j x
    let underlying : equivariantObj (ofEquivariantObj X) → X := id
    have h (m : equivariantObj (ofEquivariantObj X)) :
        underlying (ofAdd (1 : ℤ) • m) = ofAdd (1 : ℤ) • underlying m :=
      (equivariantObj_generator (ofEquivariantObj X) m).trans
        (ofEquivariantObj_frobenius X m)
    exact apply_smul_of_apply_ofAdd_one_smul h j x

private theorem equivariantCounit_hom_apply (X : EquivariantModuleCat.{u} R (Multiplicative ℤ))
    (x : equivariantObj (ofEquivariantObj X)) : (equivariantCounit X).hom.hom x = x := by
  unfold equivariantCounit
  exact DFunLike.congr_fun (EquivariantModuleCat.isoMk_hom_hom _ _) x

variable (R) in
/-- Difference modules for the generator of an integer action on `R` are equivalent to
`ℤ`-equivariant `R`-modules. The integer `j` acts by the `j`-th power of Frobenius;
conversely the positive generator gives the semilinear operator.

For an automorphism `σ`, use `MulSemiringAction.compHom R (zpowersHom (RingAut R) σ)`. -/
def equivariantEquivalence : Diff ≌ EquivariantModuleCat.{u} R (Multiplicative ℤ) where
  functor := toEquivariant
  inverse := ofEquivariant
  unitIso := NatIso.ofComponents equivariantUnit fun {X Y} f ↦
    hom_ext (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      simp only [comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.id_map,
        Functor.comp_map, ofEquivariant, homMkOfFrobenius_hom_f]
      -- Both comparison functors send f to its underlying linear map.
      change (equivariantUnit Y).hom.hom.f (f.hom.f x) =
        f.hom.f ((equivariantUnit X).hom.hom.f x)
      rw [equivariantUnit_hom_apply, equivariantUnit_hom_apply])
  counitIso := NatIso.ofComponents equivariantCounit fun {X Y} f ↦
    EquivariantModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      simp only [EquivariantModuleCat.comp_hom, Functor.comp_map, Functor.id_map,
        toEquivariant, ofEquivariant, homMkOfFrobenius_hom_f]
      exact (equivariantCounit_hom_apply Y (f.hom x)).trans
        (congrArg f.hom (equivariantCounit_hom_apply X x)).symm)
  functor_unitIso_comp M := EquivariantModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    simp only [NatIso.ofComponents_hom_app, EquivariantModuleCat.comp_hom, toEquivariant,
      EquivariantModuleCat.id_hom, LinearMap.id_apply]
    -- The forward functor maps the unit by the same underlying linear map.
    exact (congrArg (equivariantCounit (equivariantObj M)).hom.hom
      (equivariantUnit_hom_apply M x)).trans (equivariantCounit_hom_apply (equivariantObj M) x))

/-- The identity on underlying modules when passing to the integer action. -/
def equivariantObjEquiv (M : Diff) :
    (equivariantEquivalence R).functor.obj M ≃ₗ[R] M.carrier :=
  LinearEquiv.refl R M.carrier

/-- The identity on underlying modules when linearizing the generator. -/
def equivariantInverseObjEquiv (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    ((equivariantEquivalence R).inverse.obj X).carrier ≃ₗ[R] X :=
  LinearEquiv.refl R X

-- Both comparisons are definitionally `LinearEquiv.refl`, so the action, map, unit and
-- counit formulas below reduce to the corresponding statements on the original carriers.

/-- Under the forward comparison, the action is by integer powers of Frobenius. -/
@[simp] theorem equivariantObjEquiv_smul (M : Diff) (j : Multiplicative ℤ)
    (x : (equivariantEquivalence R).functor.obj M) :
    M.equivariantObjEquiv (j • x) =
      (j.toAdd • (M.frobeniusEquiv.toAddEquiv : AddAut M.carrier)) (M.equivariantObjEquiv x) :=
  operatorAction_apply M j x

/-- The positive generator acts by Frobenius. -/
@[simp↓] theorem equivariantObjEquiv_generator_smul (M : Diff)
    (x : (equivariantEquivalence R).functor.obj M) :
    M.equivariantObjEquiv (ofAdd (1 : ℤ) • x) = M.frobenius (M.equivariantObjEquiv x) :=
  equivariantObj_generator M x

/-- The inverse comparison identifies Frobenius with the positive generator. In particular,
the linearization sends `a ⊗ x` to `a` times the action of that generator on `x`. -/
@[simp] theorem equivariantInverseObjEquiv_frobenius
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ))
    (x : ((equivariantEquivalence R).inverse.obj X).carrier) :
    equivariantInverseObjEquiv X (((equivariantEquivalence R).inverse.obj X).frobenius x) =
      ofAdd (1 : ℤ) • equivariantInverseObjEquiv X x :=
  ofEquivariantObj_frobenius X x

/-- A horizontal map acts on the same elements after passing to the integer action. -/
@[simp] theorem equivariantObjEquiv_map {M N : Diff} (f : M ⟶ N)
    (x : (equivariantEquivalence R).functor.obj M) :
    N.equivariantObjEquiv (((equivariantEquivalence R).functor.map f).hom x) =
      f.hom.f (M.equivariantObjEquiv x) := (rfl)

/-- An equivariant map acts on the same elements after linearizing the generator. -/
@[simp] theorem equivariantInverseObjEquiv_map
    {X Y : EquivariantModuleCat.{u} R (Multiplicative ℤ)} (f : X ⟶ Y)
    (x : ((equivariantEquivalence R).inverse.obj X).carrier) :
    equivariantInverseObjEquiv Y (((equivariantEquivalence R).inverse.map f).hom.f x) =
      f.hom (equivariantInverseObjEquiv X x) := by
  simp only [equivariantEquivalence, ofEquivariant, homMkOfFrobenius_hom_f]
  exact ModuleCat.ofHom_apply f.hom x

variable (R) in
/-- Passing to the integer action commutes with forgetting to `R`-modules. -/
def equivariantForgetIso :
    (equivariantEquivalence R).functor ⋙ EquivariantModuleCat.toModuleCat R (Multiplicative ℤ) ≅
      forget (σ : R →+* R) :=
  NatIso.ofComponents (fun M ↦ M.equivariantObjEquiv.toModuleIso) fun f ↦
    ModuleCat.hom_ext (LinearMap.ext (equivariantObjEquiv_map f))

@[simp] theorem equivariantForgetIso_hom_app (M : Diff) :
    (equivariantForgetIso R).hom.app M = M.equivariantObjEquiv.toModuleIso.hom := (rfl)

@[simp] theorem equivariantForgetIso_inv_app (M : Diff) :
    (equivariantForgetIso R).inv.app M = M.equivariantObjEquiv.toModuleIso.inv := (rfl)

variable (R) in
/-- Linearizing the generator commutes with forgetting to `R`-modules. -/
def equivariantInverseForgetIso :
    (equivariantEquivalence R).inverse ⋙ forget (σ : R →+* R) ≅
      EquivariantModuleCat.toModuleCat R (Multiplicative ℤ) :=
  NatIso.ofComponents (fun X ↦ (equivariantInverseObjEquiv X).toModuleIso) fun f ↦
    ModuleCat.hom_ext (LinearMap.ext (equivariantInverseObjEquiv_map f))

@[simp] theorem equivariantInverseForgetIso_hom_app
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    (equivariantInverseForgetIso R).hom.app X = (equivariantInverseObjEquiv X).toModuleIso.hom :=
  (rfl)

@[simp] theorem equivariantInverseForgetIso_inv_app
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    (equivariantInverseForgetIso R).inv.app X = (equivariantInverseObjEquiv X).toModuleIso.inv :=
  (rfl)

/-- The unit becomes the identity under the two underlying module comparisons. -/
@[simp] theorem equivariantEquivalence_unitIso_hom_app_apply (M : Diff) (x : M.carrier) :
    dsimp% equivariantInverseObjEquiv ((equivariantEquivalence R).functor.obj M)
      (((equivariantEquivalence R).unitIso.hom.app M).hom.f x) = M.equivariantObjEquiv.symm x :=
  equivariantUnit_hom_apply M x

/-- The counit is the composite of the two underlying module comparisons. -/
@[simp] theorem equivariantEquivalence_counitIso_hom_app_apply
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ))
    (x : (equivariantEquivalence R).functor.obj ((equivariantEquivalence R).inverse.obj X)) :
    dsimp% ((equivariantEquivalence R).counitIso.hom.app X).hom x =
      equivariantInverseObjEquiv X
        (((equivariantEquivalence R).inverse.obj X).equivariantObjEquiv x) :=
  equivariantCounit_hom_apply X x

private def equivariantAdjunction : toEquivariant ⊣ (ofEquivariant (R := R)) :=
  (equivariantEquivalence R).toAdjunction

private theorem equivariantAdjunction_unit_app (M : Diff) :
    equivariantAdjunction.unit.app M = (equivariantUnit M).hom := rfl

private theorem equivariantAdjunction_counit_app
    (X : EquivariantModuleCat.{u} R (Multiplicative ℤ)) :
    equivariantAdjunction.counit.app X = (equivariantCounit X).hom := rfl

private abbrev skewLaurentAdjunction :=
  (equivariantAdjunction (R := R)).comp
    (EquivariantModuleCat.adjunctionModuleSkewMonoidAlgebra R (Multiplicative ℤ))

variable (R) in
/-- Difference modules for the automorphism acting by the generator of `Multiplicative ℤ`
are equivalent to left modules over the corresponding skew Laurent operator ring.

For a specified automorphism `σ`, equip the coefficient ring with the action
`MulSemiringAction.compHom R (zpowersHom (RingAut R) σ)`. -/
def skewLaurentEquivalence : Diff ≌ ModuleCat.{u} Operators :=
  -- The adjunction carries the forward and inverse functors in its type.
  have : (toEquivariant (R := R)).IsEquivalence := (equivariantEquivalence R).isEquivalence_functor
  have : (ofEquivariant (R := R)).IsEquivalence := (equivariantEquivalence R).isEquivalence_inverse
  skewLaurentAdjunction.toEquivalence

private theorem skewLaurentEquivalence_functor :
    (skewLaurentEquivalence R).functor =
      toEquivariant ⋙ EquivariantModuleCat.toModuleSkewMonoidAlgebra R (Multiplicative ℤ) := rfl

private theorem skewLaurentEquivalence_inverse :
    (skewLaurentEquivalence R).inverse =
      EquivariantModuleCat.ofModuleSkewMonoidAlgebra R (Multiplicative ℤ) ⋙ ofEquivariant := rfl

private theorem skewLaurentEquivalence_unitIso_hom :
    (skewLaurentEquivalence R).unitIso.hom = (skewLaurentAdjunction (R := R)).unit := rfl

private theorem skewLaurentEquivalence_counitIso_hom :
    (skewLaurentEquivalence R).counitIso.hom = (skewLaurentAdjunction (R := R)).counit := rfl

/-- The forward equivalence keeps the underlying additive group. -/
def skewLaurentObjAddEquiv (M : Diff) :
    M.carrier ≃+ (skewLaurentEquivalence R).functor.obj M :=
  -- Both forward functors keep the underlying additive group by construction.
  AddEquiv.refl M.carrier

private theorem skewLaurentObjAddEquiv_apply (M : Diff) (x : M.carrier) :
    M.skewLaurentObjAddEquiv x = x := rfl

private theorem skewLaurentObjAddEquiv_symm_apply (M : Diff)
    (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm x = x := rfl

/-- A monomial acts by the corresponding integer power of the semilinear automorphism
followed by multiplication by the coefficient. -/
@[simp] theorem skewLaurentObjAddEquiv_symm_single_smul (M : Diff)
    (j : Multiplicative ℤ) (a : R) (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm (single j a • x) =
      a • (j.toAdd • (M.frobeniusEquiv.toAddEquiv : AddAut M.carrier))
        (M.skewLaurentObjAddEquiv.symm x) := by
  rw [skewLaurentObjAddEquiv_symm_apply, skewLaurentObjAddEquiv_symm_apply]
  -- The monomial-action formula is stated on the equivariant carrier of the forward image.
  change single j a • (x : equivariantObj M) = _
  let := operatorAction M
  exact (EquivariantModuleCat.single_smul (equivariantObj M) j a x).trans
    (congrArg (a • ·) (operatorAction_apply M j x))

/-- The shift unit acts by the Frobenius operator under the forward equivalence. -/
@[simp↓] theorem skewLaurentObjAddEquiv_symm_shiftUnit_smul (M : Diff)
    (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm ((shiftUnit R : Operators) • x) =
      M.frobenius (M.skewLaurentObjAddEquiv.symm x) := by
  rw [coe_shiftUnit, skewLaurentObjAddEquiv_symm_single_smul, toAdd_ofAdd, one_zsmul, one_smul]
  exact M.frobeniusEquiv_apply (M.skewLaurentObjAddEquiv.symm x)

/-- The inverse shift unit acts by the inverse Frobenius operator under the forward equivalence. -/
@[simp↓] theorem skewLaurentObjAddEquiv_symm_shiftUnit_inv_smul (M : Diff)
    (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm ((↑((shiftUnit R)⁻¹) : Operators) • x) =
      M.frobeniusEquiv.symm (M.skewLaurentObjAddEquiv.symm x) := by
  rw [coe_shiftUnit_inv, skewLaurentObjAddEquiv_symm_single_smul, toAdd_ofAdd, neg_one_zsmul,
    one_smul, AddAut.neg_apply]
  -- The inverse of `toAddEquiv` is the inverse linear equivalence on elements.
  rfl

/-- A coefficient acts by scalar multiplication under the forward equivalence. -/
@[simp high] theorem skewLaurentObjAddEquiv_symm_single_one_smul (M : Diff)
    (a : R) (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm (single (1 : Multiplicative ℤ) a • x) =
      a • M.skewLaurentObjAddEquiv.symm x := by
  rw [skewLaurentObjAddEquiv_symm_single_smul, toAdd_one, zero_zsmul, AddAut.zero_apply]

/-- A monomial with natural exponent acts by that iterate of Frobenius followed by scaling. -/
@[simp high] theorem skewLaurentObjAddEquiv_symm_single_natCast_smul (M : Diff)
    (i : ℕ) (a : R) (x : (skewLaurentEquivalence R).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm (single (ofAdd (i : ℤ)) a • x) =
      a • (M.frobenius^[i]) (M.skewLaurentObjAddEquiv.symm x) := by
  rw [skewLaurentObjAddEquiv_symm_single_smul, toAdd_ofAdd, natCast_zsmul,
    ← M.coe_frobeniusEquiv]
  congr 1
  simpa only [AddAut.vadd_def, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply] using
    (vadd_iterate_apply M.frobeniusEquiv.toAddEquiv i (M.skewLaurentObjAddEquiv.symm x)).symm

/-- The forward equivalence sends a horizontal map to the same map on elements. -/
@[simp] theorem skewLaurentObjAddEquiv_map {M N : Diff} (f : M ⟶ N) (x : M.carrier) :
    (skewLaurentEquivalence R).functor.map f (M.skewLaurentObjAddEquiv x) =
      N.skewLaurentObjAddEquiv (f.hom.f x) := by
  rw [skewLaurentObjAddEquiv_apply, skewLaurentObjAddEquiv_apply]
  simp only [skewLaurentEquivalence_functor, Functor.comp_map]
  exact EquivariantModuleCat.toModuleSkewMonoidAlgebra_map_hom_apply (toEquivariant.map f) x

variable (R) in
/-- The underlying module of the inverse equivalence is restriction of scalars along
the inclusion of coefficients. -/
def skewLaurentInverseForgetIso :
    (skewLaurentEquivalence R).inverse ⋙ forget (σ : R →+* R) ≅
      ModuleCat.restrictScalars (singleOneRingHom (G := Multiplicative ℤ)) :=
  NatIso.ofComponents (fun M ↦ by
    let e : ((skewLaurentEquivalence R).inverse.obj M).carrier ≃+
        (ModuleCat.restrictScalars (singleOneRingHom (G := Multiplicative ℤ))).obj M :=
      EquivariantModuleCat.ofModuleAddEquiv (A := R) (Γ := Multiplicative ℤ) (M := M)
    exact (e.toLinearEquiv
      fun a x ↦ EquivariantModuleCat.ofModuleAddEquiv_smul_eq_single_one_smul
        (A := R) (Γ := Multiplicative ℤ) (M := M) a x).toModuleIso)
    fun f ↦ by
      ext x
      simp only [ModuleCat.hom_comp, skewLaurentEquivalence_inverse, Functor.comp_map, forget_map,
        ofEquivariant, homMkOfFrobenius_hom_f]
      -- The linear isomorphism on carriers evaluates as ofModuleAddEquiv.
      change EquivariantModuleCat.ofModuleAddEquiv
          (((EquivariantModuleCat.ofModuleSkewMonoidAlgebra R (Multiplicative ℤ)).map f).hom x) =
        f.hom (EquivariantModuleCat.ofModuleAddEquiv x)
      exact EquivariantModuleCat.ofModuleSkewMonoidAlgebra_map_hom_apply f x

private theorem skewLaurentInverseForgetIso_hom_app_apply (M : ModuleCat.{u} Operators)
    (x : ((skewLaurentEquivalence R).inverse.obj M).carrier) :
    dsimp% (skewLaurentInverseForgetIso R).hom.app M x =
      EquivariantModuleCat.ofModuleAddEquiv (Γ := Multiplicative ℤ) x := rfl

/-- On underlying elements, the unit agrees with the forward additive identification. -/
@[simp] theorem skewLaurentEquivalence_unitIso_hom_app_apply (M : Diff) (x : M.carrier) :
    dsimp% (skewLaurentInverseForgetIso R).hom.app ((skewLaurentEquivalence R).functor.obj M)
      (((skewLaurentEquivalence R).unitIso.hom.app M).hom.f x) =
        M.skewLaurentObjAddEquiv x := by
  rw [skewLaurentInverseForgetIso_hom_app_apply, skewLaurentObjAddEquiv_apply]
  rw [skewLaurentEquivalence_unitIso_hom, Adjunction.comp_unit_app, equivariantAdjunction_unit_app,
    EquivariantModuleCat.adjunctionModuleSkewMonoidAlgebra_unit_app, comp_hom_f]
  -- The carrier of the composite is expressed through the named functors.
  erw [ModuleCat.comp_apply]
  simp only [ofEquivariant, homMkOfFrobenius_hom_f]
  -- Evaluate the composite of module morphisms so each unit acts on an element.
  change EquivariantModuleCat.ofModuleAddEquiv
    ((EquivariantModuleCat.unitIso (equivariantObj M)).hom.hom
      ((equivariantUnit M).hom.hom.f x)) = x
  rw [equivariantUnit_hom_apply]
  exact EquivariantModuleCat.unitIso_hom_hom_apply (equivariantObj M) x

/-- On underlying elements, the counit agrees with the identification with restriction
of scalars after undoing the forward additive identification. -/
@[simp] theorem skewLaurentEquivalence_counitIso_hom_app_apply (M : ModuleCat.{u} Operators)
    (x : (skewLaurentEquivalence R).functor.obj ((skewLaurentEquivalence R).inverse.obj M)) :
    dsimp% (skewLaurentEquivalence R).counitIso.hom.app M x =
      (skewLaurentInverseForgetIso R).hom.app M
        (((skewLaurentEquivalence R).inverse.obj M).skewLaurentObjAddEquiv.symm x) := by
  rw [skewLaurentInverseForgetIso_hom_app_apply, skewLaurentObjAddEquiv_symm_apply]
  rw [skewLaurentEquivalence_counitIso_hom, Adjunction.comp_counit_app,
    equivariantAdjunction_counit_app,
    EquivariantModuleCat.adjunctionModuleSkewMonoidAlgebra_counit_app]
  let X := EquivariantModuleCat.ofModule R (Multiplicative ℤ) M
  let y : equivariantObj (ofEquivariantObj X) := x
  -- Evaluating the composite at y gives the equivariant counit before the skew algebra counit.
  change (EquivariantModuleCat.counitIso M).hom.hom
    (((EquivariantModuleCat.toModuleSkewMonoidAlgebra R (Multiplicative ℤ)).map
      (equivariantCounit X).hom).hom y) = EquivariantModuleCat.ofModuleAddEquiv y
  rw [EquivariantModuleCat.toModuleSkewMonoidAlgebra_map_hom_apply,
    equivariantCounit_hom_apply]
  exact EquivariantModuleCat.counitIso_hom_hom_apply M y

/-- Under the comparison with restriction of scalars, the inverse equivalence recovers
the semilinear operator as multiplication by the shift unit. -/
@[simp] theorem skewLaurentInverseForgetIso_hom_app_frobenius (M : ModuleCat.{u} Operators)
    (x : ((skewLaurentEquivalence R).inverse.obj M).carrier) :
    dsimp% (skewLaurentInverseForgetIso R).hom.app M
      (((skewLaurentEquivalence R).inverse.obj M).frobenius x) =
        (shiftUnit R : Operators) • (skewLaurentInverseForgetIso R).hom.app M x := by
  rw [skewLaurentInverseForgetIso_hom_app_apply, skewLaurentInverseForgetIso_hom_app_apply]
  have h := EquivariantModuleCat.ofModuleAddEquiv_smul_eq_of_smul
    (A := R) (Γ := Multiplicative ℤ) (M := M) (ofAdd (1 : ℤ)) x
  rw [SkewMonoidAlgebra.of_apply, ← coe_shiftUnit] at h
  exact (congrArg (EquivariantModuleCat.ofModuleAddEquiv (A := R) (Γ := Multiplicative ℤ) (M := M))
    (ofEquivariantObj_frobenius (EquivariantModuleCat.ofModule R (Multiplicative ℤ) M) x)).trans h

/-- The forward skew Laurent functor is additive. -/
instance skewLaurentEquivalence_functor_additive : (skewLaurentEquivalence R).functor.Additive :=
  (skewLaurentEquivalence R).functor.additive_of_preserves_binary_products

section RestrictScalars

/-- Isomorphism of `R`-modules between `M.carrier` and the `R`-module underlying
`(skewLaurentEquivalence R).functor.obj M`. -/
def skewLaurentRestrictScalarsIso (M : Diff) :
    M.carrier ≅ (ModuleCat.restrictScalars (singleOneRingHom : R →+* Operators)).obj
      ((skewLaurentEquivalence R).functor.obj M) :=
  (RingHom.restrictScalarsIsoOfAddEquiv (singleOneRingHom : R →+* Operators)
    M.skewLaurentObjAddEquiv.symm
    (fun a x ↦ M.skewLaurentObjAddEquiv_symm_single_one_smul a x)).symm

@[simp]
theorem skewLaurentRestrictScalarsIso_hom_apply (M : Diff) (m : M.carrier) :
    (skewLaurentRestrictScalarsIso M).hom m = M.skewLaurentObjAddEquiv m :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ m

@[simp]
theorem skewLaurentRestrictScalarsIso_inv_apply (M : Diff)
    (x : (ModuleCat.restrictScalars (singleOneRingHom : R →+* Operators)).obj
      ((skewLaurentEquivalence R).functor.obj M)) :
    (skewLaurentRestrictScalarsIso M).inv x = M.skewLaurentObjAddEquiv.symm x :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ x

/-- `skewLaurentRestrictScalarsIso` is natural in morphisms of difference modules. -/
theorem skewLaurentRestrictScalarsIso_naturality {M N : Diff} (f : M ⟶ N) :
    f.hom.f ≫ (skewLaurentRestrictScalarsIso N).hom =
      (skewLaurentRestrictScalarsIso M).hom ≫
        (ModuleCat.restrictScalars (singleOneRingHom : R →+* Operators)).map
          ((skewLaurentEquivalence R).functor.map f) := by
  ext m
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentRestrictScalarsIso_hom_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentRestrictScalarsIso_hom_apply]
  exact (M.skewLaurentObjAddEquiv_map f m).symm

/-- If `M.carrier` is projective over `R`, so is the `R`-module underlying
`(skewLaurentEquivalence R).functor.obj M`. -/
instance projective_restrictScalars_skewLaurent (M : Diff) [Module.Projective R M.carrier] :
    Module.Projective R
      ((ModuleCat.restrictScalars (singleOneRingHom : R →+* Operators)).obj
        ((skewLaurentEquivalence R).functor.obj M)) :=
  Module.Projective.of_equiv (skewLaurentRestrictScalarsIso M).toLinearEquiv

end RestrictScalars

end TauCeti.FrobeniusModuleCat
