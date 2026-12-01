/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Automorphism
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Automorphism
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Cyclic
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Quaternion

/-!
# Checks for Brauer's permutation lemma

These examples evaluate Brauer's permutation lemma,
`TauCeti.natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses`, over `ℂ` on
small groups with an automorphism. The fixed classes are counted through the class data of
`TauCeti.ClassData`: a numbered class is fixed by `σ` exactly when `σ` maps its representative
into the same class (`TauCeti.ClassData.natCard_fixedBy_conjClasses_eq_card`), which the kernel
decides. Inner automorphisms fix every class (`TauCeti.mulAut_conj_smul_conjClasses`).

* `C₃ = Multiplicative (ZMod 3)` with inversion: one fixed class, the identity, so one fixed
  irreducible character.
* `Q₈ = QuaternionGroup 2` with the automorphism `quaternionCycle` of order `3` permuting
  `i ↦ j ↦ k ↦ i`: two fixed classes, `{1}` and `{-1}`, so two fixed irreducible characters.
* `S₃ = DihedralGroup 3` with an inner automorphism: all three classes are fixed, so all three
  irreducible characters are.
* The trivial group: one class and one character.
-/

public section

open MulAction

namespace TauCeti.Examples.RepresentationTheory.Automorphism

/-- **`C₃` with inversion**: inversion fixes one irreducible character of `C₃`, the trivial one,
as it fixes one conjugacy class, that of the identity. -/
example : Nat.card (fixedBy (irreducibleCharacters ℂ (Multiplicative (ZMod 3)))
    (MulEquiv.inv (Multiplicative (ZMod 3)))) = 1 := by
  rw [natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses,
    ClassData.natCard_fixedBy_conjClasses_eq_card (cyclicClassData 3)]
  decide

open QuaternionGroup in
/-- The automorphism of `Q₈ = QuaternionGroup 2` permuting the quaternion units cyclically,
`i = a 1 ↦ j = xa 0 ↦ k = xa 3 ↦ i`. It is the action of an element of order `3` of `SL(2, 3)`
on its normal subgroup `Q₈`. -/
@[expose] def quaternionCycle : MulAut (QuaternionGroup 2) where
  toFun
    | a i => (![a 0, xa 0, a 2, xa 2] : Fin 4 → QuaternionGroup 2) i
    | xa i => (![xa 3, a 3, xa 1, a 1] : Fin 4 → QuaternionGroup 2) i
  invFun
    | a i => (![a 0, xa 3, a 2, xa 1] : Fin 4 → QuaternionGroup 2) i
    | xa i => (![a 1, xa 2, a 3, xa 0] : Fin 4 → QuaternionGroup 2) i
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- `quaternionCycle` has order `3`. -/
theorem orderOf_quaternionCycle : orderOf quaternionCycle = 3 := by
  refine orderOf_eq_prime ?_ ?_
  · ext g
    revert g
    decide
  · intro h
    have := congrArg (fun σ : MulAut (QuaternionGroup 2) => σ (QuaternionGroup.a 1)) h
    revert this
    decide

/-- **`Q₈` with an automorphism of order `3`**: `quaternionCycle` fixes two irreducible characters
of `Q₈`, the trivial and the two-dimensional one, as it fixes two conjugacy classes, `{1}` and
`{-1}`, and permutes the three classes `{±i}`, `{±j}`, `{±k}` cyclically. -/
example : Nat.card (fixedBy (irreducibleCharacters ℂ (QuaternionGroup 2)) quaternionCycle) = 2 := by
  rw [natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses,
    ClassData.natCard_fixedBy_conjClasses_eq_card (quaternionClassData 2)]
  decide

/-- **`S₃` with an inner automorphism**: every inner automorphism of `S₃ = DihedralGroup 3` fixes
its three irreducible characters, as it fixes its three conjugacy classes. -/
example (g : DihedralGroup 3) :
    Nat.card (fixedBy (irreducibleCharacters ℂ (DihedralGroup 3)) (MulAut.conj g)) = 3 := by
  have h : fixedBy (ConjClasses (DihedralGroup 3)) (MulAut.conj g) = Set.univ :=
    Set.eq_univ_of_forall (mulAut_conj_smul_conjClasses g)
  rw [natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses, h, Nat.card_univ,
    ← (dihedralClassData 3).numClasses_eq_card_conjClasses, numClasses_dihedralClassData_three]

/-- **The trivial group**: its only automorphism fixes its one irreducible character, as it fixes
its one conjugacy class. -/
example (σ : MulAut Unit) : Nat.card (fixedBy (irreducibleCharacters ℂ Unit) σ) = 1 := by
  have : Subsingleton (ConjClasses Unit) := ConjClasses.mk_surjective.subsingleton
  rw [natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses,
    Nat.card_eq_one_iff_exists]
  exact ⟨⟨ConjClasses.mk (), Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

end TauCeti.Examples.RepresentationTheory.Automorphism
