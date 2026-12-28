/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Epi

/-!
# Tensor powers of an object of a monoidal category

For an object `X` of a monoidal category `C`, `TauCeti.tensorPow X n` is the `n`-fold tensor power
of `X`, nested to the right: `tensorPow X 0 = 𝟙_ C` and `tensorPow X (n + 1) = X ⊗ tensorPow X n`.

Splitting a tensor power into two blocks is the isomorphism
`TauCeti.tensorPowAddIso X m n : tensorPow X m ⊗ tensorPow X n ≅ tensorPow X (n + m)`, defined by
recursion on `m`. The index `n + m` is the one for which this recursion is definitional; comparing
with other ways of writing the same exponent goes through `eqToHom`. The comparison is associative
(`TauCeti.tensorPowAddIso_assoc`) and unital. Appending a factor on the right is the isomorphism
`TauCeti.tensorPowSuccIso X n : tensorPow X n ⊗ X ≅ tensorPow X (n + 1)`, which is compatible
with the block decompositions on either side.

These comparisons are what is needed to move factors of a tensor power from one end to the other,
for example to state that rotating the factors of `tensorPow X n` one at a time `n` times is the
identity.

## Main declarations

* `TauCeti.tensorPow`: the tensor powers of an object;
* `TauCeti.tensorPowUnitTensorIso`: removing a tensor power of the unit on the left;
* `TauCeti.tensorPowUnitIso`: tensor powers of the monoidal unit are isomorphic to the unit;
* `TauCeti.tensorRightPowUnitIso`: tensoring on the right with a tensor power of the unit is
  isomorphic to the identity functor;
* `TauCeti.tensorPowAddIso` and `TauCeti.tensorPowAddIso_assoc`: the block decomposition
  isomorphisms and their associativity;
* `TauCeti.tensorPowMulIso`: iterated tensor powers `(X^{⊗m})^{⊗n} ≅ X^{⊗(m * n)}`;
* `TauCeti.tensorPowSuccIso`: appending a factor on the right, with its compatibilities
  `TauCeti.tensorPowSuccIso_hom_whiskerRight_tensorPowAddIso_hom` and
  `TauCeti.tensorPowAddIso_hom_whiskerRight_tensorPowSuccIso_hom`;
* `TauCeti.tensorPowAddCommIso`: the re-bracketing
  `tensorPow X m ⊗ tensorPow X n ≅ tensorPow X n ⊗ tensorPow X m`, which does not permute factors;
* `Quiver.Hom.tensorPowQuotient`: the iterated product `tensorPow X n ⟶ Q n` of morphisms
  `X ⊗ Q n ⟶ Q (n + 1)`, starting from a morphism `𝟙_ C ⟶ Q 0`. It is an epimorphism if these
  morphisms are and tensoring with `X` preserves epimorphisms
  (`Quiver.Hom.epi_tensorPowQuotient`).
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

-- Exposed and reducible: statements about morphisms into `tensorPow X (n + 1)` use it as
-- `X ⊗ tensorPow X n`, and `tensorPow X 0` as `𝟙_ C`, without rewriting the objects.
/-- The `n`-th tensor power of `X`, nested to the right: `tensorPow X 0 = 𝟙_ C` and
`tensorPow X (n + 1) = X ⊗ tensorPow X n`. -/
@[expose, reducible]
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPow X n

/-- The zeroth tensor power is the unit. -/
theorem tensorPow_zero (X : C) : tensorPow X 0 = 𝟙_ C :=
  (rfl)

/-- The tensor power `tensorPow X (n + 1)` is `X ⊗ tensorPow X n`. -/
theorem tensorPow_succ (X : C) (n : ℕ) : tensorPow X (n + 1) = X ⊗ tensorPow X n :=
  (rfl)

/-- Every tensor power of the monoidal unit is isomorphic to the monoidal unit. -/
def tensorPowUnitIso : (n : ℕ) → tensorPow (𝟙_ C) n ≅ 𝟙_ C
  | 0 => Iso.refl (𝟙_ C)
  | n + 1 => λ_ (tensorPow (𝟙_ C) n) ≪≫ tensorPowUnitIso n

/-- The zeroth tensor power of the monoidal unit is identified with the unit by the identity. -/
@[simp]
theorem tensorPowUnitIso_zero : tensorPowUnitIso (C := C) 0 = Iso.refl (𝟙_ C) :=
  (rfl)

/-- Recursive step of `tensorPowUnitIso`. -/
theorem tensorPowUnitIso_succ (n : ℕ) :
    tensorPowUnitIso (C := C) (n + 1) = λ_ (tensorPow (𝟙_ C) n) ≪≫ tensorPowUnitIso n :=
  (rfl)

/-- Recursive step of `tensorPowUnitIso`, on forward morphisms. -/
theorem tensorPowUnitIso_succ_hom (n : ℕ) :
    (tensorPowUnitIso (C := C) (n + 1)).hom =
      (λ_ (tensorPow (𝟙_ C) n)).hom ≫ (tensorPowUnitIso n).hom :=
  (rfl)

/-- Recursive step of `tensorPowUnitIso`, on inverse morphisms. -/
theorem tensorPowUnitIso_succ_inv (n : ℕ) :
    (tensorPowUnitIso (C := C) (n + 1)).inv =
      (tensorPowUnitIso n).inv ≫ (λ_ (tensorPow (𝟙_ C) n)).inv :=
  (rfl)

/-- Tensoring on the left by a power of the unit leaves an object unchanged up to isomorphism. -/
def tensorPowUnitTensorIso (n : ℕ) (X : C) : tensorPow (𝟙_ C) n ⊗ X ≅ X :=
  whiskerRightIso (tensorPowUnitIso n) X ≪≫ λ_ X

/-- Collapse the unit factors and then apply the left unitor. -/
@[simp]
theorem tensorPowUnitTensorIso_hom (n : ℕ) (X : C) :
    (tensorPowUnitTensorIso n X).hom = (tensorPowUnitIso n).hom ▷ X ≫ (λ_ X).hom :=
  (rfl)

/-- Insert the unit factors after applying the inverse left unitor. -/
@[simp]
theorem tensorPowUnitTensorIso_inv (n : ℕ) (X : C) :
    (tensorPowUnitTensorIso n X).inv = (λ_ X).inv ≫ (tensorPowUnitIso n).inv ▷ X :=
  (rfl)

variable (C) in
/-- Tensoring on the right with a tensor power of the unit is isomorphic to the identity functor. -/
def tensorRightPowUnitIso (n : ℕ) : tensorRight (tensorPow (𝟙_ C) n) ≅ 𝟭 C :=
  (tensoringRight C).mapIso (tensorPowUnitIso n) ≪≫ rightUnitorNatIso C

/-- Collapse the unit factors and then apply the right unitor. -/
@[simp]
theorem tensorRightPowUnitIso_hom_app (n : ℕ) (X : C) :
    (tensorRightPowUnitIso C n).hom.app X = X ◁ (tensorPowUnitIso n).hom ≫ (ρ_ X).hom :=
  (rfl)

/-- Insert the unit factors after applying the inverse right unitor. -/
@[simp]
theorem tensorRightPowUnitIso_inv_app (n : ℕ) (X : C) :
    (tensorRightPowUnitIso C n).inv.app X = (ρ_ X).inv ≫ X ◁ (tensorPowUnitIso n).inv :=
  (rfl)

/-- The block decomposition `tensorPow X m ⊗ tensorPow X n ≅ tensorPow X (n + m)` of a tensor
power, built from associators and the left unitor by recursion on `m`. -/
def tensorPowAddIso (X : C) : (m n : ℕ) → tensorPow X m ⊗ tensorPow X n ≅ tensorPow X (n + m)
  | 0, n => λ_ (tensorPow X n)
  | m + 1, n => α_ X (tensorPow X m) (tensorPow X n) ≪≫ whiskerLeftIso X (tensorPowAddIso X m n)

/-- The block decomposition with an empty first block is the left unitor. -/
@[simp]
theorem tensorPowAddIso_zero (X : C) (n : ℕ) : tensorPowAddIso X 0 n = λ_ (tensorPow X n) :=
  (rfl)

/-- The recursive step of the block decomposition. -/
theorem tensorPowAddIso_succ (X : C) (m n : ℕ) :
    tensorPowAddIso X (m + 1) n =
      α_ X (tensorPow X m) (tensorPow X n) ≪≫ whiskerLeftIso X (tensorPowAddIso X m n) :=
  (rfl)

/-- The recursive step of the block decomposition, on morphisms. -/
theorem tensorPowAddIso_succ_hom (X : C) (m n : ℕ) :
    (tensorPowAddIso X (m + 1) n).hom =
      (α_ X (tensorPow X m) (tensorPow X n)).hom ≫ X ◁ (tensorPowAddIso X m n).hom :=
  (rfl)

/-- The recursive step of the inverse block decomposition. -/
theorem tensorPowAddIso_succ_inv (X : C) (m n : ℕ) :
    (tensorPowAddIso X (m + 1) n).inv =
      X ◁ (tensorPowAddIso X m n).inv ≫ (α_ X (tensorPow X m) (tensorPow X n)).inv :=
  (rfl)

/-- The block decomposition with a first block of length one removes its trailing tensor unit. -/
theorem tensorPowAddIso_one_hom (X : C) (n : ℕ) :
    (tensorPowAddIso X 1 n).hom = (ρ_ X).hom ▷ tensorPow X n := by
  simp only [tensorPowAddIso_succ_hom, tensorPowAddIso_zero]
  monoidal_coherence

/-- The inverse block decomposition with a first block of length one inserts its tensor unit. -/
theorem tensorPowAddIso_one_inv (X : C) (n : ℕ) :
    (tensorPowAddIso X 1 n).inv = (ρ_ X).inv ▷ tensorPow X n := by
  simp only [tensorPowAddIso_succ_inv, tensorPowAddIso_zero]
  monoidal_coherence

/-- The block decomposition with an empty second block is the right unitor. -/
theorem tensorPowAddIso_zero_right_hom (X : C) (m : ℕ) :
    (tensorPowAddIso X m 0).hom =
      (ρ_ (tensorPow X m)).hom ≫ eqToHom (congrArg (tensorPow X) (Nat.zero_add m).symm) := by
  induction m with
  | zero => exact (unitors_equal).trans (Category.comp_id _).symm
  | succ m ih =>
    rw [tensorPowAddIso_succ_hom, ih]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom]
    simp only [MonoidalCategory.whiskerLeft_rightUnitor, Category.assoc, Nat.zero_add,
      eqToHom_iso_hom_naturality, Iso.hom_inv_id_assoc]
    -- Both sides are an `eqToHom` cast followed by the right unitor of the same object.
    congr 1

/-- The inverse of the block decomposition with an empty second block is the inverse of the right
unitor. -/
theorem tensorPowAddIso_zero_right_inv (X : C) (m : ℕ) :
    (tensorPowAddIso X m 0).inv =
      eqToHom (congrArg (tensorPow X) (Nat.zero_add m)) ≫ (ρ_ (tensorPow X m)).inv :=
  Iso.inv_ext (by simp [tensorPowAddIso_zero_right_hom])

/-- **Associativity of the block decompositions**: splitting `tensorPow X (c + (b + a))` into
three blocks of lengths `a`, `b`, `c` does not depend on the order of the two splittings. -/
theorem tensorPowAddIso_assoc (X : C) (a b c : ℕ) :
    (tensorPowAddIso X a b).hom ▷ tensorPow X c ≫ (tensorPowAddIso X (b + a) c).hom =
      (α_ (tensorPow X a) (tensorPow X b) (tensorPow X c)).hom ≫
        tensorPow X a ◁ (tensorPowAddIso X b c).hom ≫ (tensorPowAddIso X a (c + b)).hom ≫
          eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b a)) := by
  induction a with
  | zero => simp [tensorPowAddIso_zero, leftUnitor_whiskerRight]
  | succ a ih =>
    calc _ = (α_ X (tensorPow X a) (tensorPow X b)).hom ▷ tensorPow X c ≫
          (α_ X (tensorPow X a ⊗ tensorPow X b) (tensorPow X c)).hom ≫
          X ◁ ((tensorPowAddIso X a b).hom ▷ tensorPow X c ≫
            (tensorPowAddIso X (b + a) c).hom) := by
          -- `b + (a + 1)` is definitionally `b + a + 1`, the index of the recursive step.
          rw [show (tensorPowAddIso X (b + (a + 1)) c).hom = _ from
            tensorPowAddIso_succ_hom X (b + a) c, tensorPowAddIso_succ_hom]
          monoidal
      _ = _ := by
          rw [ih]
          simp only [tensorPowAddIso_succ_hom, MonoidalCategory.whiskerLeft_comp,
            MonoidalCategory.whiskerLeft_eqToHom]
          rw [← cancel_mono (eqToHom (congrArg (tensorPow X) (Nat.add_assoc c b (a + 1))).symm)]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          monoidal

/-- The block decomposition is natural in the length of the first block. -/
@[reassoc]
theorem eqToHom_whiskerRight_tensorPowAddIso_hom (X : C) {m m' : ℕ} (h : m = m') (n : ℕ) :
    eqToHom (congrArg (tensorPow X) h) ▷ tensorPow X n ≫ (tensorPowAddIso X m' n).hom =
      (tensorPowAddIso X m n).hom ≫ eqToHom (congrArg (fun k ↦ tensorPow X (n + k)) h) := by
  subst h; simp

/-- The block decomposition is natural in the length of the second block. -/
@[reassoc]
theorem whiskerLeft_eqToHom_tensorPowAddIso_hom (X : C) (m : ℕ) {n n' : ℕ} (h : n = n') :
    tensorPow X m ◁ eqToHom (congrArg (tensorPow X) h) ≫ (tensorPowAddIso X m n').hom =
      (tensorPowAddIso X m n).hom ≫ eqToHom (congrArg (fun k ↦ tensorPow X (k + m)) h) := by
  subst h; simp

/-- Iterated tensor powers `(X^{⊗m})^{⊗n} ≅ X^{⊗(m * n)}`, built by recursion on `n` using
`tensorPowAddIso`. -/
def tensorPowMulIso (X : C) (m : ℕ) :
    (n : ℕ) → tensorPow (tensorPow X m) n ≅ tensorPow X (m * n)
  | 0 => Iso.refl _
  | n + 1 =>
    whiskerLeftIso (tensorPow X m) (tensorPowMulIso X m n) ≪≫
      tensorPowAddIso X m (m * n) ≪≫
      eqToIso (congrArg (tensorPow X) (by rw [Nat.mul_succ, Nat.add_comm]))

/-- Appending a factor on the right: `tensorPow X n ⊗ X ≅ tensorPow X (n + 1)`, the block
decomposition with a second block of length one. -/
def tensorPowSuccIso (X : C) (n : ℕ) : tensorPow X n ⊗ X ≅ tensorPow X (n + 1) :=
  whiskerLeftIso (tensorPow X n) (ρ_ X).symm ≪≫ tensorPowAddIso X n 1 ≪≫
    eqToIso (congrArg (tensorPow X) (Nat.add_comm 1 n))

/-- The formula for appending a factor on the right. -/
theorem tensorPowSuccIso_hom (X : C) (n : ℕ) :
    (tensorPowSuccIso X n).hom = tensorPow X n ◁ (ρ_ X).inv ≫ (tensorPowAddIso X n 1).hom ≫
      eqToHom (congrArg (tensorPow X) (Nat.add_comm 1 n)) :=
  (rfl)

/-- Appending a factor on the right of the zeroth tensor power swaps the left and right unitors. -/
@[simp]
theorem tensorPowSuccIso_zero_hom (X : C) :
    (tensorPowSuccIso X 0).hom = (λ_ X).hom ≫ (ρ_ X).inv := by
  simp only [tensorPowSuccIso_hom, tensorPowAddIso_zero, eqToHom_refl, Category.comp_id]
  monoidal

/-- The inverse of `tensorPowSuccIso` at `0`. -/
@[simp]
theorem tensorPowSuccIso_zero_inv (X : C) :
    (tensorPowSuccIso X 0).inv = (ρ_ X).hom ≫ (λ_ X).inv :=
  Iso.inv_ext (by simp)

/-- Recursive step for appending a factor on the right of a tensor power. -/
theorem tensorPowSuccIso_succ_hom (X : C) (n : ℕ) :
    (tensorPowSuccIso X (n + 1)).hom =
      (α_ X (tensorPow X n) X).hom ≫ X ◁ (tensorPowSuccIso X n).hom := by
  have h : eqToHom (congrArg (tensorPow X) (Nat.add_comm 1 (n + 1))) =
      X ◁ eqToHom (congrArg (tensorPow X) (Nat.add_comm 1 n)) := by
    rw [MonoidalCategory.whiskerLeft_eqToHom]
  rw [tensorPowSuccIso_hom, tensorPowSuccIso_hom, tensorPowAddIso_succ_hom, h]
  monoidal

/-- Appending a factor to the first of two blocks and then joining them is joining the factor to
the second block. -/
@[reassoc]
theorem tensorPowSuccIso_hom_whiskerRight_tensorPowAddIso_hom (X : C) (m n : ℕ) :
    (tensorPowSuccIso X m).hom ▷ tensorPow X n ≫ (tensorPowAddIso X (m + 1) n).hom =
      (α_ (tensorPow X m) X (tensorPow X n)).hom ≫ (tensorPowAddIso X m (n + 1)).hom ≫
        eqToHom (congrArg (tensorPow X) (by omega)) := by
  have h := tensorPowAddIso_assoc X m 1 n
  rw [tensorPowSuccIso_hom, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    eqToHom_whiskerRight_tensorPowAddIso_hom X (Nat.add_comm 1 m), reassoc_of% h]
  rw [← cancel_mono (eqToHom (congrArg (tensorPow X) (by omega : n + (m + 1) = n + 1 + m)))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [tensorPowAddIso_succ_hom, tensorPowAddIso_zero]
  monoidal

/-- Joining two blocks and then appending a factor is appending the factor to the second block and
then joining. -/
@[reassoc]
theorem tensorPowAddIso_hom_whiskerRight_tensorPowSuccIso_hom (X : C) (m n : ℕ) :
    (tensorPowAddIso X m n).hom ▷ X ≫ (tensorPowSuccIso X (n + m)).hom =
      (α_ (tensorPow X m) (tensorPow X n) X).hom ≫ tensorPow X m ◁ (tensorPowSuccIso X n).hom ≫
        (tensorPowAddIso X m (n + 1)).hom ≫ eqToHom (congrArg (tensorPow X) (by omega)) := by
  have h := tensorPowAddIso_assoc X m n 1
  rw [tensorPowSuccIso_hom, tensorPowSuccIso_hom, ← whisker_exchange_assoc,
    reassoc_of% h, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc,
    whiskerLeft_eqToHom_tensorPowAddIso_hom_assoc X m (Nat.add_comm 1 n)]
  rw [← cancel_mono (eqToHom (congrArg (tensorPow X) (by omega : n + m + 1 = 1 + n + m)))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  monoidal

section AddComm

/-- The coherence isomorphism `tensorPow X m ⊗ tensorPow X n ≅ tensorPow X n ⊗ tensorPow X m`
which re-brackets the `m + n` factors, without permuting them. -/
def tensorPowAddCommIso (X : C) (m n : ℕ) :
    tensorPow X m ⊗ tensorPow X n ≅ tensorPow X n ⊗ tensorPow X m :=
  tensorPowAddIso X m n ≪≫ eqToIso (congrArg (tensorPow X) (Nat.add_comm n m)) ≪≫
    (tensorPowAddIso X n m).symm

/-- The defining formula of `tensorPowAddCommIso`, on morphisms. -/
theorem tensorPowAddCommIso_hom (X : C) (m n : ℕ) :
    (tensorPowAddCommIso X m n).hom = (tensorPowAddIso X m n).hom ≫
      eqToHom (congrArg (tensorPow X) (Nat.add_comm n m)) ≫ (tensorPowAddIso X n m).inv :=
  (rfl)

/-- Joining the two blocks after re-bracketing is joining them before. -/
@[reassoc (attr := simp)]
theorem tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom (X : C) (m n : ℕ) :
    (tensorPowAddCommIso X m n).hom ≫ (tensorPowAddIso X n m).hom =
      (tensorPowAddIso X m n).hom ≫ eqToHom (congrArg (tensorPow X) (Nat.add_comm n m)) := by
  simp [tensorPowAddCommIso_hom]

/-- Splitting into two blocks and then re-bracketing is splitting into the other two blocks. -/
@[reassoc (attr := simp)]
theorem tensorPowAddIso_inv_comp_tensorPowAddCommIso_hom (X : C) (m n : ℕ) :
    (tensorPowAddIso X m n).inv ≫ (tensorPowAddCommIso X m n).hom =
      eqToHom (congrArg (tensorPow X) (Nat.add_comm n m)) ≫ (tensorPowAddIso X n m).inv := by
  simp [tensorPowAddCommIso_hom]

/-- Re-bracketing in one direction and then in the other is the identity. -/
@[reassoc (attr := simp)]
theorem tensorPowAddCommIso_hom_comp_tensorPowAddCommIso_hom (X : C) (m n : ℕ) :
    (tensorPowAddCommIso X m n).hom ≫ (tensorPowAddCommIso X n m).hom =
      𝟙 (tensorPow X m ⊗ tensorPow X n) := by
  simp [tensorPowAddCommIso_hom]

/-- Re-bracketing in the other direction is the inverse. -/
@[simp]
theorem tensorPowAddCommIso_inv (X : C) (m n : ℕ) :
    (tensorPowAddCommIso X m n).inv = (tensorPowAddCommIso X n m).hom := by
  simp [tensorPowAddCommIso]

/-- Re-bracketing two blocks of the same length is the identity. -/
@[simp]
theorem tensorPowAddCommIso_self (X : C) (n : ℕ) :
    tensorPowAddCommIso X n n = Iso.refl (tensorPow X n ⊗ tensorPow X n) := by
  ext
  simp [tensorPowAddCommIso_hom]

/-- Re-bracketing with an empty second block changes only unitors. -/
theorem tensorPowAddCommIso_zero_right_hom (X : C) (m : ℕ) :
    (tensorPowAddCommIso X m 0).hom = (ρ_ (tensorPow X m)).hom ≫ (λ_ (tensorPow X m)).inv := by
  simp [tensorPowAddCommIso_hom, tensorPowAddIso_zero_right_hom]

/-- Re-bracketing with an empty first block changes only unitors. -/
theorem tensorPowAddCommIso_zero_left_hom (X : C) (n : ℕ) :
    (tensorPowAddCommIso X 0 n).hom = (λ_ (tensorPow X n)).hom ≫ (ρ_ (tensorPow X n)).inv := by
  simp [tensorPowAddCommIso_hom, tensorPowAddIso_zero_right_inv]

/-- Moving a joined pair of blocks to the left is moving the two blocks one after the other. -/
@[reassoc]
theorem whiskerLeft_tensorPowAddIso_hom_comp_tensorPowAddCommIso_hom (X : C) (m a b : ℕ) :
    tensorPow X m ◁ (tensorPowAddIso X a b).hom ≫ (tensorPowAddCommIso X m (b + a)).hom =
      (α_ _ _ _).inv ≫ (tensorPowAddCommIso X m a).hom ▷ tensorPow X b ≫ (α_ _ _ _).hom ≫
        tensorPow X a ◁ (tensorPowAddCommIso X m b).hom ≫ (α_ _ _ _).inv ≫
          (tensorPowAddIso X a b).hom ▷ tensorPow X m := by
  have h₁ := tensorPowAddIso_assoc X m a b
  have h₂ := tensorPowAddIso_assoc X a b m
  have h₃ := tensorPowAddIso_assoc X a m b
  -- Join all three blocks, and compare in the single tensor power `tensorPow X (m + (b + a))`.
  rw [← cancel_mono (tensorPowAddIso X (b + a) m).hom, ← cancel_epi (α_ _ _ _).hom]
  simp only [Category.assoc, tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom, Iso.hom_inv_id_assoc,
    h₂, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_eqToHom_tensorPowAddIso_hom_assoc X a (Nat.add_comm b m)]
  have h₁' : (α_ _ _ _).hom ≫ tensorPow X m ◁ (tensorPowAddIso X a b).hom ≫
      (tensorPowAddIso X m (b + a)).hom =
      (tensorPowAddIso X m a).hom ▷ tensorPow X b ≫ (tensorPowAddIso X (a + m) b).hom ≫
        eqToHom (congrArg (tensorPow X) (Nat.add_assoc b a m).symm) := by
    rw [reassoc_of% h₁]; simp
  have h₃' : (α_ _ _ _).hom ≫ tensorPow X a ◁ (tensorPowAddIso X m b).hom ≫
      (tensorPowAddIso X a (b + m)).hom =
      (tensorPowAddIso X a m).hom ▷ tensorPow X b ≫ (tensorPowAddIso X (m + a) b).hom ≫
        eqToHom (congrArg (tensorPow X) (Nat.add_assoc b m a).symm) := by
    rw [reassoc_of% h₃]; simp
  rw [reassoc_of% h₁', reassoc_of% h₃', ← comp_whiskerRight_assoc,
    tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom, comp_whiskerRight_assoc,
    eqToHom_whiskerRight_tensorPowAddIso_hom_assoc X (Nat.add_comm a m)]
  simp

/-- Moving a joined pair of blocks to the right is moving the two blocks one after the other. -/
@[reassoc]
theorem tensorPowAddIso_hom_whiskerRight_comp_tensorPowAddCommIso_hom (X : C) (m a b : ℕ) :
    (tensorPowAddIso X a b).hom ▷ tensorPow X m ≫ (tensorPowAddCommIso X (b + a) m).hom =
      (α_ _ _ _).hom ≫ tensorPow X a ◁ (tensorPowAddCommIso X b m).hom ≫ (α_ _ _ _).inv ≫
        (tensorPowAddCommIso X a m).hom ▷ tensorPow X b ≫ (α_ _ _ _).hom ≫
          tensorPow X m ◁ (tensorPowAddIso X a b).hom := by
  let e : (tensorPow X a ⊗ tensorPow X b) ⊗ tensorPow X m ≅
      tensorPow X m ⊗ (tensorPow X a ⊗ tensorPow X b) :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (tensorPowAddCommIso X b m) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorPowAddCommIso X a m) _ ≪≫ α_ _ _ _
  have h : tensorPow X m ◁ (tensorPowAddIso X a b).hom ≫ (tensorPowAddCommIso X m (b + a)).hom =
      e.inv ≫ (tensorPowAddIso X a b).hom ▷ tensorPow X m := by
    rw [whiskerLeft_tensorPowAddIso_hom_comp_tensorPowAddCommIso_hom]
    simp [e]
  rw [← Iso.eq_comp_inv, tensorPowAddCommIso_inv]
  calc _ = e.hom ≫ e.inv ≫ (tensorPowAddIso X a b).hom ▷ tensorPow X m := by simp
    _ = _ := by rw [← h]; simp [e]

/-- Moving a block of length one, with its trailing unit removed, from the right to the left end of
a tensor power is appending it on the right. -/
theorem whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom (X : C) (n : ℕ) :
    tensorPow X n ◁ (ρ_ X).inv ≫ (tensorPowAddCommIso X n 1).hom ≫ (ρ_ X).hom ▷ tensorPow X n =
      (tensorPowSuccIso X n).hom := by
  rw [tensorPowSuccIso_hom, ← tensorPowAddIso_one_hom,
    tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom]

/-- Moving a block of length one, with its trailing unit removed, from the left to the right end of
a tensor power is splitting off the last factor. -/
theorem rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_hom (X : C) (n : ℕ) :
    (ρ_ X).inv ▷ tensorPow X n ≫ (tensorPowAddCommIso X 1 n).hom ≫ tensorPow X n ◁ (ρ_ X).hom =
      (tensorPowSuccIso X n).inv := by
  rw [← tensorPowAddCommIso_inv, ← cancel_mono (tensorPowSuccIso X n).hom, Iso.inv_hom_id,
    ← whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom]
  simp

/-- Moving a block of length one, with its trailing unit removed, appends it on the right. -/
theorem whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_one_hom (X : C) (n : ℕ) :
    tensorPow X (n + 1) ◁ (ρ_ X).inv ≫ (tensorPowAddCommIso X (n + 1) 1).hom ≫
        (ρ_ X).hom ▷ tensorPow X (n + 1) =
      (α_ X (tensorPow X n) X).hom ≫ X ◁ (tensorPowSuccIso X n).hom := by
  rw [← tensorPowSuccIso_succ_hom, tensorPowSuccIso_hom, ← tensorPowAddIso_one_hom,
    tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom]

/-- Moving a block of length one, with its trailing unit removed, from the left to the right end
of a tensor power. This is the inverse of
`whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_one_hom`. -/
theorem rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_one_hom (X : C) (n : ℕ) :
    (ρ_ X).inv ▷ tensorPow X (n + 1) ≫ (tensorPowAddCommIso X 1 (n + 1)).hom ≫
        tensorPow X (n + 1) ◁ (ρ_ X).hom =
      X ◁ (tensorPowSuccIso X n).inv ≫ (α_ X (tensorPow X n) X).inv := by
  let e : tensorPow X (n + 1) ⊗ X ≅ X ⊗ tensorPow X (n + 1) :=
    whiskerLeftIso _ (ρ_ X).symm ≪≫ tensorPowAddCommIso X (n + 1) 1 ≪≫ whiskerRightIso (ρ_ X) _
  let e' : tensorPow X (n + 1) ⊗ X ≅ X ⊗ tensorPow X (n + 1) :=
    α_ X (tensorPow X n) X ≪≫ whiskerLeftIso X (tensorPowSuccIso X n)
  have h : e = e' := Iso.ext (whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_one_hom X n)
  simpa [e, e'] using congrArg Iso.inv h

end AddComm

section Map

/-- The `n`-th tensor power `f ⊗ₘ ⋯ ⊗ₘ f` of a morphism `f : X ⟶ Y`. -/
def tensorPowMap {X Y : C} (f : X ⟶ Y) : (n : ℕ) → tensorPow X n ⟶ tensorPow Y n
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => f ⊗ₘ tensorPowMap f n

/-- The zeroth tensor power of a morphism is the identity of the unit. -/
@[simp]
theorem tensorPowMap_zero {X Y : C} (f : X ⟶ Y) : tensorPowMap f 0 = 𝟙 (𝟙_ C) :=
  (rfl)

/-- The tensor power `tensorPowMap f (n + 1)` is `f ⊗ₘ tensorPowMap f n`. -/
theorem tensorPowMap_succ {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = f ⊗ₘ tensorPowMap f n :=
  (rfl)

/-- The tensor powers of an identity are identities. -/
@[simp]
theorem tensorPowMap_id (X : C) (n : ℕ) : tensorPowMap (𝟙 X) n = 𝟙 (tensorPow X n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tensorPowMap_succ, ih, id_tensorHom_id]

/-- The tensor powers of a composite are the composites of the tensor powers. -/
@[simp, reassoc]
theorem tensorPowMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n := by
  induction n with
  | zero => exact (Category.comp_id _).symm
  | succ n ih => simp only [tensorPowMap_succ, ih, tensorHom_comp_tensorHom]

/-- The tensor powers of an isomorphism, as an isomorphism. -/
def tensorPowMapIso {X Y : C} (e : X ≅ Y) (n : ℕ) : tensorPow X n ≅ tensorPow Y n where
  hom := tensorPowMap e.hom n
  inv := tensorPowMap e.inv n
  hom_inv_id := by rw [← tensorPowMap_comp, e.hom_inv_id, tensorPowMap_id]
  inv_hom_id := by rw [← tensorPowMap_comp, e.inv_hom_id, tensorPowMap_id]

/-- The tensor powers of an isomorphism, on morphisms. -/
@[simp]
theorem tensorPowMapIso_hom {X Y : C} (e : X ≅ Y) (n : ℕ) :
    (tensorPowMapIso e n).hom = tensorPowMap e.hom n :=
  (rfl)

/-- The tensor powers of an isomorphism, on inverses. -/
@[simp]
theorem tensorPowMapIso_inv {X Y : C} (e : X ≅ Y) (n : ℕ) :
    (tensorPowMapIso e n).inv = tensorPowMap e.inv n :=
  (rfl)

/-- The tensor powers of an identity isomorphism are identity isomorphisms. -/
@[simp]
theorem tensorPowMapIso_refl (X : C) (n : ℕ) :
    tensorPowMapIso (Iso.refl X) n = Iso.refl (tensorPow X n) :=
  Iso.ext (tensorPowMap_id X n)

/-- The block decompositions are natural. -/
@[reassoc]
theorem tensorPowAddIso_hom_naturality {X Y : C} (f : X ⟶ Y) (m n : ℕ) :
    (tensorPowMap f m ⊗ₘ tensorPowMap f n) ≫ (tensorPowAddIso Y m n).hom =
      (tensorPowAddIso X m n).hom ≫ tensorPowMap f (n + m) := by
  induction m with
  | zero => simp [tensorPowAddIso_zero, tensorPowMap_zero]
  | succ m ih =>
    -- `n + (m + 1)` is definitionally `n + m + 1`, so `tensorPowMap_succ` applies up to `rfl`;
    -- rewriting the exponent instead would change the type of `tensorPowMap f`.
    rw [tensorPowAddIso_succ_hom, tensorPowAddIso_succ_hom, tensorPowMap_succ,
      show tensorPowMap f (n + (m + 1)) = f ⊗ₘ tensorPowMap f (n + m) from rfl]
    calc _ = (α_ X (tensorPow X m) (tensorPow X n)).hom ≫
          (f ⊗ₘ ((tensorPowMap f m ⊗ₘ tensorPowMap f n) ≫ (tensorPowAddIso Y m n).hom)) := by
          monoidal
      _ = _ := by
          -- After the induction step, split `f ⊗ₘ -` into whiskerings so `monoidal` sees them.
          rw [ih, tensorHom_def', tensorHom_def' f]
          monoidal

/-- Transporting along an equality of exponents commutes with the tensor powers of a morphism. -/
@[reassoc]
theorem tensorPowMap_eqToHom {X Y : C} (f : X ⟶ Y) {m n : ℕ} (h : m = n) :
    tensorPowMap f m ≫ eqToHom (congrArg (tensorPow Y) h) =
      eqToHom (congrArg (tensorPow X) h) ≫ tensorPowMap f n := by
  subst h; simp

/-- Re-bracketing two blocks is natural. -/
@[reassoc]
theorem tensorPowAddCommIso_hom_naturality {X Y : C} (f : X ⟶ Y) (m n : ℕ) :
    (tensorPowMap f m ⊗ₘ tensorPowMap f n) ≫ (tensorPowAddCommIso Y m n).hom =
      (tensorPowAddCommIso X m n).hom ≫ (tensorPowMap f n ⊗ₘ tensorPowMap f m) := by
  rw [← cancel_mono (tensorPowAddIso Y n m).hom, Category.assoc, Category.assoc,
    tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom, tensorPowAddIso_hom_naturality_assoc,
    tensorPowAddIso_hom_naturality, tensorPowAddCommIso_hom_comp_tensorPowAddIso_hom_assoc,
    tensorPowMap_eqToHom f (Nat.add_comm n m)]

/-- Appending a factor on the right is natural. -/
@[reassoc]
theorem tensorPowSuccIso_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (tensorPowMap f n ⊗ₘ f) ≫ (tensorPowSuccIso Y n).hom =
      (tensorPowSuccIso X n).hom ≫ tensorPowMap f (n + 1) := by
  have h : (tensorPowMap f n ⊗ₘ f) ≫ tensorPow Y n ◁ (ρ_ Y).inv =
      tensorPow X n ◁ (ρ_ X).inv ≫ (tensorPowMap f n ⊗ₘ tensorPowMap f 1) := by
    rw [tensorPowMap_succ, tensorPowMap_zero]
    monoidal
  rw [tensorPowSuccIso_hom, tensorPowSuccIso_hom, reassoc_of% h,
    tensorPowAddIso_hom_naturality_assoc, tensorPowMap_eqToHom f (Nat.add_comm 1 n),
    Category.assoc, Category.assoc]

end Map

section Quotient

variable {X : C} {Q : ℕ → C} (r₀ : 𝟙_ C ⟶ Q 0) (m : ∀ n, X ⊗ Q n ⟶ Q (n + 1))

/-- The iterated product `tensorPow X n ⟶ Q n` of morphisms `m n : X ⊗ Q n ⟶ Q (n + 1)`, starting
from `r₀ : 𝟙_ C ⟶ Q 0`. -/
def _root_.Quiver.Hom.tensorPowQuotient : (n : ℕ) → (tensorPow X n ⟶ Q n)
  | 0 => r₀
  | n + 1 => X ◁ tensorPowQuotient n ≫ m n

/-- The iterated product with no factors is the first morphism. -/
@[simp]
theorem _root_.Quiver.Hom.tensorPowQuotient_zero : r₀.tensorPowQuotient m 0 = r₀ :=
  (rfl)

/-- The recursive step of the iterated product. -/
theorem _root_.Quiver.Hom.tensorPowQuotient_succ (n : ℕ) :
    r₀.tensorPowQuotient m (n + 1) = X ◁ r₀.tensorPowQuotient m n ≫ m n :=
  (rfl)

/-- The iterated product is an epimorphism if `r₀` and all `m n` are epimorphisms and tensoring with
`X` on the left preserves epimorphisms. -/
theorem _root_.Quiver.Hom.epi_tensorPowQuotient [(tensorLeft X).PreservesEpimorphisms] [Epi r₀]
    [∀ n, Epi (m n)] (n : ℕ) : Epi (r₀.tensorPowQuotient m n) := by
  induction n with
  | zero => rwa [Quiver.Hom.tensorPowQuotient_zero]
  | succ n ih =>
    rw [Quiver.Hom.tensorPowQuotient_succ]
    exact epi_comp _ _

end Quotient

end TauCeti
