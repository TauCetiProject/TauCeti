/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Ordered products along Frobenius orbits

For a Frobenius matrix `C` mapping the fibre at `a ^ q` to the fibre at `a`, the linear
Frobenius over a field of size `q ^ d` acts by the product of the matrices at the successive
conjugates of `a`, starting on the left with `C a`. See Xu–Zhu, *Bessel F-isocrystals for
reductive groups*, §4.4.3, here using column vectors and pullback-to-original Frobenius.

The order and multiplicities matter. In particular, when the point is defined over a smaller
field, the product repeats once for each turn around its orbit. The product laws use only
monoids so that they apply both to residue field units and to their Teichmüller lifts.
-/

public section

namespace TauCeti

variable {A M N : Type*} [Monoid A] [Monoid M] [Monoid N]

/-- The ordered product of `C (a ^ (q ^ i))` for `0 ≤ i < d`, in increasing order of `i`. -/
def frobeniusProduct (q : ℕ) (C : A → M) (d : ℕ) (a : A) : M :=
  ((List.range d).map fun i ↦ C (a ^ (q ^ i))).prod

variable (q : ℕ) (C : A → M) (d e : ℕ) (a : A)

theorem frobeniusProduct_def :
    frobeniusProduct q C d a = ((List.range d).map fun i ↦ C (a ^ (q ^ i))).prod :=
  (rfl)

@[simp]
theorem frobeniusProduct_zero : frobeniusProduct q C 0 a = 1 := (rfl)

@[simp]
theorem frobeniusProduct_one : frobeniusProduct q C 1 a = C a := by
  simp [frobeniusProduct_def]

/-- Split off the last factor of a Frobenius product. -/
theorem frobeniusProduct_succ :
    frobeniusProduct q C (d + 1) a = frobeniusProduct q C d a * C (a ^ (q ^ d)) := by
  simp only [frobeniusProduct_def, List.prod_range_succ]

/-- Concatenation continues at the last fibre of the first segment. -/
theorem frobeniusProduct_add :
    frobeniusProduct q C (d + e) a =
      frobeniusProduct q C d a * frobeniusProduct q C e (a ^ (q ^ d)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [← Nat.add_assoc, frobeniusProduct_succ, ih, frobeniusProduct_succ, mul_assoc,
      pow_add, pow_mul]

/-- Passage to a constant extension of degree `d` groups the factors into blocks of length `d`. -/
theorem frobeniusProduct_mul :
    frobeniusProduct q C (d * e) a =
      frobeniusProduct (q ^ d) (frobeniusProduct q C d) e a := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, frobeniusProduct_add, ih, frobeniusProduct_succ, pow_mul]

/-- A point fixed by the degree-`d` Frobenius contributes the `e`-th power over degree `d * e`. -/
theorem frobeniusProduct_mul_of_pow_eq {q d : ℕ} {a : A} (ha : a ^ (q ^ d) = a)
    (C : A → M) (e : ℕ) :
    frobeniusProduct q C (d * e) a = frobeniusProduct q C d a ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, Nat.add_comm, frobeniusProduct_add, ha, ih, pow_succ']

/-- Frobenius products commute with multiplicative maps, including extension of coefficients. -/
theorem map_frobeniusProduct {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) :
    f (frobeniusProduct q C d a) = frobeniusProduct q (f ∘ C) d a := by
  simp [frobeniusProduct_def, map_list_prod, Function.comp_def]

/-- A constant twist accumulates one scalar for each step. In particular a half Tate twist
by the inverse of a chosen square root of `q` scales the degree-`d` matrix by its `d`-th power. -/
theorem frobeniusProduct_smul {S : Type*} [Monoid S] [MulAction S M]
    [IsScalarTower S M M] [SMulCommClass S M M] (c : S) :
    frobeniusProduct q (fun x ↦ c • C x) d a = c ^ d • frobeniusProduct q C d a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [frobeniusProduct_succ, ih, frobeniusProduct_succ, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ]

/-- A fibrewise intertwining relation iterates with its right endpoint transported by Frobenius. -/
theorem frobeniusProduct_mul_of_intertwines {C D P : A → M}
    (h : ∀ x, C x * P (x ^ q) = P x * D x) :
    frobeniusProduct q C d a * P (a ^ (q ^ d)) = P a * frobeniusProduct q D d a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [frobeniusProduct_succ, pow_succ, pow_mul, mul_assoc, h, ← mul_assoc, ih,
      mul_assoc, frobeniusProduct_succ]

/-- Over a finite extension `L / k`, the number of repetitions of the product at a point of
the multiplicative group is the extension degree divided by its residue degree. -/
theorem FiniteField.frobeniusProduct_finrank (k : Type*) [Field k] [Finite k]
    {L : Type*} [Field L] [Finite L] [Algebra k L] (C : Lˣ → M) (a : Lˣ) :
    frobeniusProduct (Nat.card k) C (Module.finrank k L) a =
      frobeniusProduct (Nat.card k) C (minpoly k (a : L)).natDegree a ^
        (Module.finrank k L / (minpoly k (a : L)).natDegree) := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  have hi := Algebra.IsIntegral.isIntegral (R := k) (a : L)
  have hfix : a ^ (Fintype.card k ^ (minpoly k (a : L)).natDegree) = a := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_card_pow_natDegree_minpoly k hi]
  have hd : (minpoly k (a : L)).natDegree ∣ Module.finrank k L := by
    apply (pow_card_pow_eq_self_iff (minpoly.irreducible hi) (minpoly.aeval k _)).mp
    let := Fintype.ofFinite L
    rw [← Module.card_eq_pow_finrank, _root_.FiniteField.pow_card]
  rw [← frobeniusProduct_mul_of_pow_eq hfix, Nat.mul_div_cancel' hd]

end TauCeti
