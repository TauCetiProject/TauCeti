/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Cast.Basic

/-!
# Strassen preorders

A Strassen preorder on a type `R` with `0`, `1`, `+` and `*` is a preorder `le` for which the
commutative semiring identities hold up to the equivalence `AntisymmRel le`, which is compatible
with `+` and `*`, which orders the natural numbers `Nat.unaryCast n` as `ℕ` does, and which is
Archimedean: every `a` lies below `r * b` for some natural number `r` once `b` is not below `0`.
Asking for the identities only up to `AntisymmRel le` lets objects such as finite graphs and
tensors, which form a semiring only on isomorphism classes, carry a Strassen preorder without
passing to a quotient.

This file defines `IsStrassenPreorder` and its type `IsStrassenPreorder.Classes` of
`AntisymmRel le`-classes, which is an honest ordered commutative semiring: the operations and the
preorder descend to the classes, the identities become equalities and the preorder becomes a
partial order. This is the device through which statements about a Strassen preorder are proved
with the algebra of commutative semirings, for instance the binomial expansion of `(a + b) ^ n`.
In the semiring of classes every element is nonnegative, the natural numbers are ordered as in
`ℕ`, there are no zero divisors, and the Archimedean property reads `x ≤ r * y` for `y ≠ 0`.

## Main definitions

* `TauCeti.IsStrassenPreorder le`: `le` is a Strassen preorder.
* `TauCeti.IsStrassenPreorder.Classes hP`: the ordered commutative semiring of classes.
* `TauCeti.IsStrassenPreorder.toClasses hP`: the projection `R → hP.Classes`.

## Main results

* `TauCeti.isStrassenPreorder_le`: the order of an Archimedean ordered commutative semiring of
  characteristic zero with nonnegative elements, such as `ℕ`, is a Strassen preorder.
* `TauCeti.IsStrassenPreorder.exists_le_natCast_mul`: the Archimedean property in the classes.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, §2.3.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Definition 2.4.
* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
-/

public section

namespace TauCeti

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R]

/-- A Strassen preorder on `R`: a preorder `le` for which the commutative semiring identities
hold up to the equivalence `AntisymmRel le`, which is compatible with `+` and `*`, which orders
the natural numbers `Nat.unaryCast n` as `ℕ` does, and which is Archimedean: every `a` lies below
`r * b` for some natural number `r` once `b` is not below `0`. -/
structure IsStrassenPreorder (le : R → R → Prop) : Prop where
  /-- `le` is reflexive. -/
  refl_le : ∀ a, le a a
  /-- `le` is transitive. -/
  trans_le : ∀ a b c, le a b → le b c → le a c
  /-- Addition is commutative up to `le`. -/
  add_comm_le : ∀ a b, le (a + b) (b + a)
  /-- Addition is associative up to `AntisymmRel le`. -/
  add_assoc_equiv : ∀ a b c, AntisymmRel le (a + b + c) (a + (b + c))
  /-- `0` is a left identity for addition up to `AntisymmRel le`. -/
  zero_add_equiv : ∀ a, AntisymmRel le (0 + a) a
  /-- Multiplication is commutative up to `le`. -/
  mul_comm_le : ∀ a b, le (a * b) (b * a)
  /-- Multiplication is associative up to `AntisymmRel le`. -/
  mul_assoc_equiv : ∀ a b c, AntisymmRel le (a * b * c) (a * (b * c))
  /-- `1` is a left identity for multiplication up to `AntisymmRel le`. -/
  one_mul_equiv : ∀ a, AntisymmRel le (1 * a) a
  /-- `0` is absorbing for multiplication up to `AntisymmRel le`. -/
  zero_mul_equiv : ∀ a, AntisymmRel le (0 * a) 0
  /-- Multiplication distributes over addition up to `AntisymmRel le`. -/
  mul_add_equiv : ∀ a b c, AntisymmRel le (a * (b + c)) (a * b + a * c)
  /-- `le` is compatible with addition. -/
  add_right_mono : ∀ a b c, le a b → le (a + c) (b + c)
  /-- `le` is compatible with multiplication. -/
  mul_right_mono : ∀ a b c, le a b → le (a * c) (b * c)
  /-- `le` orders the natural numbers as `ℕ` does. -/
  unaryCast_le_iff : ∀ m n : ℕ, le (Nat.unaryCast m) (Nat.unaryCast n) ↔ m ≤ n
  /-- `le` is Archimedean: every `a` lies below a natural multiple of any `b` not below `0`. -/
  exists_le_unaryCast_mul : ∀ a b, ¬ le b 0 → ∃ r : ℕ, le a (Nat.unaryCast r * b)

/-- The order of an Archimedean ordered commutative semiring of characteristic zero in which every
element is nonnegative, such as `ℕ`, `ℚ≥0` or `ℝ≥0`, is a Strassen preorder. -/
theorem isStrassenPreorder_le {S : Type*} [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    [CharZero S] [Archimedean S] (h0 : ∀ a : S, 0 ≤ a) :
    IsStrassenPreorder (fun a b : S => a ≤ b) where
  refl_le := le_refl
  trans_le _ _ _ := le_trans
  add_comm_le a b := (add_comm a b).le
  add_assoc_equiv a b c := ⟨(add_assoc a b c).le, (add_assoc a b c).ge⟩
  zero_add_equiv a := ⟨(zero_add a).le, (zero_add a).ge⟩
  mul_comm_le a b := (mul_comm a b).le
  mul_assoc_equiv a b c := ⟨(mul_assoc a b c).le, (mul_assoc a b c).ge⟩
  one_mul_equiv a := ⟨(one_mul a).le, (one_mul a).ge⟩
  zero_mul_equiv a := ⟨(zero_mul a).le, (zero_mul a).ge⟩
  mul_add_equiv a b c := ⟨(mul_add a b c).le, (mul_add a b c).ge⟩
  add_right_mono _ _ c h := add_le_add_left h c
  mul_right_mono _ _ c h := mul_le_mul_of_nonneg_right h (h0 c)
  unaryCast_le_iff m n := by simp
  exists_le_unaryCast_mul a b hb := by
    obtain ⟨r, hr⟩ := Archimedean.arch a ((h0 b).lt_of_ne fun h => hb h.ge)
    exact ⟨r, by simpa [nsmul_eq_mul] using hr⟩

namespace IsStrassenPreorder

variable {le : R → R → Prop}

/-- A nonempty directed union of Strassen preorders is a Strassen preorder. -/
theorem sSup_of_directedOn {s : Set (R → R → Prop)} (hs : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) (h : ∀ r ∈ s, IsStrassenPreorder r) :
    IsStrassenPreorder (sSup s) := by
  obtain ⟨r, hr⟩ := hs
  have hr' := h r hr
  have inc := le_sSup hr
  have equiv {a b} (hab : AntisymmRel r a b) : AntisymmRel (sSup s) a b :=
    ⟨inc _ _ hab.1, inc _ _ hab.2⟩
  have mem {a b} : sSup s a b ↔ ∃ t ∈ s, t a b := binary_relation_sSup_iff s
  refine {
    refl_le := fun a => inc _ _ (hr'.refl_le a)
    trans_le := ?_
    add_comm_le := fun a b => inc _ _ (hr'.add_comm_le a b)
    add_assoc_equiv := fun a b c => equiv (hr'.add_assoc_equiv a b c)
    zero_add_equiv := fun a => equiv (hr'.zero_add_equiv a)
    mul_comm_le := fun a b => inc _ _ (hr'.mul_comm_le a b)
    mul_assoc_equiv := fun a b c => equiv (hr'.mul_assoc_equiv a b c)
    one_mul_equiv := fun a => equiv (hr'.one_mul_equiv a)
    zero_mul_equiv := fun a => equiv (hr'.zero_mul_equiv a)
    mul_add_equiv := fun a b c => equiv (hr'.mul_add_equiv a b c)
    add_right_mono := ?_
    mul_right_mono := ?_
    unaryCast_le_iff := ?_
    exists_le_unaryCast_mul := ?_ }
  · intro a b c hab hbc
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    obtain ⟨u, hu, hu'⟩ := mem.mp hbc
    obtain ⟨v, hv, htv, huv⟩ := hd t ht u hu
    exact le_sSup hv _ _ ((h v hv).trans_le a b c (htv _ _ ht') (huv _ _ hu'))
  · intro a b c hab
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    exact le_sSup ht _ _ ((h t ht).add_right_mono a b c ht')
  · intro a b c hab
    obtain ⟨t, ht, ht'⟩ := mem.mp hab
    exact le_sSup ht _ _ ((h t ht).mul_right_mono a b c ht')
  · intro m n
    refine ⟨fun hmn => ?_, fun hmn => inc _ _ ((hr'.unaryCast_le_iff m n).2 hmn)⟩
    obtain ⟨t, ht, ht'⟩ := mem.mp hmn
    exact ((h t ht).unaryCast_le_iff m n).1 ht'
  · intro a b hb
    obtain ⟨n, hn⟩ := hr'.exists_le_unaryCast_mul a b fun h₀ => hb (inc _ _ h₀)
    exact ⟨n, inc _ _ hn⟩

/-- Every Strassen preorder is contained in a maximal one. -/
theorem exists_maximal (hP : IsStrassenPreorder le) :
    ∃ r, le ≤ r ∧ Maximal IsStrassenPreorder r := by
  refine zorn_le_nonempty₀ {r | IsStrassenPreorder r} ?_ le hP
  intro s hs hc r hr
  exact ⟨sSup s, sSup_of_directedOn ⟨r, hr⟩ hc.directedOn (fun _ ht => hs ht),
    fun _ ht => le_sSup ht⟩

variable (hP : IsStrassenPreorder le)
include hP

/-- A Strassen preorder is a preorder. -/
theorem isPreorder : IsPreorder R le where
  refl := hP.refl_le
  trans := hP.trans_le

/-- Two-sided compatibility of a Strassen preorder with addition. -/
theorem add_le_add {a b c d : R} (h₁ : le a b) (h₂ : le c d) : le (a + c) (b + d) :=
  hP.trans_le _ _ _ (hP.add_right_mono _ _ _ h₁) <| hP.trans_le _ _ _ (hP.add_comm_le _ _) <|
    hP.trans_le _ _ _ (hP.add_right_mono _ _ _ h₂) (hP.add_comm_le _ _)

/-- Two-sided compatibility of a Strassen preorder with multiplication. -/
theorem mul_le_mul {a b c d : R} (h₁ : le a b) (h₂ : le c d) : le (a * c) (b * d) :=
  hP.trans_le _ _ _ (hP.mul_right_mono _ _ _ h₁) <| hP.trans_le _ _ _ (hP.mul_comm_le _ _) <|
    hP.trans_le _ _ _ (hP.mul_right_mono _ _ _ h₂) (hP.mul_comm_le _ _)

/-- The `AntisymmRel le`-classes of a Strassen preorder, that is, the antisymmetrization of
`le`. They form an ordered commutative semiring in which every element is nonnegative.

Its body is exposed so that the instances below can lift `+`, `*` and `≤` through the quotient. -/
@[expose] def Classes : Type _ :=
  @Antisymmetrization R le hP.isPreorder

/-- The projection of `R` onto the classes of a Strassen preorder. -/
@[expose] def toClasses : R → hP.Classes :=
  @toAntisymmetrization R le hP.isPreorder

/-- Two elements have the same class exactly when they are equivalent. -/
@[simp]
theorem toClasses_eq_toClasses {a b : R} :
    hP.toClasses a = hP.toClasses b ↔ AntisymmRel le a b :=
  @toAntisymmetrization_eq R le hP.isPreorder a b

/-- Induction principle for the classes of a Strassen preorder. -/
@[elab_as_elim]
protected theorem Classes.ind {p : hP.Classes → Prop} (h : ∀ a, p (hP.toClasses a))
    (x : hP.Classes) : p x :=
  @Antisymmetrization.ind R le hP.isPreorder p h x

/-- Every class is the class of an element. -/
theorem toClasses_surjective : Function.Surjective hP.toClasses :=
  Classes.ind hP fun a => ⟨a, rfl⟩

instance : Zero hP.Classes := ⟨hP.toClasses 0⟩

instance : One hP.Classes := ⟨hP.toClasses 1⟩

instance : Add hP.Classes :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h₁ _ _ h₂ => ⟨hP.add_le_add h₁.1 h₂.1, hP.add_le_add h₁.2 h₂.2⟩⟩

instance : Mul hP.Classes :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ => ⟨hP.mul_le_mul h₁.1 h₂.1, hP.mul_le_mul h₁.2 h₂.2⟩⟩

/-- The partial order of the classes is Mathlib's order on the antisymmetrization of `le`. -/
instance : PartialOrder hP.Classes :=
  letI : Preorder R := { le, le_refl := hP.refl_le, le_trans := hP.trans_le }
  instPartialOrderAntisymmetrization

@[simp]
theorem toClasses_zero : hP.toClasses 0 = 0 := rfl

@[simp]
theorem toClasses_one : hP.toClasses 1 = 1 := rfl

@[simp]
theorem toClasses_add (a b : R) : hP.toClasses (a + b) = hP.toClasses a + hP.toClasses b := rfl

@[simp]
theorem toClasses_mul (a b : R) : hP.toClasses (a * b) = hP.toClasses a * hP.toClasses b := rfl

/-- The order of the classes is induced by `le`. -/
@[simp]
theorem toClasses_le_toClasses {a b : R} : hP.toClasses a ≤ hP.toClasses b ↔ le a b := Iff.rfl

private theorem add_comm' (a b : R) : AntisymmRel le (a + b) (b + a) :=
  ⟨hP.add_comm_le a b, hP.add_comm_le b a⟩

private theorem mul_comm' (a b : R) : AntisymmRel le (a * b) (b * a) :=
  ⟨hP.mul_comm_le a b, hP.mul_comm_le b a⟩

instance : CommSemiring hP.Classes where
  nsmul := nsmulRec
  add_assoc := hP.toClasses_surjective.forall₃.2 fun a b c => by
    simpa only [← toClasses_add, toClasses_eq_toClasses] using hP.add_assoc_equiv a b c
  zero_add := hP.toClasses_surjective.forall.2 fun a => by
    simpa only [← toClasses_zero, ← toClasses_add, toClasses_eq_toClasses] using
      hP.zero_add_equiv a
  add_zero := hP.toClasses_surjective.forall.2 fun a => by
    have := hP.isPreorder
    simpa only [← toClasses_zero, ← toClasses_add, toClasses_eq_toClasses] using
      (hP.add_comm' a 0).trans (hP.zero_add_equiv a)
  add_comm := hP.toClasses_surjective.forall₂.2 fun a b => by
    simpa only [← toClasses_add, toClasses_eq_toClasses] using hP.add_comm' a b
  mul_assoc := hP.toClasses_surjective.forall₃.2 fun a b c => by
    simpa only [← toClasses_mul, toClasses_eq_toClasses] using hP.mul_assoc_equiv a b c
  one_mul := hP.toClasses_surjective.forall.2 fun a => by
    simpa only [← toClasses_one, ← toClasses_mul, toClasses_eq_toClasses] using
      hP.one_mul_equiv a
  mul_one := hP.toClasses_surjective.forall.2 fun a => by
    have := hP.isPreorder
    simpa only [← toClasses_one, ← toClasses_mul, toClasses_eq_toClasses] using
      (hP.mul_comm' a 1).trans (hP.one_mul_equiv a)
  zero_mul := hP.toClasses_surjective.forall.2 fun a => by
    simpa only [← toClasses_zero, ← toClasses_mul, toClasses_eq_toClasses] using
      hP.zero_mul_equiv a
  mul_zero := hP.toClasses_surjective.forall.2 fun a => by
    have := hP.isPreorder
    simpa only [← toClasses_zero, ← toClasses_mul, toClasses_eq_toClasses] using
      (hP.mul_comm' a 0).trans (hP.zero_mul_equiv a)
  left_distrib := hP.toClasses_surjective.forall₃.2 fun a b c => by
    simpa only [← toClasses_add, ← toClasses_mul, toClasses_eq_toClasses] using
      hP.mul_add_equiv a b c
  right_distrib := hP.toClasses_surjective.forall₃.2 fun a b c => by
    have := hP.isPreorder
    simpa only [← toClasses_add, ← toClasses_mul, toClasses_eq_toClasses] using
      (hP.mul_comm' _ c).trans <| (hP.mul_add_equiv c a b).trans
        ⟨hP.add_le_add (hP.mul_comm_le c a) (hP.mul_comm_le c b),
          hP.add_le_add (hP.mul_comm_le a c) (hP.mul_comm_le b c)⟩
  mul_comm := hP.toClasses_surjective.forall₂.2 fun a b => by
    simpa only [← toClasses_mul, toClasses_eq_toClasses] using hP.mul_comm' a b

/-- The class of the unary numeral `Nat.unaryCast n` is the natural number `n`. -/
@[simp]
theorem toClasses_unaryCast (n : ℕ) : hP.toClasses (Nat.unaryCast n) = n := by
  induction n with
  | zero => simp [Nat.unaryCast]
  | succ n ih => simp [Nat.unaryCast, ih]

/-- The class of the power `npowRec n a` is the `n`-th power of the class of `a`. -/
@[simp]
theorem toClasses_npowRec (n : ℕ) (a : R) : hP.toClasses (npowRec n a) = hP.toClasses a ^ n := by
  induction n with
  | zero => simp [npowRec]
  | succ n ih => simp [npowRec, ih, pow_succ]

/-- The natural numbers are ordered in the classes as in `ℕ`. -/
private theorem natCast_le_natCast {m n : ℕ} : (m : hP.Classes) ≤ n ↔ m ≤ n := by
  rw [← toClasses_unaryCast, ← toClasses_unaryCast, toClasses_le_toClasses, hP.unaryCast_le_iff]

instance : IsOrderedRing hP.Classes where
  add_le_add_left := hP.toClasses_surjective.forall₂.2 fun a b h =>
    hP.toClasses_surjective.forall.2 fun c => by
      simpa only [← toClasses_add, toClasses_le_toClasses] using
        hP.add_right_mono a b c (hP.toClasses_le_toClasses.1 h)
  zero_le_one := by exact_mod_cast hP.natCast_le_natCast.2 zero_le_one
  mul_le_mul_of_nonneg_left := hP.toClasses_surjective.forall.2 fun a _ =>
    hP.toClasses_surjective.forall₂.2 fun b c h => by
      simpa only [← toClasses_mul, toClasses_le_toClasses] using
        hP.mul_le_mul (hP.refl_le a) (hP.toClasses_le_toClasses.1 h)
  mul_le_mul_of_nonneg_right := hP.toClasses_surjective.forall.2 fun a _ =>
    hP.toClasses_surjective.forall₂.2 fun b c h => by
      simpa only [← toClasses_mul, toClasses_le_toClasses] using
        hP.mul_right_mono b c a (hP.toClasses_le_toClasses.1 h)

instance : CharZero hP.Classes where
  cast_injective _ _ h := le_antisymm (hP.natCast_le_natCast.1 h.le) (hP.natCast_le_natCast.1 h.ge)

/-- Every class of a Strassen preorder is nonnegative. -/
theorem zero_le (x : hP.Classes) : 0 ≤ x := by
  obtain ⟨a, rfl⟩ := hP.toClasses_surjective x
  have h := hP.mul_right_mono 0 1 a ((hP.toClasses_le_toClasses).1 zero_le_one)
  rwa [← hP.toClasses_le_toClasses, toClasses_mul, toClasses_mul, toClasses_zero, toClasses_one,
    zero_mul, one_mul] at h

/-- The Archimedean property of a Strassen preorder, read in its classes. -/
theorem exists_le_natCast_mul (x : hP.Classes) {y : hP.Classes} (hy : y ≠ 0) :
    ∃ r : ℕ, x ≤ r * y := by
  obtain ⟨a, rfl⟩ := hP.toClasses_surjective x
  obtain ⟨b, rfl⟩ := hP.toClasses_surjective y
  obtain ⟨r, hr⟩ := hP.exists_le_unaryCast_mul a b fun h => hy (le_antisymm h (hP.zero_le _))
  refine ⟨r, ?_⟩
  rw [← hP.toClasses_unaryCast, ← hP.toClasses_mul]
  exact hr

instance : NoZeroDivisors hP.Classes where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    by_contra! hxy
    obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul 1 hxy.1
    obtain ⟨s, hs⟩ := hP.exists_le_natCast_mul 1 hxy.2
    have h₁ : (1 : hP.Classes) ≤ r * s * (x * y) :=
      calc (1 : hP.Classes) = 1 * 1 := (one_mul 1).symm
        _ ≤ r * x * (s * y) := _root_.mul_le_mul hr hs zero_le_one (hP.zero_le _)
        _ = r * s * (x * y) := by ring
    rw [h, mul_zero] at h₁
    exact one_ne_zero (le_antisymm h₁ zero_le_one)

end IsStrassenPreorder

end TauCeti
