/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.ModEq
public import TauCeti.Data.Nat.Bit.Field

/-!
# Counting with bit planes

Let `xs` be a list of natural numbers used as bit masks. For every position `i`, some of the
masks have bit `i` set; this file counts them for all the positions at once. The counts are kept
in *bit planes*: a list `ps` of bit masks stands for the function sending a position `i` to the
number whose binary digits are the bits `i` of the entries of `ps`, the first entry holding the
lowest digit (`Nat.bitPlanesValue`). Adding a mask to all these numbers together is a ripple-carry
addition on the planes, two bitwise operations for each plane (`Nat.addBitPlanes`), so the sum of
a list of masks costs a number of operations independent of the number of positions
(`Nat.sumBitPlanes`).

The planes of the sum of `xs` are themselves bit masks: bit `i` of plane `j` is the binary digit
`j` of the number of the entries of `xs` with bit `i` set, reduced modulo `2 ^ k` for `k` planes
(`Nat.testBit_getD_sumBitPlanes`). In particular a plane has the same bit at two positions where
these numbers agree (`Nat.testBit_eq_of_mem_sumBitPlanes`), which is how a relation that a
permutation preserves gives bit masks that it preserves.

## Main definitions

* `Nat.bitPlanesValue`: the number held at a position by a list of bit planes.
* `Nat.addBitPlanes`: the bit planes with a bit mask added.
* `Nat.sumBitPlanes`: the sum of a list of bit masks in `k` bit planes.
* `Nat.bitPlanesCell`: the positions of a bit mask at which every plane has the same bit as at a
  given position.

## Main results

* `Nat.bitPlanesValue_addBitPlanes`: adding a mask adds its bit to the number at each position,
  modulo `2 ^ k` for `k` planes.
* `Nat.bitPlanesValue_sumBitPlanes`: the number at a position of the sum of a list of masks is
  the number of the masks with that bit set, modulo `2 ^ k`.
* `Nat.testBit_getD_sumBitPlanes`, `Nat.testBit_eq_of_mem_sumBitPlanes`: the bits of the planes
  of a sum.
* `Nat.testBit_bitPlanesCell`, `Nat.testBit_bitPlanesCell_eq_true_iff`: the bits of
  `Nat.bitPlanesCell`.
* `Nat.eq_of_bitPlanesCell_eq_two_pow`: a position is determined by its bits in the planes when
  its cell is a single position.
-/

public section

namespace Nat

/-- **The number held at the position `i` by the bit planes `ps`**: its binary digit `j` is the
bit `i` of the entry `j` of `ps`. -/
def bitPlanesValue : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, i => (p.testBit i).toNat + 2 * bitPlanesValue ps i

@[simp]
theorem bitPlanesValue_nil (i : ℕ) : bitPlanesValue [] i = 0 := by
  rw [bitPlanesValue]

@[simp]
theorem bitPlanesValue_cons (p : ℕ) (ps : List ℕ) (i : ℕ) :
    bitPlanesValue (p :: ps) i = (p.testBit i).toNat + 2 * bitPlanesValue ps i := by
  rw [bitPlanesValue]

/-- The number held by `k` bit planes is less than `2 ^ k`. -/
theorem bitPlanesValue_lt (ps : List ℕ) (i : ℕ) : bitPlanesValue ps i < 2 ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := Bool.toNat_le (p.testBit i)
    rw [bitPlanesValue_cons, List.length_cons, pow_succ]
    omega

/-- The binary digit `j` of the number held at the position `i` is the bit `i` of plane `j`. -/
theorem testBit_bitPlanesValue (ps : List ℕ) (i j : ℕ) :
    (bitPlanesValue ps i).testBit j = (ps.getD j 0).testBit i := by
  induction ps generalizing j with
  | nil => simp
  | cons p ps ih =>
    have hp := Bool.toNat_le (p.testBit i)
    cases j with
    | zero =>
      rw [bitPlanesValue_cons, testBit_zero, List.getD_cons_zero]
      cases p.testBit i <;> simp
    | succ j =>
      rw [bitPlanesValue_cons, testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      omega

/-- The bit planes holding the zero function. -/
@[simp]
theorem bitPlanesValue_replicate_zero (k i : ℕ) : bitPlanesValue (List.replicate k 0) i = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-! ### Adding a bit mask -/

/-- **The bit planes `ps` with the bit mask `c` added**: the number held at each position grows by
the bit of `c` at that position, modulo `2 ^ k` for `k` planes
(`Nat.bitPlanesValue_addBitPlanes`). The mask is added to the first plane by exclusive or, and
the carry, the conjunction of the two, is added to the remaining planes in the same way
(`Nat.addBitPlanes_cons`). The right fold over the planes builds a loop, a function of the carry
into the planes still to be read and of the planes already written, last one first. The loop
passes each new plane and each carry through `Nat.force` and returns only when it has read every
plane, so that the kernel evaluates the result completely before it is used. -/
@[expose]
def addBitPlanes (ps : List ℕ) (c : ℕ) : List ℕ :=
  ps.foldr
    (fun p loop c acc ↦
      force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦ loop c' (q :: acc))
    (fun _ acc ↦ acc.reverse) c []

/-- The loop of `Nat.addBitPlanes`, started with the planes `acc` already written. -/
private theorem foldr_addBitPlanes (ps : List ℕ) (c : ℕ) (acc : List ℕ) :
    ps.foldr
        (fun p loop c acc ↦
          force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦ loop c' (q :: acc))
        (fun _ acc ↦ acc.reverse) c acc = acc.reverse ++ addBitPlanes ps c := by
  induction ps generalizing c acc with
  | nil => simp [addBitPlanes]
  | cons p ps ih =>
    rw [addBitPlanes, List.foldr_cons, force_eq, force_eq, force_eq, force_eq, ih, ih _ [_]]
    simp

@[simp]
theorem addBitPlanes_nil (c : ℕ) : addBitPlanes [] c = [] :=
  (rfl)

@[simp]
theorem addBitPlanes_cons (p : ℕ) (ps : List ℕ) (c : ℕ) :
    addBitPlanes (p :: ps) c = (p ^^^ c) :: addBitPlanes ps (p &&& c) := by
  rw [addBitPlanes, List.foldr_cons, force_eq, force_eq, foldr_addBitPlanes]
  rfl

@[simp]
theorem length_addBitPlanes (ps : List ℕ) (c : ℕ) : (addBitPlanes ps c).length = ps.length := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- **Adding a bit mask to bit planes** adds the bit of the mask at each position to the number
held there, modulo `2 ^ k` for `k` planes. -/
theorem bitPlanesValue_addBitPlanes (ps : List ℕ) (c i : ℕ) :
    bitPlanesValue (addBitPlanes ps c) i ≡ bitPlanesValue ps i + (c.testBit i).toNat
      [MOD 2 ^ ps.length] := by
  induction ps generalizing c with
  | nil => simp [Nat.modEq_one]
  | cons p ps ih =>
    have h := (ih (p &&& c)).mul_left' 2
    rw [← pow_succ'] at h
    rw [addBitPlanes_cons, bitPlanesValue_cons, bitPlanesValue_cons, List.length_cons]
    have e : (p.testBit i).toNat + 2 * bitPlanesValue ps i + (c.testBit i).toNat =
        ((p ^^^ c).testBit i).toNat +
          2 * (bitPlanesValue ps i + ((p &&& c).testBit i).toNat) := by
      rw [testBit_xor, testBit_and]
      cases p.testBit i <;> cases c.testBit i <;> simp <;> omega
    rw [e]
    exact h.add_left _

/-! ### The sum of a list of bit masks -/

/-- **The sum of the bit masks `xs` in `k` bit planes**: the number held at a position is the
number of the entries of `xs` that have the bit at that position set, modulo `2 ^ k`
(`Nat.bitPlanesValue_sumBitPlanes`). The right fold over the masks builds a loop, a function of
the planes holding the sum of the masks already read. The loop adds the masks one at a time
(`Nat.sumBitPlanes_eq_foldl`) and inspects the planes after each addition, so that the kernel
evaluates them before it goes on. -/
@[expose]
def sumBitPlanes (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldr
    (fun x loop ps ↦
      match addBitPlanes ps x with
      | [] => []
      | q :: qs => loop (q :: qs))
    id (List.replicate k 0)

/-- The loop of `Nat.sumBitPlanes`, started with the planes `ps`. -/
private theorem foldr_sumBitPlanes (xs ps : List ℕ) :
    xs.foldr
        (fun x loop ps ↦
          match addBitPlanes ps x with
          | [] => []
          | q :: qs => loop (q :: qs))
        id ps = xs.foldl addBitPlanes ps := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, List.foldl_cons]
    cases h : addBitPlanes ps x with
    | nil =>
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ih' => rw [List.foldl_cons, addBitPlanes_nil, ← ih']
    | cons q qs => exact ih _

/-- The sum of a list of bit masks is obtained by adding them one at a time to planes of zeros. -/
theorem sumBitPlanes_eq_foldl (k : ℕ) (xs : List ℕ) :
    sumBitPlanes k xs = xs.foldl addBitPlanes (List.replicate k 0) :=
  foldr_sumBitPlanes xs _

@[simp]
theorem length_sumBitPlanes (k : ℕ) (xs : List ℕ) : (sumBitPlanes k xs).length = k := by
  rw [sumBitPlanes_eq_foldl]
  generalize hps : List.replicate k 0 = ps
  have hk : ps.length = k := by simp [← hps]
  clear hps
  induction xs generalizing ps with
  | nil => exact hk
  | cons x _ ih => exact ih _ (by simpa using hk)

/-- **The number held at a position by the sum of a list of bit masks** is the number of the
masks with the bit at that position set, modulo `2 ^ k` for `k` planes. -/
theorem bitPlanesValue_sumBitPlanes (k : ℕ) (xs : List ℕ) (i : ℕ) :
    bitPlanesValue (sumBitPlanes k xs) i = xs.countP (fun x ↦ x.testBit i) % 2 ^ k := by
  have key : ∀ ps : List ℕ, ps.length = k →
      bitPlanesValue (xs.foldl addBitPlanes ps) i ≡
        bitPlanesValue ps i + xs.countP (fun x ↦ x.testBit i) [MOD 2 ^ k] := by
    induction xs with
    | nil => exact fun ps _ ↦ Nat.ModEq.refl _
    | cons x xs ih =>
      intro ps hps
      have h := bitPlanesValue_addBitPlanes ps x i
      rw [hps] at h
      have e : bitPlanesValue ps i + (x :: xs).countP (fun x ↦ x.testBit i) =
          bitPlanesValue ps i + (x.testBit i).toNat + xs.countP (fun x ↦ x.testBit i) := by
        rw [List.countP_cons]
        cases x.testBit i <;> simp
        omega
      rw [e]
      exact (ih _ (by simpa using hps)).trans (h.add_right _)
  have h := key _ (List.length_replicate (n := k) (a := 0))
  rw [bitPlanesValue_replicate_zero, zero_add, ← sumBitPlanes_eq_foldl] at h
  have hlt := bitPlanesValue_lt (sumBitPlanes k xs) i
  rw [length_sumBitPlanes] at hlt
  rw [← h, Nat.mod_eq_of_lt hlt]

/-- **The bits of the planes of a sum.** Bit `i` of plane `j` of the sum of the bit masks `xs` in
`k` planes is the binary digit `j` of the number of the entries of `xs` with bit `i` set, reduced
modulo `2 ^ k`. -/
theorem testBit_getD_sumBitPlanes (k : ℕ) (xs : List ℕ) (j i : ℕ) :
    ((sumBitPlanes k xs).getD j 0).testBit i =
      (xs.countP (fun x ↦ x.testBit i) % 2 ^ k).testBit j := by
  rw [← testBit_bitPlanesValue, bitPlanesValue_sumBitPlanes]

/-- A plane of the sum of a list of bit masks has the same bit at two positions for which the
same number of the masks have their bit set. -/
theorem testBit_eq_of_mem_sumBitPlanes {k : ℕ} {xs : List ℕ} {p : ℕ}
    (hp : p ∈ sumBitPlanes k xs) {i i' : ℕ}
    (h : xs.countP (fun x ↦ x.testBit i) = xs.countP (fun x ↦ x.testBit i')) :
    p.testBit i = p.testBit i' := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [← List.getD_eq_getElem _ 0 hj, testBit_getD_sumBitPlanes, testBit_getD_sumBitPlanes, h]

/-! ### The positions at which bit planes agree with a given position -/

/-- **The positions of the bit mask `K` at which every plane of `ps` has the same bit as at the
position `z`** (`Nat.testBit_bitPlanesCell`): the part containing `z` of the partition of `K` cut
out by the planes. Each plane replaces the mask by its intersection with the plane or with the
complement of the plane, and the result passes through `Nat.force`, so that the kernel evaluates
it before it reads the next plane. -/
@[expose]
def bitPlanesCell : List ℕ → ℕ → ℕ → ℕ
  | [], K, _ => K
  | p :: ps, K, z =>
    force (bif p.testBit z then Nat.land K p else Nat.xor K (Nat.land K p)) fun K' ↦
      bitPlanesCell ps K' z

@[simp]
theorem bitPlanesCell_nil (K z : ℕ) : bitPlanesCell [] K z = K := by
  rw [bitPlanesCell]

@[simp]
theorem bitPlanesCell_cons (p : ℕ) (ps : List ℕ) (K z : ℕ) :
    bitPlanesCell (p :: ps) K z =
      bitPlanesCell ps (bif p.testBit z then K &&& p else K ^^^ (K &&& p)) z := by
  rw [bitPlanesCell, force_eq]
  rfl

/-- A position `i` lies in `Nat.bitPlanesCell ps K z` exactly when it lies in `K` and every plane
of `ps` has the same bit at `i` as at `z`. -/
theorem testBit_bitPlanesCell (ps : List ℕ) (K z i : ℕ) :
    (bitPlanesCell ps K z).testBit i =
      (K.testBit i && ps.all fun p ↦ p.testBit i == p.testBit z) := by
  induction ps generalizing K with
  | nil => simp
  | cons p ps ih =>
    rw [bitPlanesCell_cons, ih, List.all_cons, ← Bool.and_assoc]
    congr 1
    cases hz : p.testBit z <;> cases hi : p.testBit i <;> simp [hi]

/-- A position lies in `Nat.bitPlanesCell ps K z` exactly when it lies in `K` and every plane of
`ps` has the same bit there as at `z`. -/
theorem testBit_bitPlanesCell_eq_true_iff {ps : List ℕ} {K z i : ℕ} :
    (bitPlanesCell ps K z).testBit i = true ↔
      K.testBit i = true ∧ ∀ p ∈ ps, p.testBit i = p.testBit z := by
  simp [testBit_bitPlanesCell]

/-- If the planes of `ps` tell the position `z` apart from all the other positions of `K`, then a
position of `K` at which every plane has the same bit as at `z` is `z`. -/
theorem eq_of_bitPlanesCell_eq_two_pow {ps : List ℕ} {K z i : ℕ}
    (hz : bitPlanesCell ps K z = 2 ^ z) (hK : K.testBit i = true)
    (h : ∀ p ∈ ps, p.testBit i = p.testBit z) : i = z := by
  have hi := testBit_bitPlanesCell_eq_true_iff.mpr ⟨hK, h⟩
  rw [hz, testBit_two_pow, decide_eq_true_eq] at hi
  exact hi.symm

end Nat
