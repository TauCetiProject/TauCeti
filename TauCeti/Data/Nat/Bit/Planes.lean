/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import TauCeti.Data.Nat.Bit.Field
import TauCeti.Data.Nat.Bitwise

/-!
# Counting with bit planes

Let `xs` be a list of natural numbers used as bit masks. For every position `i`, some of the
masks have bit `i` set; this file counts them for all the positions at once. The counts are kept
in *bit planes*: a list `ps` of bit masks stands for the function sending a position `i` to the
number whose binary digits are the bits `i` of the entries of `ps`, the first entry holding the
lowest digit (`Nat.bitPlanesValue`). Adding a mask to all these numbers together is a ripple-carry
addition on the planes, two bitwise operations for each plane (`Nat.addBitPlanes`), so the sum of
a list of masks costs a number of operations independent of the number of positions
(`Nat.sumBitPlanes`). The numbers held by two lists of planes are added in the same way
(`List.addBitPlaneLists`), so the sums over the parts of a list give the sum over the list without
reading the masks again (`List.addBitPlaneLists_sumBitPlanes`).

The planes of the sum of `xs` are themselves bit masks: bit `i` of plane `j` is the binary digit
`j` of the number of the entries of `xs` with bit `i` set, reduced modulo `2 ^ k` for `k` planes
(`Nat.testBit_getD_sumBitPlanes`). In particular a plane has the same bit at two positions where
these numbers agree (`Nat.testBit_eq_of_mem_sumBitPlanes`), which is how a relation that a
permutation preserves gives bit masks that it preserves.

## Main definitions

* `Nat.bitPlanesValue`: the number held at a position by a list of bit planes, an abbreviation
  for `Nat.ofDigits 2` of the bits of the planes at that position.
* `Nat.addBitPlanes`: the bit planes with a bit mask added; `List.addBitPlanesThen` is the form
  that the kernel evaluates.
* `Nat.sumBitPlanes`: the sum of a list of bit masks in `k` bit planes.
* `List.addBitPlaneLists`: two lists of bit planes added to each other; `List.addBitPlanePairs`
  adds the lists of a list in pairs.
* `Nat.bitPlanesCell`: the positions of a bit mask at which every plane has the same bit as at a
  given position.

## Main results

* `Nat.bitPlanesValue_addBitPlanes`: adding a mask adds its bit to the number at each position,
  modulo `2 ^ k` for `k` planes.
* `Nat.bitPlanesValue_sumBitPlanes`: the number at a position of the sum of a list of masks is
  the number of the masks with that bit set, modulo `2 ^ k`.
* `Nat.testBit_getD_sumBitPlanes`, `Nat.testBit_eq_of_mem_sumBitPlanes`: the bits of the planes
  of a sum.
* `List.bitPlanesValue_addBitPlaneLists`, `List.addBitPlaneLists_sumBitPlanes`: adding two lists of
  `k` planes adds the numbers at each position, modulo `2 ^ k`; two partial sums of a list of
  masks add up to its sum.
* `Nat.testBit_bitPlanesCell`, `Nat.testBit_bitPlanesCell_eq_true_iff`: the bits of
  `Nat.bitPlanesCell`.
* `Nat.eq_of_bitPlanesCell_eq_two_pow`: a position is determined by its bits in the planes when
  its cell is a single position.
-/

public section

namespace Nat

/-- **The number held at the position `i` by the bit planes `ps`**: the number with the binary
digits `(p.testBit i).toNat` for `p` in `ps`, the first entry of `ps` giving the lowest digit. Its
binary digit `j` is the bit `i` of the entry `j` of `ps` (`Nat.testBit_bitPlanesValue`). -/
abbrev bitPlanesValue (ps : List ℕ) (i : ℕ) : ℕ :=
  ofDigits 2 (ps.map fun p ↦ (p.testBit i).toNat)

/-- The binary digit `j` of the number held at the position `i` is the bit `i` of plane `j`. -/
theorem testBit_bitPlanesValue (ps : List ℕ) (i j : ℕ) :
    (bitPlanesValue ps i).testBit j = (ps.getD j 0).testBit i := by
  induction ps generalizing j with
  | nil => simp [bitPlanesValue]
  | cons p ps ih =>
    have hp := Bool.toNat_le (p.testBit i)
    cases j with
    | zero =>
      rw [bitPlanesValue, List.map_cons, ofDigits_cons, testBit_zero, List.getD_cons_zero]
      cases p.testBit i <;> simp
    | succ j =>
      rw [bitPlanesValue, List.map_cons, ofDigits_cons, testBit_succ, List.getD_cons_succ, ← ih,
        bitPlanesValue]
      congr 1
      omega

/-- The number held at a position by `k` bit planes is less than `2 ^ k`. -/
theorem _root_.List.bitPlanesValue_lt (ps : List ℕ) (i : ℕ) :
    bitPlanesValue ps i < 2 ^ ps.length := by
  simpa only [List.length_map] using
    ofDigits_lt_base_pow_length (l := ps.map fun p ↦ (p.testBit i).toNat) one_lt_two
      (by simp [Bool.toNat_lt])

/-- Planes of zeros hold the number `0` at every position. -/
@[simp]
theorem bitPlanesValue_replicate_zero (k i : ℕ) :
    bitPlanesValue (List.replicate k 0) i = 0 := by
  rw [bitPlanesValue, List.map_replicate, zero_testBit, Bool.toNat_false, ofDigits_replicate_zero]

/-- Two lists of `k` bit planes that hold the same number at every position are equal. -/
theorem eq_of_forall_bitPlanesValue_eq {ps qs : List ℕ} (hl : ps.length = qs.length)
    (h : ∀ i, bitPlanesValue ps i = bitPlanesValue qs i) : ps = qs := by
  refine List.ext_getElem hl fun j hj hj' ↦ eq_of_testBit_eq fun i ↦ ?_
  rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hj', ← testBit_bitPlanesValue,
    ← testBit_bitPlanesValue, h]

/-! ### Adding the numbers held by two lists of bit planes -/

/-- **The bit planes `ps` and `qs` added to each other and to the bit mask `c`**: the number held
at a position is the sum of the two numbers held there and of the bit of `c`, modulo `2 ^ k` for
two lists of `k` planes (`List.bitPlanesValue_addBitPlaneLists`). This is a ripple-carry addition
with the carry `c` into the first plane; it stops at the end of the shorter list. -/
@[expose]
def _root_.List.addBitPlaneLists : List ℕ → List ℕ → ℕ → List ℕ
  | p :: ps, q :: qs, c =>
    (p ^^^ q ^^^ c) :: ps.addBitPlaneLists qs ((p &&& q) ||| ((p ^^^ q) &&& c))
  | _, _, _ => []

@[simp]
theorem _root_.List.nil_addBitPlaneLists (qs : List ℕ) (c : ℕ) :
    [].addBitPlaneLists qs c = [] := by
  rw [List.addBitPlaneLists]
  simp

@[simp]
theorem _root_.List.addBitPlaneLists_nil (ps : List ℕ) (c : ℕ) :
    ps.addBitPlaneLists [] c = [] := by
  rw [List.addBitPlaneLists]
  simp

@[simp]
theorem _root_.List.cons_addBitPlaneLists_cons (ps qs : List ℕ) (p q c : ℕ) :
    (p :: ps).addBitPlaneLists (q :: qs) c =
      (p ^^^ q ^^^ c) :: ps.addBitPlaneLists qs ((p &&& q) ||| ((p ^^^ q) &&& c)) := by
  rw [List.addBitPlaneLists]

@[simp]
theorem _root_.List.length_addBitPlaneLists (ps qs : List ℕ) (c : ℕ) :
    (ps.addBitPlaneLists qs c).length = min ps.length qs.length := by
  induction ps generalizing qs c with
  | nil => simp
  | cons p ps ih => cases qs <;> simp [ih]

/-- **Adding two lists of bit planes and a bit mask** adds the numbers held at each position and
the bit of the mask, modulo `2 ^ k` when the shorter list has `k` planes. -/
theorem _root_.List.bitPlanesValue_addBitPlaneLists (ps qs : List ℕ) (c i : ℕ) :
    bitPlanesValue (ps.addBitPlaneLists qs c) i ≡
      bitPlanesValue ps i + bitPlanesValue qs i + (c.testBit i).toNat
        [MOD 2 ^ min ps.length qs.length] := by
  induction ps generalizing qs c with
  | nil => simp [Nat.modEq_one]
  | cons p ps ih =>
    cases qs with
    | nil => simp [Nat.modEq_one]
    | cons q qs =>
      have h := (ih qs ((p &&& q) ||| ((p ^^^ q) &&& c))).mul_left' 2
      rw [← pow_succ', ← Nat.succ_min_succ] at h
      simp only [List.cons_addBitPlaneLists_cons, bitPlanesValue, List.map_cons, ofDigits_cons,
        List.length_cons] at h ⊢
      -- one column of the addition: the sum of three bits, with its carry
      have e (v w : ℕ) : (p.testBit i).toNat + 2 * v + ((q.testBit i).toNat + 2 * w) +
          (c.testBit i).toNat = ((p ^^^ q ^^^ c).testBit i).toNat +
            2 * (v + w + (((p &&& q) ||| ((p ^^^ q) &&& c)).testBit i).toNat) := by
        simp only [testBit_xor, testBit_and, testBit_or]
        cases p.testBit i <;> cases q.testBit i <;> cases c.testBit i <;> simp <;> omega
      rw [e]
      exact h.add_left _

/-- The lists of bit planes `L`, the first added to the second, the third to the fourth, and so
on; a last list without a partner is kept. -/
@[expose]
def _root_.List.addBitPlanePairs : List (List ℕ) → List (List ℕ)
  | ps :: qs :: L => ps.addBitPlaneLists qs 0 :: L.addBitPlanePairs
  | L => L

@[simp]
theorem _root_.List.addBitPlanePairs_nil : ([] : List (List ℕ)).addBitPlanePairs = [] :=
  (rfl)

@[simp]
theorem _root_.List.addBitPlanePairs_singleton (ps : List ℕ) : [ps].addBitPlanePairs = [ps] :=
  (rfl)

@[simp]
theorem _root_.List.addBitPlanePairs_cons_cons (ps qs : List ℕ) (L : List (List ℕ)) :
    (ps :: qs :: L).addBitPlanePairs = ps.addBitPlaneLists qs 0 :: L.addBitPlanePairs :=
  (rfl)

/-- Adding in pairs halves the number of lists, rounded up. -/
@[simp]
theorem _root_.List.length_addBitPlanePairs (L : List (List ℕ)) :
    L.addBitPlanePairs.length = (L.length + 1) / 2 := by
  induction L using List.addBitPlanePairs.induct with
  | case1 ps qs L ih =>
    rw [List.addBitPlanePairs_cons_cons, List.length_cons, ih, List.length_cons, List.length_cons]
    omega
  | case2 L h =>
    match L, h with
    | [], _ => simp
    | [_], _ => simp
    | ps :: qs :: L, h => exact (h ps qs L rfl).elim

/-- In a list made of the pairs `f a`, `g a`, the two entries of each pair are added. -/
theorem _root_.List.addBitPlanePairs_flatMap {α : Type*} (l : List α) (f g : α → List ℕ) :
    (l.flatMap fun a ↦ [f a, g a]).addBitPlanePairs =
      l.map fun a ↦ (f a).addBitPlaneLists (g a) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ### Adding a bit mask -/

/-- **The bit planes `ps` with the bit mask `c` added**: the number held at each position grows by
the bit of `c` at that position, modulo `2 ^ k` for `k` planes
(`Nat.bitPlanesValue_addBitPlanes`). The mask is added to the first plane by exclusive or, and
the carry, the conjunction of the two, is added to the remaining planes in the same way. The
kernel evaluates such an addition in the form `List.addBitPlanesThen`. -/
def addBitPlanes : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p :: ps, c => (p ^^^ c) :: addBitPlanes ps (p &&& c)

@[simp]
theorem addBitPlanes_nil (c : ℕ) : addBitPlanes [] c = [] :=
  (rfl)

@[simp]
theorem addBitPlanes_cons (p : ℕ) (ps : List ℕ) (c : ℕ) :
    addBitPlanes (p :: ps) c = (p ^^^ c) :: addBitPlanes ps (p &&& c) :=
  (rfl)

/-- Adding the bit mask `c` is adding planes of zeros with the carry `c` into the first plane. -/
theorem _root_.List.addBitPlaneLists_replicate_zero (ps : List ℕ) (c : ℕ) :
    ps.addBitPlaneLists (List.replicate ps.length 0) c = addBitPlanes ps c := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih => simp [List.replicate_succ, ih]

/-- The value of `K` at the bit planes `ps` with the bit mask `c` added
(`List.addBitPlanesThen_eq`). Each new plane and each carry passes through `Nat.force`, so that the
kernel has evaluated all the planes when it goes on with `K`. The recursion over the planes is
written with `List.rec`, which costs the kernel fewer steps than an equation for each case. -/
@[expose]
def _root_.List.addBitPlanesThen {α : Type*} : List ℕ → ℕ → (List ℕ → α) → α :=
  List.rec (fun _ K ↦ K []) fun p _ loop c K ↦
    force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦ loop c' fun qs ↦ K (q :: qs)

/-- One step of the recursion over the planes. -/
private theorem addBitPlanesThen_cons {α : Type*} (p : ℕ) (ps : List ℕ) (c : ℕ)
    (K : List ℕ → α) :
    (p :: ps).addBitPlanesThen c K = force (Nat.xor p c) fun q ↦ force (Nat.land p c) fun c' ↦
      ps.addBitPlanesThen c' fun qs ↦ K (q :: qs) :=
  (rfl)

@[simp]
theorem _root_.List.addBitPlanesThen_eq {α : Type*} (ps : List ℕ) (c : ℕ) (K : List ℕ → α) :
    ps.addBitPlanesThen c K = K (addBitPlanes ps c) := by
  induction ps generalizing c K with
  | nil => rfl
  | cons p ps ih =>
    rw [addBitPlanesThen_cons, force_eq, force_eq, ih, addBitPlanes_cons, xor_eq, land_eq]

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
  simpa [ps.addBitPlaneLists_replicate_zero c] using
    ps.bitPlanesValue_addBitPlaneLists (List.replicate ps.length 0) c i

/-! ### The sum of a list of bit masks -/

/-- **The sum of the bit masks `xs` in `k` bit planes**: the number held at a position is the
number of the entries of `xs` that have the bit at that position set, modulo `2 ^ k`
(`Nat.bitPlanesValue_sumBitPlanes`). The right fold over the masks builds a loop, a function of
the planes holding the sum of the masks already read. The loop adds the masks one at a time
(`Nat.sumBitPlanes_eq_foldl`) with `List.addBitPlanesThen`, so that the kernel evaluates the planes
after each addition before it goes on. -/
@[expose]
def sumBitPlanes (k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldr (fun x loop ps ↦ ps.addBitPlanesThen x loop) id (List.replicate k 0)

/-- The sum of a list of bit masks is obtained by adding them one at a time to planes of zeros. -/
theorem sumBitPlanes_eq_foldl (k : ℕ) (xs : List ℕ) :
    sumBitPlanes k xs = xs.foldl addBitPlanes (List.replicate k 0) := by
  rw [sumBitPlanes]
  generalize List.replicate k 0 = ps
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, List.addBitPlanesThen_eq, ih, List.foldl_cons]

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
  have hlt := (sumBitPlanes k xs).bitPlanesValue_lt i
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

/-- **The sum of a list of bit masks from two partial sums.** If at every position the number of
the entries of `zs` with this bit set is congruent modulo `2 ^ k` to the sum of these numbers for
`xs` and `ys`, then the `k` bit planes of the sum of `zs` are the bit planes of the sums of `xs` and
`ys`, added to each other. -/
theorem _root_.List.addBitPlaneLists_sumBitPlanes {k : ℕ} {xs ys zs : List ℕ}
    (h : ∀ i, zs.countP (fun z ↦ z.testBit i) ≡
      xs.countP (fun x ↦ x.testBit i) + ys.countP (fun y ↦ y.testBit i) [MOD 2 ^ k]) :
    (sumBitPlanes k xs).addBitPlaneLists (sumBitPlanes k ys) 0 = sumBitPlanes k zs := by
  refine eq_of_forall_bitPlanesValue_eq (by simp) fun i ↦ ?_
  have hlt := ((sumBitPlanes k xs).addBitPlaneLists (sumBitPlanes k ys) 0).bitPlanesValue_lt i
  have hadd := (sumBitPlanes k xs).bitPlanesValue_addBitPlaneLists (sumBitPlanes k ys) 0 i
  simp only [List.length_addBitPlaneLists, length_sumBitPlanes, min_self, zero_testBit,
    Bool.toNat_false, Nat.add_zero, bitPlanesValue_sumBitPlanes] at hlt hadd ⊢
  rw [← Nat.mod_eq_of_lt hlt, hadd, ← Nat.add_mod]
  exact (h i).symm

/-! ### The positions at which bit planes agree with a given position -/

/-- **The positions of the bit mask `K` at which every plane of `ps` has the same bit as at the
position `z`** (`Nat.testBit_bitPlanesCell`): for `z` in `K`, the part containing `z` of the
partition of `K` cut out by the planes. For `z` outside `K` it does not contain `z`. Each plane
replaces the mask by its intersection `L` with the plane or by the rest of the mask. The
intersection passes through `Nat.force`, so that the kernel evaluates the masks as it reads the
planes. The bit of the plane is tested without notation, and the recursion is written with
`List.rec`, which saves the kernel steps. -/
@[expose]
def bitPlanesCell : List ℕ → ℕ → ℕ → ℕ :=
  List.rec (fun K _ ↦ K) fun p _ loop K z ↦
    force (Nat.land K p) fun L ↦
      bif Nat.beq (Nat.land 1 (Nat.shiftRight p z)) 0 then loop (Nat.xor K L) z else loop L z

@[simp]
theorem bitPlanesCell_nil (K z : ℕ) : bitPlanesCell [] K z = K :=
  (rfl)

/-- One step of the recursion over the planes, as the kernel evaluates it. -/
private theorem bitPlanesCell_cons_eq_force (p : ℕ) (ps : List ℕ) (K z : ℕ) :
    bitPlanesCell (p :: ps) K z = force (Nat.land K p) fun L ↦
      bif Nat.beq (Nat.land 1 (Nat.shiftRight p z)) 0 then bitPlanesCell ps (Nat.xor K L) z
      else bitPlanesCell ps L z :=
  (rfl)

@[simp]
theorem bitPlanesCell_cons (p : ℕ) (ps : List ℕ) (K z : ℕ) :
    bitPlanesCell (p :: ps) K z =
      bitPlanesCell ps (bif p.testBit z then K &&& p else K ^^^ (K &&& p)) z := by
  rw [bitPlanesCell_cons_eq_force, force_eq, beq_land_one_shiftRight_zero, xor_eq, land_eq]
  cases p.testBit z <;> rfl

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
