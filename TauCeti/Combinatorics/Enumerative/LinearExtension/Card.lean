/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Order.Sum.Order
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic

/-!
# The number of linear extensions of a disjoint sum

Let `P` and `Q` be posets with `m` and `n` elements. In the disjoint sum `P ⊕ Q` there are no
relations between `P` and `Q`, so a linear extension of `P ⊕ Q` is a shuffle of a linear extension
of `P` with one of `Q`: it is determined by the two linear extensions and by the `m`-element set of
positions at which the elements of `P` are listed, and all three can be chosen freely. Writing `e`
for the number of linear extensions, this gives `e(P ⊕ Q) = (m + n choose m) e(P) e(Q)`.

A finite linear order has exactly one linear extension, so a disjoint sum of two chains with `a` and
`b` elements has `(a + b choose a)` of them.

## Main definitions

* `TauCeti.LinExt.shuffle`: the linear extension of `P ⊕ Q` that lists `P` and `Q` in the orders
  given by linear extensions of `P` and `Q`, with `P` at a given set of positions.
* `TauCeti.LinExt.sumEquiv`: every linear extension of `P ⊕ Q` is such a shuffle, in one way.

## Main results

* `TauCeti.natCard_linExt_sum`: `e(P ⊕ Q) = (m + n choose m) e(P) e(Q)`.
* `TauCeti.natCard_linExt_of_linearOrder`: a finite linear order has one linear extension.
* `TauCeti.natCard_linExt_fin_sum_fin`: the disjoint sum of the chains `Fin a` and `Fin b` has
  `(a + b choose a)` linear extensions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.5, Example 3.5.4.
-/

public section

open Finset

namespace TauCeti

namespace LinExt

variable {P Q : Type*} [Preorder P] [Preorder Q] {m n : ℕ}

/-- The **shuffle** of a linear extension `u` of `P` and a linear extension `v` of `Q` with `P` at
the set `s` of positions: the linear extension of the disjoint sum `P ⊕ Q` that lists the elements
of `P` in the order of `u` at the positions in `s`, and the elements of `Q` in the order of `v` at
the other positions. -/
def shuffle (u : LinExt P m) (v : LinExt Q n) (s : Set.powersetCard (Fin (m + n)) m) :
    LinExt (P ⊕ Q) (m + n) :=
  ⟨(finSumEquivOfFinset (Set.powersetCard.card_eq s) (by simp [card_compl])).symm.trans
      (u.val.sumCongr v.val), by
    rintro (x | x) (y | y) h
    · simpa using u.property (Sum.inl_lt_inl_iff.mp h)
    · exact absurd h Sum.not_inl_lt_inr
    · exact absurd h Sum.not_inr_lt_inl
    · simpa using v.property (Sum.inr_lt_inr_iff.mp h)⟩

section shuffle

variable (u : LinExt P m) (v : LinExt Q n) (s : Set.powersetCard (Fin (m + n)) m)

/-- In a shuffle, the element of `P` at place `i` of `u` has the `i`-th position in `s`. -/
@[simp]
theorem symm_val_shuffle_inl (p : P) :
    (shuffle u v s).val.symm (.inl p) =
      (s : Finset (Fin (m + n))).orderEmbOfFin (Set.powersetCard.card_eq s) (u.val.symm p) := by
  simp [shuffle]

/-- In a shuffle, the element of `Q` at place `j` of `v` has the `j`-th position outside `s`. -/
@[simp]
theorem symm_val_shuffle_inr (q : Q) :
    (shuffle u v s).val.symm (.inr q) =
      (s : Finset (Fin (m + n)))ᶜ.orderEmbOfFin (by simp [card_compl]) (v.val.symm q) := by
  simp [shuffle]

/-- A shuffle lists the elements of `P` in the order of `u` at the positions in `s`. -/
@[simp]
theorem val_shuffle_orderEmbOfFin (i : Fin m) :
    (shuffle u v s).val ((s : Finset (Fin (m + n))).orderEmbOfFin (Set.powersetCard.card_eq s) i) =
      .inl (u.val i) := by
  rw [← Equiv.eq_symm_apply, symm_val_shuffle_inl, Equiv.symm_apply_apply]

/-- A shuffle lists the elements of `Q` in the order of `v` at the positions outside `s`. -/
@[simp]
theorem val_shuffle_orderEmbOfFin_compl (j : Fin n) :
    (shuffle u v s).val
        ((s : Finset (Fin (m + n)))ᶜ.orderEmbOfFin (by simp [card_compl]) j) =
      .inr (v.val j) := by
  rw [← Equiv.eq_symm_apply, symm_val_shuffle_inr, Equiv.symm_apply_apply]

/-- The positions at which a shuffle lists elements of `P` are those in `s`. -/
@[simp]
theorem isLeft_val_shuffle_iff (k : Fin (m + n)) :
    ((shuffle u v s).val k).isLeft ↔ k ∈ s := by
  obtain ⟨p | q, rfl⟩ := (shuffle u v s).val.symm.surjective k
  · simpa [-symm_val_shuffle_inl] using
      (symm_val_shuffle_inl u v s p).symm ▸ orderEmbOfFin_mem _ (Set.powersetCard.card_eq s) _
  · simpa [-symm_val_shuffle_inr, ← Set.powersetCard.mem_coe_iff] using mem_compl.mp
      ((symm_val_shuffle_inr u v s q).symm ▸ orderEmbOfFin_mem _ (by simp [card_compl]) _)

end shuffle

/-- A strictly monotone injection `g` of `P` into a linear order, with image an `m`-element set `t`,
lists the elements of `P` as a linear extension: the element at place `i` is the one sent to the
`i`-th element of `t`. -/
private theorem exists_orderEmbOfFin_symm_eq {α : Type*} [LinearOrder α] {t : Finset α}
    (ht : #t = m) {g : P → α} (hg : StrictMono g) (hinj : Function.Injective g)
    (hrange : ∀ a, a ∈ t ↔ ∃ p, g p = a) :
    ∃ u : LinExt P m, ∀ p, t.orderEmbOfFin ht (u.val.symm p) = g p := by
  let e : P ≃ t := .ofBijective (fun p => ⟨g p, (hrange _).mpr ⟨p, rfl⟩⟩)
    ⟨fun _ _ h => hinj (Subtype.ext_iff.mp h), fun a =>
      ((hrange a).mp a.property).imp fun _ => Subtype.ext⟩
  have key (p : P) : t.orderEmbOfFin ht ((t.orderIsoOfFin ht).symm (e p)) = g p := by
    rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ p)
  refine ⟨⟨(t.orderIsoOfFin ht).toEquiv.trans e.symm, fun p q h => ?_⟩, key⟩
  exact (t.orderEmbOfFin ht).lt_iff_lt.mp (((key p).trans_lt (hg h)).trans_eq (key q).symm)

/-- A shuffle determines the two linear extensions and the set of positions. -/
private theorem shuffle_injective : Function.Injective
    fun x : Set.powersetCard (Fin (m + n)) m × LinExt P m × LinExt Q n =>
      shuffle x.2.1 x.2.2 x.1 := by
  rintro ⟨s, u, v⟩ ⟨s', u', v'⟩ h
  dsimp only at h
  obtain rfl : s = s' := SetLike.ext fun k => by
    rw [← isLeft_val_shuffle_iff u v, h, isLeft_val_shuffle_iff]
  have hu : u = u' := ext_symm fun p => by
    simpa using congrArg (fun w => w.val.symm (.inl p)) h
  have hv : v = v' := ext_symm fun q => by
    simpa using congrArg (fun w => w.val.symm (.inr q)) h
  rw [hu, hv]

/-- Every linear extension of `P ⊕ Q` is a shuffle, if `P` has `m` elements. -/
private theorem shuffle_surjective (hP : Nat.card P = m) : Function.Surjective
    fun x : Set.powersetCard (Fin (m + n)) m × LinExt P m × LinExt Q n =>
      shuffle x.2.1 x.2.2 x.1 := by
  intro w
  let t : Finset (Fin (m + n)) := {k | (w.val k).isLeft}
  have ht : #t = m := by
    refine Eq.trans ?_ hP
    rw [← Nat.card_congr Equiv.sumIsLeft,
      ← Nat.card_congr (w.val.subtypeEquivOfSubtype (p := fun x => x.isLeft)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨u, hu⟩ := exists_orderEmbOfFin_symm_eq ht
    (g := fun p : P => w.val.symm (.inl p))
    (fun _ _ h => w.property (Sum.inl_lt_inl_iff.mpr h))
    (w.val.symm.injective.comp Sum.inl_injective)
    (by simp [t, Equiv.symm_apply_eq, Sum.isLeft_iff, @eq_comm _ (Sum.inl _)])
  obtain ⟨v, hv⟩ := exists_orderEmbOfFin_symm_eq (t := tᶜ) (m := n) (by simp [card_compl, ht])
    (g := fun q : Q => w.val.symm (.inr q))
    (fun _ _ h => w.property (Sum.inr_lt_inr_iff.mpr h))
    (w.val.symm.injective.comp Sum.inr_injective)
    (by simp [t, Equiv.symm_apply_eq, Sum.isRight_iff, @eq_comm _ (Sum.inr _)])
  refine ⟨(⟨t, ht⟩, u, v), ext_symm ?_⟩
  rintro (p | q)
  · exact (symm_val_shuffle_inl ..).trans (hu p)
  · exact (symm_val_shuffle_inr ..).trans (hv q)

/-- **Linear extensions of a disjoint sum are shuffles.** If `P` has `m` elements, then a linear
extension of `P ⊕ Q` with `m + n` places corresponds to the `m`-element set of the positions of the
elements of `P`, the linear extension of `P` and the linear extension of `Q` in which it lists them.
The inverse is `TauCeti.LinExt.shuffle`. -/
noncomputable def sumEquiv (hP : Nat.card P = m) :
    LinExt (P ⊕ Q) (m + n) ≃ Set.powersetCard (Fin (m + n)) m × LinExt P m × LinExt Q n :=
  (Equiv.ofBijective _ ⟨shuffle_injective, shuffle_surjective hP⟩).symm

/-- The linear extension of `P ⊕ Q` with the given positions of `P` and the given linear extensions
of `P` and `Q` is their shuffle. -/
@[simp]
theorem sumEquiv_symm_apply (hP : Nat.card P = m)
    (x : Set.powersetCard (Fin (m + n)) m × LinExt P m × LinExt Q n) :
    (sumEquiv hP).symm x = shuffle x.2.1 x.2.2 x.1 :=
  (rfl)

/-- The set of positions of a linear extension `w` of `P ⊕ Q` consists of the positions at which
`w` lists elements of `P`. -/
@[simp]
theorem mem_sumEquiv_fst_iff (hP : Nat.card P = m) (w : LinExt (P ⊕ Q) (m + n))
    (k : Fin (m + n)) : k ∈ (sumEquiv hP w).1 ↔ (w.val k).isLeft := by
  obtain ⟨x, rfl⟩ := (sumEquiv hP).symm.surjective w
  rw [Equiv.apply_symm_apply, sumEquiv_symm_apply, isLeft_val_shuffle_iff]

/-- The shuffle of the linear extensions of `P` and `Q` in which `w` lists their elements, at the
positions at which `w` lists elements of `P`, is `w`. -/
@[simp]
theorem shuffle_sumEquiv (hP : Nat.card P = m) (w : LinExt (P ⊕ Q) (m + n)) :
    shuffle (sumEquiv hP w).2.1 (sumEquiv hP w).2.2 (sumEquiv hP w).1 = w := by
  rw [← sumEquiv_symm_apply hP, Equiv.symm_apply_apply]

end LinExt

variable {m n : ℕ}

/-- **Linear extensions of a disjoint sum** (Stanley, EC1, Example 3.5.4): if `P` has `m` elements,
then `P ⊕ Q` has `(m + n choose m) e(P) e(Q)` linear extensions, where `e(P)` and `e(Q)` are the
numbers of linear extensions of `P` with `m` places and of `Q` with `n` places. When `Q` does not
have `n` elements, both sides are zero. -/
theorem natCard_linExt_sum {P Q : Type*} [Preorder P] [Preorder Q] (hP : Nat.card P = m) (n : ℕ) :
    Nat.card (LinExt (P ⊕ Q) (m + n)) =
      (m + n).choose m * Nat.card (LinExt P m) * Nat.card (LinExt Q n) := by
  rw [Nat.card_congr (LinExt.sumEquiv hP), Nat.card_prod, Nat.card_prod, Set.powersetCard.card,
    Nat.card_fin, mul_assoc]

/-- A finite linear order has exactly one linear extension. -/
theorem natCard_linExt_of_linearOrder {P : Type*} [LinearOrder P] [Finite P]
    (hn : Nat.card P = n) : Nat.card (LinExt P n) = 1 := by
  have : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hn
  let e : Fin n ≃o P := Fintype.orderIsoFinOfCardEq P hn
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨e.toEquiv, e.symm.strictMono⟩, fun w =>
    LinExt.ext_symm fun x => ?_⟩
  exact DFunLike.congr_fun (Subsingleton.elim
    (w.property.orderIsoOfSurjective _ w.val.symm.surjective) e.symm) x

/-- The disjoint sum of the chains `Fin a` and `Fin b` has `(a + b choose a)` linear extensions
(Stanley, EC1, Example 3.5.4). -/
@[simp]
theorem natCard_linExt_fin_sum_fin (a b : ℕ) :
    Nat.card (LinExt (Fin a ⊕ Fin b) (a + b)) = (a + b).choose a := by
  rw [natCard_linExt_sum (Nat.card_fin a), natCard_linExt_of_linearOrder (Nat.card_fin a),
    natCard_linExt_of_linearOrder (Nat.card_fin b), mul_one, mul_one]

end TauCeti
