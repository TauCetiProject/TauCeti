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
import TauCeti.Data.Fin.Shuffle
import TauCeti.Data.Finset.Card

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
  · rw [Equiv.apply_symm_apply, symm_val_shuffle_inl]
    exact iff_of_true rfl (orderEmbOfFin_mem ..)
  · rw [Equiv.apply_symm_apply, symm_val_shuffle_inr]
    exact iff_of_false Bool.false_ne_true (mem_compl.mp (orderEmbOfFin_mem ..))

end shuffle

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
  have : Finite (P ⊕ Q) := .of_equiv _ w.val
  have : Finite P := .of_injective (Sum.inl : P → P ⊕ Q) Sum.inl_injective
  have : Finite Q := .of_injective (Sum.inr : Q → P ⊕ Q) Sum.inr_injective
  have hQ : Nat.card Q = n := by
    have h := Nat.card_congr w.val
    rw [Nat.card_fin, Nat.card_sum, hP] at h
    exact (Nat.add_left_cancel h).symm
  let eP : Fin m ≃ P := (Finite.equivFinOfCardEq hP).symm
  let eQ : Fin n ≃ Q := (Finite.equivFinOfCardEq hQ).symm
  let ρ : Fin m ⊕ Fin n ≃ Fin (m + n) := (eP.sumCongr eQ).trans w.val.symm
  have hm : #(univ.image (ρ ∘ Sum.inl)) = m := ρ.card_image_comp_inl.trans (Fintype.card_fin m)
  have hn := card_compl_of_card_eq (Fintype.card_fin (m + n)) hm
  obtain ⟨α, γ, hρ⟩ := ρ.exists_sumCongr_trans_finSumEquivOfFinset hm hn
  have hu (p : P) : orderEmbOfFin _ hm ((α.symm.trans eP).symm p) = w.val.symm (.inl p) := by
    simpa [ρ] using (DFunLike.congr_fun hρ (.inl (eP.symm p))).symm
  have hv (q : Q) : orderEmbOfFin _ hn ((γ.symm.trans eQ).symm q) = w.val.symm (.inr q) := by
    simpa [ρ] using (DFunLike.congr_fun hρ (.inr (eQ.symm q))).symm
  refine ⟨(⟨_, hm⟩, ⟨α.symm.trans eP, fun p p' h => ?_⟩, ⟨γ.symm.trans eQ, fun q q' h => ?_⟩),
    ext_symm ?_⟩
  · rw [← (orderEmbOfFin _ hm).lt_iff_lt, hu, hu]
    exact w.property (Sum.inl_lt_inl_iff.mpr h)
  · rw [← (orderEmbOfFin _ hn).lt_iff_lt, hv, hv]
    exact w.property (Sum.inr_lt_inr_iff.mpr h)
  · rintro (p | q)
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

/-- The linear extension `shuffle u v s` corresponds to the set `s` of positions and the linear
extensions `u` and `v`. -/
@[simp]
theorem sumEquiv_shuffle (hP : Nat.card P = m) (u : LinExt P m) (v : LinExt Q n)
    (s : Set.powersetCard (Fin (m + n)) m) : sumEquiv hP (shuffle u v s) = (s, u, v) := by
  rw [← sumEquiv_symm_apply hP (s, u, v), Equiv.apply_symm_apply]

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
  simpa using DFunLike.congr_fun
    (Subsingleton.elim (w.property.orderIsoOfSurjective _ w.val.symm.surjective) e.symm) x

/-- The disjoint sum of the chains `Fin a` and `Fin b` has `(a + b choose a)` linear extensions
(Stanley, EC1, Example 3.5.4). -/
-- High priority: with the order on `Fin a ⊕ Fin b` decidable (`TauCeti.Order.Sum.Decidable`),
-- `Nat.card_eq_fintype_card` also applies to the left-hand side.
@[simp high]
theorem natCard_linExt_fin_sum_fin (a b : ℕ) :
    Nat.card (LinExt (Fin a ⊕ Fin b) (a + b)) = (a + b).choose a := by
  rw [natCard_linExt_sum (Nat.card_fin a), natCard_linExt_of_linearOrder (Nat.card_fin a),
    natCard_linExt_of_linearOrder (Nat.card_fin b), mul_one, mul_one]

end TauCeti
