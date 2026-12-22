/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Tensor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.NegOnePow
import TauCeti.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The sign of a Temperley–Lieb diagram

Negating the loop value of a Temperley–Lieb category multiplies each diagram by a sign. This file
defines that sign and proves the laws it satisfies.

Number the boundary points of a planar matching `x` from `0`. The two ends of an arc have opposite
parities (`TauCeti.PlanarMatching.odd_val_add_val_apply`), because the points between them are
matched among themselves. The **opening sign** `x.openingSign` is the product of `(-1) ^ p` over
the arcs `{p < q}` of `x`. Contracting the consecutive points `a` and `a + 1` multiplies it by
`(-1) ^ (a + 1)`, and by a further `-1` if this closes a circle.

The **sign** of a diagram `f : n → m` with `c` circles is
`f.sign = (-1) ^ (n.choose 2 + c) * f.matching.openingSign`. It is multiplicative for composition
(`TauCeti.TLDiagram.sign_comp`), it is `1` on identities and on the cup, and it is `-1` on the cap
and on a closed circle. For the tensor product it is multiplicative up to a coboundary: with
`u n k = (-1) ^ (n * k.choose 2)`,

`(f.tensor g).sign * u n n' = f.sign * g.sign * u m m'`

for `f : n → m` and `g : n' → m'` (`TauCeti.TLDiagram.sign_tensor`), and
`u b c * u a (b + c) = (-1) ^ (a * b * c) * (u (a + b) c * u a b)`
(`TauCeti.TLDiagram.tensorSign_mul_tensorSign`). So the sign is a monoidal functor to signs only
after the associator is twisted by the 3-cocycle `(-1) ^ (a * b * c)` of `ℤ/2`.

## Main definitions

* `TauCeti.PlanarMatching.openingSign`: the product of `(-1) ^ p` over the arcs `{p < q}`.
* `TauCeti.TLDiagram.sign`: the sign of a Temperley–Lieb diagram.
* `TauCeti.TLDiagram.tensorSign`: the 2-cochain `(-1) ^ (n * k.choose 2)`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §2.3 (graded vector
  spaces with associator twisted by a 3-cocycle).
-/

public section

open Finset

namespace TauCeti

namespace PlanarMatching

variable {k l : ℕ}

private theorem even_sub_of_lt (x : PlanarMatching k) {i : Fin k} (_ : i < x.val.val i) :
    Even ((x.val.val i : ℕ) - i - 1) := by
  rw [← Fin.card_Ioo]
  refine x.val.prop.even_card_of_mapsTo fun j hj => ?_
  rw [Finset.mem_Ioo] at hj ⊢
  exact x.val_apply_mem_Ioo hj.1 hj.2

/-- **The two ends of an arc of a planar matching have opposite parities**: the points between them
are matched among themselves, so their number is even. -/
theorem odd_val_add_val_apply (x : PlanarMatching k) (i : Fin k) :
    Odd ((i : ℕ) + x.val.val i) := by
  rcases lt_or_gt_of_ne (x.val.apply_ne i) with h | h
  · have h' := x.even_sub_of_lt (i := x.val.val i) (by rwa [x.val.apply_apply])
    rw [x.val.apply_apply] at h'
    have := Fin.lt_def.mp h
    grind
  · have h' := x.even_sub_of_lt h
    have := Fin.lt_def.mp h
    grind

/-- The **opening sign** of a planar matching: the product of `(-1) ^ p` over the arcs `{p, q}`
with `p < q`, where the boundary points are numbered from `0`. -/
def openingSign (x : PlanarMatching k) : ℤˣ :=
  ∏ i : Fin k, if i < x.val.val i then (-1) ^ (i : ℕ) else 1

theorem openingSign_def (x : PlanarMatching k) :
    x.openingSign = ∏ i : Fin k, if i < x.val.val i then (-1) ^ (i : ℕ) else 1 := (rfl)

@[simp]
theorem openingSign_cast (h : k = l) (x : PlanarMatching k) :
    (cast h x).openingSign = x.openingSign := by
  subst h
  simp

/-- The opening sign of a juxtaposition is the product of the opening signs. -/
@[simp]
theorem openingSign_append (x : PlanarMatching k) (y : PlanarMatching l) :
    (x.append y).openingSign = x.openingSign * y.openingSign := by
  have hk : Even k := nonempty_iff.mp ⟨x⟩
  simp only [openingSign_def, Fin.prod_univ_add, append_val_castAdd, append_val_natAdd, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left, pow_add, hk.neg_one_pow, one_mul]

/-! ### Contraction -/

section Contract

/-- The boundary points of `Fin (k + 2)` other than `a` and `a + 1`, in order. -/
private def skipPair (a : Fin (k + 1)) (i : Fin k) : Fin (k + 2) :=
  a.castSucc.succAbove (a.succAbove i)

private theorem succAbove_succAbove_eq_skipPair (a : Fin (k + 1)) (i : Fin k) :
    a.castSucc.succAbove (a.succAbove i) = skipPair a i := rfl

private theorem skipPair_strictMono (a : Fin (k + 1)) : StrictMono (skipPair a) :=
  (Fin.strictMono_succAbove a.castSucc).comp (Fin.strictMono_succAbove a)

private theorem skipPair_ne_castSucc (a : Fin (k + 1)) (i : Fin k) : skipPair a i ≠ a.castSucc :=
  Fin.succAbove_ne _ _

private theorem skipPair_ne_succ (a : Fin (k + 1)) (i : Fin k) : skipPair a i ≠ a.succ := by
  rw [← Fin.succAbove_castSucc_self]
  exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne a i)

private theorem exists_skipPair_eq (a : Fin (k + 1)) {j : Fin (k + 2)} (h₁ : j ≠ a.castSucc)
    (h₂ : j ≠ a.succ) : ∃ i, skipPair a i = j := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq h₁
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := j') (y := a) fun h =>
    h₂ (by rw [h, Fin.succAbove_castSucc_self])
  exact ⟨i, rfl⟩

private theorem neg_one_pow_skipPair (a : Fin (k + 1)) (i : Fin k) :
    (-1 : ℤˣ) ^ (skipPair a i : ℕ) = (-1) ^ (i : ℕ) := by
  have h : (skipPair a i : ℕ) = if (i : ℕ) < a then (i : ℕ) else i + 2 := by
    simp only [skipPair, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all
    omega
  rw [h]
  split_ifs
  · rfl
  · simp [pow_add]

variable (x : PlanarMatching (k + 2)) (a : Fin (k + 1))

/-- The arcs other than those at `a` and `a + 1` contribute this product to the opening sign. -/
private def restSign : ℤˣ :=
  ∏ i, if skipPair a i < x.val.val (skipPair a i) then (-1) ^ (i : ℕ) else 1

private theorem openingSign_eq_mul_restSign : x.openingSign =
    (if a.castSucc < x.val.val a.castSucc then (-1) ^ (a : ℕ) else 1) *
      ((if a.succ < x.val.val a.succ then (-1) ^ ((a : ℕ) + 1) else 1) * restSign x a) := by
  rw [openingSign_def, Fin.prod_univ_succAbove _ a.castSucc, Fin.prod_univ_succAbove _ a,
    Fin.succAbove_castSucc_self]
  simp only [succAbove_succAbove_eq_skipPair, neg_one_pow_skipPair, Fin.val_castSucc, Fin.val_succ,
    restSign]

private theorem openingSign_contract_eq_prod : (x.contract a).openingSign =
    ∏ i, if skipPair a i < skipPair a ((x.contract a).val.val i) then (-1) ^ (i : ℕ) else 1 := by
  simp only [openingSign_def, (skipPair_strictMono a).lt_iff_lt]

/-- When `a` and `a + 1` are partners, contracting them leaves the other arcs unchanged. -/
private theorem openingSign_contract_of_eq (hx : x.val.val a.castSucc = a.succ) :
    (x.contract a).openingSign = x.openingSign * (-1) ^ (a : ℕ) := by
  have hx' : x.val.val a.succ = a.castSucc := x.val.apply_eq_of_apply_eq hx
  have h (i) : skipPair a ((x.contract a).val.val i) = x.val.val (skipPair a i) := by
    refine (x.succAbove_succAbove_contract_val a i).trans ?_
    rw [succAbove_succAbove_eq_skipPair, ite_eq_right, ite_eq_right]
    · exact fun h => skipPair_ne_castSucc a i (by rw [← x.val.apply_eq_of_apply_eq h, hx'])
    · exact fun h => skipPair_ne_succ a i (by rw [← x.val.apply_eq_of_apply_eq h, hx])
  rw [openingSign_eq_mul_restSign x a, openingSign_contract_eq_prod, hx, hx',
    ite_eq_left Fin.castSucc_lt_succ, ite_eq_right Fin.castSucc_lt_succ.not_gt, one_mul,
    mul_right_comm, Int.units_mul_self, one_mul]
  simp only [h, restSign]

/-- When `a` is joined to `u` and `a + 1` to `v`, contraction replaces these two arcs by the arc
`{u, v}`. The signs of the first ends of the arcs change by `(-1) ^ (a + 1)`, for each of the three
orders in which the four points can occur. -/
private theorem reconnect_sign {u v : Fin (k + 2)} (hu : x.val.val u = a.castSucc)
    (hv : x.val.val v = a.succ) (huv : u ≠ v) (hua : u ≠ a.succ) :
    (if u < v then (-1 : ℤˣ) ^ (u : ℕ) else 1) * (if v < u then (-1) ^ (v : ℕ) else 1) *
      ((if u < a.castSucc then (-1) ^ (u : ℕ) else 1) *
        if v < a.succ then (-1) ^ (v : ℕ) else 1) =
      (if a.castSucc < u then (-1) ^ (a : ℕ) else 1) *
        (if a.succ < v then (-1) ^ ((a : ℕ) + 1) else 1) * (-1) ^ ((a : ℕ) + 1) := by
  have hu' := x.val.apply_eq_of_apply_eq hu
  have hv' := x.val.apply_eq_of_apply_eq hv
  have hodd₀ := x.odd_val_add_val_apply u
  have hodd₁ := x.odd_val_add_val_apply v
  rw [hu, Fin.val_castSucc] at hodd₀
  rw [hv, Fin.val_succ] at hodd₁
  have hp₀ : (-1 : ℤˣ) ^ (u : ℕ) = (-1) ^ ((a : ℕ) + 1) := neg_one_pow_congr (by grind)
  have hp₁ : (-1 : ℤˣ) ^ (v : ℕ) = (-1) ^ (a : ℕ) := neg_one_pow_congr (by grind)
  have hcross {p q : Fin (k + 2)} (h₁ : p < q) (h₂ : q < x.val.val p) :
      ¬ x.val.val p < x.val.val q :=
    Equiv.Perm.isNoncrossingMatching_iff.mp x.property h₁ h₂
  have hlt : a.castSucc < a.succ := Fin.castSucc_lt_succ
  have c₁ : ¬ (u < v ∧ v < a.castSucc) := fun h =>
    hcross h.1 (by rw [hu]; exact h.2) (by rw [hu, hv]; exact hlt)
  have c₂ : ¬ (v < a.castSucc ∧ a.succ < u) := fun h =>
    hcross h.1 (by rw [hv]; exact hlt) (by rw [hv, hu']; exact h.2)
  have c₃ : ¬ (a.succ < u ∧ u < v) := fun h =>
    hcross hlt (by rw [hu']; exact h.1) (by rw [hu', hv']; exact h.2)
  have n₁ : u ≠ a.castSucc := fun h => x.val.apply_ne u (hu.trans h.symm)
  have n₂ : v ≠ a.succ := fun h => x.val.apply_ne v (hv.trans h.symm)
  have n₃ : v ≠ a.castSucc := fun h => hua (by rw [← hu', ← h, hv])
  rw [hp₀, hp₁, pow_succ]
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> first
    | omega
    | obtain h | h := Int.units_eq_one_or ((-1 : ℤˣ) ^ (a : ℕ)) <;> simp [h]

/-- When `a` and `a + 1` are not partners, contraction replaces the two arcs at them by one. -/
private theorem openingSign_contract_of_ne (hx : x.val.val a.castSucc ≠ a.succ) :
    (x.contract a).openingSign = x.openingSign * (-1) ^ ((a : ℕ) + 1) := by
  obtain ⟨i₀, hi₀⟩ := exists_skipPair_eq a (x.val.apply_ne a.castSucc) hx
  obtain ⟨i₁, hi₁⟩ := exists_skipPair_eq a
    (fun h => hx (x.val.apply_eq_of_apply_eq h)) (x.val.apply_ne a.succ)
  have hx₀ : x.val.val (skipPair a i₀) = a.castSucc := by rw [hi₀, x.val.apply_apply]
  have hx₁ : x.val.val (skipPair a i₁) = a.succ := by rw [hi₁, x.val.apply_apply]
  have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  have h₀₁ : i₀ ≠ i₁ := fun h => hne (by rw [← hx₀, ← hx₁, h])
  have hc (i) : skipPair a ((x.contract a).val.val i) =
      if x.val.val (skipPair a i) = a.castSucc then x.val.val a.succ
      else if x.val.val (skipPair a i) = a.succ then x.val.val a.castSucc
      else x.val.val (skipPair a i) :=
    x.succAbove_succAbove_contract_val a i
  have hc₀ : skipPair a ((x.contract a).val.val i₀) = skipPair a i₁ := by
    rw [hc, ite_eq_left hx₀, hi₁]
  have hc₁ : skipPair a ((x.contract a).val.val i₁) = skipPair a i₀ := by
    rw [hc, ite_eq_right (by rw [hx₁]; exact hne.symm), ite_eq_left hx₁, hi₀]
  -- The contracted matching differs from the other arcs of `x` only at `i₀` and `i₁`.
  have hratio : (x.contract a).openingSign * restSign x a =
      ((if skipPair a i₀ < skipPair a ((x.contract a).val.val i₀) then (-1) ^ (i₀ : ℕ) else 1) *
        if skipPair a i₀ < x.val.val (skipPair a i₀) then (-1) ^ (i₀ : ℕ) else 1) *
      ((if skipPair a i₁ < skipPair a ((x.contract a).val.val i₁) then (-1) ^ (i₁ : ℕ) else 1) *
        if skipPair a i₁ < x.val.val (skipPair a i₁) then (-1) ^ (i₁ : ℕ) else 1) := by
    rw [openingSign_contract_eq_prod, restSign, ← Finset.prod_mul_distrib]
    refine Fintype.prod_eq_mul i₀ i₁ h₀₁ fun i hi => ?_
    have h₁ : x.val.val (skipPair a i) ≠ a.castSucc := fun h =>
      hi.1 ((skipPair_strictMono a).injective (by rw [hi₀, x.val.apply_eq_of_apply_eq h]))
    have h₂ : x.val.val (skipPair a i) ≠ a.succ := fun h =>
      hi.2 ((skipPair_strictMono a).injective (by rw [hi₁, x.val.apply_eq_of_apply_eq h]))
    rw [hc, ite_eq_right h₁, ite_eq_right h₂, Int.units_mul_self]
  have hsign := reconnect_sign x a hx₀ hx₁ ((skipPair_strictMono a).injective.ne h₀₁)
    (skipPair_ne_succ a i₀)
  simp only [neg_one_pow_skipPair] at hsign
  rw [hc₀, hc₁, hx₀, hx₁, mul_mul_mul_comm, hsign] at hratio
  rw [← mul_left_inj (restSign x a), hratio, openingSign_eq_mul_restSign x a, ← hi₀, ← hi₁]
  generalize restSign x a = P, (if a.castSucc < skipPair a i₀ then (-1 : ℤˣ) ^ (a : ℕ) else 1) = p,
    (if a.succ < skipPair a i₁ then (-1 : ℤˣ) ^ ((a : ℕ) + 1) else 1) = q
  generalize (-1 : ℤˣ) ^ ((a : ℕ) + 1) = r
  calc p * q * r = p * q * r * (P * P) := by rw [Int.units_mul_self, mul_one]
    _ = _ := by ac_rfl

/-- **The opening sign and contraction.** Contracting the points `a` and `a + 1` multiplies the
opening sign by `(-1) ^ (a + 1)`, and by a further `-1` if `a` and `a + 1` are partners, so that a
circle is closed. -/
theorem openingSign_contract :
    (x.contract a).openingSign = x.openingSign *
      (-1) ^ ((a : ℕ) + 1 + if x.val.val a.castSucc = a.succ then 1 else 0) := by
  split_ifs with hx
  · rw [openingSign_contract_of_eq x a hx, pow_succ, pow_succ, mul_assoc ((-1) ^ (a : ℕ)),
      Int.units_mul_self, mul_one]
  · rw [openingSign_contract_of_ne x a hx, add_zero]

end Contract

/-- **The opening sign and gluing across the middle.** -/
theorem openingSign_glueMiddle {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))) :
    (glueMiddle m x).openingSign = x.openingSign *
      (-1) ^ (m * n + (m + 1).choose 2 + glueMiddleCircles m x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [glueMiddle_succ, ih, openingSign_contract, openingSign_cast, glueMiddleCircles_succ,
      mul_assoc, ← pow_add]
    congr 2
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
    simp only [Fin.castSucc_mk, Fin.succ_mk]
    ring

/-- Half of the points of a planar matching are the first end of their arc. -/
private theorem prod_ite_lt_neg_one (y : PlanarMatching l) :
    (∏ i : Fin l, if i < y.val.val i then (-1 : ℤˣ) else 1) = (-1) ^ (l / 2) := by
  have h : #{i | i < y.val.val i} = #{i | ¬ i < y.val.val i} := by
    refine Finset.card_bij' (fun i _ => y.val.val i) (fun i _ => y.val.val i) ?_ ?_ ?_ ?_
    · intro i hi
      simpa using (Finset.mem_filter.mp hi).2.le
    · intro i hi
      have h₁ := not_lt.mp (Finset.mem_filter.mp hi).2
      simpa using lt_of_le_of_ne h₁ (y.val.apply_ne i)
    · simp
    · simp
  have h' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
    (fun i => i < y.val.val i)
  rw [← h, Finset.card_univ, Fintype.card_fin] at h'
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  omega

/-- **The opening sign and block insertion.** Inserting a block of `l` points before position `a`
multiplies the opening signs, with a further factor `(-1) ^ a` for each of the `l / 2` arcs of the
block. -/
theorem openingSign_insertBlock {a b : ℕ} (x : PlanarMatching (a + b)) (y : PlanarMatching l) :
    (x.insertBlock y).openingSign =
      x.openingSign * y.openingSign * (-1) ^ (a * (l / 2)) := by
  have hl : Even l := nonempty_iff.mp ⟨y⟩
  have h₁ (i : Fin a) : (Fin.castAdd b (Fin.castAdd l i) <
      (x.insertBlock y).val.val (Fin.castAdd b (Fin.castAdd l i))) ↔
        Fin.castAdd b i < x.val.val (Fin.castAdd b i) := by
    rw [Fin.lt_def, Fin.lt_def, coe_insertBlock_val_castAdd_castAdd]
    have := i.isLt
    simp only [Fin.val_castAdd]
    split_ifs <;> omega
  have h₂ (j : Fin b) : (Fin.natAdd (a + l) j < (x.insertBlock y).val.val (Fin.natAdd (a + l) j)) ↔
      Fin.natAdd a j < x.val.val (Fin.natAdd a j) := by
    rw [Fin.lt_def, Fin.lt_def, coe_insertBlock_val_natAdd]
    simp only [Fin.val_natAdd]
    split_ifs <;> omega
  have h₃ (i : Fin l) : (Fin.castAdd b (Fin.natAdd a i) <
      (x.insertBlock y).val.val (Fin.castAdd b (Fin.natAdd a i))) ↔ i < y.val.val i := by
    simp only [Fin.lt_def, insertBlock_val_castAdd_natAdd, Fin.val_castAdd, Fin.val_natAdd,
      Nat.add_lt_add_iff_left]
  have h₄ : (∏ i : Fin l, if i < y.val.val i then (-1 : ℤˣ) ^ (a + i : ℕ) else 1) =
      y.openingSign * (-1) ^ (a * (l / 2)) := by
    rw [openingSign_def, mul_comm a, pow_mul, ← prod_ite_lt_neg_one y, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [pow_add, mul_comm]
    · simp
  rw [openingSign_def, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [h₁, h₂, h₃, Fin.val_castAdd, Fin.val_natAdd, h₄]
  rw [openingSign_def x, Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, pow_add, hl.neg_one_pow, mul_one]
  ac_rfl

/-- The opening sign of the fully nested matching. -/
@[simp]
theorem openingSign_nested (n : ℕ) : (nested n).openingSign = (-1) ^ n.choose 2 := by
  have h₁ (i : Fin n) : Fin.castAdd n i < (nested n).val.val (Fin.castAdd n i) := by
    rw [nested_val, Fin.revPerm_apply, Fin.lt_def, Fin.val_rev, Fin.val_castAdd]
    omega
  have h₂ (i : Fin n) : ¬ Fin.natAdd n i < (nested n).val.val (Fin.natAdd n i) := by
    rw [nested_val, Fin.revPerm_apply, Fin.lt_def, Fin.val_rev, Fin.val_natAdd]
    omega
  rw [openingSign_def, Fin.prod_univ_add]
  simp only [h₁, h₂, ite_true, ite_false, Finset.prod_const_one, mul_one, Fin.val_castAdd]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
    Nat.choose_two_right]

end PlanarMatching

namespace TLDiagram

variable {n m p n' m' : ℕ}

/-- The **sign** of a Temperley–Lieb diagram `f : n → m` with `c` circles:
`(-1) ^ (n.choose 2 + c)` times the opening sign of its matching. It is multiplicative for
composition, `1` on the cup and `-1` on the cap. -/
def sign (f : TLDiagram n m) : ℤˣ :=
  (-1) ^ (n.choose 2 + f.circles) * f.matching.openingSign

theorem sign_def (f : TLDiagram n m) :
    f.sign = (-1) ^ (n.choose 2 + f.circles) * f.matching.openingSign := (rfl)

/-- The sign of a diagram with `c` circles is `(-1) ^ c` times the sign of its matching. -/
theorem sign_mk (x : PlanarMatching (n + m)) (c : ℕ) :
    (⟨x, c⟩ : TLDiagram n m).sign = (-1) ^ c * (⟨x, 0⟩ : TLDiagram n m).sign := by
  simp only [sign_def, add_zero, pow_add]
  ac_rfl

@[simp]
theorem sign_cast (hn : n = n') (hm : m = m') (f : TLDiagram n m) :
    (cast hn hm f).sign = f.sign := by
  subst hn hm
  simp

@[simp]
theorem sign_id (n : ℕ) : (id n).sign = 1 := by
  rw [sign_def, matching_id, PlanarMatching.openingSign_nested, circles_id, add_zero,
    Int.units_mul_self]

@[simp]
theorem sign_cup : cup.sign = 1 := by
  rw [sign_def, cup_matching, PlanarMatching.openingSign_nested]
  simp

@[simp]
theorem sign_cap : cap.sign = -1 := by
  rw [sign_def, cap_matching, PlanarMatching.openingSign_nested]
  simp

/-- **The sign is multiplicative for composition of diagrams.** -/
@[simp]
theorem sign_comp (f : TLDiagram n m) (g : TLDiagram m p) :
    (f.comp g).sign = f.sign * g.sign := by
  have h : Even (n + m) := nonempty_iff.mp ⟨f⟩
  have h₁ : Even (m * n + (m + 1).choose 2 + m.choose 2) := by
    have h₂ : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    rw [h₂]
    grind
  simp only [sign_def, matching_comp, circles_comp, PlanarMatching.openingSign_glueMiddle,
    PlanarMatching.openingSign_append]
  have h₃ : (-1 : ℤˣ) ^ (m * n + (m + 1).choose 2) = (-1) ^ m.choose 2 := by
    rw [← mul_left_inj ((-1 : ℤˣ) ^ m.choose 2), ← pow_add, h₁.neg_one_pow, Int.units_mul_self]
  generalize PlanarMatching.glueMiddleCircles m (f.matching.append g.matching) = c
  simp only [pow_add _ _ c, h₃, pow_add _ (n.choose 2), pow_add _ (m.choose 2),
    pow_add _ f.circles]
  generalize (-1 : ℤˣ) ^ c = c', (-1 : ℤˣ) ^ n.choose 2 = u, (-1 : ℤˣ) ^ m.choose 2 = v,
    (-1 : ℤˣ) ^ f.circles = f', (-1 : ℤˣ) ^ g.circles = g'
  calc _ = (c' * c') * (u * f' * f.matching.openingSign *
        (v * g' * g.matching.openingSign)) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, one_mul]

/-- The 2-cochain `(-1) ^ (n * k.choose 2)`, whose coboundary is the 3-cocycle
`(-1) ^ (a * b * c)` (`TauCeti.TLDiagram.tensorSign_mul_tensorSign`). -/
def tensorSign (n k : ℕ) : ℤˣ := (-1) ^ (n * k.choose 2)

theorem tensorSign_def (n k : ℕ) : tensorSign n k = (-1) ^ (n * k.choose 2) := (rfl)

@[simp]
theorem tensorSign_zero_left (k : ℕ) : tensorSign 0 k = 1 := by simp [tensorSign_def]

@[simp]
theorem tensorSign_zero_right (n : ℕ) : tensorSign n 0 = 1 := by simp [tensorSign_def]

/-- `tensorSign n k` is `1` when `n` is even. -/
theorem tensorSign_of_even {n : ℕ} (hn : Even n) (k : ℕ) : tensorSign n k = 1 := by
  rw [tensorSign_def, (hn.mul_right _).neg_one_pow]

/-- **The coboundary of `tensorSign`** is the 3-cocycle `(-1) ^ (a * b * c)`. -/
theorem tensorSign_mul_tensorSign (a b c : ℕ) :
    tensorSign b c * tensorSign a (b + c) =
      (-1) ^ (a * b * c) * (tensorSign (a + b) c * tensorSign a b) := by
  simp only [tensorSign_def, Nat.add_choose_two, ← pow_add]
  congr 1
  ring

/-- **The sign of a tensor product**: the sign is multiplicative for juxtaposition up to the
2-cochain `tensorSign`. -/
theorem sign_tensor (f : TLDiagram n m) (g : TLDiagram n' m') :
    (f.tensor g).sign * tensorSign n n' = f.sign * g.sign * tensorSign m m' := by
  have hf : Even (n + m) := nonempty_iff.mp ⟨f⟩
  obtain ⟨h, hh⟩ : Even (n' + m') := nonempty_iff.mp ⟨g⟩
  have hhalf : (n' + m') / 2 = h := by omega
  -- `n'.choose 2 + m'.choose 2 + n' * m' = h * (2 * h - 1)` for `n' + m' = 2 * h`.
  have hE : Even (n' + h + n'.choose 2 + m'.choose 2) := by
    have h₁ := Nat.add_choose_two n' m'
    have h₂ := Nat.add_choose_two h h
    rw [hh, h₂] at h₁
    have h₃ : Even (n' * m' + n') := by
      have : Even (n' + m') := ⟨h, hh⟩
      grind
    have h₄ : Even (h * h + h) := by
      have := Nat.even_mul_succ_self h
      rwa [Nat.mul_succ] at this
    grind
  have hsign : (-1 : ℤˣ) ^ (n * n' + n * h + n * n'.choose 2) = (-1) ^ (m * m'.choose 2) := by
    refine neg_one_pow_congr ?_
    have : n * n' + n * h + n * n'.choose 2 + n * m'.choose 2 =
      n * (n' + h + n'.choose 2 + m'.choose 2) := by ring
    grind
  simp only [sign_def, matching_tensor, circles_tensor, PlanarMatching.openingSign_cast,
    PlanarMatching.openingSign_insertBlock, tensorSign_def, hhalf, Nat.add_choose_two, ← hsign]
  simp only [pow_add]
  ac_rfl

/-- The sign is multiplicative for the tensor product of diagrams with as many bottom points as top
points. -/
theorem sign_tensor_of_endo (f : TLDiagram n n) (g : TLDiagram m m) :
    (f.tensor g).sign = f.sign * g.sign :=
  mul_right_cancel (sign_tensor f g)

end TLDiagram

end TauCeti
