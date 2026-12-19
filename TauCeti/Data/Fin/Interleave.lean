/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import TauCeti.Data.Fin.Sum
import Mathlib.Data.List.OfFn

/-!
# Interleaving into an odd number of positions

`TauCeti.finSumFinInterleaveEquiv k` interleaves two copies of `Fin k` into the `2 * k` positions
of `Fin (2 * k)`, the left copy at the even positions and the right copy at the odd ones. With one
more even position, the same interleaving identifies `Fin (k + 1) ⊕ Fin k` with `Fin (2 * k + 1)`.
These are the vertex times of an open walk of `2 * k` steps alternating between two kinds of
vertices, while `Fin (2 * k)` indexes its steps: the step `s` joins the vertex times
`Fin.castSucc s` and `Fin.succ s`. Read through the two interleavings, the step `inl t` joins the
even time of `t` to the odd time of `t`, and the step `inr t` joins the odd time of `t` to the even
time of `t + 1`.

## Main declarations

* `TauCeti.finSuccSumFinInterleaveEquiv`: the interleaving
  `Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1)`, `inl t ↦ 2 * t`, `inr t ↦ 2 * t + 1`.
* `TauCeti.castSucc_finSumFinInterleaveEquiv_inl`, `TauCeti.succ_finSumFinInterleaveEquiv_inl`,
  `TauCeti.castSucc_finSumFinInterleaveEquiv_inr` and `TauCeti.succ_finSumFinInterleaveEquiv_inr`:
  the endpoints of the steps of `Fin (2 * k)`, interleaved by `TauCeti.finSumFinInterleaveEquiv`,
  as vertex times interleaved by `TauCeti.finSuccSumFinInterleaveEquiv`.
* `TauCeti.prod_ofFn_mul_finSumFinInterleaveEquiv`: in a monoid, an ordered product over
  `Fin (2 * k)` may be multiplied out two consecutive factors at a time.

## Implementation notes

The construction follows `TauCeti.finSumFinInterleaveEquiv`, whose parity decoder
`s ↦ if s % 2 = 0 then inl (s / 2) else inr (s / 2)` is its inverse here as well, now allowing the
final even position `2 * k`.
-/

public section

namespace TauCeti

variable {k : ℕ}

/-- The interleaving of `Fin (k + 1)` and `Fin k` into `Fin (2 * k + 1)`: `inl t ↦ 2 * t` and
`inr t ↦ 2 * t + 1`. It adapts `TauCeti.finSumFinInterleaveEquiv k`, whose inverse parity decoder
`s ↦ if s % 2 = 0 then inl (s / 2) else inr (s / 2)` it reuses, extended to allow the final even
position `2 * k`. -/
def finSuccSumFinInterleaveEquiv (k : ℕ) : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) where
  toFun := Sum.elim (fun t ↦ ⟨2 * t, by omega⟩) fun t ↦ ⟨2 * t + 1, by omega⟩
  invFun s := if h : s.val % 2 = 0 then .inl ⟨s / 2, by omega⟩ else .inr ⟨s / 2, by omega⟩
  left_inv := by
    rintro (t | t)
    · simp
    · simp [Fin.ext_iff]
      omega
  right_inv s := by
    by_cases h : s.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

@[simp]
theorem val_finSuccSumFinInterleaveEquiv_inl (t : Fin (k + 1)) :
    (finSuccSumFinInterleaveEquiv k (.inl t) : ℕ) = 2 * t :=
  (rfl)

@[simp]
theorem val_finSuccSumFinInterleaveEquiv_inr (t : Fin k) :
    (finSuccSumFinInterleaveEquiv k (.inr t) : ℕ) = 2 * t + 1 :=
  (rfl)

/-- The first position is the even position of the first row. -/
@[simp]
theorem finSuccSumFinInterleaveEquiv_inl_zero :
    finSuccSumFinInterleaveEquiv k (.inl 0) = 0 :=
  Fin.ext (by simp)

/-- The last position is the even position of the last row. -/
@[simp]
theorem finSuccSumFinInterleaveEquiv_inl_last :
    finSuccSumFinInterleaveEquiv k (.inl (Fin.last k)) = Fin.last (2 * k) :=
  Fin.ext (by simp)

/-- The step `inl t` starts at the even time of `t`. -/
@[simp]
theorem castSucc_finSumFinInterleaveEquiv_inl (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inl t)).castSucc =
      finSuccSumFinInterleaveEquiv k (.inl t.castSucc) :=
  Fin.ext (by simp)

/-- The step `inl t` ends at the odd time of `t`. -/
@[simp]
theorem succ_finSumFinInterleaveEquiv_inl (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inl t)).succ = finSuccSumFinInterleaveEquiv k (.inr t) :=
  Fin.ext (by simp)

/-- The step `inr t` starts at the odd time of `t`. -/
@[simp]
theorem castSucc_finSumFinInterleaveEquiv_inr (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inr t)).castSucc = finSuccSumFinInterleaveEquiv k (.inr t) :=
  Fin.ext (by simp)

/-- The step `inr t` ends at the even time of `t + 1`. -/
@[simp]
theorem succ_finSumFinInterleaveEquiv_inr (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inr t)).succ =
      finSuccSumFinInterleaveEquiv k (.inl t.succ) :=
  Fin.ext (by simp; omega)

/-- In a monoid, the ordered product of `f 0, …, f (2 * k - 1)` is the ordered product of the `k`
products `f (2 * j) * f (2 * j + 1)` of two consecutive factors. -/
theorem prod_ofFn_mul_finSumFinInterleaveEquiv {M : Type*} [Monoid M] (f : Fin (2 * k) → M) :
    (List.ofFn fun j ↦ f (finSumFinInterleaveEquiv k (.inl j)) *
      f (finSumFinInterleaveEquiv k (.inr j))).prod = (List.ofFn f).prod := by
  rw [List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  congr 2 <;> ext <;> simp

end TauCeti
