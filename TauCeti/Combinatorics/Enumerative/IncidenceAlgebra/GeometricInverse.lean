/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Order.KrullDimension

/-!
# Finite geometric inversion in an incidence algebra

On a locally finite partial order, an incidence function `f` with zero diagonal is locally
nilpotent: its `n`th power vanishes on the intervals `[a, b]` of length less than `n`, where the
length is the number of steps of a longest chain (`Order.krullDim`), and in particular on those with
at most `n` elements. On a finite order with at most `n` elements this gives `f ^ n = 0`; on an
infinite order `f` need not be nilpotent.

Over a ring, `1 - f` is therefore a unit whose inverse is the geometric series `1 + f + f² + ⋯`,
which is a finite sum on each interval (`IncidenceAlgebra.inverse_one_sub_apply`).

A strictly increasing natural-valued rank bounds the length of an interval by its rank difference.
`IncidenceAlgebra.geometricInverse` is the geometric series cut off at the rank difference; it is
the inverse of `1 - f` (`IncidenceAlgebra.geometricInverse_eq_inverse_one_sub`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §3.6.
-/

public section

open Finset
open scoped Ring

namespace IncidenceAlgebra

variable {R α : Type*}

variable [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

section Semiring

variable [Semiring R] (f : IncidenceAlgebra R α)

/-- The `n`th power of a zero-diagonal incidence function vanishes at `(a, b)` when `n` exceeds the
length of the interval `[a, b]`. -/
theorem pow_apply_eq_zero_of_krullDim_lt (hf : ∀ a, f a a = 0) {n : ℕ} {a b : α}
    (h : Order.krullDim (Set.Icc a b) < n) : (f ^ n) a b = 0 := by
  induction n generalizing a with
  | zero =>
    refine apply_eq_zero_of_not_le (fun hab => h.not_ge ?_) _
    have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    exact_mod_cast Order.krullDim_nonneg
  | succ n ih =>
    rw [pow_succ', mul_apply]
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
    obtain rfl | hlt := hax.eq_or_lt
    · rw [hf, zero_mul]
    -- the first step `a < x` contributes `1` to the length of `[a, b]`
    have hstep : 1 ≤ Order.krullDim (Set.Icc a x) :=
      Order.one_le_krullDim_iff.2 ⟨⟨a, le_rfl, hax⟩, ⟨x, hax, le_rfl⟩, hlt⟩
    have hlen : Order.krullDim (Set.Icc x b) < n := by
      refine lt_of_not_ge fun hn => h.not_ge ?_
      calc ((n + 1 : ℕ) : WithBot ℕ∞) = 1 + n := by push_cast; rw [add_comm]
        _ ≤ _ := (add_le_add hstep hn).trans (Order.krullDim_Icc_add_krullDim_Icc_le hax hxb)
    rw [ih hlen, mul_zero]

/-- The `n`th power of a zero-diagonal incidence function vanishes on the intervals with at most
`n` elements. -/
theorem pow_apply_eq_zero_of_card_le (hf : ∀ a, f a a = 0) {n : ℕ} {a b : α}
    (h : #(Icc a b) ≤ n) : (f ^ n) a b = 0 :=
  f.pow_apply_eq_zero_of_krullDim_lt hf <| Order.krullDim_lt_coe_iff.2 fun s =>
    (s.length_lt_card.trans_eq (by simp)).trans_le h

/-- On a finite partial order with at most `n` elements, the `n`th power of a zero-diagonal
incidence function is zero. -/
theorem pow_eq_zero_of_card_le [Fintype α] (hf : ∀ a, f a a = 0) {n : ℕ}
    (h : Fintype.card α ≤ n) : f ^ n = 0 := by
  ext a b
  exact f.pow_apply_eq_zero_of_card_le hf ((card_le_univ _).trans h)

variable (ρ : α → ℕ)

/-- A zero-diagonal incidence function cannot have a nonzero `n`th power on an interval
with rank difference less than `n`. -/
theorem pow_apply_eq_zero_of_rank_lt (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ)
    {n : ℕ} {a b : α} (h : ρ b < ρ a + n) : (f ^ n) a b = 0 := by
  -- the rank rises at each step of a strict chain in `[a, b]`
  refine f.pow_apply_eq_zero_of_krullDim_lt hf (Order.krullDim_lt_coe_iff.2 fun s => ?_)
  have hs := (s.map (ρ ∘ Subtype.val) (hρ.comp (Subtype.val_strictMono _))).head_add_length_le_nat
  have ha := hρ.monotone s.head.property.1
  have hb := hρ.monotone s.last.property.2
  simp only [LTSeries.head_map, LTSeries.last_map, LTSeries.map_length, Function.comp_apply] at hs
  omega

/-- The entrywise finite geometric series. For a zero-diagonal `f` and a strictly increasing
rank `ρ`, this is the inverse of `1 - f`. -/
def geometricInverse : IncidenceAlgebra R α where
  toFun a b := ∑ n ∈ range (ρ b - ρ a + 1), (f ^ n) a b
  eq_zero_of_not_le' _ _ hab := sum_eq_zero fun _ _ => apply_eq_zero_of_not_le hab _

/-- The defining finite geometric series on an interval. -/
theorem geometricInverse_apply (a b : α) :
    f.geometricInverse ρ a b = ∑ n ∈ range (ρ b - ρ a + 1), (f ^ n) a b := (rfl)

/-- Any cutoff at least the rank difference gives the same geometric inverse entry. -/
theorem geometricInverse_apply_eq_sum (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ)
    {a b : α} {N : ℕ} (hN : ρ b - ρ a ≤ N) :
    f.geometricInverse ρ a b = (∑ n ∈ range (N + 1), f ^ n) a b := by
  rw [geometricInverse_apply, sum_apply, Finset.sum_apply]
  exact sum_subset (range_mono (by omega)) fun n hn hn' => by
    apply f.pow_apply_eq_zero_of_rank_lt ρ hf hρ
    simp only [mem_range] at hn hn'
    omega

/-- The entrywise geometric series has diagonal one. -/
@[simp]
theorem geometricInverse_self (a : α) :
    f.geometricInverse ρ a a = 1 := by
  simp [geometricInverse_apply]

end Semiring

section Ring

variable [Ring R] (f : IncidenceAlgebra R α)

/-- Over a ring, `1 - f` is a unit for every zero-diagonal incidence function `f`. -/
theorem isUnit_one_sub (hf : ∀ a, f a a = 0) : IsUnit (1 - f) :=
  isUnit_iff_forall_isUnit_apply_self.2 fun a => by simp [sub_apply, hf]

/-- The geometric series for the inverse of `1 - f` may be cut off at `(a, b)` at any `N` for which
`f ^ N` vanishes at `(x, b)` for every `x ∈ [a, b]`. -/
private theorem inverse_one_sub_apply_of_forall (hf : ∀ a, f a a = 0) {a b : α} {N : ℕ}
    (hN : ∀ x ∈ Icc a b, (f ^ N) x b = 0) : (1 - f)⁻¹ʳ a b = ∑ n ∈ range N, (f ^ n) a b := by
  have hsum : (1 - f)⁻¹ʳ = ∑ n ∈ range N, f ^ n + (1 - f)⁻¹ʳ * f ^ N := by
    rw [← sub_eq_iff_eq_add, ← mul_one_sub, ← mul_neg_geom_sum,
      Ring.inverse_mul_cancel_left _ _ (f.isUnit_one_sub hf)]
  have hrem : ((1 - f)⁻¹ʳ * f ^ N) a b = 0 := by
    rw [mul_apply]
    exact sum_eq_zero fun x hx => by rw [hN x hx, mul_zero]
  rw [hsum, add_apply, hrem, add_zero, sum_apply, Finset.sum_apply]

/-- The inverse of `1 - f`, for a zero-diagonal incidence function `f`, is the geometric series
`1 + f + f² + ⋯`. At `(a, b)` it may be cut off at any `N` that exceeds the length of `[a, b]`. -/
theorem inverse_one_sub_apply_of_krullDim_lt (hf : ∀ a, f a a = 0) {a b : α} {N : ℕ}
    (hN : Order.krullDim (Set.Icc a b) < N) :
    (1 - f)⁻¹ʳ a b = ∑ n ∈ range N, (f ^ n) a b := by
  refine f.inverse_one_sub_apply_of_forall hf fun x hx =>
    f.pow_apply_eq_zero_of_krullDim_lt hf (lt_of_le_of_lt ?_ hN)
  obtain ⟨hax, hxb⟩ := mem_Icc.1 hx
  have : Nonempty (Set.Icc a x) := ⟨⟨a, le_rfl, hax⟩⟩
  exact (le_add_of_nonneg_left Order.krullDim_nonneg).trans
    (Order.krullDim_Icc_add_krullDim_Icc_le hax hxb)

/-- The inverse of `1 - f`, for a zero-diagonal incidence function `f`, is the geometric series
`1 + f + f² + ⋯`. At `(a, b)` it may be cut off at any `N ≥ #[a, b]`. -/
theorem inverse_one_sub_apply (hf : ∀ a, f a a = 0) {a b : α} {N : ℕ} (hN : #(Icc a b) ≤ N) :
    (1 - f)⁻¹ʳ a b = ∑ n ∈ range N, (f ^ n) a b :=
  f.inverse_one_sub_apply_of_forall hf fun _ hx => f.pow_apply_eq_zero_of_card_le hf <|
    (card_le_card (Icc_subset_Icc_left (mem_Icc.1 hx).1)).trans hN

variable (ρ : α → ℕ)

/-- For a strictly increasing rank `ρ`, the geometric series of a zero-diagonal `f` cut off at the
rank difference is the inverse of `1 - f`. -/
theorem geometricInverse_eq_inverse_one_sub (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ) :
    f.geometricInverse ρ = (1 - f)⁻¹ʳ := by
  ext a b
  rw [geometricInverse_apply, f.inverse_one_sub_apply_of_forall hf fun x hx => ?_]
  have := hρ.monotone (mem_Icc.1 hx).1
  exact f.pow_apply_eq_zero_of_rank_lt ρ hf hρ (by omega)

/-- The finite geometric inverse is a right inverse of `1 - f`. -/
theorem one_sub_mul_geometricInverse (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ) :
    (1 - f) * f.geometricInverse ρ = 1 := by
  rw [f.geometricInverse_eq_inverse_one_sub ρ hf hρ,
    Ring.mul_inverse_cancel _ (f.isUnit_one_sub hf)]

/-- The finite geometric inverse is also a left inverse of `1 - f`. -/
theorem geometricInverse_mul_one_sub (hf : ∀ a, f a a = 0) (hρ : StrictMono ρ) :
    f.geometricInverse ρ * (1 - f) = 1 := by
  rw [f.geometricInverse_eq_inverse_one_sub ρ hf hρ,
    Ring.inverse_mul_cancel _ (f.isUnit_one_sub hf)]

end Ring

end IncidenceAlgebra
