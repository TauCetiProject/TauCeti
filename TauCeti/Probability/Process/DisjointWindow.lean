/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# Disjoint-window selections

Writing `window N i j = (i + 1) * N + j` for the `i`-th block of `N` consecutive indices, the
windows are pairwise disjoint and sit above the initial block `{0, …, N - 1}`:
`window N i j < window N i' j'` whenever `i < i'` **and** `j < N`. Consequently, reading factor
`i` at position `js i` of its own window yields a strictly monotone — hence injective — selection
(`window_selection_strictMono`, `window_selection_injective`). This removes the diagonal terms
when expanding a product of block averages (via `prod_blockAverage_eq_smul_sum` in
`Process/BlockAverage/Basic.lean`), allowing contractability arguments to apply to every term of
the average without exception.

## The moving selection

The same windows also appear as a *moving* selection, in the shape the `L²` convergence theorems
quantify over: `disjointWindow c` is the family `n ↦ (j ↦ window (n + 1) c j)`, so at each length
factor `c` reads `[(c + 1)(n + 1), (c + 2)(n + 1))`. Two facts make it usable there —
`disjointWindow_injective` at each length, with `disjointWindow_eventually_injective` the eventual
form those theorems take, and `disjointWindow_ne` for disjointness across factors.

That combination is what fixed starts cannot supply: windows from two distinct fixed starts overlap
once the common length exceeds the gap between the starts, whereas these move outward as the length
grows. The generic fixed-start selection is `fixedStart` in `Process/BlockAverage/Basic.lean`.

## Scope

Nothing here involves a measure, real numbers, or block-average algebra: the module is pure index
arithmetic, which is why it sits with the process API rather than under `Exchangeability/L2/`.
-/

public section

open Filter

namespace TauCeti

namespace Probability

/-- The `i`-th window of `N` consecutive indices, starting after the first `(i + 1) * N` of them.
Shifting past `(i + 1) * N` rather than `i * N` keeps the windows disjoint from each other *and*
from the first `N` indices. -/
def window (N : ℕ) (i : ℕ) (j : ℕ) : ℕ := (i + 1) * N + j

@[simp]
theorem window_def (N i j : ℕ) : window N i j = (i + 1) * N + j := (rfl)

/-- **The windows sit above the initial block.** Every window index exceeds every index of the
first `N` coordinates, so an initial selection and a window selection never collide. -/
theorem lt_window {N i j j' : ℕ} (hj : j < N) : j < window N i j' := by
  have : N ≤ (i + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
  simp only [window_def]
  omega

/-- **The windows are ordered.** An index inside window `i` precedes every index of any later
window `i'`, provided the offset `j` stays inside the window. -/
theorem window_lt_window {N : ℕ} {i i' j j' : ℕ} (hj : j < N) (hi : i < i') :
    window N i j < window N i' j' := by
  have h2 : (i + 1) * N + N = (i + 2) * N := by ring
  have h3 : (i + 2) * N ≤ (i' + 1) * N := Nat.mul_le_mul_right _ (by omega)
  simp only [window_def]
  omega

/-- **A tuple reads the windows in order.** Reading factor `i` at position `js i` of *its own*
window gives a strictly monotone selection: the windows are ordered, so the factor index alone
decides the order, whatever position each factor reads. -/
theorem window_selection_strictMono {m N : ℕ} (js : Fin m → Fin N) :
    StrictMono fun i : Fin m => window N (i : ℕ) (js i : ℕ) := fun _ _ hab =>
  window_lt_window (js _).isLt (by exact_mod_cast hab)

/-- **Distinct coordinates of a tuple land in distinct windows.** Since the windows are pairwise
disjoint, the selection `i ↦ window N i (js i)` is injective for every tuple `js` — immediate from
`window_selection_strictMono`. -/
theorem window_selection_injective {m N : ℕ} (js : Fin m → Fin N) :
    Function.Injective fun i : Fin m => window N (i : ℕ) (js i : ℕ) :=
  (window_selection_strictMono js).injective

/-! ### The disjoint-window selection

The moving selection a block factorization needs: at each length, distinct factors read disjoint
windows. The generic fixed-start selection lives with `blockAverage` in
`Probability/Process/BlockAverage/Basic.lean`. -/

/-- The **disjoint-window selection**: at length `n + 1`, factor `c` reads the window
`window (n + 1) c`, occupying `[(c + 1)(n + 1), (c + 2)(n + 1))`. -/
def disjointWindow (c : ℕ) : ∀ n : ℕ, Fin (n + 1) → ℕ :=
  fun n j => window (n + 1) c (j : ℕ)

@[simp]
theorem disjointWindow_apply (c n : ℕ) (j : Fin (n + 1)) :
    disjointWindow c n j = window (n + 1) c (j : ℕ) := (rfl)

/-- A selected position uniquely determines both the factor and its offset. -/
theorem disjointWindow_eq_iff {c c' n : ℕ} {j j' : Fin (n + 1)} :
    disjointWindow c n j = disjointWindow c' n j' ↔ c = c' ∧ j = j' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [disjointWindow_apply] at h
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · exact ((window_lt_window j.isLt hlt).ne h).elim
  · exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩
  · exact ((window_lt_window j'.isLt hgt).ne' h).elim

/-- Each disjoint window is an injective selection at each length. -/
theorem disjointWindow_injective (c n : ℕ) : Function.Injective (disjointWindow c n) :=
  fun _ _ h ↦ (disjointWindow_eq_iff.mp h).2

/-- The eventual form, as the moving-selection theorems take it. -/
theorem disjointWindow_eventually_injective (c : ℕ) :
    ∀ᶠ n in atTop, Function.Injective (disjointWindow c n) :=
  Eventually.of_forall (disjointWindow_injective c)

/-- **Distinct factors never collide.** The windows of two different factors are disjoint at every
length, which is exactly what fixed starts cannot provide. -/
theorem disjointWindow_ne {c c' : ℕ} (h : c ≠ c') (n : ℕ) (j j' : Fin (n + 1)) :
    disjointWindow c n j ≠ disjointWindow c' n j' :=
  fun he ↦ h (disjointWindow_eq_iff.mp he).1

end Probability

end TauCeti

end
