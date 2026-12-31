/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Congruences and majorants of integer polynomial functions, and finite intersections

Mathlib's `Poly α` is the ring of integer polynomial functions `(α → ℕ) → ℤ` in which Diophantine
sets are defined. This file records two properties that such functions have because they are
polynomials: they preserve congruences, and each is bounded in absolute value by a monotone one.
It also extends the closure of Diophantine sets under intersection to finite families.

These are the general facts behind the elimination of bounded universal quantifiers from
Diophantine definitions: a polynomial equation between small numbers may be checked modulo a large
number, and a majorant says how large.

## Main results

* `Poly.modEq`: polynomial functions preserve congruences.
* `Poly.exists_monotone_abs_le`: every polynomial function is bounded in absolute value by a
  monotone polynomial function.
* `Dioph.iInter`: finite intersections of Diophantine sets are Diophantine.
-/

public section

namespace Poly

variable {α : Type*}

/-- Integer polynomial functions preserve congruences: if `v i ≡ w i [MOD m]` for every `i`, then
`p v ≡ p w [ZMOD m]`. -/
theorem modEq (p : Poly α) {m : ℕ} {v w : α → ℕ} (h : ∀ i, v i ≡ w i [MOD m]) :
    p v ≡ p w [ZMOD m] := by
  induction p using Poly.induction with
  | H1 i => simpa using Int.natCast_modEq_iff.2 (h i)
  | H2 n => simp
  | H3 f g hf hg => simpa using hf.sub hg
  | H4 f g hf hg => simpa using hf.mul hg

/-- Every integer polynomial function on natural assignments is bounded in absolute value by a
monotone integer polynomial function, for instance the one whose coefficients are the absolute
values of its coefficients. -/
theorem exists_monotone_abs_le (p : Poly α) : ∃ q : Poly α, Monotone q ∧ ∀ v, |p v| ≤ q v := by
  induction p using Poly.induction with
  | H1 i => exact ⟨proj i, fun v w h ↦ by simpa using h i, fun v ↦ by simp⟩
  | H2 n => exact ⟨const |n|, fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩
  | H3 f g hf hg =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨G, hG, hgG⟩ := hg
    exact ⟨F + G, fun v w h ↦ by simpa using add_le_add (hF h) (hG h), fun v ↦ by
      simpa using (abs_sub _ _).trans (add_le_add (hfF v) (hgG v))⟩
  | H4 f g hf hg =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨G, hG, hgG⟩ := hg
    have hF0 (v) : 0 ≤ F v := (abs_nonneg _).trans (hfF v)
    have hG0 (v) : 0 ≤ G v := (abs_nonneg _).trans (hgG v)
    exact ⟨F * G, fun v w h ↦ by simpa using mul_le_mul (hF h) (hG h) (hG0 v) (hF0 w), fun v ↦ by
      simpa [abs_mul] using mul_le_mul (hfF v) (hgG v) (abs_nonneg _) (hF0 v)⟩

end Poly

namespace Dioph

universe u

variable {α : Type u}

/-- Finite intersections of Diophantine sets are Diophantine. -/
theorem iInter {ι : Sort*} [Finite ι] {S : ι → Set (α → ℕ)} (h : ∀ i, Dioph (S i)) :
    Dioph (⋂ i, S i) := by
  obtain ⟨l, hl⟩ := (Set.finite_range S).exists_finset_coe
  refine (DiophList.forall l.toList (List.forall_iff_forall_mem.2 fun T hT ↦ ?_)).ext fun v ↦ ?_
  · obtain ⟨i, rfl⟩ : T ∈ Set.range S := by simpa [← hl] using hT
    exact h i
  · simp [List.forall_iff_forall_mem, ← Finset.mem_coe, hl]

end Dioph
