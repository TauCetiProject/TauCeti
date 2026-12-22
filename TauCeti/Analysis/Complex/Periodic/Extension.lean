/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Complex.Basic

/-!
# Entire extension of a periodic function on the right half-plane

A function holomorphic on the right half-plane `Re z > 0` with `w(z + 1) = w(z)` there extends to
an entire `1`-periodic function: at each point `z` take the value of `w` at `z + N` for any
natural number `N` with `Re z + N > 0`.

## Main results

* `Complex.exists_differentiable_periodic_eq`: a holomorphic `1`-periodic function on the right
  half-plane extends to an entire `1`-periodic function.

## References

* R. Remmert, *Classical Topics in Complex Function Theory*, Graduate Texts in Mathematics 172,
  Springer, 1998, Ch. 2, §2.4, pp. 43–44.
-/

public section

open Filter Topology Set

namespace Complex

/-- A function holomorphic on the right half-plane `Re z > 0` with `w(z + 1) = w(z)` there extends
to an entire `1`-periodic function. -/
theorem exists_differentiable_periodic_eq {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w {z | 0 < z.re})
    (hper : ∀ z : ℂ, 0 < z.re → w (z + 1) = w z) :
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧ Function.Periodic W 1 ∧ ∀ z : ℂ, 0 < z.re → W z = w z := by
  have hshift : ∀ z : ℂ, 0 < z.re → ∀ j : ℕ, w (z + j) = w z := by
    intro z hz j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, hper _ (by simp only [add_re, natCast_re]; positivity), ih]
  have hind : ∀ (z : ℂ) (m n : ℕ), 0 < z.re + m → 0 < z.re + n → w (z + m) = w (z + n) := by
    intro z m n hm hn
    rcases le_total m n with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.cast_add, ← add_assoc, hshift (z + m) (by simpa using hm) j]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.cast_add, ← add_assoc, hshift (z + n) (by simpa using hn) j]
  -- shift every point into the half-plane by `N z = ⌊|Re z|⌋₊ + 1`
  have hN : ∀ z : ℂ, 0 < z.re + (⌊|z.re|⌋₊ + 1 : ℕ) := fun z => by
    have := Nat.lt_floor_add_one |z.re|
    have := neg_abs_le z.re
    push_cast
    linarith
  refine ⟨fun z => w (z + (⌊|z.re|⌋₊ + 1 : ℕ)), fun z₀ => ?_, fun z => ?_, fun z hz => ?_⟩
  · have h₀ : 0 < (z₀ + ((⌊|z₀.re|⌋₊ + 1 : ℕ) : ℂ)).re := by
      rw [add_re, natCast_re]
      exact hN z₀
    have hopen : IsOpen {z : ℂ | 0 < z.re + ((⌊|z₀.re|⌋₊ + 1 : ℕ) : ℝ)} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun z => w (z + (⌊|z.re|⌋₊ + 1 : ℕ))) =ᶠ[𝓝 z₀]
        fun z => w (z + (⌊|z₀.re|⌋₊ + 1 : ℕ)) :=
      eventually_of_mem (hopen.mem_nhds (hN z₀)) fun z hz => hind z _ _ (hN z) hz
    have hd : DifferentiableAt ℂ w (z₀ + (⌊|z₀.re|⌋₊ + 1 : ℕ)) :=
      (hw _ h₀).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds h₀)
    exact (hd.comp z₀ (differentiableAt_id.add_const _)).congr_of_eventuallyEq hev
  · have h₁ := hN (z + 1)
    rw [add_re, one_re] at h₁
    dsimp only
    rw [show ∀ m : ℕ, z + 1 + (m : ℂ) = z + ((m + 1 : ℕ) : ℂ) from fun m => by push_cast; ring]
    exact hind z _ _ (by push_cast [add_re, one_re] at h₁ ⊢; linarith) (hN z)
  · simpa using hind z _ 0 (hN z) (by simpa using hz)

end Complex
