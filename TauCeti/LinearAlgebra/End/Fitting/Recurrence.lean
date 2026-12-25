/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Module

/-!
# Eventually zero solutions of linear recurrences

Let `D` be an endomorphism of an `R`-module `M`, and let `r : ℕ → M` be an eventually zero
sequence. We study the recurrence `p (j + 1) = D (p j) + r j`.

* Once `r` vanishes, `p` evolves by iterates of `D`
  (`Module.End.eq_pow_apply_of_forall_succ_eq`).
* If `D` is injective, any eventually zero solution vanishes wherever `r` does
  (`Module.End.eq_zero_of_injective_of_forall_succ_eq`).
* If `M` is Artinian, Fitting's lemma produces an eventually zero solution even when `D` is
  singular (`Module.End.exists_eventually_eq_zero_forall_succ_eq`).

## References

* Adapted from Kim Morrison's unpublished Lean project `fusion-implies-pivotal`, where the
  recurrence step was proved for a regular singular system on the unit disc.
-/

public section

open Filter

namespace Module.End

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Once `r` vanishes from index `k`, any solution of `p (j + 1) = D (p j) + r j` evolves by
iterates of `D`. -/
theorem eq_pow_apply_of_forall_succ_eq {D : End R M} {p r : ℕ → M} {k : ℕ}
    (hr : ∀ j ≥ k, r j = 0) (hp : ∀ j, p (j + 1) = D (p j) + r j) {j : ℕ} (hj : k ≤ j) (n : ℕ) :
    p (j + n) = (D ^ n) (p j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, hp, hr _ (by omega), add_zero, ih, pow_succ', mul_apply_eq_comp]

/-- If `D` is injective, an eventually zero solution of `p (j + 1) = D (p j) + r j` vanishes from
the index at which `r` does. -/
theorem eq_zero_of_injective_of_forall_succ_eq {D : End R M} (hD : Function.Injective D)
    {p r : ℕ → M} {k : ℕ} (hr : ∀ j ≥ k, r j = 0) (hp : ∀ j, p (j + 1) = D (p j) + r j)
    (hp₀ : ∀ᶠ j in atTop, p j = 0) {j : ℕ} (hj : k ≤ j) : p j = 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hp₀
  have h := eq_pow_apply_of_forall_succ_eq hr hp hj m
  rw [hm _ (Nat.le_add_left _ _)] at h
  exact (hD.iterate m) (by simpa [← pow_apply_eq_iterate] using h.symm)

end Semiring

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For an endomorphism `D` of an Artinian module and an eventually zero sequence `r`, the recursion
`p (j + 1) = D (p j) + r j` has an eventually zero solution. Here `D` may be singular. -/
theorem exists_eventually_eq_zero_forall_succ_eq [IsArtinian R M] (D : End R M) {r : ℕ → M}
    (hr : ∀ᶠ j in atTop, r j = 0) :
    ∃ p : ℕ → M, (∀ᶠ j in atTop, p j = 0) ∧ ∀ j, p (j + 1) = D (p j) + r j := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hr
  obtain ⟨n, hn, hkn⟩ :=
    (D.eventually_codisjoint_ker_pow_range_pow.and (eventually_ge_atTop k)).exists
  -- Start from the solution `q` with `q 0 = 0`, and split `q n` by Fitting's lemma.
  let q : ℕ → M := fun j ↦ Nat.rec 0 (fun i x ↦ D x + r i) j
  -- By definition of `Nat.rec`, `q` satisfies the recurrence at every step.
  have hq (j : ℕ) : q (j + 1) = D (q j) + r j := rfl
  obtain ⟨y, hy, -, ⟨x, rfl⟩, hxy⟩ :=
    Submodule.mem_sup.mp (hn.eq_top ▸ Submodule.mem_top : q n ∈ _)
  have hp (j : ℕ) : q (j + 1) - (D ^ (j + 1)) x = D (q j - (D ^ j) x) + r j := by
    rw [hq, map_sub, pow_succ', mul_apply_eq_comp, sub_add_eq_add_sub]
  refine ⟨fun j ↦ q j - (D ^ j) x, eventually_atTop.mpr ⟨n + n, fun j hj ↦ ?_⟩, hp⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := eq_pow_apply_of_forall_succ_eq (p := fun j ↦ q j - (D ^ j) x) hk hp hkn (n + i)
  have hyn : (D ^ (n + i)) y = 0 := by
    rw [add_comm, pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hy, map_zero]
  beta_reduce at h ⊢
  rw [add_assoc, h, ← hxy, add_sub_cancel_right, hyn]

end Ring

end Module.End
