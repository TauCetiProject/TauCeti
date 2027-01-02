/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Generation by adjacent transpositions

Mathlib's `Equiv.Perm.mclosure_swap_castSucc_succ` says that the adjacent transpositions
`(i i+1)` generate the permutations of `Fin (n + 1)` as a monoid, indexing them by
`i : Fin n`. Operators on `n` variables are often indexed instead by `i : Fin (n - 1)`, with the
transposition of `⟨i, _⟩` and `⟨i + 1, _⟩` in `Fin n`, which also covers `n = 0`. This file
restates the generation theorem in that indexing.

Consequently a function of `n + 1` arguments that changes sign when two adjacent arguments are
exchanged is multiplied by the sign of every permutation of its arguments. If it also vanishes when
two adjacent arguments agree, then it vanishes whenever two arguments agree.

## Main results

* `Equiv.Perm.mclosure_swap_adjacent`: the transpositions of `⟨i, _⟩` and `⟨i + 1, _⟩` for
  `i : Fin (n - 1)` generate the permutations of `Fin n` as a monoid.
* `TauCeti.apply_comp_eq_sign_smul_of_comp_swap`,
  `TauCeti.apply_eq_zero_of_not_injective_of_comp_swap`: functions that are alternating in
  adjacent arguments are alternating.
-/

public section

namespace Equiv.Perm

/-- The transpositions of the adjacent points `i` and `i + 1` of `Fin n`, indexed by
`i : Fin (n - 1)`, generate the permutations of `Fin n` as a monoid. -/
theorem mclosure_swap_adjacent (n : ℕ) :
    Submonoid.closure (Set.range fun i : Fin (n - 1) ↦
      swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩) = ⊤ := by
  cases n with
  | zero => exact eq_top_iff.mpr fun g _ ↦ Subsingleton.elim g 1 ▸ one_mem _
  | succ m =>
    -- `Fin (m + 1 - 1)` reduces to `Fin m`, and `⟨i, _⟩` and `⟨i + 1, _⟩` are by definition
    -- `i.castSucc` and `i.succ`, so this is Mathlib's generation by adjacent transpositions.
    exact mclosure_swap_castSucc_succ m

end Equiv.Perm

namespace TauCeti

open Equiv Equiv.Perm

variable {α N : Type*} [AddCommGroup N] {n : ℕ} {f : (Fin (n + 1) → α) → N}

/-- A function of `n + 1` arguments that changes sign whenever two adjacent arguments are exchanged
is multiplied by the sign of every permutation of its arguments. -/
theorem apply_comp_eq_sign_smul_of_comp_swap
    (hf : ∀ v (i : Fin n), f (v ∘ swap i.castSucc i.succ) = -f v) (e : Perm (Fin (n + 1)))
    (v : Fin (n + 1) → α) : f (v ∘ e) = sign e • f v := by
  induction (mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top e) using
    Submonoid.closure_induction_left generalizing v with
  | one => simp
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [coe_mul, ← Function.comp_assoc, ih, hf, sign_mul, sign_swap i.castSucc_lt_succ.ne]
    simp [Units.smul_def]

/-- A function of `n + 1` arguments that changes sign whenever two adjacent arguments are exchanged,
and that vanishes when two adjacent arguments agree, vanishes when any two arguments agree. -/
theorem apply_eq_zero_of_not_injective_of_comp_swap
    (hf : ∀ v (i : Fin n), f (v ∘ swap i.castSucc i.succ) = -f v)
    (hf₀ : ∀ v (i : Fin n), v i.castSucc = v i.succ → f v = 0) {v : Fin (n + 1) → α}
    (hv : ¬ Function.Injective v) : f v = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hv
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- Move the two arguments to the positions `0` and `1`.
  obtain ⟨e, he⟩ := exists_extending_pair (![0, 1] : Fin 2 → Fin (n + 2)) ![i, j]
    (by simp [Function.Injective, Fin.forall_fin_two])
    (by simp [Function.Injective, Fin.forall_fin_two, hne, hne.symm])
  have h₀ : e 0 = i := he 0
  have h₁ : e 1 = j := he 1
  have h := hf₀ (v ∘ e) 0 (by simpa [h₀, h₁] using hij)
  rwa [apply_comp_eq_sign_smul_of_comp_swap hf, smul_eq_zero_iff_eq] at h

end TauCeti
