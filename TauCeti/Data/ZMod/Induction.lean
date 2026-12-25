/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Induction on `ℤ/N`

For `N ≠ 0`, every residue in `ZMod N` is reached from `0` by adding `1` finitely often, so a
property that holds at `0` and passes from `i` to `i + 1` holds everywhere (`ZMod.induction_on`).
In particular a sequence indexed by `ZMod N` that follows a recursion `z (i + 1) = G i (z i)` is
determined by its value at `0` (`ZMod.eq_of_forall_add_one`), and a nonempty set of residues
that is closed under adding `1` is everything (`ZMod.eq_univ_of_forall_add_one_mem`); so a
nonempty proper set has a point whose successor lies outside it (`ZMod.exists_mem_add_one_notMem`).
-/

public section

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- **Induction on `ℤ/N`.** For `N ≠ 0`, a property of residues that holds at `0` and passes from
`i` to `i + 1` holds at every residue. -/
@[elab_as_elim]
theorem induction_on {P : ZMod N → Prop} (i : ZMod N) (zero : P 0)
    (add_one : ∀ i, P i → P (i + 1)) : P i := by
  have key (n : ℕ) : P n := by
    induction n with
    | zero => simpa using zero
    | succ n ih => simpa using add_one _ ih
  simpa using key i.val

/-- A sequence indexed by `ℤ/N`, `N ≠ 0`, with `z (i + 1) = G i (z i)` is determined by `z 0`. -/
theorem eq_of_forall_add_one {α : Type*} {G : ZMod N → α → α} {z z' : ZMod N → α}
    (hz : ∀ i, G i (z i) = z (i + 1)) (hz' : ∀ i, G i (z' i) = z' (i + 1)) (h0 : z 0 = z' 0) :
    z = z' :=
  funext fun i ↦ i.induction_on h0 fun i ih ↦ by rw [← hz, ← hz', ih]

/-- For `N ≠ 0`, a nonempty set of residues in `ZMod N` that is closed under adding `1` is
everything. -/
theorem eq_univ_of_forall_add_one_mem {A : Set (ZMod N)} (hA : A.Nonempty)
    (h : ∀ i ∈ A, i + 1 ∈ A) : A = Set.univ := by
  obtain ⟨i₀, hi₀⟩ := hA
  have key (i : ZMod N) : i₀ + i ∈ A :=
    i.induction_on (by simpa using hi₀) fun i hi ↦ by simpa [add_assoc] using h _ hi
  exact Set.eq_univ_of_forall fun i ↦ by simpa using key (i - i₀)

/-- For `N ≠ 0`, a nonempty proper set of residues in `ZMod N` has a point whose successor lies
outside it. This is the contrapositive of `ZMod.eq_univ_of_forall_add_one_mem`. -/
theorem exists_mem_add_one_notMem {A : Set (ZMod N)} (hA : A.Nonempty) (hA' : A ≠ Set.univ) :
    ∃ i ∈ A, i + 1 ∉ A := by
  by_contra! h
  exact hA' (eq_univ_of_forall_add_one_mem hA h)

end ZMod
