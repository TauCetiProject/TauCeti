/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Products of time-dependent transition kernels

For a sequence of kernels `P`, where `P k` moves a time-inhomogeneous Markov chain from time `k`
to time `k + 1`, `TauCeti.inhomProd P m n` is the transition kernel from time `m` to time
`m + n`: it applies `P m`, then `P (m + 1)`, up to `P (m + n - 1)`. The second index is a
duration, not an ending time. Composition follows Mathlib's convention: in `η ∘ₖ κ`, `κ` acts
first, so `inhomProd P m 2 = P (m + 1) ∘ₖ P m`.

These products satisfy the Chapman–Kolmogorov identity `inhomProd_add`, depend only on the
transitions inside their time interval, preserve s-finiteness, finiteness and the Markov
property, and reduce to kernel powers for a constant sequence.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. Appl. Probab. **18** (1986), 747–771, §4.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The `n`-step transition kernel from time `m` for the transition sequence `P`, where `P k`
takes the state at time `k` to the state at time `k + 1`. It applies `P m` first and
`P (m + n - 1)` last. -/
noncomputable def inhomProd (P : ℕ → Kernel S S) (m : ℕ) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => P (m + n) ∘ₖ inhomProd P m n

/-- No transition is applied during an interval of length zero. -/
@[simp]
theorem inhomProd_zero (P : ℕ → Kernel S S) (m : ℕ) :
    inhomProd P m 0 = Kernel.id := (rfl)

/-- A product is extended by the transition at its ending time. -/
theorem inhomProd_succ (P : ℕ → Kernel S S) (m n : ℕ) :
    inhomProd P m (n + 1) = P (m + n) ∘ₖ inhomProd P m n := (rfl)

/-- A one-step product is the transition at the starting time. -/
@[simp]
theorem inhomProd_one (P : ℕ → Kernel S S) (m : ℕ) :
    inhomProd P m 1 = P m := by
  rw [inhomProd_succ, inhomProd_zero, Nat.add_zero, Kernel.comp_id]

/-- In a two-step product the transition at the earlier time acts first. -/
theorem inhomProd_two (P : ℕ → Kernel S S) (m : ℕ) :
    inhomProd P m 2 = P (m + 1) ∘ₖ P m := by
  rw [inhomProd_succ, inhomProd_one]

/-- Products of s-finite transition kernels are s-finite. -/
instance isSFiniteKernel_inhomProd (P : ℕ → Kernel S S) [∀ k, IsSFiniteKernel (P k)]
    (m n : ℕ) : IsSFiniteKernel (inhomProd P m n) := by
  induction n with
  | zero => rw [inhomProd_zero]; infer_instance
  | succ n ih => rw [inhomProd_succ]; infer_instance

/-- Products of finite transition kernels are finite. -/
instance isFiniteKernel_inhomProd (P : ℕ → Kernel S S) [∀ k, IsFiniteKernel (P k)]
    (m n : ℕ) : IsFiniteKernel (inhomProd P m n) := by
  induction n with
  | zero => rw [inhomProd_zero]; infer_instance
  | succ n ih => rw [inhomProd_succ]; infer_instance

/-- Products of Markov transition kernels are Markov. -/
instance isMarkovKernel_inhomProd (P : ℕ → Kernel S S) [∀ k, IsMarkovKernel (P k)]
    (m n : ℕ) : IsMarkovKernel (inhomProd P m n) := by
  induction n with
  | zero => rw [inhomProd_zero]; infer_instance
  | succ n ih => rw [inhomProd_succ]; infer_instance

/-- **Chapman–Kolmogorov.** The transition kernel of an interval is the composition of the
transition kernels of its two consecutive pieces. -/
theorem inhomProd_add (P : ℕ → Kernel S S) (m n n' : ℕ) :
    inhomProd P m (n + n') = inhomProd P (m + n) n' ∘ₖ inhomProd P m n := by
  induction n' with
  | zero => rw [Nat.add_zero, inhomProd_zero, Kernel.id_comp]
  | succ n' ih => rw [← Nat.add_assoc, inhomProd_succ, ih, inhomProd_succ, Nat.add_assoc,
      Kernel.comp_assoc]

/-- The first transition of a nonempty product acts before the rest. -/
theorem inhomProd_succ' (P : ℕ → Kernel S S) (m n : ℕ) :
    inhomProd P m (n + 1) = inhomProd P (m + 1) n ∘ₖ P m := by
  rw [Nat.add_comm n 1, inhomProd_add, inhomProd_one]

/-- Shifting the transition sequence by `k` shifts the starting time by `k`. -/
theorem inhomProd_shift (P : ℕ → Kernel S S) (k m n : ℕ) :
    inhomProd (fun i ↦ P (k + i)) m n = inhomProd P (k + m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inhomProd_succ, ih, inhomProd_succ, Nat.add_assoc]

/-- A product depends only on the transitions inside its time interval. -/
theorem inhomProd_congr {P Q : ℕ → Kernel S S} {m n : ℕ}
    (h : ∀ k, m ≤ k → k < m + n → P k = Q k) :
    inhomProd P m n = inhomProd Q m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inhomProd_succ, inhomProd_succ, h (m + n) (by omega) (by omega),
      ih fun k hk hk' ↦ h k hk (by omega)]

/-- The transition kernel of an interval is the product of the list of its transitions, with the
latest one first. -/
theorem inhomProd_eq_list_prod (P : ℕ → Kernel S S) (m n : ℕ) :
    inhomProd P m n = ((List.range' m n).reverse.map P).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inhomProd_succ, ih, List.range'_concat, List.reverse_append, List.map_append,
      List.prod_append]
    simp [Kernel.mul_def]

/-- For a constant transition sequence the product is the power of the kernel. -/
@[simp]
theorem inhomProd_const (κ : Kernel S S) (m n : ℕ) :
    inhomProd (fun _ ↦ κ) m n = κ ^ n := by
  induction n with
  | zero => rw [inhomProd_zero, pow_zero, Kernel.one_def]
  | succ n ih => rw [inhomProd_succ, ih, pow_succ', Kernel.mul_def]

end TauCeti
