/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Products of time-dependent transition kernels

For a sequence of kernels `P`, `TauCeti.inhomProd P m n` applies the transitions at times
`m, …, m + n - 1`, in that order. The second index is a duration, rather than an ending time.
These products describe the transition laws of a time-inhomogeneous Markov chain from every
starting time. They satisfy the Chapman–Kolmogorov identity and reduce to kernel powers for a
constant sequence. Composition follows Mathlib's convention: in `η ∘ₖ κ`, `κ` acts first.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The `n`-step transition kernel from time `m` for the transition sequence `P`.
The transition `P k` takes the state at time `k` to the state at time `k + 1`. -/
noncomputable def inhomProd (P : ℕ → Kernel S S) (m : ℕ) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => P (m + n) ∘ₖ inhomProd P m n

/-- No transition is applied during a zero-length interval. -/
@[simp]
theorem inhomProd_zero (P : ℕ → Kernel S S) (m : ℕ) :
    inhomProd P m 0 = Kernel.id := (rfl)

/-- Extend a product by the transition at its ending time. -/
theorem inhomProd_succ (P : ℕ → Kernel S S) (m n : ℕ) :
    inhomProd P m (n + 1) = P (m + n) ∘ₖ inhomProd P m n := (rfl)

/-- A one-step product is the transition at the starting time. -/
@[simp]
theorem inhomProd_one (P : ℕ → Kernel S S) (m : ℕ) :
    inhomProd P m 1 = P m := by
  simp [inhomProd_succ]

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

/-- Products of uniformly finite transition kernels are uniformly finite. -/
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

/-- **Chapman–Kolmogorov:** splitting a time interval composes its two transition kernels. -/
theorem inhomProd_add (P : ℕ → Kernel S S) (m n n' : ℕ) :
    inhomProd P m (n + n') = inhomProd P (m + n) n' ∘ₖ inhomProd P m n := by
  induction n' with
  | zero => simp
  | succ n' ih =>
    simp only [← Nat.add_assoc, inhomProd_succ, ih, Kernel.comp_assoc]

/-- Separate the first transition from a nonempty product. -/
theorem inhomProd_succ_left (P : ℕ → Kernel S S) (m n : ℕ) :
    inhomProd P m (n + 1) = inhomProd P (m + 1) n ∘ₖ P m := by
  simpa only [Nat.add_comm 1 n, inhomProd_one] using inhomProd_add P m 1 n

/-- Shifting the transition sequence shifts the starting time by the same amount. -/
theorem inhomProd_shift (P : ℕ → Kernel S S) (k m n : ℕ) :
    inhomProd (fun i ↦ P (k + i)) m n = inhomProd P (k + m) n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [inhomProd_succ, ih, Nat.add_assoc]

/-- A product depends only on the transitions inside its time interval. -/
theorem inhomProd_congr {P Q : ℕ → Kernel S S} {m n : ℕ}
    (h : ∀ k, m ≤ k → k < m + n → P k = Q k) :
    inhomProd P m n = inhomProd Q m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [inhomProd_succ, inhomProd_succ, h (m + n) (by omega) (by omega),
      ih (fun k hk hk' ↦ h k hk (by omega))]

end TauCeti

namespace ProbabilityTheory.Kernel

open TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- For a constant transition sequence the product is the usual power of the kernel. -/
@[simp]
theorem inhomProd_const (κ : Kernel S S) (m n : ℕ) :
    inhomProd (fun _ ↦ κ) m n = κ ^ n := by
  induction n with
  | zero => rw [inhomProd_zero, pow_zero, Kernel.one_def]
  | succ n ih => rw [inhomProd_succ, ih, pow_succ', Kernel.mul_def]

end ProbabilityTheory.Kernel
