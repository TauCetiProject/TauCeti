/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Rounding errors of Horner's rule

Horner's rule evaluates `p(x) = ∑ᵢ aᵢ xⁱ` of degree `n` by `qₙ = aₙ`, `qᵢ = x qᵢ₊₁ + aᵢ`, and
returns `q₀`. In floating-point arithmetic every step rounds twice, `qᵢ = ∘(∘(x qᵢ₊₁) + aᵢ)`,
or once with a fused multiply-add, `qᵢ = ∘(x qᵢ₊₁ + aᵢ)`. Under the standard model of
floating-point arithmetic the computed value is the exact value of a polynomial with relatively
perturbed coefficients, and this gives the forward error bound.

## Main definitions

* `TauCeti.horner rnd x n a`, `TauCeti.hornerFMA rnd x n a`: Horner's rule with the rounding map
  `rnd`, for the coefficients `a : Fin (n + 1) → ℝ`, without and with a fused multiply-add.
* `TauCeti.HornerStable rnd u x n a`, `TauCeti.HornerFMAStable rnd u x n a`: the standard model
  with unit roundoff `u` at every rounding of the computation.

## Main results

* `TauCeti.horner_id`, `TauCeti.hornerFMA_id`: with exact arithmetic both rules return `p(x)`.
* `TauCeti.HornerStable.mono`, `TauCeti.HornerFMAStable.mono`: the standard model persists
  when the roundoff bound is enlarged.
* `TauCeti.HornerStable.nonneg`, `TauCeti.HornerFMAStable.nonneg`: the standard model at a
  positive degree forces `0 ≤ u`.
* `TauCeti.hornerStable_of_forall_hasRelativeError`,
  `TauCeti.hornerFMAStable_of_forall_hasRelativeError`: a rounding map with relative error at most
  `u` at every input satisfies the standard model throughout either rule.

* `TauCeti.horner_backward`: **Horner's rule**. Under the standard model with `2 n u < 1`, the
  computed value is `∑ (1 + θᵢ) aᵢ xⁱ` with `|θᵢ| ≤ γ_{2i+1}` for `i < n` and `|θₙ| ≤ γ_{2n}`,
  hence `|p(x) - q₀| ≤ γ_{2n} ∑ |aᵢ| |x|ⁱ`.
* `TauCeti.hornerFMA_backward`: **Horner's rule with a fused multiply-add**. With `n u < 1`,
  `|θᵢ| ≤ γ_{i+1}` for `i < n`, `|θₙ| ≤ γ_n`, and `|p(x) - q₀| ≤ γ_n ∑ |aᵢ| |x|ⁱ`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996, (5.2),
  p. 104, and (5.3), p. 105.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.3, p. 167, (5.7) and the remark on the fused multiply-add, p. 168.
-/

public section

noncomputable section

namespace TauCeti

open Finset

/-! ### Horner's rule -/

/-- Horner's rule `qₙ = aₙ`, `qᵢ = ∘(∘(x qᵢ₊₁) + aᵢ)` with the rounding map `rnd`, for
`p(x) = ∑ aᵢ xⁱ` of degree `n`. -/
def horner (rnd : ℝ → ℝ) (x : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, a => a 0
  | n + 1, a => rnd (rnd (x * horner rnd x n (fun i ↦ a i.succ)) + a 0)

/-- Horner's rule with one fused multiply-add per step, `qᵢ = ∘(x qᵢ₊₁ + aᵢ)`. -/
def hornerFMA (rnd : ℝ → ℝ) (x : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, a => a 0
  | n + 1, a => rnd (x * hornerFMA rnd x n (fun i ↦ a i.succ) + a 0)

/-- The standard model with unit roundoff `u` at both operations of every Horner step. -/
def HornerStable (rnd : ℝ → ℝ) (u x : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → Prop
  | 0, _ => True
  | n + 1, a =>
    let q := horner rnd x n (fun i ↦ a i.succ)
    HornerStable rnd u x n (fun i ↦ a i.succ) ∧ HasRelativeError u (x * q) (rnd (x * q)) ∧
      HasRelativeError u (rnd (x * q) + a 0) (rnd (rnd (x * q) + a 0))

/-- The standard model with unit roundoff `u` at the fused multiply-add of every Horner step. -/
def HornerFMAStable (rnd : ℝ → ℝ) (u x : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → Prop
  | 0, _ => True
  | n + 1, a =>
    let q := hornerFMA rnd x n (fun i ↦ a i.succ)
    HornerFMAStable rnd u x n (fun i ↦ a i.succ) ∧
      HasRelativeError u (x * q + a 0) (rnd (x * q + a 0))

/-- Horner's rule for a constant polynomial returns its coefficient. -/
@[simp, grind =]
theorem horner_zero (rnd : ℝ → ℝ) (x : ℝ) (a : Fin 1 → ℝ) : horner rnd x 0 a = a 0 := (rfl)

/-- One step of Horner's rule. -/
@[simp, grind =]
theorem horner_succ (rnd : ℝ → ℝ) (x : ℝ) (n : ℕ) (a : Fin (n + 2) → ℝ) :
    horner rnd x (n + 1) a = rnd (rnd (x * horner rnd x n (fun i ↦ a i.succ)) + a 0) := (rfl)

/-- Horner's rule with a fused multiply-add for a constant polynomial returns its coefficient.
-/
@[simp, grind =]
theorem hornerFMA_zero (rnd : ℝ → ℝ) (x : ℝ) (a : Fin 1 → ℝ) : hornerFMA rnd x 0 a = a 0 :=
  (rfl)

/-- One step of Horner's rule with a fused multiply-add. -/
@[simp, grind =]
theorem hornerFMA_succ (rnd : ℝ → ℝ) (x : ℝ) (n : ℕ) (a : Fin (n + 2) → ℝ) :
    hornerFMA rnd x (n + 1) a = rnd (x * hornerFMA rnd x n (fun i ↦ a i.succ) + a 0) := (rfl)

/-- A constant polynomial is evaluated without rounding. -/
@[simp, grind ←]
theorem hornerStable_zero (rnd : ℝ → ℝ) (u x : ℝ) (a : Fin 1 → ℝ) : HornerStable rnd u x 0 a :=
  trivial

/-- Unfolding `HornerStable` at a step. -/
@[simp, grind =]
theorem hornerStable_succ_iff {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 2) → ℝ} :
    HornerStable rnd u x (n + 1) a ↔ HornerStable rnd u x n (fun i ↦ a i.succ) ∧
      HasRelativeError u (x * horner rnd x n (fun i ↦ a i.succ))
        (rnd (x * horner rnd x n (fun i ↦ a i.succ))) ∧
      HasRelativeError u (rnd (x * horner rnd x n (fun i ↦ a i.succ)) + a 0)
        (rnd (rnd (x * horner rnd x n (fun i ↦ a i.succ)) + a 0)) :=
  Iff.rfl

/-- A constant polynomial is evaluated without rounding, with a fused multiply-add. -/
@[simp, grind ←]
theorem hornerFMAStable_zero (rnd : ℝ → ℝ) (u x : ℝ) (a : Fin 1 → ℝ) :
    HornerFMAStable rnd u x 0 a :=
  trivial

/-- Unfolding `HornerFMAStable` at a step. -/
@[simp, grind =]
theorem hornerFMAStable_succ_iff {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 2) → ℝ} :
    HornerFMAStable rnd u x (n + 1) a ↔ HornerFMAStable rnd u x n (fun i ↦ a i.succ) ∧
      HasRelativeError u (x * hornerFMA rnd x n (fun i ↦ a i.succ) + a 0)
        (rnd (x * hornerFMA rnd x n (fun i ↦ a i.succ) + a 0)) :=
  Iff.rfl

/-- The standard model at a positive degree forces `0 ≤ u`. -/
theorem HornerStable.nonneg {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : HornerStable rnd u x n a) (hn : n ≠ 0) : 0 ≤ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact (hornerStable_succ_iff.1 h).2.1.nonneg

/-- The standard model with a fused multiply-add at a positive degree forces `0 ≤ u`. -/
theorem HornerFMAStable.nonneg {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : HornerFMAStable rnd u x n a) (hn : n ≠ 0) : 0 ≤ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact (hornerFMAStable_succ_iff.1 h).2.nonneg

/-- The standard model for Horner's rule persists when the roundoff bound is enlarged. -/
theorem HornerStable.mono {rnd : ℝ → ℝ} {u v x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : HornerStable rnd u x n a) (huv : u ≤ v) : HornerStable rnd v x n a := by
  induction n with
  | zero => exact hornerStable_zero rnd v x a
  | succ n ih =>
    obtain ⟨h, h₁, h₂⟩ := hornerStable_succ_iff.1 h
    exact hornerStable_succ_iff.2 ⟨ih h, h₁.mono huv, h₂.mono huv⟩

/-- The standard model for fused Horner's rule persists when the roundoff bound is enlarged. -/
theorem HornerFMAStable.mono {rnd : ℝ → ℝ} {u v x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (h : HornerFMAStable rnd u x n a) (huv : u ≤ v) : HornerFMAStable rnd v x n a := by
  induction n with
  | zero => exact hornerFMAStable_zero rnd v x a
  | succ n ih =>
    obtain ⟨h, h₁⟩ := hornerFMAStable_succ_iff.1 h
    exact hornerFMAStable_succ_iff.2 ⟨ih h, h₁.mono huv⟩

/-- A rounding map that satisfies the standard model at every input satisfies it at every
rounding of Horner's rule. -/
theorem hornerStable_of_forall_hasRelativeError {rnd : ℝ → ℝ} {u : ℝ}
    (h : ∀ t, HasRelativeError u t (rnd t)) (x : ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ) :
    HornerStable rnd u x n a := by
  induction n with
  | zero => exact hornerStable_zero rnd u x a
  | succ n ih => exact hornerStable_succ_iff.2 ⟨ih _, h _, h _⟩

/-- A rounding map that satisfies the standard model at every input satisfies it at every
rounding of Horner's rule with a fused multiply-add. -/
theorem hornerFMAStable_of_forall_hasRelativeError {rnd : ℝ → ℝ} {u : ℝ}
    (h : ∀ t, HasRelativeError u t (rnd t)) (x : ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ) :
    HornerFMAStable rnd u x n a := by
  induction n with
  | zero => exact hornerFMAStable_zero rnd u x a
  | succ n ih => exact hornerFMAStable_succ_iff.2 ⟨ih _, h _⟩

/-! ### Backward and forward error -/

/-- `γ` at the index `if p then N else k` is at most `γ_N` for `N u < 1`, provided that `0 ≤ u`
and `k ≤ N` whenever `p` fails. -/
private theorem roundingGamma_ite_le {p : Prop} [Decidable p] {u : ℝ} {k N : ℕ}
    (h : ¬p → 0 ≤ u ∧ k ≤ N) (hN : (N : ℝ) * u < 1) :
    roundingGamma u (if p then N else k) ≤ roundingGamma u N := by
  split_ifs with hp
  exacts [le_rfl, roundingGamma_mono (h hp).1 (h hp).2 hN]

/-- One Horner step on the perturbed sum: with the factor `1 + d` on `a₀` and the factors
`(1 + θᵢ) c` on the tail, the sum is `(1 + d) a₀ + x (∑ (1 + θᵢ) aᵢ₊₁ xⁱ) c`. -/
private theorem sum_cons_mul_pow {n : ℕ} (x d c : ℝ) (θ : Fin (n + 1) → ℝ)
    (a : Fin (n + 2) → ℝ) :
    ∑ i, (1 + (Fin.cons d (fun i ↦ (1 + θ i) * c - 1) : Fin (n + 2) → ℝ) i) * a i *
        x ^ (i : ℕ) = (1 + d) * a 0 + x * (∑ i, (1 + θ i) * a i.succ * x ^ (i : ℕ)) * c := by
  rw [Fin.sum_univ_mul_pow_succ, mul_sum, sum_mul, sum_mul]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

/-- The backward error of Horner's rule, by induction on the degree. -/
private theorem exists_horner_eq_sum {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hn : ((2 * n : ℕ) : ℝ) * u < 1) (h : HornerStable rnd u x n a) :
    ∃ θ : Fin (n + 1) → ℝ, horner rnd x n a = ∑ i, (1 + θ i) * a i * x ^ (i : ℕ) ∧
      ∀ i : Fin (n + 1), |θ i| ≤ roundingGamma u (if (i : ℕ) = n then 2 * n else 2 * i + 1) := by
  induction n with
  | zero => exact ⟨0, by simp, fun _ ↦ by simp [roundingGamma_zero]⟩
  | succ n ih =>
    obtain ⟨h, ⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩⟩ := hornerStable_succ_iff.1 h
    obtain ⟨θ, hq, hθ⟩ := ih (natCast_mul_lt_one_of_le (by omega) hn) h
    have hu1 : u < 1 := by simpa using natCast_mul_lt_one_of_le (j := 1) (by omega) hn
    refine ⟨Fin.cons δ₂ fun i ↦ (1 + θ i) * ((1 + δ₁) * (1 + δ₂)) - 1, ?_, ?_⟩
    · rw [horner_succ, h₂, h₁, hq, sum_cons_mul_pow]
      ring
    · refine Fin.cases ?_ fun i ↦ ?_
      · simpa using hδ₂.trans (le_roundingGamma_one hu1)
      set k := if (i : ℕ) = n then 2 * n else 2 * i + 1 with hk
      have hidx : (if ((i.succ : Fin (n + 2)) : ℕ) = n + 1 then 2 * (n + 1)
          else 2 * ((i.succ : Fin (n + 2)) : ℕ) + 1) = k + 1 + 1 := by
        simp only [Fin.val_succ, hk]
        split_ifs <;> omega
      have hk2 : ((k + 1 + 1 : ℕ) : ℝ) * u < 1 :=
        natCast_mul_lt_one_of_le (by rw [hk]; split_ifs <;> omega) hn
      have h₁' := hasRelativeError_one_left_iff.1 (hasRelativeError_mul_of_roundingGamma
        (natCast_mul_lt_one_of_le (Nat.le_succ _) hk2) (hθ i)
        (hδ₁.trans (le_roundingGamma_one hu1)))
      have h₂' := hasRelativeError_one_left_iff.1 (hasRelativeError_mul_of_roundingGamma hk2 h₁'
        (hδ₂.trans (le_roundingGamma_one hu1)))
      rw [add_sub_cancel, mul_assoc] at h₂'
      rwa [Fin.cons_succ, hidx]

/-- The backward error of Horner's rule with a fused multiply-add, by induction on the degree. -/
private theorem exists_hornerFMA_eq_sum {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hn : (n : ℝ) * u < 1) (h : HornerFMAStable rnd u x n a) :
    ∃ θ : Fin (n + 1) → ℝ, hornerFMA rnd x n a = ∑ i, (1 + θ i) * a i * x ^ (i : ℕ) ∧
      ∀ i : Fin (n + 1), |θ i| ≤ roundingGamma u (if (i : ℕ) = n then n else i + 1) := by
  induction n with
  | zero => exact ⟨0, by simp, fun _ ↦ by simp [roundingGamma_zero]⟩
  | succ n ih =>
    obtain ⟨h, ⟨δ, hδ, h₁⟩⟩ := hornerFMAStable_succ_iff.1 h
    obtain ⟨θ, hq, hθ⟩ := ih (natCast_mul_lt_one_of_le (by omega) hn) h
    have hu1 : u < 1 := by simpa using natCast_mul_lt_one_of_le (j := 1) (by omega) hn
    refine ⟨Fin.cons δ fun i ↦ (1 + θ i) * (1 + δ) - 1, ?_, ?_⟩
    · rw [hornerFMA_succ, h₁, hq, sum_cons_mul_pow]
      ring
    · refine Fin.cases ?_ fun i ↦ ?_
      · simpa using hδ.trans (le_roundingGamma_one hu1)
      set k := if (i : ℕ) = n then n else i + 1 with hk
      have hidx : (if ((i.succ : Fin (n + 2)) : ℕ) = n + 1 then n + 1
          else ((i.succ : Fin (n + 2)) : ℕ) + 1) = k + 1 := by
        simp only [Fin.val_succ, hk]
        split_ifs <;> omega
      have h₁' := hasRelativeError_one_left_iff.1 (hasRelativeError_mul_of_roundingGamma
        (natCast_mul_lt_one_of_le (by split_ifs <;> omega) hn) (hθ i)
        (hδ.trans (le_roundingGamma_one hu1)))
      rwa [Fin.cons_succ, hidx]

/-- **Horner's rule** [H, (5.2)–(5.3)]: under the standard model with `2 n u < 1`, the computed
value is `q₀ = ∑ (1 + θᵢ) aᵢ xⁱ` with `|θᵢ| ≤ γ_{2i+1}` for `i < n` and `|θₙ| ≤ γ_{2n}`, hence
`|p(x) - q₀| ≤ γ_{2n} ∑ |aᵢ| |x|ⁱ`. -/
theorem horner_backward {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hn : ((2 * n : ℕ) : ℝ) * u < 1) (h : HornerStable rnd u x n a) :
    (∃ θ : Fin (n + 1) → ℝ, horner rnd x n a = ∑ i, (1 + θ i) * a i * x ^ (i : ℕ) ∧
        ∀ i : Fin (n + 1),
          |θ i| ≤ roundingGamma u (if (i : ℕ) = n then 2 * n else 2 * i + 1)) ∧
      |∑ i, a i * x ^ (i : ℕ) - horner rnd x n a| ≤
        roundingGamma u (2 * n) * ∑ i, |a i| * |x| ^ (i : ℕ) := by
  obtain ⟨θ, heq, hθ⟩ := exists_horner_eq_sum hn h
  refine ⟨⟨θ, heq, hθ⟩, ?_⟩
  -- For `i < n` there is a rounding, so `0 ≤ u`.
  have hγ (i : Fin (n + 1)) : |θ i| ≤ roundingGamma u (2 * n) :=
    (hθ i).trans (roundingGamma_ite_le (fun hi ↦ ⟨h.nonneg (by omega), by omega⟩) hn)
  simpa only [heq, mul_assoc, abs_mul, abs_pow] using
    abs_sum_sub_sum_one_add_mul_le (f := fun i ↦ a i * x ^ (i : ℕ)) univ fun i _ ↦ hγ i

/-- **Horner's rule with a fused multiply-add** [M, p. 168]: with `n u < 1`, the computed value
is `q₀ = ∑ (1 + θᵢ) aᵢ xⁱ` with `|θᵢ| ≤ γ_{i+1}` for `i < n` and `|θₙ| ≤ γ_n`, hence
`|p(x) - q₀| ≤ γ_n ∑ |aᵢ| |x|ⁱ`. -/
theorem hornerFMA_backward {rnd : ℝ → ℝ} {u x : ℝ} {n : ℕ} {a : Fin (n + 1) → ℝ}
    (hn : (n : ℝ) * u < 1) (h : HornerFMAStable rnd u x n a) :
    (∃ θ : Fin (n + 1) → ℝ, hornerFMA rnd x n a = ∑ i, (1 + θ i) * a i * x ^ (i : ℕ) ∧
        ∀ i : Fin (n + 1), |θ i| ≤ roundingGamma u (if (i : ℕ) = n then n else i + 1)) ∧
      |∑ i, a i * x ^ (i : ℕ) - hornerFMA rnd x n a| ≤
        roundingGamma u n * ∑ i, |a i| * |x| ^ (i : ℕ) := by
  obtain ⟨θ, heq, hθ⟩ := exists_hornerFMA_eq_sum hn h
  refine ⟨⟨θ, heq, hθ⟩, ?_⟩
  -- For `i < n` there is a rounding, so `0 ≤ u`.
  have hγ (i : Fin (n + 1)) : |θ i| ≤ roundingGamma u n :=
    (hθ i).trans (roundingGamma_ite_le (fun hi ↦ ⟨h.nonneg (by omega), by omega⟩) hn)
  simpa only [heq, mul_assoc, abs_mul, abs_pow] using
    abs_sum_sub_sum_one_add_mul_le (f := fun i ↦ a i * x ^ (i : ℕ)) univ fun i _ ↦ hγ i

/-! ### Exact evaluation -/

/-- With exact arithmetic, Horner's rule evaluates the polynomial. -/
@[simp]
theorem horner_id (x : ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ) :
    horner id x n a = ∑ i, a i * x ^ (i : ℕ) := by
  -- Exact rounding has unit roundoff `0`, and `γ_{2n} = 0` at `u = 0`.
  have h := (horner_backward (rnd := id) (u := 0) (by simp)
    (hornerStable_of_forall_hasRelativeError (fun t ↦ hasRelativeError_self le_rfl) x n a)).2
  simp only [roundingGamma_zero_left, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h.symm

/-- With exact arithmetic, Horner's rule with a fused multiply-add evaluates the polynomial. -/
@[simp]
theorem hornerFMA_id (x : ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ) :
    hornerFMA id x n a = ∑ i, a i * x ^ (i : ℕ) := by
  -- Exact rounding has unit roundoff `0`, and `γ_n = 0` at `u = 0`.
  have h := (hornerFMA_backward (rnd := id) (u := 0) (by simp)
    (hornerFMAStable_of_forall_hasRelativeError (fun t ↦ hasRelativeError_self le_rfl) x n a)).2
  simp only [roundingGamma_zero_left, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h.symm

end TauCeti
