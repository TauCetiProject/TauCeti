/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.SieveSystem

/-!
# Sieve systems from unnormalized forms

`TauCeti.SieveSystem.of_floor_descent` builds a sieve system by dividing the
forms `floor i` for `i ≤ n` and the top form `density` by a common mass.
The hypotheses express each form as an integral in the entry at position `i`.
At `i < n` the integrand uses `floor (i + 1)` and at `i = n` it uses `density`.

Adapted from `exists_intermediateGroup_sieveSystem` in
`New/Spanning/MainTerm/FiniteSieveSystem.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`, from lsernau/grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory Function Matrix
open scoped ENNReal NNReal ComplexOrder

namespace TauCeti.SieveSystem

section

variable {C U : Type*} [Ring C] [MeasureSpace C] [TopologicalSpace U]
  {u : C → U} {back : U → C} {n : ℕ}
  {floor : ℕ → (ℕ → U) → (ℕ → U) → ℂ}
  {density : (ℕ → U) → (ℕ → U) → ℂ}
  {twistedFloor : ℕ → (ℕ → U) → (ℕ → U) → C → ℂ}
  {ψ : C → ℂ} {mass : ℝ} {energy : ℝ}
  {weight : ℕ → (ℕ → U) → ℝ} {decay : C → ℝ}

/-- The forms `floor i / mass` for `i ≤ n`, with top form `density / mass`, form a `SieveSystem`.
The integrals `twistedFloor i` use the character `ψ` and a common entry at position `i`.
They integrate `floor (i + 1)` for `i < n` and `density` at `i = n`, and give `floor i` at
frequency zero. The normalized forms satisfy the frequency, off-diagonal and bottom bounds,
and `density` is continuous and positive semidefinite on heads with a common last entry. -/
theorem of_floor_descent
    (hψ : ψ 0 = 1) (hmass : 0 ≤ mass)
    (hfloorInt : ∀ i, i < n → ∀ p q ξ, Integrable fun c ↦
      ψ (ξ * c) * floor (i + 1) (update p i (u c)) (update q i (u c)))
    (hfloorEq : ∀ i, i < n → ∀ p q ξ,
      (∫ c, ψ (ξ * c) * floor (i + 1) (update p i (u c)) (update q i (u c))) =
        twistedFloor i p q ξ)
    (hdensityInt : ∀ p q ξ, Integrable fun c ↦
      ψ (ξ * c) * density (update p n (u c)) (update q n (u c)))
    (hdensityEq : ∀ p q ξ,
      (∫ c, ψ (ξ * c) * density (update p n (u c)) (update q n (u c))) =
        twistedFloor n p q ξ)
    (hzero : ∀ i, i ≤ n → ∀ p q, twistedFloor i p q 0 = floor i p q)
    (htwist : ∀ i, i ≤ n → ∀ p q ξ, IsUnit ξ →
      ‖twistedFloor i p q ξ / (mass : ℂ)‖ ≤ decay ξ * (weight i p * weight i q))
    (hpos : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → U) (t : U), (∀ k, a k n = t) →
      (Matrix.of fun k l ↦ density (a k) (a l)).PosSemidef)
    (hcontinuous : Continuous density.uncurry)
    (hbottom : ∀ p q, ‖floor 0 p q / (mass : ℂ)‖ ≤ energy)
    (hoff : ∀ i, i < n → ∀ p q, IsUnit (back (p i) - back (q i)) →
      ‖floor (i + 1) p q / (mass : ℂ)‖ ≤
        decay (back (p i) - back (q i)) * (weight (i + 1) p * weight (i + 1) q)) :
    SieveSystem u back n
      (fun i p q ↦ (if i ≤ n then floor i p q else density p q) / (mass : ℂ))
      ψ energy weight decay := by
  have hstep (i : ℕ) (hi : i ≤ n) (p q : ℕ → U) (ξ : C) :
      let f := fun c ↦ ψ (ξ * c) * ((if i + 1 ≤ n then
        floor (i + 1) (update p i (u c)) (update q i (u c))
        else density (update p i (u c)) (update q i (u c))) / (mass : ℂ))
      Integrable f ∧ ∫ c, f c = twistedFloor i p q ξ / (mass : ℂ) := by
    dsimp only
    simp_rw [← mul_div_assoc, integral_div]
    by_cases h : i < n
    · simp only [ite_eq_left (show i + 1 ≤ n from h), hfloorEq i h]
      exact ⟨(hfloorInt i h p q ξ).div_const _, trivial⟩
    · have hei : i = n := le_antisymm hi (Nat.le_of_not_gt h)
      subst i
      simp only [ite_eq_right (Nat.not_succ_le_self n), hdensityEq]
      exact ⟨(hdensityInt p q ξ).div_const _, trivial⟩
  refine ⟨hψ, fun i hi p q ξ ↦ (hstep i hi p q ξ).1, ?_,
    fun i hi p q ξ hξ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi p q
    simpa only [zero_mul, hψ, one_mul, ite_eq_left hi, hzero i hi] using (hstep i hi p q 0).2
  · rw [(hstep i hi p q ξ).2]
    exact htwist i hi p q ξ hξ
  · intro ι _ a t ha
    simp only [Nat.not_succ_le_self, ite_false, div_eq_inv_mul]
    exact (hpos a t ha).smul (α := ℂ) (by positivity)
  · simpa only [uncurry_def, Nat.not_succ_le_self, ite_false] using
      hcontinuous.div_const (mass : ℂ)
  · simpa only [Nat.zero_le, ite_true] using hbottom
  · intro i hi p q hξ
    simpa only [ite_eq_left (Nat.succ_le_of_lt hi)] using hoff i hi p q hξ

end

end TauCeti.SieveSystem
