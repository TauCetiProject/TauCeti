/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Scheme predicates for Lax equivalence

The family `C` gives one continuous linear step operator for each positive step size.
The exact evolution in `IsConsistentScheme` and `IsConvergentScheme` is given by a
`Semigroups.StronglyContinuousSemigroup`; `IsStableScheme` only uses `C`.
The exact step scheme satisfies all three predicates on a Banach space, using the
semigroup's finite-horizon operator norm bound and continuity of its orbits.

## References

Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
Equations*, §4.2, equations (4.2.7) and (4.2.8) for convergence and stability.
-/

public section

open Filter Topology NNReal

namespace TauCeti

open Semigroups

section Stability

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A scheme `C` is stable up to time `T` if, for all sufficiently small positive steps `τ`,
one operator-norm bound controls all powers `C τ ^ n` with `n * τ ≤ T`. -/
def IsStableScheme (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧ ∃ K : ℝ, ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ,
    (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K

/-- Stability of `C` up to `T` is a uniform bound on powers at sufficiently small positive steps.
This is not a simp lemma: the bound witnesses should be exposed only when requested. -/
theorem isStableScheme_iff {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} :
    IsStableScheme C T ↔
      ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧ ∃ K : ℝ, ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ,
        (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K :=
  Iff.rfl

/-- Stability is preserved when the time horizon is decreased. -/
theorem IsStableScheme.mono {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsStableScheme C T) (hT : T' ≤ T) : IsStableScheme C T' := by
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp h
  exact isStableScheme_iff.mpr ⟨τ₀, hτ₀, K, fun τ hτ hle n hn =>
    hK τ hτ hle n (hn.trans hT)⟩

/-- Every scheme `C` is stable at horizon zero: only the zeroth power is tested. -/
@[simp]
theorem isStableScheme_zero (C : ℝ≥0 → X →L[ℝ] X) : IsStableScheme C 0 := by
  refine isStableScheme_iff.mpr ⟨1, zero_lt_one, ‖(1 : X →L[ℝ] X)‖, ?_⟩
  intro τ hτ _ n hn
  have hmul : (n : ℝ≥0) * τ = 0 := le_antisymm hn bot_le
  have hn₀ : n = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hτ.ne' )
  simp only [hn₀, pow_zero, le_refl]

end Stability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A scheme `C` is consistent with `S` up to time `T` if on a dense set of initial values `x`,
the one-step error along the exact orbit `S t x` is little-o of the positive step size `τ`,
uniformly for `t ≤ T`. -/
def IsConsistentScheme (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
    ∀ τ : ℝ≥0, 0 < τ → τ < δ → ∀ t : ℝ≥0, t ≤ T →
      ‖C τ (S t x) - S τ (S t x)‖ ≤ ε * (τ : ℝ)

/-- Consistency of `C` with `S` up to `T` is a uniform one-step error estimate on a dense set.
This is not a simp lemma: default simplification should not expose the dense-set witness. -/
theorem isConsistentScheme_iff {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X}
    {T : ℝ≥0} : IsConsistentScheme S C T ↔
      ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ τ : ℝ≥0, 0 < τ → τ < δ → ∀ t : ℝ≥0, t ≤ T →
          ‖C τ (S t x) - S τ (S t x)‖ ≤ ε * (τ : ℝ) :=
  Iff.rfl

/-- Consistency is preserved when the time horizon is decreased. -/
theorem IsConsistentScheme.mono {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsConsistentScheme S C T) (hT : T' ≤ T) : IsConsistentScheme S C T' := by
  obtain ⟨D, hD, hδ⟩ := isConsistentScheme_iff.mp h
  refine isConsistentScheme_iff.mpr ⟨D, hD, fun x hx ε hε => ?_⟩
  obtain ⟨δ, hδ₀, hbound⟩ := hδ x hx ε hε
  exact ⟨δ, hδ₀, fun τ hτ hτδ t ht => hbound τ hτ hτδ t (ht.trans hT)⟩

/-- A scheme `C` converges to `S` up to time `T` if, for each initial value `x`, its iterates
`(C (τ j) ^ n j) x` tend to `S t x` along positive steps `τ j` tending to zero whenever the
discrete times `n j * τ j` are bounded by `T` and tend to `t`. -/
def IsConvergentScheme (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∀ (x : X) (τ : ℕ → ℝ≥0) (n : ℕ → ℕ) {t : ℝ≥0}, (∀ j, 0 < τ j) →
    Tendsto τ atTop (𝓝 0) → (∀ j, (n j : ℝ≥0) * τ j ≤ T) →
    Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 t) →
    Tendsto (fun j => (C (τ j) ^ n j) x) atTop (𝓝 (S t x))

/-- Convergence of `C` to `S` up to `T` is pointwise convergence along all vanishing positive step
sequences whose bounded discrete times converge.
This is not a simp lemma: default simplification should not introduce quantifiers over sequences. -/
theorem isConvergentScheme_iff {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X}
    {T : ℝ≥0} : IsConvergentScheme S C T ↔
      ∀ (x : X) (τ : ℕ → ℝ≥0) (n : ℕ → ℕ) {t : ℝ≥0}, (∀ j, 0 < τ j) →
        Tendsto τ atTop (𝓝 0) → (∀ j, (n j : ℝ≥0) * τ j ≤ T) →
        Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 t) →
        Tendsto (fun j => (C (τ j) ^ n j) x) atTop (𝓝 (S t x)) :=
  Iff.rfl

/-- Convergence is preserved when the time horizon is decreased. -/
theorem IsConvergentScheme.mono {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsConvergentScheme S C T) (hT : T' ≤ T) : IsConvergentScheme S C T' := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t hτ hzero hle ht
  exact isConvergentScheme_iff.mp h x τ n hτ hzero (fun j => (hle j).trans hT) ht

/-- The exact step scheme of a strongly continuous semigroup on a Banach space is stable
at every finite horizon, since its powers are the exact operators at the discrete times. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isStableScheme [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsStableScheme S T := by
  obtain ⟨K, _, hK⟩ := S.exists_norm_realOperator_le T
  refine isStableScheme_iff.mpr ⟨1, zero_lt_one, K, fun τ _ _ n hn => ?_⟩
  simpa only [S.realOperator_coe, S.map_natCast_mul] using
    hK (↑((n : ℝ≥0) * τ)) (NNReal.coe_le_coe.mpr hn)

/-- The scheme taking the exact step `S τ` is consistent at every horizon `T`. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConsistentScheme
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsConsistentScheme S S T := by
  refine isConsistentScheme_iff.mpr ⟨Set.univ, dense_univ, ?_⟩
  intro x _ ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro τ _ _ t _
  have hnonneg : 0 ≤ ε * (τ : ℝ) := mul_nonneg hε.le τ.coe_nonneg
  simpa only [sub_self, norm_zero] using hnonneg

/-- The exact step scheme of a strongly continuous semigroup on a Banach space converges
at every horizon by continuity of each exact orbit in time. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConvergentScheme [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsConvergentScheme S S T := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t _ _ _ ht
  have horbit : Continuous (fun t : ℝ≥0 => S t x) := by
    simpa only [Function.comp_def, S.realOperator_coe] using
      (S.continuous_realOperator_apply x).comp NNReal.continuous_coe
  simpa only [Function.comp_def, S.map_natCast_mul] using (horbit.tendsto t).comp ht

/-- Every scheme `C` converges to `S` at horizon zero: neither evolution advances time. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConvergentScheme_zero
    (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) :
    IsConvergentScheme S C 0 := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t hτ _ hle ht
  have htime (j : ℕ) : (n j : ℝ≥0) * τ j = 0 := le_antisymm (hle j) bot_le
  have hn (j : ℕ) : n j = 0 :=
    Nat.cast_eq_zero.mp ((mul_eq_zero.mp (htime j)).resolve_right (hτ j).ne')
  have hlimit : Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 0) := by
    simpa only [htime] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0)) atTop (𝓝 0))
  have ht₀ : t = 0 := tendsto_nhds_unique ht hlimit
  simpa only [hn, pow_zero, one_apply_eq_self, ht₀, S.map_zero_apply] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

end TauCeti
