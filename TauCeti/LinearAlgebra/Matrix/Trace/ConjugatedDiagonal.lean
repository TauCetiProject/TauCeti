/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace


/-!
# Trace formulas for conjugated diagonal projectors

Given `k : ι → α` and `w : α`, conjugating the coordinate projector
`diagonal ({i | w = k i}.indicator 1)` by a unit frame matrix `W` over `B` and specializing along
`θ : B →ₐ[R₀] K` recovers weight multiplicities `|{i | w = k₁ i}|` as weighted trace sums
`∑ s, θ (z s) * (u (ε s)).trace`.

## Main results

* `Module.Basis.sum_map_mul_apply_eq_ite_mul_of_mem_span`: for
  `z = W *ᵥ diagonal ({i | w = k i}.indicator 1) *ᵥ W⁻¹ *ᵥ (ε-coordinates of x)` and `ψ` in the
  `K`-span of the weight-`k'` rows `β l` of `(θ W)⁻¹`, `∑ s, θ (z s) * ψ (ε s)` equals `ψ x` if
  `w = k'` and `0` otherwise.
* `Module.Basis.sum_map_mul_trace_eq_card_filter_of_mem_span`: trace formula for
  `|{i | w = k₁ i}|`.

## Provenance

Adapted and generalized from `New.Period.sum_thetaBdR_mul_apply_eq_ite_of_mem_span` and
`New.Period.sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame` in
`src/Lib/PadicHodge/Limit/TraceLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Module.Basis

open Matrix

/-- For `z = W *ᵥ diagonal ({i | w = k i}.indicator 1) *ᵥ W⁻¹ *ᵥ (ε-coordinates of x)` (where
the `ε`-coordinates of `x` are `algebraMap R₀ B ∘ ε.repr x`) and any semilinear functional `ψ` in
the `K`-span of `β '' {l | k l = k'}`, the weighted sum `∑ s, θ (z s) * ψ (ε s)` equals `ψ x` if
`w = k'` and `0` otherwise. -/
theorem sum_map_mul_apply_eq_ite_mul_of_mem_span
    {R₀ B K T ι α : Type*} [CommSemiring R₀] [Semiring B]
    [CommSemiring K] [Algebra R₀ B] [Algebra R₀ K]
    [AddCommMonoid T] [Module R₀ T] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ε : Module.Basis ι R₀ T) (θ : B →ₐ[R₀] K)
    {x : T} {w k' : α} {W : (Matrix ι ι B)ˣ} {k : ι → α} {z : ι → B}
    (hz : z = (W : Matrix ι ι B) *ᵥ diagonal ({i | w = k i}.indicator 1) *ᵥ
      (↑W⁻¹ : Matrix ι ι B) *ᵥ (algebraMap R₀ B ∘ ε.repr x))
    {β : ι → (T →ₛₗ[algebraMap R₀ K] K)}
    (hβ : ∀ l s : ι, β l (ε s) = θ ((↑W⁻¹ : Matrix ι ι B) l s))
    {ψ : T →ₛₗ[algebraMap R₀ K] K} (hψ : ψ ∈ Submodule.span K (β '' {l | k l = k'})) :
    ∑ s : ι, θ (z s) * ψ (ε s) = (if w = k' then 1 else 0) * ψ x := by
  have h_coord : (↑W⁻¹ : Matrix ι ι B) *ᵥ z =
      diagonal ({i | w = k i}.indicator 1) *ᵥ
        (↑W⁻¹ : Matrix ι ι B) *ᵥ (algebraMap R₀ B ∘ ε.repr x) := by
    rw [hz, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  induction hψ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, hl : k l = k', rfl⟩ := h
    have h_coord_l := congrArg (fun v : ι → B ↦ θ (v l)) h_coord
    have h_inv (v : ι → B) :
        θ (((↑W⁻¹ : Matrix ι ι B) *ᵥ v) l) = ∑ s : ι, θ (v s) * β l (ε s) := by
      simpa [Matrix.mulVec_eq_sum, hβ] using θ.toRingHom.map_mulVec (↑W⁻¹ : Matrix ι ι B) v l
    have hβx : β l x = ∑ s : ι, θ (algebraMap R₀ B (ε.repr x s)) * β l (ε s) := by
      conv_lhs => rw [← ε.sum_repr x]
      simp only [map_sum, LinearMap.map_smulₛₗ, AlgHom.commutes, smul_eq_mul]
    rw [← h_inv z, h_coord_l, Matrix.mulVec_diagonal]
    by_cases hw : w = k'
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hw, hl, ↓reduceIte, one_mul,
        h_inv, Function.comp_apply, hβx]
    · simp [hw, hl]
  | zero => simp only [LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]
  | add ψ₁ ψ₂ _ _ h₁ h₂ => simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂]
  | smul a ψ' _ h => simp only [LinearMap.smul_apply, mul_smul_comm, ← Finset.smul_sum, h]

/-- Trace formula for weight multiplicity: if `u x = 1` and each entry `(i, c)` of
`P⁻¹ * u y` lies on `T` in the weight-`k₁ i` span of `β`, then
`∑ s, θ (z s) * (u (ε s)).trace = |{i | w = k₁ i}|`. -/
theorem sum_map_mul_trace_eq_card_filter_of_mem_span
    {R₀ B K T ι α κ : Type*} [CommSemiring R₀] [Semiring B]
    [CommSemiring K] [Algebra R₀ B] [Algebra R₀ K]
    [AddCommMonoid T] [Module R₀ T] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [Fintype κ] [DecidableEq κ]
    (ε : Module.Basis ι R₀ T) (θ : B →ₐ[R₀] K)
    {x : T} {w : α} {W : (Matrix ι ι B)ˣ} {k : ι → α} {z : ι → B}
    (hz : z = (W : Matrix ι ι B) *ᵥ diagonal ({i | w = k i}.indicator 1) *ᵥ
      (↑W⁻¹ : Matrix ι ι B) *ᵥ (algebraMap R₀ B ∘ ε.repr x))
    {β : ι → (T →ₛₗ[algebraMap R₀ K] K)}
    (hβ : ∀ l s : ι, β l (ε s) = θ ((↑W⁻¹ : Matrix ι ι B) l s))
    {P : (Matrix κ κ K)ˣ} {k₁ : κ → α} (u : T → Matrix κ κ K) (hx : u x = 1)
    (hmem : ∀ i c : κ, ∃ ψ ∈ Submodule.span K (β '' {l | k l = k₁ i}),
      ∀ y : T, ψ y = ((↑P⁻¹ : Matrix κ κ K) * u y) i c) :
    ∑ s : ι, θ (z s) * (u (ε s)).trace =
      ((Finset.univ.filter fun i : κ ↦ w = k₁ i).card : K) := by
  let F (y : T) : Matrix κ κ K := (↑P⁻¹ : Matrix κ κ K) * u y
  -- Entrywise, `sum_map_mul_apply_eq_ite_mul_of_mem_span` projects row `i` onto `{i | w = k₁ i}`.
  have h_proj : ∑ s : ι, θ (z s) • F (ε s) = diagonal ({i | w = k₁ i}.indicator 1) * F x := by
    ext i c
    obtain ⟨ψ, hψ, hψ_eq⟩ := hmem i c
    rw [Matrix.sum_apply, Matrix.diagonal_mul]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [F, ← hψ_eq]
    exact sum_map_mul_apply_eq_ite_mul_of_mem_span ε θ hz hβ hψ
  calc
    ∑ s : ι, θ (z s) * (u (ε s)).trace
        = ((P : Matrix κ κ K) * ∑ s : ι, θ (z s) • F (ε s)).trace := by
          simp [F, Finset.mul_sum]
    _ = ((P : Matrix κ κ K) * (diagonal ({i | w = k₁ i}.indicator 1) * F x)).trace := by
          rw [h_proj]
    _ = (diagonal ({i | w = k₁ i}.indicator 1) * F x * (P : Matrix κ κ K)).trace :=
          Matrix.trace_mul_comm _ _
    _ = (diagonal ({i | w = k₁ i}.indicator (1 : κ → K))).trace := by
          simp [F, hx, mul_assoc]
    _ = ((Finset.univ.filter fun i : κ ↦ w = k₁ i).card : K) := by
          simp [Matrix.trace_diagonal, Set.indicator_apply, Finset.sum_boole]

end Module.Basis
