/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.ConjugatedDiagonal

/-!
# Bounded-denominator trace formulas

Combining an integral adjugate lift of a conjugated diagonal weight projector with a
denominator-clearing multiplier `κ : B` (`θ κ ≠ 0`) yields coefficients `z : ι → K` of norm `≤ 1`
recovering every compatible weight multiplicity `|{i | w = k₁ i}|` from traces up to `(θ κ)⁻¹`.

## Main results

* `Module.Basis.exists_forall_norm_le_one_and_inv_mul_sum_mul_trace_eq_card_filter`: coefficients
  of norm `≤ 1` from a bounded-denominator multiplier `κ`.

## Provenance

Adapted and generalized from `New.Period.exists_uniform_trace_sum_eq_jump` in
`src/Lib/PadicHodge/Limit/TraceLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Module.Basis

open Matrix

/-- Bounded-denominator trace formula for weight multiplicities: given an integral adjugate lift
of the conjugated weight projector and a multiplier `κ : B` (`θ κ ≠ 0`) satisfying `hbound`
(`‖θ (κ * z)‖ ≤ 1` whenever `e • z` lies in the image of `O`), there exist coefficients
`z : ι → K` with `‖z s‖ ≤ 1` such that `(θ κ)⁻¹ * ∑ s, z s * (u (ε s)).trace = |{i | w = k₁ i}|`
for every unit matrix `P`, weight map `k₁`, and family `u : T → Matrix κ' κ' K` with `u x = 1`
whose entries `((P⁻¹ * u ·) i c)` agree with functionals in the `K`-span of
`β '' {l | k l = k₁ i}`. -/
theorem exists_forall_norm_le_one_and_inv_mul_sum_mul_trace_eq_card_filter
    {R₀ A S B K T ι α : Type*} [CommSemiring R₀] [CommSemiring A] [CommRing S] [CommRing B]
    [NormedField K] [Algebra R₀ B] [Algebra R₀ K] [Algebra A S] [Algebra A B]
    [AddCommMonoid T] [Module R₀ T] [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (ε : Module.Basis ι R₀ T) (O : S →ₐ[A] B) (θ : B →ₐ[R₀] K) {e : A} {κ : B} (hκ : θ κ ≠ 0)
    (hbound : ∀ z : B, (∃ m : S, O m = e • z) → ‖θ (κ * z)‖ ≤ 1)
    {x : T} {w : α} {U U' : Matrix ι ι A} (hUU' : U * U' = e • (1 : Matrix ι ι A))
    {y : Matrix ι ι S} (hy_det : (O.mapMatrix y).det = 1) {W : (Matrix ι ι B)ˣ} {k : ι → α}
    (hconj : SemiconjBy ((algebraMap A B).mapMatrix U * O.mapMatrix y)
      (diagonal ({i | w = k i}.indicator 1))
      ((W : Matrix ι ι B) * diagonal ({i | w = k i}.indicator 1) * (↑W⁻¹ : Matrix ι ι B)))
    {v : ι → S} (hv : O ∘ v = algebraMap R₀ B ∘ ε.repr x) {β : ι → (T →ₛₗ[algebraMap R₀ K] K)}
    (hβ : ∀ l s : ι, β l (ε s) = θ ((↑W⁻¹ : Matrix ι ι B) l s)) :
    ∃ z : ι → K, (∀ s : ι, ‖z s‖ ≤ 1) ∧
      ∀ {κ' : Type*} [Fintype κ'] [DecidableEq κ']
        (P : (Matrix κ' κ' K)ˣ) (k₁ : κ' → α) (u : T → Matrix κ' κ' K), u x = 1 →
        (∀ i c : κ', ∃ ψ ∈ Submodule.span K (β '' {l | k l = k₁ i}),
          ∀ t : T, ψ t = ((↑P⁻¹ : Matrix κ' κ' K) * u t) i c) →
        (θ κ)⁻¹ * ∑ s : ι, z s * (u (ε s)).trace =
          ((Finset.univ.filter fun i : κ' ↦ w = k₁ i).card : K) := by
  set zB : ι → B := (W : Matrix ι ι B) *ᵥ diagonal ({i | w = k i}.indicator 1) *ᵥ
    (↑W⁻¹ : Matrix ι ι B) *ᵥ (algebraMap R₀ B ∘ ε.repr x) with hzB
  have hP : (algebraMap A B).mapMatrix (diagonal ({i | w = k i}.indicator (1 : ι → A))) =
      diagonal ({i | w = k i}.indicator (1 : ι → B)) := by
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
    congr 1
    ext i
    by_cases hi : w = k i <;> simp [hi]
  refine ⟨fun s ↦ θ (κ * zB s), fun s ↦ ?_, fun P k₁ u hx hmem ↦ ?_⟩
  · have hM := O.mapMatrix_mul_adjugate_mul_eq_smul hUU' (by rwa [hP])
    rw [hy_det, one_smul] at hM
    refine hbound (zB s) ⟨_, ((O : S →+* B).map_mulVec
      ((algebraMap A S).mapMatrix U * y *
        (algebraMap A S).mapMatrix (diagonal ({i | w = k i}.indicator 1)) * y.adjugate *
        (algebraMap A S).mapMatrix U') v s).trans ?_⟩
    rw [AlgHom.mapMatrix_apply] at hM
    rw [AlgHom.coe_toRingHom, hM, Matrix.smul_mulVec, Pi.smul_apply, hv, hzB]
    simp only [Matrix.mulVec_mulVec, mul_assoc]
  · simp only [map_mul, mul_assoc, ← Finset.mul_sum, inv_mul_cancel_left₀ hκ]
    exact sum_map_mul_trace_eq_card_filter_of_mem_span ε θ hzB hβ u hx hmem

end Module.Basis
