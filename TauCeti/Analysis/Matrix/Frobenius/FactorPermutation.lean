/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Kronecker.FactorPermutation
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius norm bounds for traces along the cycles of a permutation

Let `σ` be a permutation of a finite type `ι` and let `A i`, `i : ι`, be square matrices. The trace
of the permutation of tensor factors `σ` against `⨂ᵢ A i` is the product, over the cycles of `σ`, of
the traces of the products of the matrices along the cycle. If `σ` has no fixed point, every one of
these products has at least two factors, and the trace is at most the product of the Frobenius norms
of the matrices.

## Main results

* `Matrix.norm_trace_factorPermHom_mul_kroneckerPi_le`: the bound for a permutation without fixed
  points.
* `Matrix.norm_trace_factorPermHom_mul_kroneckerPi_le_of_trace_eq_zero`: the bound for every
  permutation when the matrices have trace zero.
-/

public section

open Equiv
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]

/-- The trace of a product of at least two matrices is at most the product of their Frobenius
norms. -/
private theorem norm_trace_list_prod_le {l : List (Matrix κ κ 𝕜)} (hl : 2 ≤ l.length) :
    ‖l.prod.trace‖ ≤ (l.map norm).prod := by
  match l with
  | [] | [_] => simp at hl
  | A :: B :: l =>
    rw [List.prod_cons, List.map_cons, List.prod_cons (a := ‖A‖)]
    exact (norm_trace_mul_le_frobenius_norm_mul _ _).trans <|
      mul_le_mul_of_nonneg_left (List.norm_prod_le' (List.cons_ne_nil B l)) (norm_nonneg _)

/-- **The trace of a permutation of tensor factors without fixed points against `⨂ᵢ A i`** is at
most the product of the Frobenius norms of the matrices `A i`. -/
theorem norm_trace_factorPermHom_mul_kroneckerPi_le {σ : Perm ι} (hσ : ∀ i, σ i ≠ i)
    (A : ι → Matrix κ κ 𝕜) :
    ‖(factorPermHom κ 𝕜 σ * kroneckerPi A).trace‖ ≤ ∏ i, ‖A i‖ := by
  classical
  have hσ' (i : ι) : σ⁻¹ i ≠ i := fun h ↦ hσ i (Perm.inv_eq_iff_eq.1 h).symm
  -- the product of the norms factorizes over the cycles, as a trace of `1 × 1` matrices
  have hprod : ∏ i, ‖A i‖ = ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ⁻¹) ι,
      (List.ofFn fun t : Fin (Function.minimalPeriod (σ⁻¹ • ·) ω.out) ↦
        ‖A ((σ⁻¹ ^ (t : ℕ)) ω.out)‖).prod := by
    have h := trace_factorPermHom_inv_mul_kroneckerPi σ⁻¹ fun i ↦ scalar Unit ‖A i‖
    have hs (l : List ℝ) : (l.map (scalar Unit)).prod.trace = l.prod := by
      rw [← map_list_prod]
      simp
    rw [trace_factorPermHom_mul_kroneckerPi_eq_sum] at h
    simp only [← Function.comp_def (scalar Unit), ← List.map_ofFn, hs] at h
    simpa using h
  rw [← inv_inv σ, trace_factorPermHom_inv_mul_kroneckerPi, norm_prod, hprod]
  gcongr with ω
  refine (norm_trace_list_prod_le ?_).trans_eq (by simp [List.map_ofFn, Function.comp_def])
  rw [List.length_ofFn]
  have h0 : 0 < Function.minimalPeriod (σ⁻¹ • ·) ω.out :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((MulAction.injective σ⁻¹).mem_periodicPts _)
  have h1 : Function.minimalPeriod (σ⁻¹ • ·) ω.out ≠ 1 := fun h ↦
    hσ' _ (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
  lia

/-- For matrices with trace zero, the trace of any permutation of tensor factors against `⨂ᵢ A i` is
at most the product of the Frobenius norms of the matrices `A i`. -/
theorem norm_trace_factorPermHom_mul_kroneckerPi_le_of_trace_eq_zero (σ : Perm ι)
    {A : ι → Matrix κ κ 𝕜} (hA : ∀ i, (A i).trace = 0) :
    ‖(factorPermHom κ 𝕜 σ * kroneckerPi A).trace‖ ≤ ∏ i, ‖A i‖ := by
  by_cases hσ : ∃ i, σ i = i
  · obtain ⟨i, hi⟩ := hσ
    rw [trace_factorPermHom_mul_kroneckerPi_eq_zero hi (hA i), norm_zero]
    positivity
  · exact norm_trace_factorPermHom_mul_kroneckerPi_le (not_exists.1 hσ) A

end Matrix
