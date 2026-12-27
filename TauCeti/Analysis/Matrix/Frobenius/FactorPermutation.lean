/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Kronecker.FactorPermutation
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace

/-!
# Frobenius norm bounds for traces along the cycles of a permutation

Let `σ` be a permutation of a finite type `ι` and let `A i`, `i : ι`, be square matrices. The trace
of the permutation of tensor factors `σ` against `⨂ᵢ A i` is the product, over the cycles of `σ⁻¹`,
of the traces of the ordered products `A i * A (σ⁻¹ i) * A (σ⁻² i) * ⋯` along the cycle. If `σ` has
no fixed point, every one of these products has at least two factors, and the trace is at most the
product of the Frobenius norms of the matrices.

## Main results

* `Matrix.norm_trace_factorPermHom_mul_kroneckerPi_le_of_forall_ne`: the bound for a permutation
  without fixed points.
* `Matrix.norm_trace_factorPermHom_mul_kroneckerPi_le_of_trace_eq_zero`: the bound for every
  permutation when the matrices have trace zero.
-/

public section

open Equiv
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [SeminormedCommRing R] [NormOneClass R]

/-- **The trace of a permutation of tensor factors without fixed points against `⨂ᵢ A i`** is at
most the product of the Frobenius norms of the matrices `A i`. -/
theorem norm_trace_factorPermHom_mul_kroneckerPi_le_of_forall_ne {σ : Perm ι}
    (hσ : ∀ i, σ i ≠ i) (A : ι → Matrix κ κ R) :
    ‖(factorPermHom κ R σ * kroneckerPi A).trace‖ ≤ ∏ i, ‖A i‖ := by
  classical
  have hσ' (i : ι) : σ⁻¹ i ≠ i := fun h ↦ hσ i (Perm.inv_eq_iff_eq.1 h).symm
  -- the product of the norms factorizes over the cycles
  have hprod : ∏ i, ‖A i‖ = ∏ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ⁻¹) ι,
      (List.ofFn fun t : Fin (Function.minimalPeriod (σ⁻¹ • ·) ω.out) ↦
        ‖A ((σ⁻¹ ^ (t : ℕ)) ω.out)‖).prod := by
    rw [← σ⁻¹.orbitElemEquiv.prod_comp, Fintype.prod_sigma]
    simp only [List.prod_ofFn, Perm.orbitElemEquiv_apply]
  rw [← inv_inv σ, trace_factorPermHom_inv_mul_kroneckerPi, hprod]
  refine (Finset.norm_prod_le _ _).trans ?_
  gcongr with ω
  refine (norm_trace_list_prod_le_prod_frobenius_norm ?_).trans_eq
    (by simp [List.map_ofFn, Function.comp_def])
  rw [List.length_ofFn]
  have h0 : 0 < Function.minimalPeriod (σ⁻¹ • ·) ω.out := σ⁻¹.minimalPeriod_pos ω.out
  have h1 : Function.minimalPeriod (σ⁻¹ • ·) ω.out ≠ 1 := fun h ↦
    hσ' _ (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
  lia

/-- For matrices with trace zero, the trace of any permutation of tensor factors against `⨂ᵢ A i` is
at most the product of the Frobenius norms of the matrices `A i`. -/
theorem norm_trace_factorPermHom_mul_kroneckerPi_le_of_trace_eq_zero (σ : Perm ι)
    {A : ι → Matrix κ κ R} (hA : ∀ i, (A i).trace = 0) :
    ‖(factorPermHom κ R σ * kroneckerPi A).trace‖ ≤ ∏ i, ‖A i‖ := by
  by_cases hσ : ∃ i, σ i = i
  · obtain ⟨i, hi⟩ := hσ
    rw [trace_factorPermHom_mul_kroneckerPi_eq_zero hi (hA i), norm_zero]
    positivity
  · exact norm_trace_factorPermHom_mul_kroneckerPi_le_of_forall_ne (not_exists.1 hσ) A

end Matrix
