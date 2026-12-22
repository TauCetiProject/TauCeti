/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# The weight spaces of `V(λ)` are finite-dimensional

For generic `q`, every weight space of the highest-weight module `V(λ)` over the quantized
enveloping algebra of a Cartan datum is finite-dimensional. The simple roots are linearly
independent, so for each `β` there are finitely many words `i₁ ⋯ iₙ` with `αᵢ₁ + ⋯ + αᵢₙ = β`, and
the vectors `Fᵢ₁ ⋯ Fᵢₙ u_λ` over these words span `V(λ)_(λ - β)`. The set of simple roots may be
infinite.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace_irreducibleIntegrable_eq_span`: the `F`-words on
  `u_λ` of weight `μ` span `V(λ)_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.finite_weightSpace_irreducibleIntegrable`: `V(λ)_μ` is
  finite-dimensional.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

/-- For generic `q`, the weight space `V(λ)_μ` is spanned by the vectors `Fᵢ₁ ⋯ Fᵢₙ u_λ` of
weight `μ`. -/
theorem weightSpace_irreducibleIntegrable_eq_span (hq : IsGenericQuantumParameter q) (mu : X) :
    weightSpace D q (IrreducibleIntegrable D q lam) mu =
      Submodule.span K ((fun w : List ι => (w.map (f D q)).prod • highestVector D q lam) ''
        {w | (w.map D.root).sum = lam - mu}) := by
  let P (nu : X) := Submodule.span K
    ((fun w : List ι => (w.map (f D q)).prod • highestVector D q lam) ''
      {w | (w.map D.root).sum = lam - nu})
  have hP : P ≤ weightSpace D q (IrreducibleIntegrable D q lam) := fun nu => by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have h := list_prod_f_smul_mem_weightSpace
      (highestVector_mem_weightSpace (D := D) (q := q) (lam := lam)) w
    rwa [hw, sub_sub_cancel] at h
  have htop : iSup P = ⊤ := by
    rw [eq_top_iff, ← span_list_prod_f_smul_highestVector_eq_top hq.ne_zero, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (lam - (w.map D.root).sum)
      (Submodule.subset_span ⟨w, (sub_sub_cancel _ _).symm, rfl⟩)
  exact (congrFun (((iSupIndep_weightSpace hq).le_iff_eq_of_iSup_eq_top htop).mp hP) mu).symm

/-- **The weight spaces of `V(λ)` are finite-dimensional**, for generic `q`. The set of simple
roots may be infinite. -/
theorem finite_weightSpace_irreducibleIntegrable (hq : IsGenericQuantumParameter q) (mu : X) :
    Module.Finite K (weightSpace D q (IrreducibleIntegrable D q lam) mu) := by
  rw [weightSpace_irreducibleIntegrable_eq_span hq]
  exact .span_of_finite K ((D.linearIndependent_root.finite_setOf_sum_map_eq _).image _)

end TauCeti.QuantizedEnvelopingAlgebra
