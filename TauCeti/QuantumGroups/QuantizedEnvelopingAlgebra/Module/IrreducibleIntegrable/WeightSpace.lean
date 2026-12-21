/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import Mathlib.Data.Fintype.List

/-!
# The weight spaces of `V(λ)` are finite-dimensional

For generic `q`, every weight space of the highest-weight module `V(λ)` over the quantized
enveloping algebra of a Cartan datum is finite-dimensional. The simple roots are linearly
independent, so for each `β` there are finitely many words `i₁ ⋯ iₙ` with `αᵢ₁ + ⋯ + αᵢₙ = β`, and
the vectors `Fᵢ₁ ⋯ Fᵢₙ u_λ` over these words span `V(λ)_(λ - β)`. The set of simple roots may be
infinite.

## Main results

* `TauCeti.CartanDatum.finite_setOf_list_sum_map_root_eq`: finitely many words of simple roots have
  a given sum.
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

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Finitely many words `i₁ ⋯ iₙ` satisfy `αᵢ₁ + ⋯ + αᵢₙ = β`, since the simple roots are linearly
independent. -/
theorem CartanDatum.finite_setOf_list_sum_map_root_eq (D : CartanDatum ι X Y) (β : X) :
    {w : List ι | (w.map D.root).sum = β}.Finite := by
  classical
  obtain h | ⟨w₀, hw₀⟩ := {w : List ι | (w.map D.root).sum = β}.eq_empty_or_nonempty
  · rw [h]; exact Set.finite_empty
  have hsum (w : List ι) : (w.map D.root).sum =
      Finsupp.linearCombination ℕ D.root (Multiset.toFinsupp (w : Multiset ι)) := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.sum_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
        map_add, Multiset.toFinsupp_singleton, Finsupp.linearCombination_single, one_smul]
  have hind : LinearIndependent ℕ D.root := D.linearIndependent_root.restrict_scalars' ℕ
  refine (Multiset.lists (w₀ : Multiset ι)).toFinset.finite_toSet.subset fun w hw => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_lists_iff]
  exact Multiset.toFinsupp.injective
    (hind (((hsum w₀).symm.trans hw₀).trans (hw.symm.trans (hsum w))))

namespace QuantizedEnvelopingAlgebra

variable {K : Type*} [Field K] [DecidableEq ι] {D : CartanDatum ι X Y} {q : K} {lam : X}

/-- For generic `q`, the weight space `V(λ)_μ` is spanned by the vectors `Fᵢ₁ ⋯ Fᵢₙ u_λ` of
weight `μ`. -/
theorem weightSpace_irreducibleIntegrable_eq_span (hq : IsGenericQuantumParameter q) (mu : X) :
    weightSpace D q (IrreducibleIntegrable D q lam) mu =
      Submodule.span K ((fun w : List ι => (w.map (f D q)).prod • highestVector D q lam) ''
        {w | (w.map D.root).sum = lam - mu}) := by
  set P := Submodule.span K ((fun w : List ι => (w.map (f D q)).prod • highestVector D q lam) ''
    {w | (w.map D.root).sum = lam - mu})
  have hP : P ≤ weightSpace D q (IrreducibleIntegrable D q lam) mu := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have h := list_prod_f_smul_mem_weightSpace
      (highestVector_mem_weightSpace (D := D) (q := q) (lam := lam)) w
    rwa [hw, sub_sub_cancel] at h
  refine le_antisymm (fun v hv => ?_) hP
  -- All other words have a weight different from `μ`.
  have htop : v ∈ P ⊔ ⨆ (nu : X) (_ : nu ∈ {nu | nu ≠ mu}),
      weightSpace D q (IrreducibleIntegrable D q lam) nu := by
    refine (span_list_prod_f_smul_highestVector_eq_top hq.ne_zero).ge.trans
      (Submodule.span_le.mpr ?_) (Submodule.mem_top (x := v))
    rintro _ ⟨w, rfl⟩
    by_cases hw : (w.map D.root).sum = lam - mu
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, hw, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_
        (list_prod_f_smul_mem_weightSpace highestVector_mem_weightSpace w)))
      exact fun h => hw (by rw [← h, sub_sub_cancel])
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp htop
  have hd := (iSupIndep_weightSpace (D := D) (M := IrreducibleIntegrable D q lam) hq).disjoint_biSup
    (x := mu) (y := {nu | nu ≠ mu}) (by simp)
  rwa [Submodule.disjoint_def.mp hd b (by simpa using sub_mem hv (hP ha)) hb, add_zero]

/-- **The weight spaces of `V(λ)` are finite-dimensional**, for generic `q`. The set of simple
roots may be infinite. -/
theorem finite_weightSpace_irreducibleIntegrable (hq : IsGenericQuantumParameter q) (mu : X) :
    Module.Finite K (weightSpace D q (IrreducibleIntegrable D q lam) mu) := by
  rw [weightSpace_irreducibleIntegrable_eq_span hq]
  exact .span_of_finite K ((D.finite_setOf_list_sum_map_root_eq _).image _)

end QuantizedEnvelopingAlgebra

end TauCeti
