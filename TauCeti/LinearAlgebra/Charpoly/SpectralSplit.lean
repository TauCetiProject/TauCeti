/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.RingTheory.Polynomial.ConjugationFactor

/-!
# Invariant decompositions from conjugation-invariant spectral cuts

For a real endomorphism, a conjugation-invariant predicate on complex characteristic roots
produces complementary real invariant subspaces. The characteristic roots of the two
restrictions are exactly the two filtered multisets. Repeated roots retain their algebraic
multiplicity and conjugate pairs lie on the same side of the cut.

The complementary spaces are the kernels supplied by the coprime-kernel results
`Polynomial.disjoint_ker_aeval_of_isCoprime` and
`Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime`.
The annihilating-polynomial lemma `LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero`
puts the roots of each restriction on the corresponding side of the cut. The identity
`LinearMap.charpoly_eq_mul_restrict_of_isCompl` then recovers the multiplicities from the
characteristic polynomial of the original endomorphism.

The file also shows that if every characteristic root has modulus `< 1`, then all of them lie in
a disc of some radius `r < 1` (`LinearMap.exists_lt_one_forall_aroots_lt`).
-/

public section

open Polynomial Module

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A conjugation-invariant cut of the complex spectrum gives complementary real invariant
subspaces whose restricted characteristic roots realize that cut, with multiplicity. -/
theorem exists_isCompl_restrict_aroots_of_conj_invariant (f : End ℝ V)
    (P : ℂ → Prop) [DecidablePred P] (hP : ∀ z ∈ f.charpoly.aroots ℂ, P (starRingEnd ℂ z) ↔ P z) :
    ∃ (U W : Submodule ℝ V) (_ : IsCompl U W)
      (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W),
      (f.restrict hU).charpoly.aroots ℂ = (f.charpoly.aroots ℂ).filter P ∧
      (f.restrict hW).charpoly.aroots ℂ = (f.charpoly.aroots ℂ).filter (fun z ↦ ¬ P z) := by
  obtain ⟨p, q, hp, hq, hpq, hmul, hrp, hrq⟩ :=
    f.charpoly_monic.exists_isCoprime_factors_of_conj_invariant P hP
  let U := ker (aeval f p)
  let W := ker (aeval f q)
  have hUW : IsCompl U W := by
    refine ⟨disjoint_ker_aeval_of_isCoprime f hpq, codisjoint_iff.2 ?_⟩
    rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hpq, hmul, aeval_self_charpoly, ker_zero]
  let hU := f.mapsTo_ker_aeval p
  let hW := f.mapsTo_ker_aeval q
  let a := (f.restrict hU).charpoly.aroots ℂ
  let b := (f.restrict hW).charpoly.aroots ℂ
  have ht : f.charpoly.aroots ℂ = a + b := by
    rw [charpoly_eq_mul_restrict_of_isCompl f hUW hU hW,
      aroots_mul (mul_ne_zero (f.restrict hU).charpoly_monic.ne_zero
        (f.restrict hW).charpoly_monic.ne_zero)]
  have ha (z : ℂ) (hz : z ∈ a) : P z := by
    have hpz := aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _
      (f.aeval_restrict_ker_aeval p) hz
    have hmem : z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
      rwa [mem_roots (hp.map _).ne_zero, IsRoot, eval_map_algebraMap]
    rw [hrp, Multiset.mem_filter] at hmem
    exact hmem.2
  have hb (z : ℂ) (hz : z ∈ b) : ¬ P z := by
    have hqz := aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _
      (f.aeval_restrict_ker_aeval q) hz
    have hmem : z ∈ (q.map (algebraMap ℝ ℂ)).roots := by
      rwa [mem_roots (hq.map _).ne_zero, IsRoot, eval_map_algebraMap]
    rw [hrq, Multiset.mem_filter] at hmem
    exact hmem.2
  refine ⟨U, W, hUW, hU, hW, ?_, ?_⟩
  · rw [ht, Multiset.filter_add, Multiset.filter_eq_self.2 ha,
      Multiset.filter_eq_nil.2 hb, add_zero]
  · rw [ht, Multiset.filter_add, Multiset.filter_eq_nil.2 (fun z hz ↦ not_not.2 (ha z hz)),
      Multiset.filter_eq_self.2 hb, zero_add]

/-- The complex characteristic roots of a real endomorphism split, with multiplicity, into
the roots of its restrictions to the stable and expanding invariant subspaces. -/
theorem exists_isCompl_restrict_aroots_norm_le_one (f : End ℝ V) :
    ∃ (U W : Submodule ℝ V) (_ : IsCompl U W)
      (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W),
      (f.restrict hU).charpoly.aroots ℂ = (f.charpoly.aroots ℂ).filter (fun z ↦ ‖z‖ ≤ 1) ∧
      (f.restrict hW).charpoly.aroots ℂ = (f.charpoly.aroots ℂ).filter (fun z ↦ 1 < ‖z‖) := by
  obtain ⟨U, W, hUW, hU, hW, hstable, hexpanding⟩ :=
    f.exists_isCompl_restrict_aroots_of_conj_invariant (fun z ↦ ‖z‖ ≤ 1)
      (fun z _ ↦ by rw [Complex.norm_conj])
  exact ⟨U, W, hUW, hU, hW, hstable, by simpa only [not_le] using hexpanding⟩

/-- If every complex characteristic root of `f` has modulus `< 1`, then, as there are finitely
many, all of them lie in a disc of some radius `0 < r < 1`. -/
theorem exists_lt_one_forall_aroots_lt (f : End ℝ V) (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ < r := by
  set m : NNReal := (f.charpoly.aroots ℂ).toFinset.sup (‖·‖₊)
  have hm : (m : ℝ) < 1 := by
    have : m < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun z hz ↦ by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      exact hf z (Multiset.mem_toFinset.1 hz)
    exact_mod_cast this
  refine ⟨(1 + m) / 2, by positivity, by linarith, fun z hz ↦ ?_⟩
  have : ‖z‖₊ ≤ m := Finset.le_sup (f := (‖·‖₊)) (Multiset.mem_toFinset.2 hz)
  have : ‖z‖ ≤ m := by exact_mod_cast this
  linarith

end LinearMap
