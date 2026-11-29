/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.Charpoly.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.RingTheory.Polynomial.ConjugationFactor

/-!
# Invariant decompositions from conjugation-invariant spectral cuts

For a real endomorphism, a conjugation-invariant predicate on complex characteristic roots
produces complementary real invariant subspaces. The characteristic roots of the two
restrictions are exactly the two filtered multisets. Repeated roots retain their algebraic
multiplicity and conjugate pairs lie on the same side of the cut.
-/

public section

open Polynomial Module

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem mapsTo_ker_aeval (f : End ℝ V) (p : ℝ[X]) :
    ∀ x ∈ ker (aeval f p), f x ∈ ker (aeval f p) := by
  have he := Module.End.aeval_comp_of_comp_eq (f := f) (g := f) (g₂ := f) rfl p
  intro x hx
  simpa only [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, LinearMap.mem_ker] using
    LinearMap.congr_fun he x

private theorem aeval_restrict_ker_aeval (f : End ℝ V) (p : ℝ[X]) :
    aeval (f.restrict (mapsTo_ker_aeval f p)) p = 0 := by
  let U := ker (aeval f p)
  have h := Module.End.aeval_comp_of_comp_eq (f := U.subtype)
    (g := f.restrict (mapsTo_ker_aeval f p)) (g₂ := f) rfl p
  ext x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_zero, LinearMap.zero_apply,
    LinearMap.mem_ker.1 x.property] using hx.symm

variable [FiniteDimensional ℝ V]

private theorem aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero (g : End ℝ V)
    {p : ℝ[X]} (hp : aeval g p = 0) {z : ℂ} (hz : z ∈ g.charpoly.aroots ℂ) :
    aeval z p = 0 := by
  have h : aeval z p ∈ (aeval g p).charpoly.aroots ℂ := by
    rw [aroots_charpoly_aeval g (IsAlgClosed.splits _) p]
    exact Multiset.mem_map.2 ⟨z, hz, rfl⟩
  rw [hp, charpoly_zero, aroots_X_pow, Multiset.nsmul_singleton, Multiset.mem_replicate] at h
  exact h.2

private theorem charpoly_eq_mul_restrict_of_isCompl (f : End ℝ V)
    {U W : Submodule ℝ V} (hUW : IsCompl U W)
    (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W) :
    f.charpoly = (f.restrict hU).charpoly * (f.restrict hW).charpoly := by
  let e := Submodule.prodEquivOfIsCompl U W hUW
  have he : e.conj ((f.restrict hU).prodMap (f.restrict hW)) = f := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply,
      LinearMap.coe_restrict_apply, map_add]
  calc
    f.charpoly = (e.conj ((f.restrict hU).prodMap (f.restrict hW))).charpoly :=
      congrArg LinearMap.charpoly he.symm
    _ = _ := by rw [LinearEquiv.charpoly_conj, charpoly_prodMap]

/-- A conjugation-invariant cut of the complex spectrum gives complementary real invariant
subspaces whose restricted characteristic roots realize that cut, with multiplicity. -/
theorem exists_isCompl_restrict_aroots_of_conj_invariant (f : End ℝ V)
    (P : ℂ → Prop) [DecidablePred P] (hP : ∀ z, P (starRingEnd ℂ z) ↔ P z) :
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
  let hU := mapsTo_ker_aeval f p
  let hW := mapsTo_ker_aeval f q
  let a := (f.restrict hU).charpoly.aroots ℂ
  let b := (f.restrict hW).charpoly.aroots ℂ
  have ht : f.charpoly.aroots ℂ = a + b := by
    rw [charpoly_eq_mul_restrict_of_isCompl f hUW hU hW,
      aroots_mul (mul_ne_zero (f.restrict hU).charpoly_monic.ne_zero
        (f.restrict hW).charpoly_monic.ne_zero)]
  have ha (z : ℂ) (hz : z ∈ a) : P z := by
    have hpz := aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _ (aeval_restrict_ker_aeval f p) hz
    have hmem : z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
      rwa [mem_roots (hp.map _).ne_zero, IsRoot, eval_map_algebraMap]
    rw [hrp, Multiset.mem_filter] at hmem
    exact hmem.2
  have hb (z : ℂ) (hz : z ∈ b) : ¬ P z := by
    have hqz := aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _ (aeval_restrict_ker_aeval f q) hz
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
      (fun z ↦ by rw [Complex.norm_conj])
  exact ⟨U, W, hUW, hU, hW, hstable, by simpa only [not_le] using hexpanding⟩

end LinearMap
