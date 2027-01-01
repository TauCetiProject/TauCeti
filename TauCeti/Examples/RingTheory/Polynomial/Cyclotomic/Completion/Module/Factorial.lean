/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Factorial

/-!
# The factorial completion of a module over a polynomial ring: checks

* The completion of the zero module is zero, and every completion has zero projection at `N = 0`, as
  `P_0 = 1`.
* For the polynomial module `𝔽₂[q]` of the `ℤ`-module `𝔽₂`, which has torsion, the comparison with
  Habiro's completion at all positive orders sends a vector to itself and preserves projections.
* The module `ℤ[q]/(P_r)` is its own completion, although it is not a polynomial module.
* The identification of the completion of `ℤ[q]` with the full cyclotomic completion sends a
  polynomial to itself.
* In the description of the completion of `⨁_{k ≥ 1} ℤ[q]` by null families, the family `(P_k)` is
  admitted, while the constant family `1` and the family `((q - 1) ^ k)` are rejected. The last one
  is null for the `(q - 1)`-adic topology, but modulo `Φ₂ = q + 1` its members are
  `(-2) ^ k ≠ 0`.
-/

open Filter Polynomial TauCeti PolyFamilyLimitModule
open scoped DirectSum

/-- The completion of the zero module is zero. -/
example : Subsingleton (FactorialCompletionModule ℤ PUnit) :=
  ⟨fun _ _ ↦ PolyFamilyLimitModule.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The projection at `N = 0` is zero, as `P_0 = 1`. -/
example (A : Type*) [AddCommGroup A] [Module ℤ[X] A] (x : FactorialCompletionModule ℤ A) :
    proj 0 x = 0 := by
  simpa using proj_smul_eq_zero (g := factorialPoly ℤ) (p := 1) (i := 0) (by simp) x

/-- The comparison for `𝔽₂[q]` over `ℤ` sends a vector to itself. -/
example (v : PolynomialModule ℤ (ZMod 2)) :
    FactorialCompletionModule.cycloEquiv ℤ _ (of _ _ v) =
      (of _ _ v : CycloCompletionModule ℤ {n | 0 < n} (ZMod 2)) := by
  simp

/-- The comparison for `𝔽₂[q]` over `ℤ` retains the residue modulo `P_N`: if `v` represents the
coordinate at `N`, it represents the projection to `(-1) ^ N P_N`. -/
example (N : ℕ) (x : FactorialCompletionModule ℤ (PolynomialModule ℤ (ZMod 2)))
    (v : PolynomialModule ℤ (ZMod 2)) (hv : proj N x = Submodule.Quotient.mk v) :
    proj (factorialIndex ℤ N) (FactorialCompletionModule.cycloEquiv ℤ _ x) =
      Submodule.Quotient.mk v := by
  rw [FactorialCompletionModule.proj_cycloEquiv (factorialIndex_dvd_iff.2 dvd_rfl), hv,
    ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply]

/-- The module `ℤ[q]/(P_r)` is its own factorial completion. -/
example (r : ℕ) :
    Function.Bijective (of (factorialPoly ℤ) (ℤ[X] ⧸ Ideal.span {factorialPoly ℤ r})) :=
  of_bijective_of_forall_smul_eq_zero (directed_dvd_factorialPoly ℤ) (i := r) fun n ↦ by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The completion of the module `ℤ[q]` is the full cyclotomic completion, by an isomorphism that
sends a polynomial to itself in both directions. -/
example (p : ℤ[X]) :
    FactorialCompletionModule.selfEquiv ℤ (of _ _ p) = CycloCompletion.fromPoly ℤ {n | 0 < n} p ∧
      (FactorialCompletionModule.selfEquiv ℤ).symm (CycloCompletion.fromPoly ℤ {n | 0 < n} p) =
        of (factorialPoly ℤ) ℤ[X] p := by
  simp

/-- The family `(P_k)` is null. -/
example : (fun k : ℕ+ ↦ CycloCompletion.fromPoly ℤ {n | 0 < n} (factorialPoly ℤ k)) ∈
    PolyFamilyLimit.nullFamilies (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) ℕ+ := by
  refine CycloCompletion.mem_nullFamilies_iff_proj_factorialIndex.2 fun N ↦ ?_
  have h : ∀ᶠ k : ℕ in cofinite, N ≤ k := Nat.cofinite_eq_atTop ▸ eventually_ge_atTop N
  filter_upwards [PNat.coe_injective.tendsto_cofinite.eventually h] with k hk
  rw [PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_eq_zero, factorialIndex_dvd_iff]
  exact factorialPoly_dvd_factorialPoly hk

/-- The constant family `1` is not null: every member remains `1` modulo `P_1 = 1 - q`. -/
example : (fun _ : ℕ+ ↦ CycloCompletion.fromPoly ℤ {n | 0 < n} 1) ∉
    PolyFamilyLimit.nullFamilies (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) ℕ+ := fun h ↦ by
  obtain ⟨_, hk⟩ := (CycloCompletion.mem_nullFamilies_iff_proj_factorialIndex.1 h 1).exists
  rw [PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_eq_zero, factorialIndex_dvd_iff,
    factorialPoly_one] at hk
  simpa using eval_dvd (x := 1) hk

/-- The family `((q - 1) ^ k)` is not null in the full completion: modulo `Φ₂ = q + 1` its members
are `(-2) ^ k ≠ 0`. -/
example : (fun k : ℕ+ ↦ CycloCompletion.fromPoly ℤ {n | 0 < n} ((X - 1) ^ (k : ℕ))) ∉
    PolyFamilyLimit.nullFamilies (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) ℕ+ := fun h ↦ by
  obtain ⟨k, hk⟩ := (PolyFamilyLimit.mem_nullFamilies.1 h
    ⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex (by simp)⟩).exists
  rw [PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_eq_zero] at hk
  have hk' : X + 1 ∣ (X - 1 : ℤ[X]) ^ (k : ℕ) := by simpa only [cyclotomic_two] using hk
  have := eval_dvd (x := -1) hk'
  norm_num at this
