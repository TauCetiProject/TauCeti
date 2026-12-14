/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module
import TauCeti.RingTheory.Ideal.Operations

/-!
# The cyclotomic completion of a polynomial module: checks

The completion of the zero module is zero, and so is every completion without positive orders.

The completion of the module `ℤ[q]` at the single order `1` is not discrete, as every neighborhood
`f ℤ[q]^{1}` of zero contains the nonzero vector `f`. The geometric series `∑ (q - 1) ^ n` of
vectors converges in it, as it is complete and its terms tend to zero.

Over `ℤ`, for the module `ℤ` and the single order `1`, the cyclotomic index consists of the powers
of `Φ₁ = q - 1`, so the completion `ℤ[q]^{1}` is the limit of the quotients of `ℤ[q]` by the powers
of `q - 1`. The polynomial map sends a vector of `ℤ[q]` into it:

* the vector `q - 1` projects to zero modulo `q - 1`, so it is `q - 1` times an element of the
  completion, but it is not `(q - 1) ^ 2` times one, as its projection modulo `(q - 1) ^ 2` is
  nonzero;
* the projection modulo `(q - 1) ^ 2` retains the constant vector `7`, the degree-one vector `3q`
  and the affine vector `1 - q`.

In every completion of `ℤ[q]`, multiplication by `2` in the completed ring sends the constant vector
`3` to `6`, the degree-one vector `-2q` to `-4q` and the degree-two vector `5q²` to `10q²`.
-/

open Polynomial PolynomialModule TauCeti PolyFamilyLimitModule

/-- The completion of the zero module is zero. -/
example (R : Type*) [CommRing R] (S : Set ℕ) : Subsingleton (CycloCompletionModule R S PUnit) :=
  inferInstance

/-- With no orders, the completion is zero. -/
example (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Subsingleton (CycloCompletionModule R ∅ M) :=
  inferInstance

/-- With the order `0` alone, which contributes no cyclotomic factor, the completion is zero. -/
example (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Subsingleton (CycloCompletionModule R {0} M) :=
  inferInstance

/-- The geometric series `∑ (q - 1) ^ n` of vectors converges in `ℤ[q]^{1}`: every index divides
`(q - 1) ^ n` for large `n`, so the terms tend to zero, and the completion is complete. -/
example : Summable fun n : ℕ ↦ (X - 1 : ℤ[X]) ^ n •
    (PolyFamilyLimitModule.of _ _ (single ℤ 0 1) : CycloCompletionModule ℤ {1} ℤ) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (G := CycloCompletionModule ℤ {1} ℤ) ?_
  rw [Nat.cofinite_eq_atTop]
  refine CycloCompletionModule.hasBasis_nhds_zero_span_smul_top.tendsto_right_iff.2 fun f _ ↦ ?_
  obtain ⟨N, hN⟩ := exists_dvd_cycloChain f.property
  have hc : cycloChain ℤ {1} N ∣ (X - 1 : ℤ[X]) ^ N := by
    classical
    rw [cycloChain_def, ← cyclotomic_one, ← Finset.prod_singleton (fun m ↦ cyclotomic m ℤ ^ N) 1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun m hm ↦
      Finset.mem_singleton.2 (Finset.mem_filter.1 hm).2
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨h, hh⟩ := (hN.trans hc).trans (pow_dvd_pow _ hn)
  rw [SetLike.mem_coe, hh, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The topology of `ℤ[q]^{1}` is not discrete: each basic neighborhood `f ℤ[q]^{1}` of zero
contains the vector `f`, which is not zero, since `f (q - 1)` does not divide it. -/
example : ¬DiscreteTopology (CycloCompletionModule ℤ {1} ℤ) := by
  intro _
  obtain ⟨f, -, hf⟩ := CycloCompletionModule.hasBasis_nhds_zero_span_smul_top.mem_iff.1
    ((isOpen_discrete ({0} : Set (CycloCompletionModule ℤ {1} ℤ))).mem_nhds rfl)
  have hfX : (f : ℤ[X]) * cyclotomic 1 ℤ ∈ cycloIndex ℤ {1} :=
    mul_mem f.property (cyclotomic_mem_cycloIndex (Set.mem_singleton 1))
  have h0 : proj ⟨_, hfX⟩ ((f : ℤ[X]) •
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 1) : CycloCompletionModule ℤ {1} ℤ)) = 0 := by
    rw [Set.mem_singleton_iff.1 (hf (Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self _) Submodule.mem_top)), map_zero]
  rw [_root_.map_smul, proj_of, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton_smul_top_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hy' := congrArg equivPolynomialSelf hy
  rw [_root_.map_smul, _root_.map_smul, mul_smul, smul_eq_mul, smul_eq_mul] at hy'
  have hunit : IsUnit (cyclotomic 1 ℤ) := IsUnit.of_mul_eq_one (equivPolynomialSelf y) <|
    mul_left_cancel₀ (monic_of_mem_cycloIndex f.property).ne_zero <| by simpa using hy'
  exact not_isUnit_X_sub_C (1 : ℤ) (by simpa using hunit)

/-- The vector `q - 1` projects to zero modulo `q - 1`, so it is `q - 1` times an element of the
completion. -/
example : ∃ y : CycloCompletionModule ℤ {1} ℤ,
    (X - 1 : ℤ[X]) • y = PolyFamilyLimitModule.of _ _ (single ℤ 1 1 - single ℤ 0 1) := by
  have h : (X - 1 : ℤ[X]) ∈ cycloIndex ℤ {1} := by
    simpa using cyclotomic_mem_cycloIndex (R := ℤ) (Set.mem_singleton 1)
  refine (CycloCompletionModule.proj_eq_zero_iff ⟨_, h⟩ _).1 ?_
  rw [proj_of, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  exact ⟨single ℤ 0 1, equivPolynomialSelf.injective <| by simp [monomial_one_one_eq_X]⟩

/-- The vector `q - 1` is not `(q - 1) ^ 2` times an element of the completion: its projection
modulo `(q - 1) ^ 2` does not vanish, as the derivative of `q - 1` at `q = 1` does not. -/
example : ¬∃ y : CycloCompletionModule ℤ {1} ℤ,
    ((X - 1) ^ 2 : ℤ[X]) • y = PolyFamilyLimitModule.of _ _ (single ℤ 1 1 - single ℤ 0 1) := by
  have h : ((X - 1) ^ 2 : ℤ[X]) ∈ cycloIndex ℤ {1} := by
    simpa using cyclotomic_pow_mem_cycloIndex (R := ℤ) (Set.mem_singleton 1) 2
  rw [← CycloCompletionModule.proj_eq_zero_iff ⟨_, h⟩, proj_of, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa [monomial_one_one_eq_X, derivative_sq] using
    congrArg (fun v ↦ (derivative (equivPolynomialSelf v)).eval 1) hy

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the constant vector `7`. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1})
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 7) : CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa using congrArg (fun v ↦ (equivPolynomialSelf v).eval 1) hy

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the degree-one vector `3q`. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1})
      (PolyFamilyLimitModule.of _ _ (single ℤ 1 3) : CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa using congrArg (fun v ↦ (equivPolynomialSelf v).eval 1) hy

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the affine vector `1 - q`, whose derivative
at `q = 1` does not vanish. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1}) (PolyFamilyLimitModule.of _ _ (single ℤ 0 1 - single ℤ 1 1) :
      CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa [monomial_one_one_eq_X, derivative_sq] using
    congrArg (fun v ↦ (derivative (equivPolynomialSelf v)).eval 1) hy

/-- Multiplication by `2` in the completed ring sends the constant vector `3` to `6`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 0 3) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 0 6) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num

/-- Multiplication by `2` in the completed ring sends the degree-one vector `-2q` to `-4q`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 1 (-2)) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 1 (-4)) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num

/-- Multiplication by `2` in the completed ring sends the degree-two vector `5q²` to `10q²`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 2 5) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 2 10) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num
