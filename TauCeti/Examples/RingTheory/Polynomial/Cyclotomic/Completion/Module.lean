/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module
import TauCeti.RingTheory.Ideal.Operations

/-!
# The cyclotomic completion of a polynomial module: checks

The completion of the zero module is zero, and so is every completion without positive orders.

Over `ℤ`, for the module `ℤ` and the single order `1`, the cyclotomic index consists of the powers
of `Φ₁ = q - 1`, so the completion `ℤ[q]^{1}` is the limit of the quotients of `ℤ[q]` by the powers
of `q - 1`. The polynomial map sends a vector of `ℤ[q]` into it:

* the vector `q - 1` projects to zero modulo `q - 1`, so it is `q - 1` times an element of the
  completion, but it is not `(q - 1) ^ 2` times one, as its projection modulo `(q - 1) ^ 2` is
  nonzero;
* the projection modulo `(q - 1) ^ 2` retains the constant vector `7`, the degree-one vector `3q`
  and the affine vector `1 - q`.

For the module `ℤ` itself, the scalar-module comparison identifies the completion of `ℤ[q]` with the
ring completion. It sends the constant vector `r`, the degree-one vector `q` and the degree-two
vector `q²` to the images of the polynomials `C r`, `q` and `q²`, and `1` back to the constant
vector `1`. It works coordinatewise: a vector whose projection modulo `f` is the class of the
constant vector `1` goes to an element with residue `1` modulo `f`, and the projection modulo `f`
of the inverse comparison of an element depends only on its residue modulo `f`.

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

/-- The scalar-module comparison sends the constant vector `r` to the constant `C r`. -/
example (S : Set ℕ) (r : ℤ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 0 r) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S (C r) := by
  simp

/-- The scalar-module comparison sends the degree-one vector `q` to `q`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 1 1) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S X := by
  simp [monomial_one_one_eq_X]

/-- The scalar-module comparison sends the degree-two vector `q²` to `q²`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 2 1) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S (X ^ 2) := by
  simp [monomial_one_right_eq_X_pow]

/-- The inverse comparison sends `1` to the constant vector `1`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv.symm (1 : CycloCompletion ℤ S) =
      PolyFamilyLimitModule.of _ _ (single ℤ 0 1) := by
  rw [CycloCompletionModule.scalarEquiv_symm_apply, one_smul]

/-- Coordinatewise, the comparison sends a vector whose projection modulo `f` is the class of the
constant vector `1` to an element with residue `1` modulo `f`. -/
example (S : Set ℕ) (f : cycloIndex ℤ S) (x : CycloCompletionModule ℤ S ℤ)
    (hx : proj f x = Submodule.Quotient.mk (single ℤ 0 1)) :
    PolyFamilyLimit.proj f (CycloCompletionModule.scalarEquiv x) = 1 := by
  simp [hx]

/-- Coordinatewise, the projection modulo `f` of the inverse comparison of `a` depends only on the
residue of `a` modulo `f`. -/
example (S : Set ℕ) (f : cycloIndex ℤ S) (a b : CycloCompletion ℤ S)
    (h : PolyFamilyLimit.proj f a = PolyFamilyLimit.proj f b) :
    proj f (CycloCompletionModule.scalarEquiv.symm a) =
      proj f (CycloCompletionModule.scalarEquiv.symm b) := by
  simp [h]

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
