/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.InnerProductSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots

/-!
# Ridge polynomials with prescribed directions

`OrthonormalBasis.polynomial_mem_span_ridgePolynomial_iff` characterizes when ridge polynomials
with directions in a set span every polynomial up to a given degree. Only homogeneous
polynomials of the top degree need to be tested for vanishing on the directions.

The key to necessity is to restrict a representation to each line through the origin and
compare coefficients. This isolates a single degree even when the profiles mix degrees,
so that `OrthonormalBasis.pow_inner_mem_span_pow_inner_iff` applies.

See Allan Pinkus, *Ridge Functions* (2015), Corollary 5.12 and Proposition 5.19, pp. 44–47.
-/

public section

open Polynomial TauCeti
open scoped RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

/-- Restricting a sum of ridge polynomials to radial lines preserves the degree bound.
Each coefficient is a linear combination of the corresponding powers in the same directions. -/
theorem exists_polynomial_eval_smul_of_mem_span_ridgePolynomial {Ω : Set E} {m : ℕ}
    {f : E → ℝ} (hf : f ∈ Submodule.span ℝ
      {g | ∃ a ∈ Ω, ∃ r : ℝ[X], r.natDegree ≤ m ∧ g = fun x ↦ r.eval ⟪a, x⟫}) :
    ∃ p : E → ℝ[X], (∀ x, (p x).natDegree ≤ m) ∧ (∀ x t, (p x).eval t = f (t • x)) ∧
      ∀ k : ℕ, (fun x ↦ (p x).coeff k) ∈ Submodule.span ℝ ((fun a x ↦ ⟪a, x⟫ ^ k) '' Ω) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, ha, r, hr, rfl⟩ := hg
    refine ⟨fun x ↦ r.comp (C ⟪a, x⟫ * X), fun x ↦ ?_, fun x t ↦ ?_, fun k ↦ ?_⟩
    · exact (natDegree_comp_C_mul_X_le _ _).trans hr
    · simp [eval_comp, real_inner_smul_right, mul_comm t]
    · simp only [comp_C_mul_X_coeff]
      exact Submodule.smul_mem _ (r.coeff k) (Submodule.subset_span ⟨a, ha, rfl⟩)
  | zero => exact ⟨0, by simp, by simp, fun k ↦ by simp [← Pi.zero_def]⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, dp, hp, hp'⟩ := hf
    obtain ⟨q, dq, hq, hq'⟩ := hg
    refine ⟨p + q, fun x ↦ natDegree_add_le_of_degree_le (dp x) (dq x),
      by simp [hp, hq], fun k ↦ ?_⟩
    simpa only [Pi.add_def, coeff_add] using Submodule.add_mem _ (hp' k) (hq' k)
  | smul c f _ hf =>
    obtain ⟨p, dp, hp, hp'⟩ := hf
    refine ⟨c • p, fun x ↦ (natDegree_smul_le _ _).trans (dp x), by simp [hp], fun k ↦ ?_⟩
    simpa only [Pi.smul_def, AddMonoidAlgebra.coeff_smul_apply] using Submodule.smul_mem _ c (hp' k)

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

namespace OrthonormalBasis

/-- **Pinkus's ridge polynomial criterion** (Proposition 5.19). In a nonzero space, the
ridge polynomials of degree at most `m` with directions in `Ω` span all polynomials of degree
at most `m` exactly when no nonzero homogeneous polynomial of degree `m` vanishes on `Ω`. -/
theorem polynomial_mem_span_ridgePolynomial_iff [Nontrivial E] (u : OrthonormalBasis ι ℝ E)
    (Ω : Set E) (m : ℕ) :
    (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m →
      (fun x ↦ MvPolynomial.eval (fun i ↦ ⟪u i, x⟫) p) ∈ Submodule.span ℝ
        {g | ∃ a ∈ Ω, ∃ r : ℝ[X], r.natDegree ≤ m ∧ g = fun x ↦ r.eval ⟪a, x⟫}) ↔
      ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous m →
        (∀ a ∈ Ω, MvPolynomial.eval (fun i ↦ ⟪u i, a⟫) q = 0) → q = 0 := by
  rw [← u.polynomialsOfDegreeLE_le_iff_eval, polynomialsOfDegreeLE_le_iff]
  constructor
  · intro h q hq hΩ
    apply polynomialEvalₗ_injective ι
    rw [map_zero]
    ext y
    obtain ⟨c, rfl⟩ := u.repr.surjective y
    obtain ⟨p, -, hp, hcoeff⟩ :=
      exists_polynomial_eval_smul_of_mem_span_ridgePolynomial (h c m le_rfl)
    have heq (x : E) : p x = C (⟪c, x⟫ ^ m) * X ^ m := by
      apply Polynomial.funext
      intro t
      simp [hp, real_inner_smul_right, mul_pow, mul_comm]
    have hc := hcoeff m
    simp only [heq, coeff_C_mul_X_pow, ite_true] at hc
    simpa only [polynomialEvalₗ_apply, u.repr_apply_apply, Pi.zero_apply] using
      (u.pow_inner_mem_span_pow_inner_iff Ω c m).1 hc q hq hΩ
  · intro h c k hk
    have hc : (fun x ↦ ⟪c, x⟫ ^ k) ∈ Submodule.span ℝ ((fun a x ↦ ⟪a, x⟫ ^ k) '' Ω) := by
      rw [u.pow_inner_mem_span_pow_inner_iff]
      intro q hq hΩ
      -- Raise the degree without losing a nonzero polynomial.
      obtain ⟨i⟩ := u.toBasis.index_nonempty
      have hd : (q * MvPolynomial.X i ^ (m - k)).IsHomogeneous m := by
        simpa [Nat.add_sub_of_le hk] using hq.mul ((MvPolynomial.isHomogeneous_X ℝ i).pow (m - k))
      have hz := h _ hd fun a ha ↦ by rw [map_mul, hΩ a ha, zero_mul]
      rw [(mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (MvPolynomial.X_ne_zero i)), map_zero]
    refine Submodule.span_le.2 ?_ hc
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, ha, X ^ k, by simpa using hk, by simp⟩

end OrthonormalBasis
