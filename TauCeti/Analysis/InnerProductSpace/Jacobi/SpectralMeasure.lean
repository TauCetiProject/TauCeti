/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.Moment
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Operator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralMeasureAt
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Spectral measures of self-adjoint extensions of a Jacobi operator

Let `a b : ℕ → ℝ`, let `τ` be the Jacobi expression and `T` the minimal Jacobi operator on
`ℓ²(ℕ, ℂ)`.
If `A` is a self-adjoint extension of `T` in `ℓ²`, its spectral measure `ν` at `e₀` solves the
moment problem of the Jacobi matrix, since `∫ xⁿ dν = ⟪e₀, Aⁿ e₀⟫ = (τⁿ e₀)₀`. The polynomials are
dense in `L²(ν)`. If no `aₙ` vanishes, this is so because the vectors `τⁿ e₀` span the finitely
supported sequences. If some `aₘ` vanishes, every solution of the moment problem is concentrated on
finitely many points.

## Main statements

* `TauCeti.JacobiMatrix.mem_jacobiMeasures_of_isSpectralMeasureAt`: the spectral measure at `e₀` of
  a self-adjoint extension solves the moment problem and has dense polynomials.
* `TauCeti.JacobiMatrix.exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures`: if some `aₘ`
  vanishes, every solution is concentrated on the zeros of a nonzero polynomial.
* `TauCeti.JacobiMatrix.polynomialsDense_of_mem_jacobiMeasures_of_apply_eq_zero`: if some `aₘ`
  vanishes, the polynomials are dense in `L²` of every solution.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Theorem 6.1, p. 121, Corollary 6.3 and Definition 6.4, p. 123.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory
open scoped InnerProductSpace lp

namespace TauCeti.JacobiMatrix

variable {a b : ℕ → ℝ} {A : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)} {μ ν : Measure ℝ}

/-- The vectors `τⁿ e₀` as elements of `ℓ²`; they are finitely supported. -/
private def iterVec (a b : ℕ → ℝ) (n : ℕ) : ℓ²(ℕ, ℂ) :=
  ⟨(jacobiExpr a b)^[n] (Pi.single 0 1), Function.HasFiniteSupport.memℓp
    ((Set.finite_Iic n).subset fun _ hk ↦ not_lt.1 fun h ↦
      hk (jacobiExpr_iterate_single_apply_of_lt a b h)) 2⟩

/-- The entries of `iterVec a b n` are those of `τⁿ e₀`. -/
private theorem coe_iterVec (a b : ℕ → ℝ) (n : ℕ) :
    ⇑(iterVec a b n) = (jacobiExpr a b)^[n] (Pi.single 0 1) :=
  (rfl)

/-- `τ⁰ e₀` is the unit vector `e₀` of `ℓ²`. -/
private theorem iterVec_zero (a b : ℕ → ℝ) : iterVec a b 0 = lp.single 2 0 1 :=
  lp.ext <| by rw [coe_iterVec, lp.coeFn_single, Function.iterate_zero_apply]

/-- An extension `A` of the minimal operator maps `τⁿ e₀` to `τⁿ⁺¹ e₀`. -/
private theorem mem_graph_iterVec (hA : jacobiMin a b ≤ A) (n : ℕ) :
    (iterVec a b n, iterVec a b (n + 1)) ∈ A.graph := by
  have hn : iterVec a b n ∈ (jacobiMin a b).domain :=
    (mem_jacobiMin_domain a b).2 <| (Set.finite_Iic n).subset fun _ hk ↦ not_lt.1 fun h ↦
      hk (jacobiExpr_iterate_single_apply_of_lt a b h)
  refine LinearPMap.le_graph_of_le hA ((LinearPMap.exists_apply_eq_iff_mem_graph _).1
    ⟨hn, lp.ext ?_⟩)
  rw [coe_jacobiMin_apply, coe_iterVec, coe_iterVec, Function.iterate_succ_apply']

/-- If no `aₙ` vanishes, a subspace of `ℓ²` that contains all `τⁿ e₀` is dense. -/
private theorem dense_of_forall_iterVec_mem (ha : ∀ n, a n ≠ 0) (S : Submodule ℂ ℓ²(ℕ, ℂ))
    (hS : ∀ n, iterVec a b n ∈ S) : Dense (S : Set ℓ²(ℕ, ℂ)) := by
  -- Subtracting a multiple of `τⁿ e₀` removes the last entry of a finitely supported sequence.
  have key (n : ℕ) : ∀ u : ℓ²(ℕ, ℂ), (∀ k, n ≤ k → u k = 0) → u ∈ S := by
    induction n with
    | zero =>
      intro u hu
      rw [show u = 0 from lp.ext (funext fun k ↦ hu k k.zero_le)]
      exact S.zero_mem
    | succ n ih =>
      intro u hu
      have hn : iterVec a b n n ≠ 0 := by
        rw [coe_iterVec, jacobiExpr_iterate_single_apply_self]
        exact prod_ne_zero_iff.2 fun j _ ↦ Complex.ofReal_ne_zero.2 (ha j)
      have h := ih (u - (u n / iterVec a b n n) • iterVec a b n) fun k hk ↦ by
        rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rcases hk.eq_or_lt with rfl | hk
        · rw [div_mul_cancel₀ _ hn, sub_self]
        · rw [hu k hk, coe_iterVec, jacobiExpr_iterate_single_apply_of_lt a b hk, mul_zero,
            sub_zero]
      simpa using S.add_mem h (S.smul_mem (u n / iterVec a b n n) (hS n))
  refine (dense_jacobiMin_domain a b).mono fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := ((mem_jacobiMin_domain a b).1 hu).bddAbove
  exact key (N + 1) u fun k hk ↦ by_contra fun h ↦ absurd (hN h) (by omega)

/-- If `aₘ = 0`, then every solution of the moment problem of the Jacobi matrix is concentrated on
the zeros of a nonzero real polynomial. -/
theorem exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures (hμ : μ ∈ jacobiMeasures a b) {m : ℕ}
    (hm : a m = 0) : ∃ q : ℝ[X], q ≠ 0 ∧ ∀ᵐ x ∂μ, q.eval x = 0 := by
  classical
  -- For the least such `m`, the polynomial `q = (x - bₘ) pₘ - aₘ₋₁ pₘ₋₁` has degree `m + 1` and
  -- is orthogonal to all polynomials.
  wlog hmin : ∀ j < m, a j ≠ 0 generalizing m
  · have h : ∃ m, a m = 0 := ⟨m, hm⟩
    exact this (Nat.find_spec h) fun j hj ↦ Nat.find_min h hj
  have hint := fun n ↦ ((mem_jacobiMeasures.1 hμ).2 n).1
  have hL (k : ℕ) : rieszFunctional (moment id · μ) (X ^ k) = jacobiMoment a b k := by
    simpa [moment_def] using ((mem_jacobiMeasures.1 hμ).2 k).2
  let r : ℝ[X] := C (b m) * firstKind a b m +
    if m = 0 then 0 else C (a (m - 1)) * firstKind a b (m - 1)
  have hr : r.natDegree ≤ m := by
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans
      (natDegree_firstKind_le a b m)) ?_
    split_ifs
    · simp
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_firstKind_le a b _).trans (Nat.sub_le _ _))
  have horth (k : ℕ) :
      rieszFunctional (moment id · μ) (X ^ k * (X * firstKind a b m - r)) = 0 := by
    have e : X ^ k * (X * firstKind a b m - r) = X ^ (k + 1) * firstKind a b m -
        (b m • (X ^ k * firstKind a b m) +
          if m = 0 then 0 else a (m - 1) • (X ^ k * firstKind a b (m - 1))) := by
      simp only [r, smul_eq_C_mul]
      split_ifs <;> ring
    rw [e, map_sub, map_add, map_smul, apply_X_pow_mul_firstKind hL,
      apply_X_pow_mul_firstKind hL, Function.iterate_succ_apply', jacobiExpr_apply]
    rcases m with _ | m
    · simp [hm]
    · simp [hm, apply_X_pow_mul_firstKind hL, jacobiSeq_succ]
  have hall (p : ℝ[X]) :
      rieszFunctional (moment id · μ) (p * (X * firstKind a b m - r)) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, horth, smul_zero]
  refine ⟨X * firstKind a b m - r, fun h ↦ ?_, ?_⟩
  · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (m + 1)) h
    simp only [coeff_sub, coeff_X_mul, coeff_firstKind_self, coeff_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hr), sub_zero] at hc
    exact inv_ne_zero (prod_ne_zero_iff.2 fun j hj ↦ hmin j (mem_range.1 hj)) hc
  · have h0 := hall (X * firstKind a b m - r)
    rw [← OrthogonalPolynomials.integral_eval_eq_rieszFunctional_moment hint,
      integral_eq_zero_iff_of_nonneg (fun x ↦ by simpa using mul_self_nonneg _)
        (integrable_eval_of_forall_integrable_pow hint _)] at h0
    filter_upwards [h0] with x hx
    simpa using hx

/-- If some `aₘ` vanishes, then the polynomials are dense in `L²(μ)` for every solution `μ` of the
moment problem of the Jacobi matrix. -/
theorem polynomialsDense_of_mem_jacobiMeasures_of_apply_eq_zero (hμ : μ ∈ jacobiMeasures a b)
    {m : ℕ} (hm : a m = 0) : μ.PolynomialsDense := by
  have : IsProbabilityMeasure μ := (mem_jacobiMeasures.1 hμ).1
  obtain ⟨q, hq, h⟩ := exists_ne_zero_ae_eval_eq_zero_of_mem_jacobiMeasures hμ hm
  have hfin : {x | q.eval x = 0}.Finite :=
    q.roots.toFinset.finite_toSet.subset fun x hx ↦ by simpa [hq] using hx
  obtain ⟨l, hl⟩ := hfin.bddBelow
  obtain ⟨u, hu⟩ := hfin.bddAbove
  exact Measure.polynomialsDense_of_ae_mem_Icc (h.mono fun x hx ↦ ⟨hl hx, hu hx⟩)

/-- The spectral measure at `e₀` of a self-adjoint extension in `ℓ²` of the minimal Jacobi operator
solves the moment problem of the Jacobi matrix, and the polynomials are dense in its `L²` space
(Schmüdgen 2017, Theorem 6.1 and Corollary 6.3). This holds for all real sequences `a` and `b`. -/
theorem mem_jacobiMeasures_of_isSpectralMeasureAt (hA : jacobiMin a b ≤ A) (hsa : IsSelfAdjoint A)
    (hν : A.IsSpectralMeasureAt (lp.single 2 0 1) ν) :
    ν ∈ jacobiMeasures a b ∧ ν.PolynomialsDense := by
  rw [← iterVec_zero a b, hsa.isSpectralMeasureAt_iff] at hν
  have hmom (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) ν ∧ ∫ x, x ^ n ∂ν = jacobiMoment a b n := by
    have hi := hsa.integrable_pow_diag_spectralPVM (mem_graph_iterVec hA) n
    have h := hsa.integral_pow_diag_spectralPVM (mem_graph_iterVec hA) n
    rw [← hν] at hi h
    refine ⟨hi, ?_⟩
    rw [jacobiMoment_def, ← Complex.ofReal_re (∫ x, x ^ n ∂ν), h, iterVec_zero,
      lp.inner_single_left, coe_iterVec]
    simp
  have hmem : ν ∈ jacobiMeasures a b := by
    refine mem_jacobiMeasures.2 ⟨⟨?_⟩, hmom⟩
    have h0 := (hmom 0).2
    rw [jacobiMoment_zero] at h0
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h0
  refine ⟨hmem, ?_⟩
  by_cases ha : ∀ n, a n ≠ 0
  · rw [hν]
    refine hsa.polynomialsDense_diag_spectralPVM fun S h0 hS ↦
      dense_of_forall_iterVec_mem (b := b) ha S fun n ↦ ?_
    induction n with
    | zero => exact h0
    | succ n ih => exact hS _ (mem_graph_iterVec hA n) ih
  · push Not at ha
    exact polynomialsDense_of_mem_jacobiMeasures_of_apply_eq_zero hmem ha.choose_spec

end TauCeti.JacobiMatrix
