/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Support
public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Summable
import TauCeti.MeasureTheory.Function.Lp.ContinuousFunctions
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Density of polynomials on the unit circle

For a nonzero finite measure `μ` on the unit circle, the polynomials are dense in `L²(μ)` if and
only if the Verblunsky coefficients of `μ` are not square summable. This is the Kolmogorov–Krein
theorem.

A polynomial `1 - z P` of degree at most `n` reverses to a monic polynomial of degree `n`. Hence
the distance in `L²(μ)` from `z⁻¹` to the polynomials of degree less than `n` is `‖Φₙ‖`, for the
monic orthogonal polynomial `Φₙ = monicOP μ n`, and `z⁻¹` is a limit of polynomials exactly when
these norms have infimum `0`. If it is, then so is every `z⁻ᵏ P`, since
`z⁻¹ P = P(0) z⁻¹ + Q` with a polynomial `Q`. These functions are uniformly dense in the continuous
functions by the Stone–Weierstrass theorem, and continuous functions are dense in `L²(μ)`.

For a nontrivial measure `‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)`, and the products tend to `0`
exactly when `∑ |αⱼ|²` diverges. A nonzero measure carried by a finite set satisfies both sides:
`Φₙ` has norm `0` for large `n`, and the coefficients do not tend to `0`, since eventually
`αₙ = conj(F(gⁿ⁺¹))` for a continuous function on a compact group with `F(1) = 1`, and the
powers of `g` accumulate at `1`.

## Main statements

* `MeasureTheory.Measure.polynomial_dense_iff`: the **Kolmogorov–Krein theorem**, the polynomials
  are dense in `L²(μ)` if and only if `∑ |αₙ|²` diverges.
* `MeasureTheory.Measure.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt`: for every
  finite measure, the polynomials are dense in `L²(μ)` if and only if the norms of the monic
  orthogonal polynomials have infimum `0`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1, Theorem 2.2.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 8.5.2, p. 245.
-/

public section

open Filter MeasureTheory Polynomial ComplexConjugate Topology

namespace TauCeti

variable {μ : Measure Circle}

/-! ## Approximation of `z⁻¹` by polynomials -/

/-- Multiplication by `z` preserves the squared error integral on the unit circle. -/
theorem _root_.MeasureTheory.Measure.integral_norm_inv_sub_eval_sq (μ : Measure Circle) (P : ℂ[X]) :
    ∫ z : Circle, ‖(z : ℂ)⁻¹ - P.eval (z : ℂ)‖ ^ 2 ∂μ =
      (polyInner μ (1 - X * P) (1 - X * P)).re := by
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_re]
  congr 1 with z
  have h : (1 - X * P).eval (z : ℂ) = z * ((z : ℂ)⁻¹ - P.eval (z : ℂ)) := by
    rw [mul_sub, mul_inv_cancel₀ z.coe_ne_zero]
    simp
  rw [h, norm_mul, Circle.norm_coe, one_mul]

/-- For finite `μ`, a polynomial approximates the inverse coordinate with squared error below
`ε` exactly when some monic orthogonal polynomial has squared norm below `ε`. The integral
equivalence holds for arbitrary measures. -/
theorem _root_.MeasureTheory.Measure.exists_integral_norm_inv_sub_lt_iff (μ : Measure Circle)
    (ε : ℝ) :
    (∃ P : ℂ[X], ∫ z : Circle, ‖(z : ℂ)⁻¹ - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ∃ n, (polyInner μ (monicOP μ n) (monicOP μ n)).re < ε := by
  simp only [μ.integral_norm_inv_sub_eval_sq]
  constructor
  · rintro ⟨P, hP⟩
    -- The reversal of `1 - X P` is monic.
    have hdeg : (1 - X * P).natDegree ≤ P.natDegree + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_mul_le).trans (by rw [natDegree_X, add_comm])
    have hcoeff : (reversedPoly (P.natDegree + 1) (1 - X * P)).coeff (P.natDegree + 1) = 1 := by
      simp [coeff_reversedPoly, revAt_le]
    have hle : (reversedPoly (P.natDegree + 1) (1 - X * P)).natDegree ≤ P.natDegree + 1 :=
      natDegree_reversedPoly_le hdeg
    refine ⟨P.natDegree + 1, (polyInner_monicOP_le μ (monic_of_natDegree_le_of_coeff_eq_one _ hle
      hcoeff) (natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ one_ne_zero))).trans_lt ?_⟩
    rwa [polyInner_reversedPoly_reversedPoly μ hdeg hdeg]
  · rintro ⟨n, hn⟩
    refine ⟨-(reversedPoly n (monicOP μ n)).divX, ?_⟩
    have h : 1 - X * -(reversedPoly n (monicOP μ n)).divX = reversedPoly n (monicOP μ n) := by
      conv_rhs => rw [← divX_mul_X_add (reversedPoly n (monicOP μ n)),
        coeff_zero_reversedPoly_monicOP, C_1]
      ring
    rwa [h, polyInner_reversedPoly_reversedPoly μ (natDegree_monicOP μ n).le
      (natDegree_monicOP μ n).le]

/-! ## Laurent polynomials -/

open Circle (coordinate)

section Dense

variable [IsFiniteMeasure μ]

variable (μ) in
/-- Evaluate a polynomial on the circle as an element of `L²(μ)`. -/
private noncomputable def polyToLp : ℂ[X] →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ (aeval (R := ℂ) coordinate).toLinearMap

private theorem polyToLp_apply (P : ℂ[X]) :
    polyToLp μ P = ContinuousMap.toLp 2 μ ℂ (aeval coordinate P) := rfl

/-- A square integrable function lies in the closure of the polynomials exactly when its mean
square distance to them is `0`. -/
private theorem toLp_mem_polyClosure_iff {f : Circle → ℂ} (hf : MemLp f 2 μ) :
    hf.toLp f ∈ (polyToLp μ).rangeClosure ↔
      ∀ ε > (0 : ℝ), ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε := by
  have h (P : ℂ[X]) : ‖hf.toLp f - polyToLp μ P‖ ^ 2 =
      ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ := by
    rw [polyToLp_apply]
    simpa only [Pi.sub_apply, aeval_continuousMap_apply, Circle.coordinate_apply] using
      Lp.norm_sq_eq_integral_of_ae_eq (Lp.coeFn_sub_ae_eq_of_ae_eq hf.coeFn_toLp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (aeval coordinate P)))
  rw [LinearMap.mem_rangeClosure_iff, Metric.mem_closure_range_iff]
  simp only [dist_eq_norm]
  refine ⟨fun H ε hε ↦ ?_, fun H ε hε ↦ ?_⟩
  · obtain ⟨P, hP⟩ := H (√ε) (Real.sqrt_pos.2 hε)
    exact ⟨P, h P ▸ (Real.lt_sqrt (norm_nonneg _)).1 hP⟩
  · obtain ⟨P, hP⟩ := H (ε ^ 2) (by positivity)
    exact ⟨P, lt_of_pow_lt_pow_left₀ 2 hε.le ((h P).trans_lt hP)⟩

/-- If `z⁻¹` is a limit of polynomials, then so is `z⁻ᵏ P` for every polynomial `P`: write
`z⁻¹ P = P(0) z⁻¹ + Q` with a polynomial `Q`. -/
private theorem toLp_star_coordinate_pow_mul_mem
    (h : ContinuousMap.toLp 2 μ ℂ (star coordinate) ∈ (polyToLp μ).rangeClosure)
    (k : ℕ) (P : ℂ[X]) :
    ContinuousMap.toLp 2 μ ℂ (star coordinate ^ k * aeval coordinate P) ∈
      (polyToLp μ).rangeClosure := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero, one_mul, ← polyToLp_apply]
    exact (polyToLp μ).apply_mem_rangeClosure P
  | succ k ih =>
    have hz : ContinuousMap.toLp 2 μ ℂ (star coordinate ^ k * star coordinate) ∈
        (polyToLp μ).rangeClosure := by
      let M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
        Lp.multiplicationOperator (ContinuousMap.toLp ⊤ μ ℂ (star coordinate ^ k))
      have hm := (polyToLp μ).mem_of_mem_rangeClosure_of_forall
        ((polyToLp μ).isClosed_rangeClosure.preimage M.continuous) (fun Q ↦ by
          rw [Set.mem_preimage, polyToLp_apply]
          simpa only [SetLike.mem_coe, M, Lp.multiplicationOperator_apply,
            ContinuousMap.toLp_smul_toLp, smul_eq_mul] using ih Q) h
      simpa only [SetLike.mem_coe, Set.mem_preimage, M, Lp.multiplicationOperator_apply,
        ContinuousMap.toLp_smul_toLp, smul_eq_mul] using hm
    have hP : star coordinate ^ (k + 1) * aeval coordinate P =
        star coordinate ^ k * aeval coordinate P.divX +
          P.coeff 0 • (star coordinate ^ k * star coordinate) := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, pow_succ,
        mul_add, mul_smul_comm, mul_one]
      linear_combination star coordinate ^ k * aeval coordinate P.divX * Circle.star_coordinate_mul
    rw [hP, map_add, map_smul]
    exact add_mem (ih _) (Submodule.smul_mem _ _ hz)

/-- A closed complex subspace of `L²(μ)` containing all Laurent monomials is the whole space. -/
theorem _root_.Submodule.eq_top_of_laurent_monomials_mem (S : Submodule ℂ (Lp ℂ 2 μ))
    (hS : IsClosed (S : Set (Lp ℂ 2 μ)))
    (h : ∀ k n : ℕ, ContinuousMap.toLp 2 μ ℂ (star coordinate ^ k * coordinate ^ n) ∈ S) :
    S = ⊤ := by
  have htop := Circle.elemental_coordinate_eq_top
  rw [StarAlgebra.elemental] at htop
  have hle : (StarAlgebra.adjoin ℂ {coordinate}).toSubalgebra.toSubmodule ≤
      S.comap (ContinuousMap.toLp 2 μ ℂ).toLinearMap := by
    rw [StarAlgebra.adjoin_eq_span, Set.star_singleton, Set.singleton_union, Submodule.span_le]
    intro g hg
    obtain ⟨n, k, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hg
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, mul_comm]
    exact h k n
  rw [← Submodule.coe_eq_univ, ← hS.dense_iff]
  exact (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).dense_of_mapsTo
    (ContinuousMap.toLp 2 μ ℂ).continuous
    (StarSubalgebra.dense_iff_topologicalClosure_eq_top.2 htop) fun _ hg ↦ hle hg

end Dense

/-- **Density of polynomials and the norms of the orthogonal polynomials.** For a finite measure
`μ` on the unit circle, the polynomials are dense in `L²(μ)` if and only if the norms in `L²(μ)` of
the monic orthogonal polynomials have infimum `0`. The measure may be trivial or zero. -/
theorem _root_.MeasureTheory.Measure.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt
    (μ : Measure Circle) [IsFiniteMeasure μ] :
    (∀ f : Circle → ℂ, MemLp f 2 μ → ∀ ε > (0 : ℝ),
        ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ∀ ε > (0 : ℝ), ∃ n, (polyInner μ (monicOP μ n) (monicOP μ n)).re < ε := by
  simp only [← μ.exists_integral_norm_inv_sub_lt_iff]
  have hmem : MemLp (fun z : Circle ↦ (z : ℂ)⁻¹) 2 μ := by
    have hc : Continuous fun z : Circle ↦ (z : ℂ)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun z ↦ z.coe_ne_zero
    exact .of_bound hc.aestronglyMeasurable 1 (.of_forall fun z ↦ by simp)
  refine ⟨fun h ↦ h _ hmem, fun h f hf ↦ ?_⟩
  rw [← toLp_mem_polyClosure_iff hf]
  suffices hi : ContinuousMap.toLp 2 μ ℂ (star coordinate) ∈ (polyToLp μ).rangeClosure by
    rw [Submodule.eq_top_of_laurent_monomials_mem _ (polyToLp μ).isClosed_rangeClosure
      (fun k n ↦ by
        simpa only [map_pow, aeval_X] using toLp_star_coordinate_pow_mul_mem hi k (X ^ n))]
    trivial
  rw [← toLp_mem_polyClosure_iff hmem] at h
  convert h using 1
  refine Lp.ext ?_
  filter_upwards [hmem.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star coordinate)]
    with z h₁ h₂
  rw [h₁, h₂]
  simp [← Circle.coe_inv_eq_conj]

/-! ## The Kolmogorov–Krein theorem -/

/-- **The Kolmogorov–Krein theorem.** For a nonzero finite measure `μ` on the unit circle, the
polynomials are dense in `L²(μ)` if and only if the Verblunsky coefficients of `μ` are not square
summable. The measure may be carried by a finite set. For `μ = 0` the statement fails: all
coefficients are `0` and every function is `0` almost everywhere. -/
theorem _root_.MeasureTheory.Measure.polynomial_dense_iff (μ : Measure Circle) [IsFiniteMeasure μ]
    [NeZero μ] :
    (∀ f : Circle → ℂ, MemLp f 2 μ → ∀ ε > (0 : ℝ),
        ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ¬Summable fun n ↦ ‖verblunsky μ n‖ ^ 2 := by
  rw [μ.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt]
  by_cases hμ : IsNontrivial μ
  swap
  · obtain ⟨s, hs⟩ : ∃ s : Finset Circle, μ (↑s)ᶜ = 0 := by
      simpa only [isNontrivial_iff, not_forall, not_not] using hμ
    refine iff_of_true (fun ε hε ↦ ⟨s.card, ?_⟩) fun hsum ↦ not_tendsto_norm_verblunsky hμ ?_
    · rwa [polyInner_monicOP_self_eq_zero hs le_rfl, Complex.zero_re]
    · simpa using hsum.tendsto_atTop_zero.sqrt
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos
  have hlt (n : ℕ) : ‖verblunsky μ n‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n) two_ne_zero
  simp only [polyInner_monicOP_self hμ, Complex.ofReal_re]
  refine ⟨fun H hsum ↦ ?_, fun H ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := exists_pos_le_prod_of_summable_abs_sub_one
      (f := fun n ↦ 1 - ‖verblunsky μ n‖ ^ 2) (fun n ↦ sub_pos.2 (hlt n))
      (by simpa only [sub_right_comm, sub_self, zero_sub, abs_neg, abs_pow, abs_norm]
            using hsum)
    obtain ⟨n, hn⟩ := H _ (mul_pos hm hδ)
    rw [verblunskyProd_def] at hn
    exact (lt_of_mul_lt_mul_left hn hm.le).not_ge (hbound (Finset.range n))
  · have hprod := hasProd_one_sub_zero_iff (u := fun n ↦ ‖verblunsky μ n‖ ^ 2)
      (fun _ ↦ sq_nonneg _) fun n ↦ (hlt n).le
    have h := (hprod.2 (Or.inr H)).tendsto_prod_nat.const_mul (μ.real Set.univ)
    rw [mul_zero] at h
    simpa only [verblunskyProd_def] using (h.eventually_lt_const hε).exists

end TauCeti
