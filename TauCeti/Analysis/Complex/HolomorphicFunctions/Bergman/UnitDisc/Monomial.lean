/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc.Kernel

/-!
# The monomial basis of the weighted Bergman spaces of the unit disc

For `k ≥ 2` and an integrable holomorphic function `h` on the unit disc, the integral of
`conj (z ^ j) h(z)` for the weighted Bergman measure of exponent `k` is the Taylor coefficient of
order `j` of `h` at `0`, divided by `C_j = (k - 1 + j).choose j`. Hence the functions
`√C_j z ^ j` form a Hilbert basis of the weighted Bergman space.

## Main definitions

* `TauCeti.bergmanMonomialBasis`: the Hilbert basis `j ↦ √C_j z ^ j`, for `k ≥ 2`.

## Main results

* `TauCeti.memLp_pow_bergmanMeasure`: the monomials lie in every `Lᵖ` space of the measure.
* `TauCeti.integral_conj_pow_mul_bergmanMeasure`: the Taylor coefficients as integrals.
* `TauCeti.coeFn_bergmanMonomialBasis`: the basis functions.
* `TauCeti.inner_bergmanMonomialBasis`, `TauCeti.inner_bergmanMonomialBasis_of`: the coefficient
  of index `j` of a holomorphic function is `(√C_j)⁻¹` times its Taylor coefficient of order `j`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.6, pp. 309–310.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18,
  (5.171)–(5.176), pp. 234–236.
-/

public noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti

/-- The monomials belong to every `Lᵖ` space of the weighted Bergman measures. -/
theorem memLp_pow_bergmanMeasure (k j : ℕ) (p : ℝ≥0∞) :
    MemLp (fun z : ℂ ↦ z ^ j) p (bergmanMeasure k) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le

/-- For `k ≥ 2`, an integrable holomorphic function `h` on the disc is the sum of the power series
with coefficients `C_j ∫ conj (z ^ j) h(z) dμ(z)`, where `C_j = (k - 1 + j).choose j`. -/
private theorem hasSum_pow_mul_integral_conj_pow_mul {k : ℕ} (hk : 2 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hint : Integrable h (bergmanMeasure k)) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ ↦ w ^ j * (((k - 1 + j).choose j : ℂ) *
      ∫ z, conj (z ^ j) * h z ∂bergmanMeasure k)) (h w) := by
  set F : ℕ → ℂ → ℂ := fun j z ↦ w ^ j * (((k - 1 + j).choose j : ℂ) * (conj (z ^ j) * h z))
  have hbound (j : ℕ) : ∀ᵐ z ∂bergmanMeasure k, ‖conj (z ^ j) * h z‖ ≤ ‖h z‖ := by
    filter_upwards [ae_mem_bergmanMeasure k] with z hz
    rw [norm_mul, norm_conj, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le)
  have hmono (j : ℕ) : Integrable (fun z ↦ conj (z ^ j) * h z) (bergmanMeasure k) :=
    hint.mono (AEStronglyMeasurable.mul (by fun_prop) hint.1) (hbound j)
  have hF (j : ℕ) : Integrable (F j) (bergmanMeasure k) := ((hmono j).const_mul _).const_mul _
  have hsum : Summable fun j ↦ ∫ z, ‖F j z‖ ∂bergmanMeasure k := by
    have hgeom := (summable_choose_mul_geometric_of_norm_lt_one (k - 1) (r := ‖w‖)
      (by rwa [norm_norm])).mul_right (∫ z, ‖h z‖ ∂bergmanMeasure k)
    refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
    simp only [F, norm_mul (w ^ j), norm_mul ((k - 1 + j).choose j : ℂ), integral_const_mul,
      norm_pow, norm_natCast]
    rw [add_comm j, Nat.choose_symm_add, mul_comm _ (‖w‖ ^ j), mul_assoc]
    have := integral_mono_ae (hmono j).norm hint.norm (hbound j)
    gcongr ‖w‖ ^ j * (_ * ?_)
  have hS := hasSum_integral_of_summable_integral_norm hF hsum
  simp only [F, integral_const_mul] at hS
  convert hS using 1
  rw [← integral_kernel_mul_bergmanMeasure hk hh hint hw]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  rw [← ((bergman_monomial_kernel hk 0 hw (mem_ball_zero_iff.1 hz)).2.mul_right (h z)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [mul_pow, map_pow]
  ring

/-- **Taylor coefficients as integrals.** For `k ≥ 2` and a function `h` holomorphic on the unit
disc and integrable for the weighted Bergman measure, the integral of `conj (z ^ j) h(z)` is the
Taylor coefficient of order `j` of `h` at `0` divided by `(k - 1 + j).choose j`. -/
theorem integral_conj_pow_mul_bergmanMeasure {k : ℕ} (hk : 2 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hint : Integrable h (bergmanMeasure k)) (j : ℕ) :
    ∫ z, conj (z ^ j) * h z ∂bergmanMeasure k =
      ((k - 1 + j).choose j : ℂ)⁻¹ * (iteratedDeriv j h 0 / j.factorial) := by
  have hball {w : ℂ} (hw : w ∈ eball (0 : ℂ) 1) : w ∈ ball (0 : ℂ) 1 := by
    rwa [← eball_ofReal, ENNReal.ofReal_one]
  have h₁ := hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum (f := h) (x := 0) one_pos fun w hw ↦ by
    simpa only [zero_add, smul_eq_mul] using
      hasSum_pow_mul_integral_conj_pow_mul hk hh hint (mem_ball_zero_iff.1 (hball hw))
  have h₂ := hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum (f := h) (x := 0)
    (a := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0) one_pos fun w hw ↦ by
      simpa only [zero_add, sub_zero, smul_eq_mul, mul_left_comm] using
        hasSum_taylorSeries_on_ball hh (hball hw)
  have hc := congrArg (fun p ↦ p.coeff j)
    (h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂.hasFPowerSeriesAt)
  simp only [coeff_mkPiRingSeries] at hc
  have hC : ((k - 1 + j).choose j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [eq_inv_mul_iff_mul_eq₀ hC, hc, div_eq_inv_mul]

/-! ### The Hilbert basis -/

/-- The function `√C_j z ^ j`, `C_j = (k - 1 + j).choose j`, in the weighted Bergman space. -/
private def normalizedMonomial (k j : ℕ) :
    weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k) :=
  WeightedBergmanSpace.of (fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j) (by fun_prop)
    ((memLp_pow_bergmanMeasure k j 2).const_mul _)

/-- The normalising factor `√C_j` squares to `C_j`. -/
private theorem ofReal_sqrt_choose_sq (k j : ℕ) :
    (√((k - 1 + j).choose j) : ℂ) ^ 2 = ((k - 1 + j).choose j : ℂ) := by
  rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]

private theorem ofReal_sqrt_choose_ne_zero (k j : ℕ) : (√((k - 1 + j).choose j) : ℂ) ≠ 0 := by
  rw [← pow_ne_zero_iff two_ne_zero, ofReal_sqrt_choose_sq]
  exact Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'

private theorem inner_normalizedMonomial {k : ℕ} (hk : 2 ≤ k) (j : ℕ)
    (u : weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) :
    ⟪normalizedMonomial k j, u⟫_ℂ = (√((k - 1 + j).choose j) : ℂ)⁻¹ *
      (iteratedDeriv j (WeightedBergmanSpace.representative u) 0 / j.factorial) := by
  have hu := WeightedBergmanSpace.coeFn_ae_eq_representative u
  have hint : Integrable (WeightedBergmanSpace.representative u) (bergmanMeasure k) :=
    ((Lp.memLp (u : Lp ℂ 2 (bergmanMeasure k))).ae_eq hu).integrable one_le_two
  calc
    _ = ∫ z, (√((k - 1 + j).choose j) : ℂ) *
        (conj (z ^ j) * WeightedBergmanSpace.representative u z) ∂bergmanMeasure k := by
      rw [Submodule.coe_inner, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [WeightedBergmanSpace.coeFn_of _ _
        ((memLp_pow_bergmanMeasure k j 2).const_mul _), hu] with z hz hz'
      rw [normalizedMonomial, hz, hz', RCLike.inner_apply, map_mul, conj_ofReal]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_conj_pow_mul_bergmanMeasure hk (by
        simpa using WeightedBergmanSpace.differentiableOn_representative u) hint, ← mul_assoc,
        ← ofReal_sqrt_choose_sq, pow_two, mul_inv,
        mul_inv_cancel_left₀ (ofReal_sqrt_choose_ne_zero k j)]

private theorem orthonormal_normalizedMonomial {k : ℕ} (hk : 2 ≤ k) :
    Orthonormal ℂ (normalizedMonomial k) := by
  have := isBergmanMeasure_bergmanMeasure_iff.2 hk
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  have hrep : WeightedBergmanSpace.representative (normalizedMonomial k j) =ᶠ[𝓝 0]
      fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact WeightedBergmanSpace.representative_of _ _ _ (by simpa using hz)
  rw [inner_normalizedMonomial hk, hrep.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  split_ifs with hij
  · subst hij
    rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 i.factorial_ne_zero), mul_one,
      inv_mul_cancel₀ (ofReal_sqrt_choose_ne_zero k i)]
  · simp

variable (k : ℕ) [Fact (2 ≤ k)]

/-- **The monomial basis of the weighted Bergman space of the unit disc**, for `k ≥ 2`: the basis
function of index `j` is `√C_j z ^ j`, where `C_j = (k - 1 + j).choose j`. -/
def bergmanMonomialBasis :
    HilbertBasis ℕ ℂ (weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_normalizedMonomial Fact.out) <| by
    have := isBergmanMeasure_bergmanMeasure_iff.2 (Fact.out : 2 ≤ k)
    refine (Submodule.eq_bot_iff _).2 fun u hu ↦ WeightedBergmanSpace.ext fun z hz ↦ ?_
    -- All Taylor coefficients of the holomorphic representative vanish.
    have hcoeff (j : ℕ) : iteratedDeriv j (WeightedBergmanSpace.representative u) 0 = 0 := by
      have h := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self j)) hu
      rw [inner_normalizedMonomial Fact.out] at h
      exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left
        (inv_ne_zero (ofReal_sqrt_choose_ne_zero k j)))).resolve_right
          (Nat.cast_ne_zero.2 j.factorial_ne_zero)
    have h := hasSum_taylorSeries_on_ball (c := 0) (r := 1)
      (by simpa using WeightedBergmanSpace.differentiableOn_representative u) (by simpa using hz)
    simp only [hcoeff, smul_zero] at h
    rw [WeightedBergmanSpace.representative_zero hz, h.unique hasSum_zero]

private theorem bergmanMonomialBasis_eq (j : ℕ) :
    bergmanMonomialBasis k j = normalizedMonomial k j := by
  rw [bergmanMonomialBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The basis function of index `j` is `√C_j z ^ j` almost everywhere, with
`C_j = (k - 1 + j).choose j`. -/
theorem coeFn_bergmanMonomialBasis (j : ℕ) :
    ((bergmanMonomialBasis k j : weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) :
      Lp ℂ 2 (bergmanMeasure k)) =ᵐ[bergmanMeasure k]
        fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j := by
  rw [bergmanMonomialBasis_eq]
  exact WeightedBergmanSpace.coeFn_of _ _ ((memLp_pow_bergmanMeasure k j 2).const_mul _)

variable {k}

/-- **Coefficients in the monomial basis.** The coefficient of index `j` of an element of the
weighted Bergman space is the Taylor coefficient of order `j` at `0` of its holomorphic
representative, divided by `√C_j`, where `C_j = (k - 1 + j).choose j`. -/
theorem inner_bergmanMonomialBasis (j : ℕ)
    (u : weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)) :
    ⟪bergmanMonomialBasis k j, u⟫_ℂ = (√((k - 1 + j).choose j) : ℂ)⁻¹ *
      (iteratedDeriv j (WeightedBergmanSpace.representative u) 0 / j.factorial) := by
  rw [bergmanMonomialBasis_eq, inner_normalizedMonomial Fact.out]

/-- The coefficient of index `j` in the monomial basis of the class of a square integrable
holomorphic function `f` is the Taylor coefficient of order `j` of `f` at `0`, divided by `√C_j`,
where `C_j = (k - 1 + j).choose j`. -/
theorem inner_bergmanMonomialBasis_of (j : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (unitBallOpens ℂ)) (hm : MemLp f 2 (bergmanMeasure k)) :
    ⟪bergmanMonomialBasis k j, WeightedBergmanSpace.of f hf hm⟫_ℂ =
      (√((k - 1 + j).choose j) : ℂ)⁻¹ * (iteratedDeriv j f 0 / j.factorial) := by
  have hrep : WeightedBergmanSpace.representative (WeightedBergmanSpace.of f hf hm) =ᶠ[𝓝 0] f := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact WeightedBergmanSpace.representative_of _ _ _ (by simpa using hz)
  rw [inner_bergmanMonomialBasis, hrep.iteratedDeriv_eq]

end TauCeti
