/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NoncongruenceUniformCoefficientDetermination.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.Liouville

/-!
# Analytic estimates and Wronskians for uniform coefficient determination

This is the analytic stage of the endpoint attributed in the parent module to
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR 5007.
-/

public section

open Complex Derivative Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups
namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

noncomputable section
namespace HolomorphicWeakVectorForm

variable {d : ℕ} {data : NormalizedCuspData d} {k : ℤ}
/-- A strict lower bound on all nonzero coefficient exponents gives the corresponding sharp
exponential cusp rate. -/
theorem cuspComponent_isBigO_exp_of_coeff_exponent_gt
    (F : HolomorphicWeakVectorForm data k) (i : Fin d) (C : ℝ)
    (hcoeff : ∀ n, F.coeff i n ≠ 0 → C < data.exponent i n) :
    (fun τ ↦ data.cuspBasis (F τ) i) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * C * τ.im) := by
  let a : ℤ → ℝ := fun n ↦ ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n)
  let A := ∑' n, a n
  have ha : Summable a := by simpa only [a, mul_one] using F.normal_convergence i 1 one_pos
  refine Asymptotics.isBigO_iff.mpr ⟨A * Real.exp (2 * Real.pi * C), ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun τ hτ ↦ ?_⟩
  have hmajor : HasSum (fun n ↦ a n *
      Real.exp (-2 * Real.pi * C * (τ.im - 1)))
      (A * Real.exp (-2 * Real.pi * C * (τ.im - 1))) := ha.hasSum.mul_right _
  have hterm (n : ℤ) :
      ‖F.coeff i n * Complex.exp
        (2 * Real.pi * Complex.I * data.exponent i n * (τ : ℂ))‖ ≤
        a n * Real.exp (-2 * Real.pi * C * (τ.im - 1)) := by
    by_cases hn : F.coeff i n = 0
    · simp [hn, a]
    have he : C ≤ data.exponent i n := (hcoeff n hn).le
    have hy : 0 ≤ τ.im - 1 := sub_nonneg.mpr hτ
    have hexp : -2 * Real.pi * data.exponent i n * (τ.im - 1) ≤
        -2 * Real.pi * C * (τ.im - 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left he (by nlinarith [Real.pi_pos] : -2 * Real.pi ≤ 0)) hy
    have hnormexp : ‖Complex.exp
        (2 * Real.pi * Complex.I * data.exponent i n * (τ : ℂ))‖ =
        Real.exp (-2 * Real.pi * data.exponent i n * τ.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [mul_re, ofReal_re, ofReal_im, mul_im, Complex.I_re, Complex.I_im]
      norm_num
    rw [norm_mul, hnormexp]
    calc
      ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n * τ.im) =
          a n * Real.exp (-2 * Real.pi * data.exponent i n * (τ.im - 1)) := by
        simp only [a]
        calc
          _ = ‖F.coeff i n‖ * Real.exp
              (-2 * Real.pi * data.exponent i n +
                -2 * Real.pi * data.exponent i n * (τ.im - 1)) := by
            congr 2
            ring
          _ = _ := by rw [Real.exp_add]; ring
      _ ≤ a n * Real.exp (-2 * Real.pi * C * (τ.im - 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  have hnorm := (F.hasSum_expansion i τ).norm_le_of_bounded hmajor hterm
  calc
    ‖data.cuspBasis (F τ) i‖ ≤ A * Real.exp (-2 * Real.pi * C * (τ.im - 1)) := hnorm
    _ = (A * Real.exp (2 * Real.pi * C)) *
        ‖Real.exp (-2 * Real.pi * C * τ.im)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        _ = A * Real.exp
            (2 * Real.pi * C + -2 * Real.pi * C * τ.im) := by
          congr 2
          ring
        _ = _ := by rw [Real.exp_add]; ring

/-- Each actual cusp component has an exponential bound, derived from its finite lower cutoff and
normal convergence rather than postulated as a separate weak-form hypothesis. -/
theorem cuspComponent_isBigO_exp (F : HolomorphicWeakVectorForm data k) (i : Fin d) :
    ∃ C : ℝ, (fun τ ↦ data.cuspBasis (F τ) i) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  let e₀ := data.exponent i (data.lower i)
  let C := max 0 (-2 * Real.pi * e₀)
  let a : ℤ → ℝ := fun n ↦ ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n)
  let A := ∑' n, a n
  have ha : Summable a := by simpa only [a, mul_one] using F.normal_convergence i 1 one_pos
  refine ⟨C, Asymptotics.isBigO_iff.mpr ⟨A, ?_⟩⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun τ hτ ↦ ?_⟩
  have hmajor : HasSum (fun n ↦ a n * Real.exp (C * τ.im))
      (A * Real.exp (C * τ.im)) := ha.hasSum.mul_right _
  have hterm (n : ℤ) :
      ‖F.coeff i n * Complex.exp
        (2 * Real.pi * Complex.I * data.exponent i n * (τ : ℂ))‖ ≤
        a n * Real.exp (C * τ.im) := by
    by_cases hn : F.coeff i n = 0
    · simp [hn, a]
    have hnlow : data.lower i ≤ n := by
      by_contra h
      exact hn (F.coeff_eq_zero_of_lt i n (lt_of_not_ge h))
    have he : e₀ ≤ data.exponent i n := by
      have hnlowR : (data.lower i : ℝ) ≤ n := by exact_mod_cast hnlow
      simpa only [e₀, NormalizedCuspData.exponent, add_comm] using
        add_le_add_right hnlowR (data.shift i)
    have hC : 0 ≤ C := le_max_left _ _
    have hexp : -2 * Real.pi * data.exponent i n * τ.im ≤
        -2 * Real.pi * data.exponent i n + C * τ.im := by
      have hCe : -2 * Real.pi * data.exponent i n ≤ C := by
        exact (mul_le_mul_of_nonpos_left he (by nlinarith [Real.pi_pos] : -2 * Real.pi ≤ 0)).trans
          (le_max_right _ _)
      nlinarith
    have hnormexp : ‖Complex.exp
        (2 * Real.pi * Complex.I * data.exponent i n * (τ : ℂ))‖ =
        Real.exp (-2 * Real.pi * data.exponent i n * τ.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [mul_re, ofReal_re, ofReal_im, mul_im, Complex.I_re, Complex.I_im]
      norm_num
    rw [norm_mul, hnormexp]
    calc
      ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n * τ.im) ≤
          ‖F.coeff i n‖ * Real.exp (-2 * Real.pi * data.exponent i n + C * τ.im) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (norm_nonneg _)
      _ = a n * Real.exp (C * τ.im) := by rw [Real.exp_add]; simp only [a]; ring
  have hnorm := (F.hasSum_expansion i τ).norm_le_of_bounded hmajor hterm
  simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)] using hnorm
/-- Increasing the real exponential rate gives a valid eventual majorant at the cusp. -/
theorem exp_isBigO_exp_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun τ : ℍ ↦ Real.exp (a * τ.im)) =O[atImInfty]
      fun τ ↦ Real.exp (b * τ.im) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨0, fun τ hτ ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hτ)
/-- A finite sum of functions having exponential cusp bounds again has such a bound. -/
theorem finset_sum_isBigO_exp {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ C : ℝ, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C : ℝ, (fun τ ↦ ∑ i ∈ s, f i τ) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      change (fun _ : ℍ ↦ (0 : ℂ)) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (0 * τ.im))
      exact Asymptotics.isBigO_zero _ _
  | @insert i s hi ih =>
      obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i s)
      obtain ⟨b, hb⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      refine ⟨max a b, ?_⟩
      simpa [Finset.sum_insert, hi] using
        (ha.trans (exp_isBigO_exp_of_le (le_max_left a b))).add
          (hb.trans (exp_isBigO_exp_of_le (le_max_right a b)))
/-- A finite sum preserves a common exponential rate. -/
theorem finset_sum_isBigO_exp_same {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (C : ℝ)
    (h : ∀ i ∈ s, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    (fun τ ↦ ∑ i ∈ s, f i τ) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change (fun _ : ℍ ↦ (0 : ℂ)) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im))
      exact Asymptotics.isBigO_zero _ _
  | @insert i s hi ih =>
      simpa [Finset.sum_insert, hi] using
        (h i (Finset.mem_insert_self i s)).add
          (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
/-- Every actual value-span coordinate inherits an exponential cusp bound from the normally
convergent component expansions. -/
theorem scalarCoordinate_isBigO_exp (F : HolomorphicWeakVectorForm data k)
    (j : Fin F.effectiveRank) :
    ∃ C : ℝ, F.scalarCoordinate j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  let L := F.scalarCoordinateExtension j
  let c : Fin d → ℂ := fun i ↦ L (data.cuspBasis.symm (Pi.single i 1))
  have hsingle (i : Fin d) (x : ℂ) :
      L (data.cuspBasis.symm (Pi.single i x)) = x * c i := by
    rw [show Pi.single i x = x • Pi.single i (1 : ℂ) by
      ext j
      by_cases h : j = i <;> simp [h]]
    simp only [map_smul, smul_eq_mul, c]
  have hcoord (τ : ℍ) : F.scalarCoordinate j τ =
      ∑ i, c i * data.cuspBasis (F τ) i := by
    rw [F.scalarCoordinate_eq_extension]
    change L (F τ) = _
    calc
      L (F τ) = L (data.cuspBasis.symm (data.cuspBasis (F τ))) := by simp
      _ = L (data.cuspBasis.symm (∑ i, Pi.single i (data.cuspBasis (F τ) i))) := by
        congr 2
        ext i
        simp
      _ = ∑ i, c i * data.cuspBasis (F τ) i := by
        simp only [map_sum, hsingle, mul_comm]
  obtain ⟨C, hC⟩ := finset_sum_isBigO_exp Finset.univ
    (fun i τ ↦ c i * data.cuspBasis (F τ) i) fun i _ ↦ by
      obtain ⟨Ci, hi⟩ := F.cuspComponent_isBigO_exp i
      exact ⟨Ci, hi.const_mul_left (c i)⟩
  refine ⟨C, ?_⟩
  convert hC using 1
  funext τ
  simpa using hcoord τ

/-- If all actual component coefficients occur strictly above `C`, every value-span coordinate
decays with the common sharp rate `-2πC`. -/
theorem scalarCoordinate_isBigO_exp_of_coeff_exponent_gt
    (F : HolomorphicWeakVectorForm data k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C < data.exponent i n)
    (j : Fin F.effectiveRank) :
    F.scalarCoordinate j =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi * C) * τ.im) := by
  classical
  let L := F.scalarCoordinateExtension j
  let c : Fin d → ℂ := fun i ↦ L (data.cuspBasis.symm (Pi.single i 1))
  have hsingle (i : Fin d) (x : ℂ) :
      L (data.cuspBasis.symm (Pi.single i x)) = x * c i := by
    rw [show Pi.single i x = x • Pi.single i (1 : ℂ) by
      ext j
      by_cases h : j = i <;> simp [h]]
    simp only [map_smul, smul_eq_mul, c]
  have hcoord (τ : ℍ) : F.scalarCoordinate j τ =
      ∑ i, c i * data.cuspBasis (F τ) i := by
    rw [F.scalarCoordinate_eq_extension]
    change L (F τ) = _
    calc
      L (F τ) = L (data.cuspBasis.symm (data.cuspBasis (F τ))) := by simp
      _ = L (data.cuspBasis.symm
          (∑ i, Pi.single i (data.cuspBasis (F τ) i))) := by
        congr 2
        ext i
        simp
      _ = ∑ i, c i * data.cuspBasis (F τ) i := by
        simp only [map_sum, hsingle, mul_comm]
  have hsum := finset_sum_isBigO_exp_same Finset.univ
    (fun i τ ↦ c i * data.cuspBasis (F τ) i) (-2 * Real.pi * C) fun i _ ↦
      (F.cuspComponent_isBigO_exp_of_coeff_exponent_gt i C (hcoeff i)).const_mul_left (c i)
  convert hsum using 1
  funext τ
  simpa using hcoord τ

/-- A holomorphic function with an exponential cusp bound has a normalized derivative with the
same exponential rate.  This is the fixed-radius Cauchy estimate needed for the strict determinant
order estimate; it does not assume boundedness of the original weak function. -/
theorem normalizedDerivOfComplex_isBigO_exp_same {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    normalizedDerivOfComplex f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hgrowth
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  let c₀ := max c 0
  refine Asymptotics.isBigO_iff.mpr ⟨(2 * Real.pi)⁻¹ * c₀ * Real.exp |C|, ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr
    ⟨max (A + 1) 2, fun z hz ↦ ?_⟩
  have hzA : A + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 2 ≤ z.im := (le_max_right _ _).trans hz
  have him (w : ℂ) (hw : w ∈ Metric.closedBall (z : ℂ) 1) :
      z.im - 1 ≤ w.im ∧ w.im ≤ z.im + 1 := by
    have h := (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im] at h
    constructor
    · linarith [neg_le_of_abs_le h]
    · linarith [le_of_abs_le h]
  have hbd (w : ℂ) (hw : w ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ ofComplex) w‖ ≤ c₀ * Real.exp (C * z.im + |C|) := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    have hwpos : 0 < w.im := by linarith
    have hwA : A ≤ (ofComplex w).im := by
      simpa [ofComplex_apply_of_im_pos hwpos] using (show A ≤ w.im by linarith)
    have hc₀ : c ≤ c₀ := le_max_left _ _
    have hdist : |w.im - z.im| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hwim.1, hwim.2]
    have hC : C * w.im ≤ C * z.im + |C| := by
      calc
        C * w.im = C * z.im + C * (w.im - z.im) := by ring
        _ ≤ C * z.im + |C * (w.im - z.im)| :=
          by simpa [add_comm] using
            add_le_add_left (le_abs_self (C * (w.im - z.im))) (C * z.im)
        _ = C * z.im + |C| * |w.im - z.im| := by rw [abs_mul]
        _ ≤ C * z.im + |C| := by
          have := mul_le_mul_of_nonneg_left hdist (abs_nonneg C)
          simpa using add_le_add_left this (C * z.im)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hwpos]
    have hAw := hA _ hwA
    change ‖f (ofComplex w)‖ ≤ c * ‖Real.exp (C * (ofComplex w).im)‖ at hAw
    rw [ofComplex_apply_of_im_pos hwpos, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)] at hAw
    exact hAw.trans <|
      mul_le_mul hc₀ (Real.exp_le_exp.mpr hC) (Real.exp_nonneg _) (le_max_right _ _)
  have hderiv : ‖deriv (f ∘ ofComplex) (z : ℂ)‖ ≤
      c₀ * Real.exp (C * z.im + |C|) := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      ((UpperHalfPlane.mdifferentiable_iff.mp hf).diffContOnCl_ball fun w hw ↦ by
        have hwim := him w hw
        change 0 < w.im
        linarith)
      hbd
  have hinv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  change ‖normalizedDerivOfComplex f z‖ ≤ _
  rw [show ‖normalizedDerivOfComplex f z‖ =
      (2 * Real.pi)⁻¹ * ‖deriv (f ∘ ofComplex) (z : ℂ)‖ by
        simp [normalizedDerivOfComplex]]
  calc
    (2 * Real.pi)⁻¹ * ‖deriv (f ∘ ofComplex) (z : ℂ)‖ ≤
        (2 * Real.pi)⁻¹ * (c₀ * Real.exp (C * z.im + |C|)) :=
      mul_le_mul_of_nonneg_left hderiv hinv
    _ = ((2 * Real.pi)⁻¹ * c₀ * Real.exp |C|) *
        ‖Real.exp (C * z.im)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_add]
      ring

/-- A rate-forgetting form of `normalizedDerivOfComplex_isBigO_exp_same`. -/
theorem normalizedDerivOfComplex_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C' : ℝ, normalizedDerivOfComplex f =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im) :=
  ⟨C, normalizedDerivOfComplex_isBigO_exp_same hf hgrowth⟩
end HolomorphicWeakVectorForm

/-! ### Derivative chains and Wronskians -/
/-- The `n`-fold normalized derivative of a scalar function on the upper half-plane. -/
@[expose] def normalizedDerivativeIterate (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (normalizedDerivOfComplex^[n]) f
@[simp]
theorem normalizedDerivativeIterate_zero (f : ℍ → ℂ) :
    normalizedDerivativeIterate 0 f = f := rfl
theorem normalizedDerivativeIterate_succ (n : ℕ) (f : ℍ → ℂ) :
    normalizedDerivativeIterate (n + 1) f =
      normalizedDerivOfComplex (normalizedDerivativeIterate n f) := by
  rw [normalizedDerivativeIterate, normalizedDerivativeIterate, Function.iterate_succ_apply']

theorem normalizedDerivativeIterate_mdifferentiable {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ n, MDiff (normalizedDerivativeIterate n f)
  | 0 => hf
  | n + 1 => by
      rw [normalizedDerivativeIterate_succ]
      exact normalizedDerivOfComplex_mdifferentiable
        (normalizedDerivativeIterate_mdifferentiable hf n)

/-- The normalized derivative commutes with finite sums of holomorphic functions. -/
private theorem normalizedDerivOfComplex_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    normalizedDerivOfComplex (∑ i ∈ s, f i) =
      ∑ i ∈ s, normalizedDerivOfComplex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normalizedDerivOfComplex_const 0
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        normalizedDerivOfComplex_add _ _ (hf i (Finset.mem_insert_self i s))
          (MDifferentiable.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- In the standard complex chart, the normalized derivative chain is the ordinary iterated
derivative multiplied by the expected constant power. -/
theorem normalizedDerivativeIterate_eq_iteratedDeriv {f : ℍ → ℂ} (hf : MDiff f) :
    ∀ (n : ℕ) (τ : ℍ), normalizedDerivativeIterate n f τ =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ n * iteratedDeriv n (f ∘ ofComplex) τ
  | 0, τ => by simp
  | n + 1, τ => by
      rw [normalizedDerivativeIterate_succ]
      let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
      have hlocal : Filter.EventuallyEq (nhds (τ : ℂ))
          (normalizedDerivativeIterate n f ∘ ofComplex)
          (fun z ↦ c ^ n * iteratedDeriv n (f ∘ ofComplex) z) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
        let w : ℍ := ⟨z, hz⟩
        simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hz, w, c] using
          normalizedDerivativeIterate_eq_iteratedDeriv hf n w
      rw [normalizedDerivOfComplex, Filter.EventuallyEq.deriv_eq hlocal,
        deriv_const_mul_field, ← iteratedDeriv_succ]
      dsimp only [c]
      rw [pow_succ]
      ring

/-- Every fixed normalized derivative of a holomorphic exponentially bounded function remains
exponentially bounded, with no boundedness assumption on the original function. -/
theorem normalizedDerivativeIterate_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ n, ∃ C' : ℝ, normalizedDerivativeIterate n f =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im)
  | 0 => ⟨C, hgrowth⟩
  | n + 1 => by
      rw [normalizedDerivativeIterate_succ]
      obtain ⟨C', hn⟩ := normalizedDerivativeIterate_isBigO_exp hf hgrowth n
      exact HolomorphicWeakVectorForm.normalizedDerivOfComplex_isBigO_exp
        (normalizedDerivativeIterate_mdifferentiable hf n) hn

private theorem finset_prod_isBigO_exp {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ C : ℝ, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C : ℝ, (fun τ ↦ ∏ i ∈ s, f i τ) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simpa using (Asymptotics.isBigO_const_const (1 : ℂ)
        (c' := (1 : ℝ)) one_ne_zero atImInfty)
  | @insert i s hi ih =>
      obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i s)
      obtain ⟨b, hb⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      refine ⟨a + b, ?_⟩
      simpa [Finset.prod_insert hi, ← Real.exp_add, add_mul] using ha.mul hb

private theorem finset_prod_isBigO_exp_same {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (C : ℝ) (h : ∀ i ∈ s, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    (fun τ ↦ ∏ i ∈ s, f i τ) =O[atImInfty]
      fun τ ↦ Real.exp ((s.card * C) * τ.im) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (Asymptotics.isBigO_const_const (1 : ℂ)
        (c' := (1 : ℝ)) one_ne_zero atImInfty)
  | @insert i s hi ih =>
      have hmul := (h i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      simpa [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        ← Real.exp_add, add_mul, add_comm] using hmul
/-- The changing-weight Serre derivative chain starting in integral weight `k`. -/
@[expose] def serreDerivativeChain (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | n + 1, f => serreDerivative (k + 2 * n) (serreDerivativeChain k n f)
@[simp]
theorem serreDerivativeChain_zero (k : ℤ) (f : ℍ → ℂ) :
    serreDerivativeChain k 0 f = f := rfl
@[simp]
theorem serreDerivativeChain_succ (k : ℤ) (n : ℕ) (f : ℍ → ℂ) :
    serreDerivativeChain k (n + 1) f =
      serreDerivative (k + 2 * n) (serreDerivativeChain k n f) := rfl
/-- Every stage of the changing-weight Serre chain remains holomorphic. -/
theorem serreDerivativeChain_mdifferentiable {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ) :
    ∀ n, MDiff (serreDerivativeChain k n f)
  | 0 => hf
  | n + 1 => serreDerivative_mdifferentiable (k + 2 * n)
      (serreDerivativeChain_mdifferentiable hf k n)

/-- Every changing-weight Serre iterate is a monic combination of the ordinary normalized
derivatives of no greater order. -/
private theorem exists_serreDerivativeChain_expansion (k : ℤ) :
    ∀ n : ℕ, ∃ A : Fin (n + 1) → ℍ → ℂ,
      (∀ i, MDiff (A i)) ∧ A (Fin.last n) = 1 ∧
        ∀ (f : ℍ → ℂ), MDiff f →
          serreDerivativeChain k n f =
            ∑ i, A i * normalizedDerivativeIterate i f
  | 0 => by
      refine ⟨fun _ ↦ 1, fun _ ↦ mdifferentiable_const, rfl, ?_⟩
      intro f _
      simp
  | n + 1 => by
      obtain ⟨A, hAmd, hAlast, hA⟩ := exists_serreDerivativeChain_expansion k n
      let b : ℍ → ℂ := fun τ ↦ ((k + 2 * n : ℤ) : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ
      have hb : MDiff b := by
        exact mdifferentiable_const.mul E2_mdifferentiable
      let B : Fin (n + 2) → ℍ → ℂ := fun r ↦
        (∑ i, if r = i.castSucc then
            normalizedDerivOfComplex (A i) - b * A i else 0) +
          ∑ i, if r = i.succ then A i else 0
      have hBmd : ∀ r, MDiff (B r) := fun r ↦ by
        dsimp only [B]
        apply MDifferentiable.add
        · exact MDifferentiable.sum fun i _ ↦ by
            split_ifs
            · exact (normalizedDerivOfComplex_mdifferentiable (hAmd i)).sub (hb.mul (hAmd i))
            · exact mdifferentiable_const
        · exact MDifferentiable.sum fun i _ ↦ by
            split_ifs
            · exact hAmd i
            · exact mdifferentiable_const
      have hBlast : B (Fin.last (n + 1)) = 1 := by
        funext τ
        have hcast (i : Fin (n + 1)) : Fin.last (n + 1) ≠ i.castSucc :=
          (Fin.castSucc_ne_last i).symm
        have hsucc (i : Fin (n + 1)) :
            Fin.last (n + 1) = i.succ ↔ i = Fin.last n := by
          simp only [Fin.ext_iff, Fin.val_last, Fin.val_succ]
          omega
        simp only [B, hcast, ite_false, hsucc, Finset.sum_const_zero, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, hAlast, Pi.one_apply]
      refine ⟨B, hBmd, hBlast, fun f hf ↦ ?_⟩
      rw [serreDerivativeChain_succ, serreDerivative_eq, hA f hf,
        normalizedDerivOfComplex_finset_sum Finset.univ
          (fun i ↦ A i * normalizedDerivativeIterate i f)
          (fun i _ ↦ (hAmd i).mul (normalizedDerivativeIterate_mdifferentiable hf i))]
      simp_rw [normalizedDerivOfComplex_mul _ _ (hAmd _)
        (normalizedDerivativeIterate_mdifferentiable hf _),
        ← normalizedDerivativeIterate_succ]
      funext τ
      simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Pi.add_apply, Finset.sum_apply, B, b]
      simp_rw [add_mul]
      simp_rw [Finset.sum_mul]
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm
          (s := (Finset.univ : Finset (Fin (n + 2))))
          (t := (Finset.univ : Finset (Fin (n + 1)))),
        Finset.sum_comm
          (s := (Finset.univ : Finset (Fin (n + 2))))
          (t := (Finset.univ : Finset (Fin (n + 1))))]
      simp_rw [ite_apply]
      simp only [ite_mul, Pi.zero_apply, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      simp only [Fin.val_castSucc, Fin.val_succ]
      simp only [Pi.sub_apply, Pi.mul_apply, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring_nf

/-- Every stage of the changing-weight Serre chain preserves the same exponential cusp rate. -/
theorem serreDerivativeChain_isBigO_exp_same {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∀ n, serreDerivativeChain k n f =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im)
  | 0 => hgrowth
  | n + 1 => by
      have hn := serreDerivativeChain_isBigO_exp_same hf hgrowth k n
      have hderiv := HolomorphicWeakVectorForm.normalizedDerivOfComplex_isBigO_exp_same
        (serreDerivativeChain_mdifferentiable hf k n) hn
      have hcorr : (fun τ ↦ ((k : ℂ) + 2 * (n : ℂ)) * 12⁻¹ *
          EisensteinSeries.E2 τ * serreDerivativeChain k n f τ) =O[atImInfty]
          fun τ ↦ Real.exp (C * τ.im) := by
        simpa only [Function.const_apply, Pi.mul_apply, Pi.one_apply, one_mul] using
          Asymptotics.IsBigO.mul ((Filter.const_boundedAtFilter atImInfty
              (((k : ℂ) + 2 * (n : ℂ)) * 12⁻¹)).mul
            EisensteinSeries.isBoundedAtImInfty_E2) hn
      rw [serreDerivativeChain_succ, serreDerivative_eq]
      exact hderiv.sub hcorr

/-- Every fixed Serre-chain stage therefore has some exponential cusp bound. -/
theorem serreDerivativeChain_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∀ n, ∃ C' : ℝ, serreDerivativeChain k n f =O[atImInfty]
      fun τ ↦ Real.exp (C' * τ.im) :=
  fun n ↦ ⟨C, serreDerivativeChain_isBigO_exp_same hf hgrowth k n⟩
/-- The changing-weight chain is equivariant for the full modular slash action at every order. -/
theorem serreDerivativeChain_slash {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ)
    (γ : SL(2, ℤ)) : ∀ n : ℕ,
    serreDerivativeChain k n f ∣[k + 2 * (n : ℤ)] γ =
      serreDerivativeChain k n (f ∣[k] γ)
  | 0 => by simp
  | n + 1 => by
      rw [serreDerivativeChain_succ,
        show k + 2 * ((n + 1 : ℕ) : ℤ) = (k + 2 * (n : ℤ)) + 2 by push_cast; ring]
      have hslash := serreDerivative_slash_equivariant
        (k := k + 2 * (n : ℤ)) (γ := γ)
        (serreDerivativeChain_mdifferentiable hf k n)
      rw [serreDerivativeChain_slash hf k γ n] at hslash
      rw [serreDerivativeChain_succ]
      convert hslash using 1 <;> norm_num [Int.cast_add, Int.cast_mul]
/-- Constant scalar multiplication commutes with every stage of the changing-weight chain. -/
theorem serreDerivativeChain_smul {f : ℍ → ℂ} (hf : MDiff f) (c : ℂ) (k : ℤ) :
    ∀ n, serreDerivativeChain k n (c • f) = c • serreDerivativeChain k n f
  | 0 => rfl
  | n + 1 => by
      rw [serreDerivativeChain_succ, serreDerivativeChain_succ,
        serreDerivativeChain_smul hf c k n,
        serreDerivative_smul _ _ (serreDerivativeChain_mdifferentiable hf k n)]
/-- Addition commutes with every stage of the changing-weight chain. -/
theorem serreDerivativeChain_add {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) (k : ℤ) :
    ∀ n, serreDerivativeChain k n (f + g) =
      serreDerivativeChain k n f + serreDerivativeChain k n g
  | 0 => rfl
  | n + 1 => by
      rw [serreDerivativeChain_succ, serreDerivativeChain_succ, serreDerivativeChain_succ,
        serreDerivativeChain_add hf hg k n,
        serreDerivative_add _ (serreDerivativeChain_mdifferentiable hf k n)
          (serreDerivativeChain_mdifferentiable hg k n)]
@[simp]
theorem serreDerivativeChain_zero_function (k : ℤ) (n : ℕ) :
    serreDerivativeChain k n (0 : ℍ → ℂ) = 0 := by
  have h := serreDerivativeChain_smul (f := (0 : ℍ → ℂ)) mdifferentiable_const 0 k n
  simpa only [zero_smul] using h
/-- Finite sums commute with every stage of the changing-weight chain. -/
theorem serreDerivativeChain_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MDiff (f i)) (k : ℤ) (n : ℕ) :
    serreDerivativeChain k n (∑ i ∈ s, f i) = ∑ i ∈ s, serreDerivativeChain k n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        serreDerivativeChain_add (hf a (Finset.mem_insert_self a s))
          (MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k n,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
/-- Applying a constant matrix before or after a Serre-chain stage gives the same result. -/
theorem serreDerivativeChain_mulVec {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ)
    (f : Fin s → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (n : ℕ) (i : Fin s) :
    serreDerivativeChain k n (fun τ ↦ Matrix.mulVec A (fun j ↦ f j τ) i) =
      fun τ ↦ Matrix.mulVec A (fun j ↦ serreDerivativeChain k n (f j) τ) i := by
  classical
  have hfun : (fun τ ↦ Matrix.mulVec A (fun j ↦ f j τ) i) = ∑ j, A i j • f j := by
    funext τ
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, serreDerivativeChain_finset_sum Finset.univ (fun j ↦ A i j • f j)
    (fun j _ ↦ (hf j).const_smul _) k n]
  simp_rw [serreDerivativeChain_smul (hf _) (A i _) k n]
  funext τ
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The unnormalized derivative matrix used in the analytic independence argument. -/
private def rawWronskianMatrix {s : ℕ} (f : Fin s → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ iteratedDeriv j (f i) z

@[simp] private theorem rawWronskianMatrix_apply {s : ℕ} (f : Fin s → ℂ → ℂ)
    (z : ℂ) (i j : Fin s) : rawWronskianMatrix f z i j = iteratedDeriv j (f i) z := rfl

/-- The unnormalized complex Wronskian, used internally for the analytic independence argument. -/
private def rawWronskian {s : ℕ} (f : Fin s → ℂ → ℂ) (z : ℂ) : ℂ :=
  Matrix.det (rawWronskianMatrix f z)

/-- The upper-triangular Leibniz change-of-columns matrix for multiplication by `a`. -/
private def wronskianLeibnizMatrix (s : ℕ) (a : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ ((j : ℕ).choose i : ℂ) * iteratedDeriv ((j : ℕ) - i) a z

/-- Multiplying every member of an analytic family by the same function multiplies its raw
Wronskian by the corresponding power.  This is the algebraic step used by quotient induction. -/
private theorem rawWronskian_mul {s : ℕ} (a : ℂ → ℂ) (f : Fin s → ℂ → ℂ)
    (z : ℂ) (ha : AnalyticAt ℂ a z) (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    rawWronskian (fun i ↦ a * f i) z = a z ^ s * rawWronskian f z := by
  let A := wronskianLeibnizMatrix s a z
  let W : Matrix (Fin s) (Fin s) ℂ := rawWronskianMatrix f z
  have hmatrix : rawWronskianMatrix (fun i ↦ a * f i) z = W * A := by
    ext i j
    simp only [rawWronskianMatrix_apply, Matrix.mul_apply, W, A,
      wronskianLeibnizMatrix]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
      iteratedDeriv (x : ℕ) (f i) z *
        (((j : ℕ).choose (x : ℕ) : ℂ) * iteratedDeriv ((j : ℕ) - (x : ℕ)) a z))]
    have hsubset : Finset.range ((j : ℕ) + 1) ⊆ Finset.range s :=
      Finset.range_mono (Nat.succ_le_of_lt j.isLt)
    rw [← Finset.sum_subset hsubset]
    · rw [show a * f i = f i * a by ext w; exact mul_comm _ _]
      rw [iteratedDeriv_mul (hf i).contDiffAt ha.contDiffAt]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · intro n _ hnsmall
      have hjn : j < n := by
        simp only [Finset.mem_range] at hnsmall
        omega
      simp [Nat.choose_eq_zero_of_lt hjn]
  have htri : A.IsUpperTriangular := by
    intro i j hji
    simp only [A, wronskianLeibnizMatrix]
    exact mul_eq_zero.mpr <| Or.inl <| by
      exact_mod_cast Nat.choose_eq_zero_of_lt hji
  rw [rawWronskian, hmatrix, Matrix.det_mul, Matrix.det_of_isUpperTriangular htri]
  simp [A, W, wronskianLeibnizMatrix, rawWronskian, mul_comm]

/-- Expanding a raw Wronskian whose first function is `1` leaves the Wronskian of the
derivatives of the remaining functions. -/
private theorem rawWronskian_cons_one {s : ℕ} (f : Fin s → ℂ → ℂ) (z : ℂ) :
    rawWronskian (Fin.cases (1 : ℂ → ℂ) f) z =
      rawWronskian (fun i ↦ deriv (f i)) z := by
  rw [rawWronskian, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, rawWronskianMatrix_apply, iteratedDeriv_zero,
      Fin.cases_zero, Pi.one_apply, one_mul]
    rw [rawWronskian]
    apply congrArg Matrix.det
    ext i j
    simp [rawWronskianMatrix_apply, iteratedDeriv_succ']
  · intro j _ hj
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
    simp [rawWronskianMatrix_apply, iteratedDeriv_succ']
  · simp

/-- Constant linear independence after restricting a family to a set. -/
private def LinearIndependentOn {s : ℕ} (U : Set ℂ) (f : Fin s → ℂ → ℂ) : Prop :=
  ∀ c : Fin s → ℂ, (∀ z ∈ U, ∑ i, c i * f i z = 0) → ∀ i, c i = 0

/-- Analytic independence on a connected set can be checked on any neighborhood contained in
that set. -/
private theorem linearIndependentOn_of_mem_nhds {s : ℕ} {U V : Set ℂ} {z₀ : ℂ}
    (f : Fin s → ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hUconn : IsPreconnected U) (hz₀ : z₀ ∈ U) (hV : V ∈ nhds z₀)
    (hli : LinearIndependentOn U f) : LinearIndependentOn V f := by
  intro c hrel
  let G : ℂ → ℂ := fun z ↦ ∑ i, c i * f i z
  have hGan : AnalyticOnNhd ℂ G U := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hf i z hz)
  have hlocal : Filter.EventuallyEq (nhds z₀) G 0 := by
    filter_upwards [hV] with z hz
    simpa only [Pi.zero_apply] using hrel z hz
  have hglobal : U.EqOn G 0 :=
    hGan.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUconn hz₀ hlocal
  exact hli c fun z hz ↦ hglobal hz

/-- A globally independent family on the upper half-plane remains independent after passing to
the standard complex chart. -/
private theorem linearIndependentOn_comp_ofComplex {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hli : LinearIndependent ℂ f) :
    LinearIndependentOn upperHalfPlaneSet (fun i ↦ f i ∘ ofComplex) := by
  intro c hrel
  have hsum : ∑ i, c i • f i = 0 := by
    funext τ
    have h := hrel (τ : ℂ) τ.im_pos
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, ofComplex_apply] using h
  exact Fintype.linearIndependent_iff.mp hli c hsum

/-- On a connected open set, differentiating the nonconstant members of an independent family
whose first member is `1` preserves independence. -/
private theorem linearIndependentOn_deriv_of_cons_one {s : ℕ} {U : Set ℂ}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U) (g : Fin s → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (hli : LinearIndependentOn U (Fin.cases (1 : ℂ → ℂ) g)) :
    LinearIndependentOn U (fun i ↦ deriv (g i)) := by
  intro c hrel
  let G : ℂ → ℂ := fun z ↦ ∑ i, c i * g i z
  have hGan : AnalyticOnNhd ℂ G U := fun z hz ↦ by
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hg i z hz)
  have hGderiv : U.EqOn (deriv G) 0 := by
    intro z hz
    rw [show G = ∑ i ∈ Finset.univ, (fun w ↦ c i * g i w) by
      funext w
      simp only [G, Finset.sum_apply] ]
    have hd := deriv_sum (u := Finset.univ)
      (A := fun i : Fin s ↦ fun w ↦ c i * g i w)
      (fun i _ ↦ (analyticAt_const.mul (hg i z hz)).differentiableAt)
    rw [hd]
    simp only [deriv_const_mul_field]
    simpa only [Pi.zero_apply] using hrel z hz
  obtain ⟨C, hC⟩ :=
    hUopen.exists_is_const_of_deriv_eq_zero hUconn hGan.differentiableOn hGderiv
  let c' : Fin (s + 1) → ℂ := Fin.cases (-C) c
  have hrelation : ∀ z ∈ U,
      ∑ i, c' i * Fin.cases (1 : ℂ → ℂ) g i z = 0 := by
    intro z hz
    rw [Fin.sum_univ_succ]
    simp only [c', Fin.cases_zero, Pi.one_apply, mul_one, Fin.cases_succ]
    change -C + G z = 0
    rw [hC z hz]
    exact neg_add_cancel C
  intro i
  simpa only [c', Fin.cases_succ] using hli c' hrelation i.succ

/-- An independent finite family of analytic functions on a nonempty connected open subset of
`ℂ` has a nonzero raw Wronskian somewhere on that subset. -/
private theorem exists_rawWronskian_ne_zero {s : ℕ} {U : Set ℂ}
    (f : Fin s → ℂ → ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hUne : U.Nonempty) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hli : LinearIndependentOn U f) : ∃ z ∈ U, rawWronskian f z ≠ 0 := by
  induction s generalizing U with
  | zero =>
      obtain ⟨z, hz⟩ := hUne
      exact ⟨z, hz, by simp [rawWronskian]⟩
  | succ s ih =>
      let f₀ : ℂ → ℂ := f 0
      let ft : Fin s → ℂ → ℂ := fun i ↦ f i.succ
      have hf₀ : AnalyticOnNhd ℂ f₀ U := hf 0
      obtain ⟨z₀, hz₀U, hf₀z₀⟩ : ∃ z₀ ∈ U, f₀ z₀ ≠ 0 := by
        by_contra h
        push Not at h
        let c : Fin (s + 1) → ℂ := Fin.cases 1 0
        have hc := hli c (fun z hz ↦ by
          rw [Fin.sum_univ_succ]
          simp [c, f₀, h z hz]) 0
        simp [c] at hc
      have hzeroFree : {z | z ∈ U ∧ f₀ z ≠ 0} ∈ nhds z₀ := by
        change U ∩ f₀ ⁻¹' ({0} : Set ℂ)ᶜ ∈ nhds z₀
        apply Filter.inter_mem
        · exact hUopen.mem_nhds hz₀U
        · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
            (hf₀ z₀ hz₀U).continuousAt.preimage_mem_nhds
              (isOpen_compl_singleton.mem_nhds hf₀z₀)
      obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hzeroFree
      let V : Set ℂ := Metric.ball z₀ r
      have hVopen : IsOpen V := Metric.isOpen_ball
      have hVconn : IsPreconnected V := (convex_ball z₀ r).isPreconnected
      have hz₀V : z₀ ∈ V := Metric.mem_ball_self hr
      have hVU : V ⊆ U := fun z hz ↦ (hrsub hz).1
      have hf₀ne : ∀ z ∈ V, f₀ z ≠ 0 := fun z hz ↦ (hrsub hz).2
      let q : Fin s → ℂ → ℂ := fun i z ↦ ft i z / f₀ z
      have hq : ∀ i, AnalyticOnNhd ℂ (q i) V := fun i ↦
        (hf i.succ).mono hVU |>.div (hf₀.mono hVU) hf₀ne
      have hliV : LinearIndependentOn V f :=
        linearIndependentOn_of_mem_nhds f hf hUconn hz₀U
          (Metric.ball_mem_nhds z₀ hr) hli
      have hliq : LinearIndependentOn V (Fin.cases (1 : ℂ → ℂ) q) := by
        intro c hc
        apply hliV c
        intro z hz
        have h := hc z hz
        rw [Fin.sum_univ_succ] at h ⊢
        simp only [Fin.cases_zero, Pi.one_apply, mul_one, Fin.cases_succ] at h ⊢
        have hterm (i : Fin s) :
            f₀ z * (c i.succ * q i z) = c i.succ * f i.succ z := by
          dsimp only [q, ft]
          field_simp [hf₀ne z hz]
        calc
          c 0 * f₀ z + ∑ i : Fin s, c i.succ * f i.succ z =
              f₀ z * (c 0 + ∑ i : Fin s, c i.succ * q i z) := by
            symm
            rw [mul_add, Finset.mul_sum]
            rw [mul_comm (f₀ z) (c 0)]
            congr 1
            exact Finset.sum_congr rfl fun (i : Fin s) _ ↦ hterm i
          _ = 0 := by rw [h, mul_zero]
      have hdqli : LinearIndependentOn V (fun i ↦ deriv (q i)) :=
        linearIndependentOn_deriv_of_cons_one hVopen hVconn q hq hliq
      have hdq : ∀ i, AnalyticOnNhd ℂ (deriv (q i)) V := fun i ↦ (hq i).deriv
      obtain ⟨z, hzV, hW⟩ := ih (fun i ↦ deriv (q i)) hVopen hVconn
        ⟨z₀, hz₀V⟩ hdq hdqli
      have hcons : rawWronskian (Fin.cases (1 : ℂ → ℂ) q) z ≠ 0 := by
        rw [rawWronskian_cons_one]
        exact hW
      have hmul : rawWronskian
          (fun i ↦ f₀ * Fin.cases (1 : ℂ → ℂ) q i) z ≠ 0 := by
        rw [rawWronskian_mul f₀ (Fin.cases (1 : ℂ → ℂ) q) z
          (hf₀ z (hVU hzV))]
        · exact mul_ne_zero (pow_ne_zero _ (hf₀ne z hzV)) hcons
        · intro i
          refine Fin.cases analyticAt_const (fun j ↦ ?_) i
          exact hq j z hzV
      have heq (i : Fin (s + 1)) :
          (f₀ * Fin.cases (1 : ℂ → ℂ) q i) =ᶠ[nhds z] f i := by
        filter_upwards [hVopen.mem_nhds hzV] with w hw
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [f₀]
        · simp only [Pi.mul_apply, Fin.cases_succ, q, ft]
          calc
            f₀ w * (f j.succ w / f₀ w) =
                (f j.succ w / f₀ w) * f₀ w := mul_comm _ _
            _ = f j.succ w := div_mul_cancel₀ _ (hf₀ne w hw)
      have hraw : rawWronskian
          (fun i ↦ f₀ * Fin.cases (1 : ℂ → ℂ) q i) z = rawWronskian f z := by
        unfold rawWronskian
        congr 1
        ext i j
        exact Filter.EventuallyEq.iteratedDeriv_eq j (heq i)
      exact ⟨z, hVU hzV, hraw ▸ hmul⟩
/-- The ordinary normalized-derivative matrix of a scalar family. -/
@[expose] def ordinaryWronskianMatrix {s : ℕ} (f : Fin s → ℍ → ℂ) (τ : ℍ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ normalizedDerivativeIterate j (f i) τ

@[simp] theorem ordinaryWronskianMatrix_apply {s : ℕ} (f : Fin s → ℍ → ℂ)
    (τ : ℍ) (i j : Fin s) : ordinaryWronskianMatrix f τ i j =
      normalizedDerivativeIterate j (f i) τ := rfl

/-- The ordinary normalized Wronskian of `s` scalar functions. -/
@[expose] def ordinaryWronskian {s : ℕ} (f : Fin s → ℍ → ℂ) (τ : ℍ) : ℂ :=
  Matrix.det (ordinaryWronskianMatrix f τ)

/-- The normalized Wronskian differs from the raw chart Wronskian only by nonzero constants in
its derivative columns. -/
private theorem ordinaryWronskian_eq_rawWronskian {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (τ : ℍ) :
    ordinaryWronskian f τ =
      rawWronskian (fun i ↦ f i ∘ ofComplex) τ *
        ∏ j : Fin s, ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ (j : ℕ) := by
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let R : Matrix (Fin s) (Fin s) ℂ :=
    fun i j ↦ iteratedDeriv j (f i ∘ ofComplex) τ
  have hmatrix : ordinaryWronskianMatrix f τ =
      R * Matrix.diagonal (fun j : Fin s ↦ c ^ (j : ℕ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change normalizedDerivativeIterate j (f i) τ =
      iteratedDeriv j (f i ∘ ofComplex) τ * c ^ (j : ℕ)
    simpa only [c, mul_comm] using
      normalizedDerivativeIterate_eq_iteratedDeriv (hf i) j τ
  rw [ordinaryWronskian, hmatrix, Matrix.det_mul, Matrix.det_diagonal]
  rfl

/-- Consequently, nonvanishing of the raw chart Wronskian is equivalent to nonvanishing of the
normalized Wronskian. -/
private theorem ordinaryWronskian_ne_zero_iff_rawWronskian_ne_zero {s : ℕ}
    (f : Fin s → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (τ : ℍ) :
    ordinaryWronskian f τ ≠ 0 ↔ rawWronskian (fun i ↦ f i ∘ ofComplex) τ ≠ 0 := by
  rw [ordinaryWronskian_eq_rawWronskian f hf τ]
  exact mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero (j : ℕ) (inv_ne_zero (by
      norm_num [Real.pi_ne_zero, Complex.I_ne_zero])))

/-- The ordinary Wronskian of any finite complex-linearly independent holomorphic family on the
upper half-plane is not identically zero. -/
theorem ordinaryWronskian_ne_zero {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (hli : LinearIndependent ℂ f) : ordinaryWronskian f ≠ 0 := by
  have hfan : ∀ i, AnalyticOnNhd ℂ (f i ∘ ofComplex) upperHalfPlaneSet :=
    fun i z hz ↦ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (hf i) hz
  obtain ⟨z, hz, hraw⟩ := exists_rawWronskian_ne_zero
    (fun i ↦ f i ∘ ofComplex) isOpen_upperHalfPlaneSet
      (convex_halfSpace_im_gt 0).isPreconnected
      ⟨Complex.I, by simp [upperHalfPlaneSet]⟩ hfan
      (linearIndependentOn_comp_ofComplex f hli)
  let τ : ℍ := ⟨z, hz⟩
  apply Function.ne_iff.mpr
  refine ⟨τ, (ordinaryWronskian_ne_zero_iff_rawWronskian_ne_zero f hf τ).mpr ?_⟩
  simpa only [τ] using hraw
/-- The matrix formed from the changing-weight Serre derivative chain. -/
@[expose] def serreWronskianMatrix {s : ℕ} (k : ℤ) (f : Fin s → ℍ → ℂ) (τ : ℍ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ serreDerivativeChain k j (f i) τ

@[simp] theorem serreWronskianMatrix_apply {s : ℕ} (k : ℤ) (f : Fin s → ℍ → ℂ)
    (τ : ℍ) (i j : Fin s) : serreWronskianMatrix k f τ i j =
      serreDerivativeChain k j (f i) τ := rfl

/-- The modular Wronskian formed with the changing-weight Serre derivative chain. -/
@[expose] def serreWronskian {s : ℕ} (k : ℤ) (f : Fin s → ℍ → ℂ) (τ : ℍ) : ℂ :=
  Matrix.det (serreWronskianMatrix k f τ)

/-- Replacing ordinary derivatives by the changing-weight Serre chain is a common monic
upper-triangular change of columns, so it does not change the Wronskian. -/
theorem serreWronskian_eq_ordinary {s : ℕ} (k : ℤ) (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) : serreWronskian k f = ordinaryWronskian f := by
  classical
  funext τ
  let A (j : Fin s) : Fin ((j : ℕ) + 1) → ℍ → ℂ :=
    (exists_serreDerivativeChain_expansion k j).choose
  have hA (j : Fin s) := (exists_serreDerivativeChain_expansion k j).choose_spec
  let T : Matrix (Fin s) (Fin s) ℂ := fun l j ↦
    ∑ r, if l = Fin.castLE j.isLt r then A j r τ else 0
  let W : Matrix (Fin s) (Fin s) ℂ := ordinaryWronskianMatrix f τ
  have hmatrix : serreWronskianMatrix k f τ = W * T := by
    ext i j
    have hexp := congrFun ((hA j).2.2 (f i) (hf i)) τ
    rw [Matrix.mul_apply]
    simp only [T, W, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa [Fin.castLE, mul_comm] using hexp
  have htri : T.IsUpperTriangular := by
    intro i j hji
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with hir
    · have : (i : ℕ) = r := congrArg Fin.val hir
      have hr : (r : ℕ) ≤ j := Nat.le_of_lt_succ r.isLt
      have hij : (i : ℕ) ≤ j := by simpa [this] using hr
      exact (not_lt_of_ge hij hji).elim
    · rfl
  have hdiag (j : Fin s) : T j j = 1 := by
    rw [show T j j = ∑ r, if j = Fin.castLE j.isLt r then A j r τ else 0 by rfl]
    rw [Finset.sum_eq_single (Fin.last (j : ℕ))]
    · simpa [Fin.castLE] using congrFun (hA j).2.1 τ
    · intro r _ hr
      split_ifs with hjr
      · exfalso
        apply hr
        apply Fin.ext
        simpa using (congrArg Fin.val hjr).symm
      · rfl
    · simp
  rw [serreWronskian, ordinaryWronskian, hmatrix, Matrix.det_mul,
    Matrix.det_of_isUpperTriangular htri]
  simp [hdiag, W]

/-- The Serre Wronskian of a finite linearly independent holomorphic family is not identically
zero, in every rank. -/
theorem serreWronskian_ne_zero {s : ℕ} (k : ℤ) (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (hli : LinearIndependent ℂ f) :
    serreWronskian k f ≠ 0 := by
  rw [serreWronskian_eq_ordinary k f hf]
  exact ordinaryWronskian_ne_zero f hf hli
/-- Holomorphy of the Serre Wronskian, obtained directly from the Leibniz determinant formula. -/
theorem serreWronskian_mdifferentiable {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (k : ℤ) : MDiff (serreWronskian k f) := by
  classical
  change MDiff (fun τ ↦ Matrix.det (serreWronskianMatrix k f τ))
  simp_rw [Matrix.det_apply', serreWronskianMatrix_apply]
  have hterm (σ : Equiv.Perm (Fin s)) : MDiff (fun τ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin s, serreDerivativeChain k i (f (σ i)) τ) := by
    have hp : MDiff (∏ i : Fin s, serreDerivativeChain k i (f (σ i))) :=
      MDifferentiable.prod fun i _ ↦ serreDerivativeChain_mdifferentiable (hf (σ i)) k i
    have hp' : MDiff (fun τ ↦ ∏ i : Fin s,
        serreDerivativeChain k i (f (σ i)) τ) := by
      convert hp using 1
      ext τ
      simp only [Finset.prod_apply]
    exact mdifferentiable_const.mul hp'
  have hsum : MDiff (∑ σ : Equiv.Perm (Fin s), fun τ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin s, serreDerivativeChain k i (f (σ i)) τ) :=
    MDifferentiable.sum fun σ _ ↦ hterm σ
  convert hsum using 1
  ext τ
  simp only [Finset.sum_apply]

/-- Exponential bounds for the entries give an exponential bound for the actual Serre
Wronskian, by the finite Leibniz determinant formula. -/
theorem serreWronskian_isBigO_exp {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i))
    (hgrowth : ∀ i, ∃ C : ℝ, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∃ C : ℝ, serreWronskian k f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  unfold serreWronskian
  simp_rw [Matrix.det_apply', serreWronskianMatrix_apply]
  apply HolomorphicWeakVectorForm.finset_sum_isBigO_exp Finset.univ
  intro (σ : Equiv.Perm (Fin s)) _
  obtain ⟨C, hC⟩ := finset_prod_isBigO_exp Finset.univ
    (fun (i : Fin s) τ ↦ serreDerivativeChain k i (f (σ i)) τ) fun i _ ↦ by
      obtain ⟨C, hC⟩ := hgrowth (σ i)
      exact serreDerivativeChain_isBigO_exp (hf (σ i)) hC k i
  refine ⟨C, ?_⟩
  simpa only [Finset.prod_const_one, one_mul] using
    hC.const_mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- A common exponential rate for the scalar family gives the sharp sum-of-columns rate for its
actual Serre Wronskian. -/
theorem serreWronskian_isBigO_exp_same {s : ℕ} (f : Fin s → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (C : ℝ)
    (hgrowth : ∀ i, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    serreWronskian k f =O[atImInfty]
      fun τ ↦ Real.exp (((s : ℝ) * C) * τ.im) := by
  classical
  unfold serreWronskian
  simp_rw [Matrix.det_apply', serreWronskianMatrix_apply]
  apply HolomorphicWeakVectorForm.finset_sum_isBigO_exp_same Finset.univ _ ((s : ℝ) * C)
  intro (σ : Equiv.Perm (Fin s)) _
  have hprod := finset_prod_isBigO_exp_same Finset.univ
    (fun (i : Fin s) τ ↦ serreDerivativeChain k i (f (σ i)) τ) C fun i _ ↦
      serreDerivativeChain_isBigO_exp_same (hf (σ i)) (hgrowth (σ i)) k i
  simpa only [Finset.card_fin, Finset.prod_const_one, one_mul] using
    hprod.const_mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)
/-- A constant change of scalar coordinate family multiplies the Serre Wronskian by its
determinant. -/
theorem serreWronskian_mulVec {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ)
    (f : Fin s → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) :
    serreWronskian k (fun i τ ↦ Matrix.mulVec A (fun j ↦ f j τ) i) =
      fun τ ↦ A.det * serreWronskian k f τ := by
  funext τ
  rw [serreWronskian, serreWronskian, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  have h := congrFun (serreDerivativeChain_mulVec A f hf k j i) τ
  simpa only [serreWronskianMatrix_apply, Matrix.mulVec, dotProduct] using h
/-- Nonvanishing of the Wronskian is independent of every compatible fixed invertible change of
scalar coordinates. -/
theorem serreWronskian_mulVec_ne_zero_iff {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ)
    (hA : A.det ≠ 0) (f : Fin s → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) :
    serreWronskian k (fun i τ ↦ Matrix.mulVec A (fun j ↦ f j τ) i) ≠ 0 ↔
      serreWronskian k f ≠ 0 := by
  rw [serreWronskian_mulVec A f hf k]
  constructor
  · intro h hzero
    apply h
    funext τ
    simp [hzero]
  · intro h hzero
    apply h
    funext τ
    have hτ := congrFun hzero τ
    simpa only [Pi.zero_apply] using (mul_eq_zero.mp hτ).resolve_left hA
/-- Determinant covariance of the Serre Wronskian under the actual restricted representation. -/
theorem scalarCoordinate_serreWronskian_covariant {d : ℕ}
    {data : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm data k) (γ : SL(2, ℤ)) :
    serreWronskian k (fun i ↦ F.scalarCoordinate i ∣[k] γ) =
      fun τ ↦ (F.determinantCharacter γ : ℂ) *
        serreWronskian k F.scalarCoordinate τ := by
  have hfamily : (fun i ↦ F.scalarCoordinate i ∣[k] γ) =
      fun i τ ↦ Matrix.mulVec (F.restrictedMatrix γ) (fun j ↦ F.scalarCoordinate j τ) i := by
    funext i
    exact F.scalarCoordinate_slash γ i
  rw [hfamily, serreWronskian_mulVec (F.restrictedMatrix γ) F.scalarCoordinate
    F.scalarCoordinate_mdifferentiable k, F.restrictedMatrix_det]
@[simp]
theorem ordinaryWronskian_zero (f : Fin 0 → ℍ → ℂ) : ordinaryWronskian f = 1 := by
  funext τ
  simp [ordinaryWronskian, Matrix.det_fin_zero]
@[simp]
theorem serreWronskian_zero (k : ℤ) (f : Fin 0 → ℍ → ℂ) :
    serreWronskian k f = 1 := by
  funext τ
  simp [serreWronskian, Matrix.det_fin_zero]
/-- In rank one both Wronskians are the original scalar function. -/
theorem wronskian_one (k : ℤ) (f : Fin 1 → ℍ → ℂ) :
    ordinaryWronskian f = f 0 ∧ serreWronskian k f = f 0 := by
  constructor <;> funext τ
  · rw [ordinaryWronskian, Matrix.det_fin_one]
    simp
  · rw [serreWronskian, Matrix.det_fin_one]
    simp
/-- Hence a nonzero rank-one family has a nonzero Serre Wronskian. -/
theorem serreWronskian_one_ne_zero (k : ℤ) (f : Fin 1 → ℍ → ℂ) (hf : f 0 ≠ 0) :
    serreWronskian k f ≠ 0 := by
  rw [(wronskian_one k f).2]
  exact hf
/-- The ordinary rank-two Wronskian in its familiar scalar form. -/
theorem ordinaryWronskian_two (f : Fin 2 → ℍ → ℂ) :
    ordinaryWronskian f = fun τ ↦
      f 0 τ * normalizedDerivOfComplex (f 1) τ -
        normalizedDerivOfComplex (f 0) τ * f 1 τ := by
  funext τ
  simp only [ordinaryWronskian, ordinaryWronskianMatrix, Matrix.det_fin_two]
  change f 0 τ * normalizedDerivativeIterate 1 (f 1) τ -
    normalizedDerivativeIterate 1 (f 0) τ * f 1 τ = _
  rw [normalizedDerivativeIterate_succ, normalizedDerivativeIterate_succ,
    normalizedDerivativeIterate_zero, normalizedDerivativeIterate_zero]

/-- Two linearly independent holomorphic functions on the upper half-plane have nonzero ordinary
Wronskian.  The proof is the analytic quotient argument on a zero-free ball, followed by the
identity principle on the connected upper half-plane. -/
theorem ordinaryWronskian_two_ne_zero (f : Fin 2 → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hli : LinearIndependent ℂ f) : ordinaryWronskian f ≠ 0 := by
  exact ordinaryWronskian_ne_zero f hf hli

/-- In rank two the correction term in the first Serre derivative is a common multiple of the
first determinant column, so it does not alter the Wronskian. -/
theorem serreWronskian_two_eq_ordinary (k : ℤ) (f : Fin 2 → ℍ → ℂ) :
    serreWronskian k f = ordinaryWronskian f := by
  funext τ
  simp only [serreWronskian, ordinaryWronskian, serreWronskianMatrix,
    ordinaryWronskianMatrix, Matrix.det_fin_two]
  change f 0 τ * serreDerivativeChain k 1 (f 1) τ -
      serreDerivativeChain k 1 (f 0) τ * f 1 τ =
    f 0 τ * normalizedDerivativeIterate 1 (f 1) τ -
      normalizedDerivativeIterate 1 (f 0) τ * f 1 τ
  simp only [serreDerivativeChain_succ, serreDerivativeChain_zero,
    normalizedDerivativeIterate_succ, normalizedDerivativeIterate_zero]
  rw [serreDerivative_eq, serreDerivative_eq]
  ring

/-- A linearly independent holomorphic rank-two family has nonzero Serre Wronskian. -/
theorem serreWronskian_two_ne_zero (k : ℤ) (f : Fin 2 → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (hli : LinearIndependent ℂ f) : serreWronskian k f ≠ 0 := by
  rw [serreWronskian_two_eq_ordinary]
  exact ordinaryWronskian_two_ne_zero f hf hli
/-- The total weight of an `s × s` changing-weight Wronskian. -/
def wronskianWeight (s : ℕ) (k : ℤ) : ℤ :=
  (s : ℤ) * k + (s : ℤ) * ((s : ℤ) - 1)
theorem wronskianWeight_eq (s : ℕ) (k : ℤ) :
    wronskianWeight s k = (s : ℤ) * (k + s - 1) := by
  simp [wronskianWeight]
  ring
/-- The column weights in the changing-weight Wronskian sum to its total weight. -/
theorem sum_serreDerivativeChain_weights (s : ℕ) (k : ℤ) :
    ∑ j : Fin s, (k + 2 * (j : ℕ) : ℤ) = wronskianWeight s k := by
  induction s with
  | zero => simp [wronskianWeight]
  | succ s ih =>
      rw [Fin.sum_univ_succ]
      have htail :
          (∑ j : Fin s, (k + 2 * (j.succ : ℕ) : ℤ)) =
            (∑ j : Fin s, (k + 2 * (j : ℕ) : ℤ)) + 2 * s := by
        simp_rw [show ∀ j : Fin s,
          (k + 2 * (j.succ : ℕ) : ℤ) = (k + 2 * (j : ℕ) : ℤ) + 2 by
            intro j
            norm_num [Fin.succ]
            ring]
        rw [Finset.sum_add_distrib]
        simp [mul_comm]
      rw [htail, ih]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, wronskianWeight]
      push_cast
      ring
/-- Product of the automorphy factors of all Wronskian columns. -/
theorem prod_zpow_neg_serreDerivativeChain_weights {s : ℕ} (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∏ j : Fin s, z ^ (-(k + 2 * (j : ℕ)) : ℤ) = z ^ (-wronskianWeight s k) := by
  classical
  have hprod (t : Finset (Fin s)) :
      ∏ j ∈ t, z ^ (-(k + 2 * (j : ℕ)) : ℤ) =
        z ^ (∑ j ∈ t, (-(k + 2 * (j : ℕ)) : ℤ)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ hz]
  rw [hprod Finset.univ]
  congr 1
  rw [Finset.sum_neg_distrib, sum_serreDerivativeChain_weights]
/-- The Serre Wronskian has the sum of its column weights. -/
theorem serreWronskian_slash {s : ℕ} (f : Fin s → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (γ : SL(2, ℤ)) :
    serreWronskian k (fun i ↦ f i ∣[k] γ) =
      serreWronskian k f ∣[wronskianWeight s k] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have hz : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hmat :
      serreWronskianMatrix k (fun i ↦ f i ∣[k] γ) τ =
        serreWronskianMatrix k f (γ • τ) *
          Matrix.diagonal (fun j : Fin s ↦
            denom γ τ ^ (-(k + 2 * (j : ℕ)) : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hij := congrFun (serreDerivativeChain_slash (hf i) k γ j) τ
    simpa only [serreWronskianMatrix_apply, ModularForm.SL_slash_apply] using hij.symm
  rw [serreWronskian, hmat, Matrix.det_mul, Matrix.det_diagonal,
    prod_zpow_neg_serreDerivativeChain_weights k hz, serreWronskian]
/-- The actual value-span Wronskian transforms by its determinant character. -/
theorem actual_serreWronskian_slash {d : ℕ} {data : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm data k) (γ : SL(2, ℤ)) :
    serreWronskian k F.scalarCoordinate ∣[wronskianWeight F.effectiveRank k] γ =
      fun τ ↦ (F.determinantCharacter γ : ℂ) *
        serreWronskian k F.scalarCoordinate τ := by
  calc
    serreWronskian k F.scalarCoordinate ∣[wronskianWeight F.effectiveRank k] γ =
        serreWronskian k (fun i ↦ F.scalarCoordinate i ∣[k] γ) :=
      (serreWronskian_slash F.scalarCoordinate F.scalarCoordinate_mdifferentiable k γ).symm
    _ = fun τ ↦ (F.determinantCharacter γ : ℂ) *
        serreWronskian k F.scalarCoordinate τ :=
      scalarCoordinate_serreWronskian_covariant F γ


end
end TauCetiRoadmap.ModularCovariantDifferentialEquations

