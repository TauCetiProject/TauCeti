/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NoncongruenceUniformCoefficientDetermination.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import Mathlib.Analysis.Complex.Liouville
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# Analytic estimates for uniform coefficient determination

This is the analytic stage of the endpoint attributed in the parent module to
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR 5007.
-/

public section

open Complex Derivative Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups
namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

open TauCeti (modularWronskian serreIter)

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
      rw [mul_assoc (2 * Real.pi * Complex.I), Complex.norm_exp_two_pi_mul_I_mul]
      congr 1
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        UpperHalfPlane.coe_im]
      ring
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

/-- Each cusp component has an exponential bound from its finite lower cutoff. -/
theorem cuspComponent_isBigO_exp (F : HolomorphicWeakVectorForm data k) (i : Fin d) :
    ∃ C : ℝ, (fun τ ↦ data.cuspBasis (F τ) i) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  let e := data.exponent i (data.lower i) - 1
  refine ⟨-2 * Real.pi * e, F.cuspComponent_isBigO_exp_of_coeff_exponent_gt i e ?_⟩
  intro n hn
  have hlow : (data.lower i : ℝ) ≤ n := by exact_mod_cast F.lower_le_of_coeff_ne_zero hn
  simp only [e, NormalizedCuspData.exponent]
  linarith

/-- If all actual component coefficients occur strictly above `C`, every value-span coordinate
decays with the common sharp rate `-2πC`. -/
theorem scalarCoordinate_isBigO_exp_of_coeff_exponent_gt
    (F : HolomorphicWeakVectorForm data k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C < data.exponent i n)
    (j : Fin F.effectiveRank) :
    F.scalarCoordinate j =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi * C) * τ.im) := by
  classical
  let L := (F.scalarCoordinateExtension j).comp data.cuspBasis.symm.toLinearMap
  let c : Fin d → ℂ := fun i ↦ L (fun t ↦ if i = t then 1 else 0)
  have hcoord (τ : ℍ) :
      F.scalarCoordinate j τ = ∑ i, c i * data.cuspBasis (F τ) i := by
    rw [F.scalarCoordinate_eq_extension]
    have h := L.pi_apply_eq_sum_univ (data.cuspBasis (F τ))
    simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, smul_eq_mul, mul_comm, c] using h
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ)
    (A := fun i τ ↦ c i * data.cuspBasis (F τ) i) fun i _ ↦
      (F.cuspComponent_isBigO_exp_of_coeff_exponent_gt i C (hcoeff i)).const_mul_left (c i)
  exact hsum.congr_left fun τ ↦ by simpa only [Finset.sum_apply] using (hcoord τ).symm

/-- Every actual value-span coordinate has an exponential cusp bound from the lower cutoffs of
the normally convergent component expansions. -/
theorem scalarCoordinate_isBigO_exp (F : HolomorphicWeakVectorForm data k)
    (j : Fin F.effectiveRank) :
    ∃ C : ℝ, F.scalarCoordinate j =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let B := ∑ i, |data.exponent i (data.lower i)|
  refine ⟨-2 * Real.pi * (-B - 1),
    F.scalarCoordinate_isBigO_exp_of_coeff_exponent_gt (-B - 1) ?_ j⟩
  intro i n hn
  have hlow : (data.lower i : ℝ) ≤ n := by exact_mod_cast F.lower_le_of_coeff_ne_zero hn
  have hB : |data.exponent i (data.lower i)| ≤ B :=
    Finset.single_le_sum (fun t _ ↦ abs_nonneg (data.exponent t (data.lower t))) (Finset.mem_univ i)
  have he : -B ≤ data.exponent i (data.lower i) := by
    linarith [neg_abs_le (data.exponent i (data.lower i))]
  simp only [NormalizedCuspData.exponent] at he ⊢
  linarith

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

end HolomorphicWeakVectorForm

/-! ### Growth of Serre iterates and modular Wronskians -/

/-- Every iterated Serre derivative `TauCeti.serreIter k n f` of a holomorphic function keeps the
exponential cusp rate of `f`. -/
theorem serreIter_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∀ n, serreIter k n f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)
  | 0 => by simpa using hgrowth
  | n + 1 => by
      have hn := serreIter_isBigO_exp hf hgrowth k n
      have hderiv := HolomorphicWeakVectorForm.normalizedDerivOfComplex_isBigO_exp_same
        (TauCeti.mdifferentiable_serreIter hf k n) hn
      have hcorr : (fun τ ↦ ((k + 2 * n : ℤ) : ℂ) * 12⁻¹ *
          EisensteinSeries.E2 τ * serreIter k n f τ) =O[atImInfty]
          fun τ ↦ Real.exp (C * τ.im) := by
        simpa only [Function.const_apply, Pi.mul_apply, Pi.one_apply, one_mul] using
          Asymptotics.IsBigO.mul ((Filter.const_boundedAtFilter atImInfty
              (((k + 2 * n : ℤ) : ℂ) * 12⁻¹)).mul
            EisensteinSeries.isBoundedAtImInfty_E2) hn
      rw [TauCeti.serreIter_succ, serreDerivative_eq]
      exact hderiv.sub hcorr

/-- A common exponential rate `C` for a holomorphic family `f : Fin s → ℍ → ℂ` gives the rate
`s C` for its modular Wronskian, by the Leibniz expansion of the determinant. -/
theorem modularWronskian_isBigO_exp {s : ℕ} {f : Fin s → ℍ → ℂ}
    (hf : ∀ i, MDiff (f i)) {C : ℝ}
    (hgrowth : ∀ i, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    modularWronskian k f =O[atImInfty] fun τ ↦ Real.exp (((s : ℝ) * C) * τ.im) := by
  classical
  rw [funext (TauCeti.modularWronskian_apply k f)]
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  have hσ : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      (fun τ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin s, serreIter k i (f (σ i)) τ) =O[atImInfty]
        fun τ ↦ Real.exp (((s : ℝ) * C) * τ.im) := by
    intro σ _
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have hprod := Asymptotics.IsBigO.finsetProd (s := Finset.univ)
      (f := fun (i : Fin s) τ ↦ serreIter k i (f (σ i)) τ)
      (g := fun _ τ ↦ Real.exp (C * τ.im)) fun i _ ↦
        serreIter_isBigO_exp (hf (σ i)) (hgrowth (σ i)) k i
    refine hprod.trans (Asymptotics.isBigO_of_le _ fun τ ↦ le_of_eq ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
    ring_nf
  convert Asymptotics.IsBigO.sum hσ using 1
  funext τ
  simp only [Finset.sum_apply]

/-- An exponential cusp bound for each member of a holomorphic family gives one for its modular
Wronskian. -/
theorem exists_modularWronskian_isBigO_exp {s : ℕ} {f : Fin s → ℍ → ℂ}
    (hf : ∀ i, MDiff (f i))
    (hgrowth : ∀ i, ∃ C : ℝ, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∃ C : ℝ, modularWronskian k f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose C hC using hgrowth
  let C₀ : ℝ := ∑ i, |C i|
  have hle (i : Fin s) : C i ≤ C₀ := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))
  exact ⟨_, modularWronskian_isBigO_exp hf
    (fun i ↦ TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (hle i) (hC i)) k⟩

/-- The modular Wronskian of the actual value-span coordinates has weight `s (k + s - 1)`, where
`s` is the effective rank, and transforms by the determinant character. -/
theorem modularWronskian_scalarCoordinate_slash {d : ℕ} {data : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm data k) (γ : SL(2, ℤ)) :
    modularWronskian k F.scalarCoordinate ∣[(F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)] γ =
      fun τ ↦ (F.determinantCharacter γ : ℂ) * modularWronskian k F.scalarCoordinate τ := by
  rw [TauCeti.modularWronskian_slash F.scalarCoordinate_mdifferentiable
    (A := F.restrictedMatrix γ) fun i ↦ ?_, F.restrictedMatrix_det]
  rw [F.scalarCoordinate_slash γ i]
  funext τ
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

end
end TauCetiRoadmap.ModularCovariantDifferentialEquations

