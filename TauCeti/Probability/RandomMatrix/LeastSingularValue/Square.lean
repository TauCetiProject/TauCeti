/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Probability.RandomMatrix.LeastSingularValue.Basic
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp
import TauCeti.Probability.RandomMatrix.ColumnDistance.LCD
import TauCeti.Probability.RandomMatrix.LeastSingularValue.SmallDimensions

/-!
# The least singular value of a square sub-Gaussian matrix

Arithmetic anti-concentration for a unit normal to the other columns bounds the probability
that a column is close to their span. Averaging these bounds in the least-singular-value
reduction gives the lower tail on the scale `1 / √n`.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), Theorem 1.2 and §5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Real TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
  {P : Measure Ω} {A : Ω → Matrix n n ℝ}

private theorem exists_measureReal_singularValues_card_sub_one_lt_le_mul_exp (K : ℝ≥0) :
    ∃ B D a : ℝ, 0 < B ∧ 0 < D ∧ 0 < a ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ} {ν : n → Measure ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        (∀ i j, 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P) →
        (∀ i j, HasLaw (fun ω ↦ A ω i j) (ν j) P) →
        2 ≤ Fintype.card n → ∀ {t : ℝ}, 0 ≤ t →
        P.real {ω | (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1) <
          t / √(Fintype.card n)} ≤ B * t + D * exp (-a * Fintype.card n) := by
  obtain ⟨B, D, a, _, hD, ha, hcol⟩ := exists_measureReal_infDist_col_span_lt_le K
  obtain ⟨ρ, hρ, _, a', C, ha', hC, hreduce⟩ :=
    TauCeti.Probability.exists_measureReal_singularValues_card_sub_one_lt_le K
  let b := min a a'
  refine ⟨max 4 (C * B / ρ), 4 + C * D, b, by positivity, by positivity, lt_min ha ha', ?_⟩
  intro Ω n _ _ _ P A ν hind hA hvar hlaw hn t ht
  have := hind.isProbabilityMeasure
  have hρ' : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hdimNat : 1 ≤ Fintype.card n := by omega
  have hdim' : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hdimNat
  have hdim : (0 : ℝ) < Fintype.card n := zero_lt_one.trans_le hdim'
  have hs := sqrt_pos.2 hdim
  by_cases hcut : t / √(Fintype.card n) ≤ √(Fintype.card n) / 4
  · have hscale : (ρ : ℝ) / √(Fintype.card n) * (t / ρ) = t / √(Fintype.card n) := by
      field_simp
    have h := hreduce hind hA hvar le_rfl (ε := t / ρ) (hscale.symm ▸ hcut)
    rw [hscale] at h
    refine h.trans ?_
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      hcol hind hA hvar hlaw i (div_nonneg ht hρ'.le))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have havg := (div_le_div_of_nonneg_right hsum hdim.le).trans_eq
      (mul_div_cancel_left₀ _ hdim.ne')
    have hexp (x : ℝ) (hx : b ≤ x) : exp (-x * Fintype.card n) ≤
        exp (-b * Fintype.card n) := by gcongr
    calc
      _ ≤ 4 * exp (-b * Fintype.card n) +
          C * (B * (t / ρ) + D * exp (-b * Fintype.card n)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hexp a' (min_le_right _ _)) (by norm_num))
          (mul_le_mul_of_nonneg_left (havg.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hexp a (min_le_left _ _)) hD.le))) hC.le)
      _ = (C * B / ρ) * t + (4 + C * D) * exp (-b * Fintype.card n) := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) ht) _
  · have hlarge := (lt_div_iff₀ hs).1 (lt_of_not_ge hcut)
    have hsq := sq_sqrt hdim.le
    have ht' : 1 ≤ 4 * t := by nlinarith
    exact measureReal_le_one.trans (ht'.trans ((mul_le_mul_of_nonneg_right
      (le_max_left _ _) ht).trans (le_add_of_nonneg_right (by positivity))))

private theorem measureReal_singularValues_card_sub_one_le_le_of_measureReal_ge
    [DecidableEq n] [IsProbabilityMeasure P] (hA : AEMeasurable A P)
    {u p t : ℝ} (hn : 0 < Fintype.card n) (ht : 0 ≤ t) (htu : t < u)
    (hgood : p ≤ P.real {ω | u ≤ (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1)}) :
    P.real {ω | (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1) ≤
      t / √(Fintype.card n)} ≤ 1 - p := by
  let s (ω : Ω) := (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1)
  have hs : AEMeasurable s P := by
    have hm := (LinearMap.continuous_minimalStretch.comp
      Matrix.continuous_toEuclideanCLM).measurable.comp_aemeasurable hA
    simpa only [s, Function.comp_def, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      LinearMap.minimalStretch_def, finrank_euclideanSpace] using hm
  have hm : NullMeasurableSet {ω | u ≤ s ω} P := nullMeasurableSet_le aemeasurable_const hs
  have hcompl := measureReal_compl₀ hm
  rw [probReal_univ] at hcompl
  have hrest : P.real {ω | u ≤ s ω}ᶜ ≤ 1 - p := by
    rw [hcompl]
    exact sub_le_sub_left hgood _
  have hone : 1 ≤ √(Fintype.card n : ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hn)
  refine (measureReal_mono (s₂ := {ω | u ≤ s ω}ᶜ) fun ω hω ↦ ?_).trans hrest
  exact not_le.mpr ((mem_ofPred.mp hω).trans_lt ((div_le_self ht hone).trans_lt htu))

/-- **Rudelson–Vershynin least-singular-value bound.** For independent real sub-Gaussian
entries with common upper variance proxy and second moments at least one, assume the entries
within each column have a common law. The probability that the least singular value of the
unnormalized square matrix is at most `t / √n` is bounded by `C * t + c ^ n`, where
`C > 0` and `0 < c < 1` depend only on the proxy. -/
theorem exists_measureReal_singularValues_card_sub_one_le_le (K : ℝ≥0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ} {ν : n → Measure ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        (∀ i j, 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P) →
        (∀ i j, HasLaw (fun ω ↦ A ω i j) (ν j) P) →
        ∀ {t : ℝ}, 0 ≤ t →
        P.real {ω | (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1) ≤
          t / √(Fintype.card n)} ≤ C * t + c ^ Fintype.card n := by
  obtain ⟨B, D, a, hB, _, ha, hlarge⟩ :=
    exists_measureReal_singularValues_card_sub_one_lt_le_mul_exp K
  let N := ⌈2 * log D / a⌉₊ + 2
  have hN : 2 ≤ N := by dsimp [N]; omega
  obtain ⟨u, p, hu, hp, _, hsmall⟩ :=
    exists_le_measureReal_singularValues_card_sub_one_ge_of_card_le K N
  let C := max B u⁻¹
  let c := max (exp (-(a / 2))) (1 - p / (N + 1))
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  have hc : 0 < c := (exp_pos _).trans_le (le_max_left _ _)
  refine ⟨C, c, hC, hc, max_lt (exp_lt_one_iff.mpr (by linarith))
    (sub_lt_self _ (div_pos hp (by positivity))), ?_⟩
  intro Ω n _ _ _ P A ν hind hA hvar hlaw t ht
  have := hind.isProbabilityMeasure
  let d := Fintype.card n
  by_cases hd : Fintype.card n = 0
  · exact measureReal_le_one.trans (by
      rw [hd, pow_zero]
      exact le_add_of_nonneg_left (mul_nonneg hC.le ht))
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  have hs : 0 < √(d : ℝ) := sqrt_pos.2 (by positivity)
  by_cases hcut : N ≤ d
  · have hceil : ⌈2 * log D / a⌉₊ ≤ d := by omega
    have hdecay : D * exp (-a * d) ≤ c ^ d :=
      mul_exp_neg_mul_le_pow_of_ceil_le ha hceil (le_max_left _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hshift : t < t + ε / C := lt_add_of_pos_right _ (div_pos hε hC)
    refine (measureReal_mono (fun ω hω ↦ (mem_ofPred.mp hω).trans_lt
      ((div_lt_div_iff_of_pos_right hs).2 hshift))).trans
      ((hlarge hind hA hvar hlaw (hN.trans hcut) (ht.trans hshift.le)).trans ?_)
    have hcoef := mul_le_mul_of_nonneg_right (le_max_left B u⁻¹) (ht.trans hshift.le)
    have hlinear : C * (t + ε / C) = C * t + ε := by field_simp
    have hsum := add_le_add hcoef hdecay
    rw [hlinear] at hsum
    linarith
  · by_cases htu : u ≤ t
    · have hCu := mul_le_mul_of_nonneg_right (le_max_right B u⁻¹) ht
      have hunit : 1 ≤ u⁻¹ * t := by rwa [inv_mul_eq_div, le_div_iff₀ hu, one_mul]
      exact measureReal_le_one.trans (hunit.trans
        (hCu.trans (le_add_of_nonneg_right (pow_nonneg hc.le _))))
    have hdN : d ≤ N := (le_of_not_ge hcut)
    have hmeas : AEMeasurable A P := .of_eval fun i ↦ .of_eval fun j ↦ (hA i j).aemeasurable
    have hrest := measureReal_singularValues_card_sub_one_le_le_of_measureReal_ge hmeas hd' ht
      (lt_of_not_ge htu) (hsmall hind hA hvar hd' hdN)
    have hpower : 1 - p ≤ c ^ d :=
      TauCeti.one_sub_le_pow_of_le hp.le (hdN.trans (Nat.le_succ N))
        ((neg_nonpos.mpr zero_le_one).trans hc.le) (le_max_right _ _)
    exact hrest.trans (hpower.trans (le_add_of_nonneg_left (mul_nonneg hC.le ht)))

end ProbabilityTheory.iIndepFun
