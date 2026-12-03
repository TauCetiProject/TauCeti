/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.LeastSingularValue.Square
public import TauCeti.Probability.Distributions.Gaussian.SmallBall
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Examples: least singular values in small cases

Checks for the Rudelson–Vershynin least-singular-value bound
`TauCeti.Probability.exists_measureReal_singularValues_card_sub_one_le_le`.

* For `N = 1` the least singular value is `|ξ|`. For a standard Gaussian `ξ` the probability
  `ℙ(|ξ| ≤ ε)` is at most `√(2/π) ε`, and its ratio to `ε` tends to `√(2/π)` as `ε → 0`, so the
  term linear in `ε` cannot be improved.
* A `2 × 2` matrix with independent Rademacher entries is singular with probability `1/2`, which
  is consistent with the term `c ^ N` at `ε = 0`.
* Scaling the matrix by `1/√N` scales the least singular value by `1/√N`, so the threshold
  `ε/√N` for `X` is the threshold `ε/N` for `X/√N`.
* Independent Gaussian entries whose column `j` has law `N(0, 1 + (j mod 2))` satisfy the
  hypotheses of the theorem with variance proxy `2`, although columns `0` and `1` have different
  laws.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), Theorem 1.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set Filter Topology TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LeastSingularValue

/-! ### One-dimensional matrices -/

/-- The least singular value of a `1 × 1` matrix is the norm of its entry. -/
theorem singularValues_zero_fin_one {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 1) (Fin 1) 𝕜) :
    (toEuclideanLin A).singularValues 0 = ‖A 0 0‖ := by
  have hx : ‖EuclideanSpace.single (0 : Fin 1) (1 : 𝕜)‖ = 1 := by simp
  rw [LinearMap.singularValues_eq_single_of_finrank_eq_one _ (by simp) hx,
    Finsupp.single_eq_same]
  simp [EuclideanSpace.norm_eq]

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin 1) (Fin 1) ℝ}
  (hA : HasLaw (fun ω ↦ A ω 0 0) (gaussianReal 0 1) P)

include hA

/-- For `N = 1` with a standard Gaussian entry `ξ`, the least singular value is at most `ε`
exactly when `|ξ| ≤ ε`. -/
theorem measureReal_singularValues_zero_le_eq (ε : ℝ) :
    P.real {ω | (toEuclideanLin (A ω)).singularValues 0 ≤ ε} =
      (gaussianReal 0 1).real (Icc (-ε) ε) := by
  have hset : {ω | (toEuclideanLin (A ω)).singularValues 0 ≤ ε} =
      {ω | A ω 0 0 ∈ Icc (-ε) ε} := by
    ext ω
    simp [singularValues_zero_fin_one, Real.norm_eq_abs, abs_le]
  rw [hset]
  exact hA.measureReal_eq (p := (· ∈ Icc (-ε) ε)) measurableSet_Icc

-- With a standard Gaussian entry, `ℙ(s_min ≤ ε) ≤ √(2/π) ε`.
example {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (toEuclideanLin (A ω)).singularValues 0 ≤ ε} ≤ √(2 / π) * ε := by
  rw [measureReal_singularValues_zero_le_eq hA, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (gaussianReal_zero_one_Icc_neg_le ε)

-- The bound is sharp as `ε → 0`: `ℙ(s_min ≤ ε) / ε → √(2/π)`.
example : Tendsto (fun ε ↦ P.real {ω | (toEuclideanLin (A ω)).singularValues 0 ≤ ε} / ε)
    (𝓝[>] 0) (𝓝 √(2 / π)) := by
  simp_rw [measureReal_singularValues_zero_le_eq hA]
  have hpdf : Tendsto (fun ε ↦ 2 * gaussianPDFReal 0 1 ε) (𝓝[>] 0) (𝓝 √(2 / π)) := by
    have hc : Continuous fun ε ↦ 2 * gaussianPDFReal 0 1 ε := by
      simp only [gaussianPDFReal_def]
      fun_prop
    have h0 : 2 * gaussianPDFReal 0 1 0 = √(2 / π) := by
      have harg : (2 : ℝ) / π = 2 ^ 2 / (2 * π) := by
        field_simp
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
      simp [div_eq_mul_inv]
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpdf tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [le_div_iff₀ hε, measureReal_def]
    have h := ofReal_mul_le_gaussianReal_Icc 0 0 1 ε
    simp only [sub_zero, abs_zero, zero_add, zero_sub] at h
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))] at h'
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [div_le_iff₀ hε, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (gaussianReal_zero_one_Icc_neg_le ε)

end Gaussian

/-! ### Rademacher entries -/

/-- An almost surely `±1`-valued variable `g` equals an independent Rademacher variable `d` with
probability `1/2`. -/
private theorem measureReal_eq_of_indepFun_of_hasLaw_rademacherMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g d : Ω → ℝ} (hind : IndepFun g d P)
    (hg : AEMeasurable g P) (hgpm : ∀ᵐ ω ∂P, g ω = 1 ∨ g ω = -1)
    (hd : HasLaw d rademacherMeasure P) :
    P.real {ω | g ω = d ω} = 1 / 2 := by
  have := hd.isProbabilityMeasure
  -- Split `{g = d}` along the common sign.
  have hsplit : {ω | g ω = d ω} =ᵐ[P]
      ((g ⁻¹' {1} ∩ d ⁻¹' {1}) ∪ (g ⁻¹' {-1} ∩ d ⁻¹' {-1}) : Set Ω) := by
    filter_upwards [hgpm, ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hd.map_eq]
      with ω hg' hd'
    rcases hg' with h₁ | h₁ <;> rcases hd' with h₂ | h₂ <;> simp [h₁, h₂] <;> norm_num
  have hmul (x : ℝ) :
      P.real (g ⁻¹' {x} ∩ d ⁻¹' {x}) = P.real (g ⁻¹' {x}) * P.real (d ⁻¹' {x}) := by
    simp only [measureReal_def]
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
      (measurableSet_singleton x), ENNReal.toReal_mul]
  have hhalf (x : ℝ) (hx : x = -1 ∨ x = 1) : P.real (d ⁻¹' {x}) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply₀ hd.aemeasurable
      (measurableSet_singleton x).nullMeasurableSet, hd.map_eq]
    simp [hx]
  -- The two sign events of `g` exhaust the probability space.
  have hsigns : P.real (g ⁻¹' {1}) + P.real (g ⁻¹' {-1}) = 1 := by
    have hunion : g ⁻¹' {1} ∪ g ⁻¹' {-1} =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hgpm] with ω hω
      simpa using hω
    rw [← measureReal_union₀ (hg.nullMeasurable (measurableSet_singleton _))
      (Disjoint.aedisjoint (by
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        norm_num [mem_preimage, mem_singleton_iff.mp h₁] at h₂)),
      measureReal_congr hunion, probReal_univ]
  rw [measureReal_congr hsplit, measureReal_union₀
      ((hg.nullMeasurable (measurableSet_singleton _)).inter
        (hd.aemeasurable.nullMeasurable (measurableSet_singleton _)))
      (Disjoint.aedisjoint (by
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        norm_num [mem_preimage, mem_singleton_iff.mp h₁.1] at h₂)),
    hmul, hmul, hhalf 1 (Or.inr rfl), hhalf (-1) (Or.inl rfl), ← add_mul, hsigns, one_mul]

-- A `2 × 2` matrix with independent Rademacher entries is singular with probability `1/2`:
-- `det = ad - bc` vanishes exactly when the sign `d` equals the independent sign `abc`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin 2) (Fin 2) ℝ}
    (hind : iIndepFun (fun ij : Fin 2 × Fin 2 ↦ fun ω ↦ A ω ij.1 ij.2) P)
    (hA : ∀ i j, HasLaw (fun ω ↦ A ω i j) rademacherMeasure P) :
    P.real {ω | (A ω).det = 0} = 1 / 2 := by
  have hmeas (ij : Fin 2 × Fin 2) : AEMeasurable (fun ω ↦ A ω ij.1 ij.2) P :=
    (hA ij.1 ij.2).aemeasurable
  let g : Ω → ℝ := fun ω ↦ A ω 0 0 * A ω 0 1 * A ω 1 0
  have hind' : IndepFun g (fun ω ↦ A ω 1 1) P := by
    have h := hind.indepFun_finsetProd_of_notMem₀ hmeas
      (s := {(0, 0), (0, 1), (1, 0)}) (i := (1, 1)) (by decide)
    convert h using 1
    ext ω
    simp [g, Finset.prod_apply, mul_assoc]
  have hpm (i j : Fin 2) : ∀ᵐ ω ∂P, A ω i j = 1 ∨ A ω i j = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hA i j).map_eq
  have hgpm : ∀ᵐ ω ∂P, g ω = 1 ∨ g ω = -1 := by
    filter_upwards [hpm 0 0, hpm 0 1, hpm 1 0] with ω h₀₀ h₀₁ h₁₀
    rcases h₀₀ with h₀₀ | h₀₀ <;> rcases h₀₁ with h₀₁ | h₀₁ <;> rcases h₁₀ with h₁₀ | h₁₀ <;>
      norm_num [g, h₀₀, h₀₁, h₁₀]
  -- On the event where all entries are signs, `ad = bc` exactly when `d = abc`.
  have hdet : {ω | (A ω).det = 0} =ᵐ[P] {ω | g ω = A ω 1 1} := by
    filter_upwards [hpm 0 0, hpm 0 1, hpm 1 0, hpm 1 1] with ω h₀₀ h₀₁ h₁₀ h₁₁
    rw [det_fin_two]
    rcases h₀₀ with h₀₀ | h₀₀ <;> rcases h₀₁ with h₀₁ | h₀₁ <;> rcases h₁₀ with h₁₀ | h₁₀ <;>
      rcases h₁₁ with h₁₁ | h₁₁ <;> norm_num [g, h₀₀, h₀₁, h₁₀, h₁₁]
  rw [measureReal_congr hdet]
  exact measureReal_eq_of_indepFun_of_hasLaw_rademacherMeasure hind'
    (((hmeas (0, 0)).mul (hmeas (0, 1))).mul (hmeas (1, 0))) hgpm (hA 1 1)

/-! ### Rescaling -/

-- `s_min(X / √N) = s_min(X) / √N`.
example {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) (i : ℕ) :
    (toEuclideanLin ((√(Fintype.card n))⁻¹ • X)).singularValues i =
      (toEuclideanLin X).singularValues i / √(Fintype.card n) := by
  rw [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, norm_inv,
    Real.norm_of_nonneg (sqrt_nonneg _), inv_mul_eq_div]

/-! ### Columns with different Gaussian laws -/

/-- The variance `1 + (j mod 2)` of column `j`. -/
def columnVariance {N : ℕ} (j : Fin N) : ℝ≥0 := 1 + ((j : ℕ) % 2 : ℕ)

/-- Every column variance is at least `1`, as the second-moment hypothesis requires. -/
theorem one_le_columnVariance {N : ℕ} (j : Fin N) : 1 ≤ columnVariance j := by
  simp [columnVariance]

/-- Every column variance is at most `2`, so `2` is a common variance proxy. -/
theorem columnVariance_le_two {N : ℕ} (j : Fin N) : columnVariance j ≤ 2 := by
  have h : (((j : ℕ) % 2 : ℕ) : ℝ≥0) ≤ 1 := by exact_mod_cast (by omega : (j : ℕ) % 2 ≤ 1)
  rw [columnVariance]
  exact (add_le_add_right h 1).trans_eq one_add_one_eq_two

-- Gaussian entries with column variances `1 + (j mod 2)` satisfy the Rudelson–Vershynin bound.
example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
      {A : Ω → Matrix (Fin N) (Fin N) ℝ},
      iIndepFun (fun ij : Fin N × Fin N ↦ fun ω ↦ A ω ij.1 ij.2) P →
      (∀ i j, HasLaw (fun ω ↦ A ω i j) (gaussianReal 0 (columnVariance j)) P) →
      ∀ {t : ℝ}, 0 ≤ t →
      P.real {ω | (toEuclideanLin (A ω)).singularValues (N - 1) ≤ t / √N} ≤ C * t + c ^ N := by
  obtain ⟨C, c, hC, hc, hc₁, h⟩ := exists_measureReal_singularValues_card_sub_one_le_le 2
  refine ⟨C, c, hC, hc, hc₁, fun {Ω _ P N A} hind hA {t} ht ↦ ?_⟩
  have hsub (i j : Fin N) : HasSubgaussianMGF (fun ω ↦ A ω i j) 2 P :=
    have h := (hA i j).hasSubgaussianMGF
    ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (exp_le_exp.2 (by
      gcongr
      exact_mod_cast columnVariance_le_two j))⟩
  have hsq (i j : Fin N) : 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P := by
    rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2),
      (hA i j).integral_comp (f := fun x ↦ x ^ 2) (by fun_prop)]
    have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 (columnVariance j))
      (X := fun x : ℝ ↦ x) aemeasurable_id' integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal] at hvar
    rw [← hvar]
    exact_mod_cast one_le_columnVariance j
  simpa using h hind hsub hsq (fun i j ↦ hA i j) ht

-- Columns `0` and `1` have different laws, so the entries are not identically distributed.
example :
    gaussianReal 0 (columnVariance (0 : Fin 2)) ≠ gaussianReal 0 (columnVariance (1 : Fin 2)) := by
  intro h
  have := congrArg (fun μ ↦ Var[id; μ]) h
  simp [variance_id_gaussianReal, columnVariance] at this

end TauCeti.Examples.LeastSingularValue
