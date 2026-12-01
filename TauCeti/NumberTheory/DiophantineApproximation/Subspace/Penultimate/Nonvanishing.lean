/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Auxiliary
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma
public import TauCeti.NumberTheory.Height.Subspace.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Hyperplane
import TauCeti.NumberTheory.Height.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

/-!
# A nonvanishing derivative at a grid point of a chain of hyperplanes

Let `K` be a number field, `F` a finite set of linear forms on `ι → K` and `m ≥ 1` a number of
blocks. Take `η > 0` with `4 log (2 #F) < card ι (card ι + 1) η² m`, so that Siegel's lemma gives
the multihomogeneous auxiliary polynomial `P` of multidegree `d`, whose derivatives of weighted
order at most `m η` have coefficients, in the coordinates given by any invertible matrix with rows
in `F`, concentrated in the band `|∑ h, J (h, i) / d h - m / card ι| ≤ 2 m (card ι - 1) η`.
Take `0 < σ ≤ 1 / 2` with `4 σ ^ (1 / 2 ^ (m - 1)) < η`.

`TauCeti.NumberField.exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero` states that there
are constants `C₃`, `C` and `D₀` such that the following holds for every multidegree `d` with
`D₀ ≤ d h` and `d (h + 1) ≤ σ d h`, and every family of hyperplanes `V h` of `ι → K`, spanned by
vectors `y h a`, with `C ∑ h', d h' ≤ d h · h(V h)`. Some derivative `R` of `P` has its
coefficients in that band and height at most `C₃ ∑ h, d h`, and it does not vanish at a point
`(∑ a, z h a • y h a)_h` with integers `|z h a| ≤ 2 card τ / η + 1`.

This is the half of the penultimate-minimum theorem that does not look at absolute values: a
chain of hyperplanes of large height carries such a point, and the product formula then bounds
`R` at that point (Bombieri–Gubler, Theorem 7.5.13, Steps IV–VI; Evertse 1996, §7).

The proof combines four results. Siegel's lemma gives `P`
(`MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero`). The
generalized Roth lemma bounds its index along normal vectors of the `V h` by
`2 m σ ^ (1 / 2 ^ (m - 1)) < m η / 2` (`MvPolynomial.formIndex_le_of_degree_ratio`), the height of
a hyperplane being that of a normal vector
(`Submodule.relativeSubspaceLogHeight_eq_logHeight_of_forall_dotProduct_eq_zero`). A derivative of
that order then survives on `∏ h, V h`
(`MvPolynomial.exists_aeval_blockLinearForm_hasseDeriv_ne_zero_of_formIndex_ne_top`), and Evertse's
grid lemma moves it to an integer point at the cost of weighted order `m card τ / B < m η / 2`
(`MvPolynomial.IsMultiHomogeneous.exists_int_eval_hasseDeriv_ne_zero_of_blockLinearForm_le`).

## Main results

* `TauCeti.NumberField.exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero`: the nonvanishing
  derivative at a grid point of a chain of hyperplanes.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.5.13, Steps IV–VI.
* J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compos. Math. **101**
  (1996), §7.
-/

public section

open Finset Height Module MvPolynomial Submodule
open scoped ENNReal

namespace TauCeti.NumberField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- A weighted order computed in `ℝ≥0∞` and bounded by a real number is bounded in `ℝ`. -/
private theorem sum_div_le_of_ofReal {κ : Type*} [Fintype κ] {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {I : κ × ι →₀ ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∑ h, (∑ i, I (h, i) : ℝ≥0∞) / d h ≤ ENNReal.ofReal θ) :
    ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ θ := by
  rw [← ENNReal.ofReal_le_ofReal_iff hθ]
  refine le_of_eq_of_le ?_ h
  rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd h)), ENNReal.ofReal_natCast,
    ← Nat.cast_sum, ENNReal.ofReal_natCast, Nat.cast_sum]

/-- The open interval of Siegel's lemma lies in the symmetric band of half-width
`2 m (card ι - 1) η`. -/
private theorem abs_sub_le_of_mem_Ioo [Nontrivial ι] {x μ m η : ℝ} (hm : 0 ≤ m) (hη : 0 ≤ η)
    (hx : x ∈ Set.Ioo (μ - 2 * m * η) (μ + 2 * m * (Fintype.card ι - 1) * η)) :
    |x - μ| ≤ 2 * m * (Fintype.card ι - 1) * η := by
  have h1 : (1 : ℝ) ≤ Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  have h2 : 2 * m * η ≤ 2 * m * (Fintype.card ι - 1) * η := by
    nlinarith [mul_nonneg hm hη]
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- The grid radius `B = 2 c / η + 1` makes the increment `c / B` of the weighted order at most
`η / 2`. -/
private theorem div_two_mul_div_add_one_le {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    c / (2 * c / η + 1) ≤ η / 2 := by
  have h : η / 2 * (2 * c / η + 1) = c + η / 2 := by field_simp
  rw [div_le_iff₀ (by positivity), h]
  linarith

/-- If the span of `y` is cut out by `x ⬝ᵥ a = 0`, then every vector `v` with `∑ i, a i v i = 0` is
a combination of the `y b`. -/
private theorem exists_eq_sum_of_dotProduct_eq_zero {τ : Type*} [Fintype τ] {y : τ → ι → K}
    {a : ι → K} (hya : ∀ x, x ∈ span K (Set.range y) ↔ x ⬝ᵥ a = 0) {v : ι → K}
    (hv : ∑ i, a i * v i = 0) : ∃ c : τ → K, ∀ i, v i = ∑ b, y b i * c b := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp
    ((hya v).mpr (by rwa [dotProduct_comm]))
  refine ⟨c, fun i ↦ ?_⟩
  rw [← hc, Finset.sum_apply]
  exact sum_congr rfl fun b _ ↦ by simp [mul_comm]

/-- The Roth step for a chain of hyperplanes: a multihomogeneous `P` of height at most
`C₂ ∑ h, d h` has a derivative of weighted order at most `2 m σ ^ (1 / 2 ^ (m - 1))` that does not
vanish on the product of the hyperplanes spanned by the `y h`, provided these have large height. -/
private theorem exists_sum_div_le_aeval_hasseDeriv_ne_zero [NumberField K] [LinearOrder ι]
    [Nontrivial ι] {m : ℕ} [NeZero m] {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {σ : ℝ} (hσ₀ : 0 < σ)
    (hσ : σ ≤ 1 / 2) (hratio : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h)
    {P : MvPolynomial (Fin m × ι) K} (hP0 : P ≠ 0) (hPhom : IsMultiHomogeneous d P) {C₂ : ℝ}
    (hPlog : P.logHeight ≤ C₂ * ∑ h, (d h : ℝ)) {τ : Type*} [Fintype τ] {y : Fin m → τ → ι → K}
    (hy : ∀ h, finrank K (span K (Set.range (y h))) + 1 = Fintype.card ι)
    (hV : ∀ h, (Fintype.card ι - 1) * σ⁻¹ * (C₂ + 4 * m * finrank ℚ K) * ∑ h', (d h' : ℝ) ≤
      d h * relativeSubspaceLogHeight (span K (Set.range (y h)))) :
    ∃ I : Fin m × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ 2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ∧
      aeval (blockLinearForm fun h i a ↦ y h a i) (hasseDeriv I P) ≠ 0 := by
  -- Normal vectors of the hyperplanes, whose heights are those of the hyperplanes.
  have hn (h : Fin m) :
      ∃ a : ι → K, a ≠ 0 ∧ ∀ x, x ∈ span K (Set.range (y h)) ↔ x ⬝ᵥ a = 0 := by
    obtain ⟨a, ha, hiff, -⟩ := exists_ne_zero_mem_iff_dotProduct_eq_zero_and_plucker_omitOne (hy h)
    exact ⟨a, ha, hiff⟩
  choose M hM0 hMV using hn
  -- The generalized Roth lemma bounds the index of `P` along the normal vectors.
  have hidx : formIndex d M P ≤ ENNReal.ofReal (2 * m * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := by
    refine formIndex_le_of_degree_ratio hP0 hPhom (fun _ ↦ le_rfl) hd hσ₀ hσ hratio fun h ↦ ?_
    rw [← relativeSubspaceLogHeight_eq_logHeight_of_forall_dotProduct_eq_zero (hy h) (hM0 h)
      fun x hx ↦ (hMV h x).mp hx]
    refine le_trans ?_ (hV h)
    have hc : 0 ≤ (Fintype.card ι - 1 : ℝ) * σ⁻¹ := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      exact mul_nonneg (by linarith) (inv_nonneg.mpr hσ₀.le)
    have hd0 : (d 0 : ℝ) ≤ ∑ h', (d h' : ℝ) :=
      single_le_sum (f := fun h' ↦ (d h' : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ 0)
    have hK : (0 : ℝ) ≤ 4 * m * finrank ℚ K := by positivity
    calc (Fintype.card ι - 1 : ℝ) * σ⁻¹ * (P.logHeight + 4 * m * d 0 * finrank ℚ K)
        ≤ (Fintype.card ι - 1 : ℝ) * σ⁻¹ * ((C₂ + 4 * m * finrank ℚ K) * ∑ h', (d h' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          nlinarith
      _ = _ := by ring
  -- A derivative of that order does not vanish on the product of the hyperplanes.
  obtain ⟨I, hIeq, hIne⟩ := exists_aeval_blockLinearForm_hasseDeriv_ne_zero_of_formIndex_ne_top
    (B := fun h i a ↦ y h a i) hM0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hidx)
    fun h _ hv ↦ exists_eq_sum_of_dotProduct_eq_zero (hMV h) hv
  exact ⟨I, sum_div_le_of_ofReal hd (by positivity) (hIeq.trans_le hidx), hIne⟩

/-- **A nonvanishing derivative at a grid point of a chain of hyperplanes** (Bombieri–Gubler,
Theorem 7.5.13, Steps IV–VI). Let `F` be a finite set of linear forms on `ι → K` and `m ≥ 1`, with
`4 log (2 #F) < card ι (card ι + 1) η² m` and `0 < σ ≤ 1 / 2`, `4 σ ^ (1 / 2 ^ (m - 1)) < η`.
There are `C₃`, `C` and `D₀ > 0` such that for every multidegree `d` with `D₀ ≤ d h` and
`d (h + 1) ≤ σ d h`, and all vectors `y h a` spanning hyperplanes `V h` with
`C ∑ h', d h' ≤ d h · h(V h)`, there are a multihomogeneous `R` of multidegree at most `d`, with
`log H(R) ≤ C₃ ∑ h, d h`, and integers `|z h a| ≤ 2 card τ / η + 1`, such that `R` does not vanish
at the point `(∑ a, z h a • y h a)_h`. For every invertible matrix `A` with rows in `F`, the
coefficients of `R` in the coordinates `A` are supported in the band
`|∑ h, J (h, i) / d h - m / card ι| ≤ 2 m (card ι - 1) η`. -/
theorem exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero [NumberField K] [LinearOrder ι]
    [Nontrivial ι] {m : ℕ} [NeZero m] (F : Finset (ι → K)) {η : ℝ}
    (hm : 4 * Real.log (2 * #F) < Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * m)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) < η)
    {τ : Type*} [Fintype τ] :
    ∃ C₃ C : ℝ, ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ d : Fin m → ℕ, (∀ h, D₀ ≤ d h) →
      (∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h) →
      ∀ y : Fin m → τ → ι → K,
      (∀ h, finrank K (span K (Set.range (y h))) + 1 = Fintype.card ι) →
      (∀ h, C * ∑ h', (d h' : ℝ) ≤
        d h * relativeSubspaceLogHeight (span K (Set.range (y h)))) →
      ∃ (R : MvPolynomial (Fin m × ι) K) (d' : Fin m → ℕ) (z : Fin m → τ → ℤ),
        IsMultiHomogeneous d' R ∧ (∀ h, d' h ≤ d h) ∧ R.logHeight ≤ C₃ * ∑ h, (d h : ℝ) ∧
        (∀ A : Matrix ι ι K, IsUnit A.det → (∀ i, A i ∈ F) →
          ∀ J ∈ (blockSubst A⁻¹ R).support, ∀ i,
            |∑ h, (J (h, i) : ℝ) / d h - m / Fintype.card ι| ≤
              2 * m * (Fintype.card ι - 1) * η) ∧
        (∀ h a, ((z h a).natAbs : ℝ) ≤ 2 * Fintype.card τ / η + 1) ∧
        eval (fun p ↦ ∑ a, (z p.1 a : K) * y p.1 a p.2) R ≠ 0 := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hση
  obtain ⟨C₂, C₃, D₀, -, -, hD₀, hP⟩ :=
    exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero (κ := Fin m) F
      (η := η) (by simpa using hm)
  refine ⟨C₂ + totalWeight K * Real.log 2,
    (Fintype.card ι - 1) * σ⁻¹ * (C₂ + 4 * m * finrank ℚ K), D₀, hD₀,
    fun d hd hratio y hy hV ↦ ?_⟩
  have hd₀ (h : Fin m) : 0 < d h := hD₀.trans_le (hd h)
  obtain ⟨P, hP0, hPhom, hPlog, hband, -⟩ := hP d hd
  -- Siegel's polynomial has a derivative of small order surviving on the hyperplanes.
  obtain ⟨I, hIθ, hIne⟩ :=
    exists_sum_div_le_aeval_hasseDeriv_ne_zero hd₀ hσ₀ hσ hratio hP0 hPhom hPlog hy hV
  have hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / d h < m * η / 2 := hIθ.trans_lt (by nlinarith)
  -- Evertse's grid lemma moves the nonvanishing to an integer point.
  have hb (h : Fin m) : ∃ a, y h a ≠ 0 := by
    by_contra! h0
    have := hy h
    rw [span_eq_bot.mpr (by rintro _ ⟨a, rfl⟩; exact h0 a), finrank_bot] at this
    have : 1 < Fintype.card ι := Fintype.one_lt_card
    omega
  have hB : (1 : ℝ) ≤ 2 * Fintype.card τ / η + 1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨z, j, hz, -, hj, hne⟩ :=
    hPhom.exists_int_eval_hasseDeriv_ne_zero_of_blockLinearForm_le (S := ℝ) hd₀ hb hB hI hIne
  have hj' : ∑ h, (∑ i, (j (h, i) : ℝ)) / d h ≤ m * η := by
    have : (m : ℝ) * Fintype.card τ / (2 * Fintype.card τ / η + 1) ≤ m * (η / 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_two_mul_div_add_one_le (Nat.cast_nonneg _) hη) hm0.le
    simp only [Fintype.card_fin] at hj
    linarith
  refine ⟨hasseDeriv j P, fun h ↦ d h - ∑ i, j (h, i), z, hPhom.hasseDeriv j,
    fun h ↦ Nat.sub_le _ _, ?_, fun A hA hAF J hJ i ↦ ?_, hz, hne⟩
  · -- A derivative multiplies the height by at most `2 ^ ∑ h, d h` at each archimedean place.
    have hdeg : ((P.totalDegree : ℕ) : ℝ) ≤ ∑ h, (d h : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hPhom.isHomogeneous.totalDegree_le
    have := logHeight_hasseDeriv_le j P
    have : (totalWeight K : ℝ) * (P.totalDegree * Real.log 2) ≤
        totalWeight K * Real.log 2 * ∑ h, (d h : ℝ) := by
      rw [mul_comm (P.totalDegree : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hdeg (by positivity)
    linarith
  · -- Outside the band the coefficients vanish, by Siegel's lemma.
    by_contra hJi
    refine mem_support_iff.mp hJ (hband A hA hAF j (by simpa using hj') J ⟨i, fun hx ↦ hJi ?_⟩)
    exact abs_sub_le_of_mem_Ioo hm0.le hη.le (by simpa using hx)

end TauCeti.NumberField
