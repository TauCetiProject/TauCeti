/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair

/-!
# Variance, Robertson–Schrödinger uncertainty, and canonical eigenvector exclusion

For symmetric complex linear operators `A, B : E →ₗ[ℂ] E` on a complex inner-product space `E`
(representing either bounded observables or unbounded observables restricted to a common invariant
domain `D(AB) ∩ D(BA)`), and a vector `ψ : E`, define:

- the expectation value `expectation A ψ = (⟪ψ, A ψ⟫_ℂ).re` (which is exact since `⟪ψ, A ψ⟫_ℂ`
  is real for symmetric `A`),
- the centered operator `centeredOp A ψ = A - (expectation A ψ : ℂ) • LinearMap.id`,
- the standard deviation `stddev A ψ = ‖centeredOp A ψ ψ‖`.

Using Mathlib's inner-product space API and Tau Ceti's `2 × 2` Gram determinant
(`TauCeti.rclike_det_gram_fin_two`), this file proves:

1. **Form inequality**: `|(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| ≤ stddev A ψ * stddev B ψ`.
2. **Commutator identity**: `⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ = 2 * I * Im ⟪(A-a)ψ, (B-b)ψ⟫_ℂ`
   for symmetric `A, B` and any `a, b : ℝ` (with `a = expectation A ψ`, `b = expectation B ψ`).
3. **Robertson–Schrödinger inequality** (for `‖ψ‖ = 1`):
   `((1 / 2) * ‖⟪ψ, [A, B] ψ⟫_ℂ‖)^2 + (Re ⟪(A-a)ψ, (B-b)ψ⟫_ℂ)^2 ≤ (stddev A ψ * stddev B ψ)^2`,
   and its commutator corollary `(1 / 2) * ‖⟪ψ, [A, B] ψ⟫_ℂ‖ ≤ stddev A ψ * stddev B ψ`.
4. **Saturation criterion**: when both standard deviations are nonzero, equality in the form
   inequality holds if and only if `(A - a) ψ = (μ * I) • (B - b) ψ` for some nonzero real `μ`.
   By contrast, nonzero real proportionality forces `Im ⟪(A-a)ψ, (B-b)ψ⟫_ℂ = 0`, so it cannot
   saturate the form inequality.
5. **Canonical pair bound and eigenvector exclusion**: if symmetric `A, B` satisfy
   `[A, B] ψ = I • ψ`, then `(1 / 2) * ‖ψ‖^2 ≤ ‖A ψ‖ * ‖B ψ‖` (without assuming `‖ψ‖ = 1`), and
   if `ψ ≠ 0` then `ψ` cannot be an eigenvector of `A` or of `B`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics, with Applications to Schrödinger
  Operators*, Graduate Studies in Mathematics 99, AMS (2009), Theorem 8.2.
* E. Schrödinger, *Zum Heisenbergschen Unschärfeprinzip*, Sitzungsber. Preuss. Akad. Wiss.,
  Phys.-Math. Kl. (1930), 296–303.
* H. P. Robertson, *The uncertainty principle*, Phys. Rev. 34 (1929), 163–164.
-/

public section

open Complex
open scoped InnerProductSpace Matrix

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real expectation value `Re ⟪ψ, A ψ⟫_ℂ` of a linear operator `A` in the vector `ψ`. -/
noncomputable def expectation (A : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re

/-- The centered operator `A - ⟨A⟩_ψ • id`. -/
noncomputable def centeredOp (A : E →ₗ[ℂ] E) (ψ : E) : E →ₗ[ℂ] E :=
  A - (expectation A ψ : ℂ) • LinearMap.id

/-- The standard deviation `Δ_ψ A = ‖(A - ⟨A⟩_ψ) ψ‖`. -/
noncomputable def stddev (A : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  ‖centeredOp A ψ ψ‖

/-- For a symmetric operator `A`, the expectation `⟪ψ, A ψ⟫_ℂ` is real. -/
theorem inner_self_eq_expectation {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (ψ : E) :
    ⟪ψ, A ψ⟫_ℂ = (expectation A ψ : ℂ) := by
  have him : (⟪ψ, A ψ⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪ψ, A ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
      rw [inner_conj_symm]
      exact hA ψ ψ
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

/-- Shifting a symmetric operator by a real multiple of the identity preserves symmetry. -/
theorem isSymmetric_sub_real_smul_id {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (c : ℝ) :
    (A - (c : ℂ) • LinearMap.id).IsSymmetric := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [hA x y]

/-- The centered operator of a symmetric operator is symmetric. -/
theorem isSymmetric_centeredOp {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (ψ : E) :
    (centeredOp A ψ).IsSymmetric :=
  isSymmetric_sub_real_smul_id hA (expectation A ψ)

/-- The commutator of two symmetric operators satisfies
`⟪ψ, [A, B] ψ⟫_ℂ = 2 * I * (⟪A ψ, B ψ⟫_ℂ).im`. -/
theorem inner_commutator_eq_two_mul_I_mul_im {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    ⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ = 2 * I * ((⟪A ψ, B ψ⟫_ℂ).im : ℂ) := by
  have h1 : ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := (hA ψ (B ψ)).symm
  have h2 : ⟪ψ, B (A ψ)⟫_ℂ = ⟪B ψ, A ψ⟫_ℂ := (hB ψ (A ψ)).symm
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_sub_right, h1, h2]
  have hconj : ⟪B ψ, A ψ⟫_ℂ = starRingEnd ℂ ⟪A ψ, B ψ⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj, Complex.sub_conj]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- **Shifted commutator identity**: for symmetric `A, B` and any real shifts `a, b`,
`⟪ψ, [A, B] ψ⟫_ℂ = 2 * I * (⟪(A - a) ψ, (B - b) ψ⟫_ℂ).im`. -/
theorem inner_commutator_eq_two_mul_I_mul_im_sub {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (a b : ℝ) (ψ : E) :
    ⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ =
      2 * I * ((⟪(A - (a : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)) ψ,
        (B - (b : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)) ψ⟫_ℂ).im : ℂ) := by
  have hcomm :
      (A - (a : ℂ) • LinearMap.id).comp (B - (b : ℂ) • LinearMap.id) -
        (B - (b : ℂ) • LinearMap.id).comp (A - (a : ℂ) • LinearMap.id) =
      A.comp B - B.comp A := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul]
    module
  rw [← hcomm]
  exact inner_commutator_eq_two_mul_I_mul_im
    (isSymmetric_sub_real_smul_id hA a) (isSymmetric_sub_real_smul_id hB b) ψ

/-- The modulus of the commutator expectation equals twice the absolute imaginary part of the
centered inner product. -/
theorem norm_inner_commutator_eq_two_mul_abs_im {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    ‖⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ‖ =
      2 * |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| := by
  have h := inner_commutator_eq_two_mul_I_mul_im_sub hA hB (expectation A ψ) (expectation B ψ) ψ
  have hnorm2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
  rw [h, norm_mul, norm_mul, hnorm2, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- **Gram/Cauchy–Schwarz inequality for two vectors in squared form**:
`(Im ⟪u, v⟫_ℂ)² + (Re ⟪u, v⟫_ℂ)² ≤ (‖u‖ * ‖v‖)²`, obtained directly from
`TauCeti.rclike_det_gram_fin_two`. -/
theorem im_sq_add_re_sq_le_norm_sq_mul_norm_sq (u v : E) :
    (⟪u, v⟫_ℂ).im ^ 2 + (⟪u, v⟫_ℂ).re ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
  have hcs : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
  have hnsq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul hcs hcs (norm_nonneg _) (by positivity)
    linarith [pow_two ‖⟪u, v⟫_ℂ‖, pow_two ‖u‖, pow_two ‖v‖]
  have hdet : 0 ≤ (Matrix.gram ℂ ![u, v]).det.re := by
    rw [rclike_det_gram_fin_two]
    change 0 ≤ (↑(‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  rw [rclike_det_gram_fin_two] at hdet
  change 0 ≤ (↑(‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2) : ℂ).re at hdet
  rw [Complex.ofReal_re] at hdet
  have hnorm : ‖⟪u, v⟫_ℂ‖ ^ 2 = (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mul_pow]
  linarith

/-- **Form uncertainty inequality**:
`|Im ⟪(A - ⟨A⟩_ψ) ψ, (B - ⟨B⟩_ψ) ψ⟫_ℂ| ≤ Δ_ψ A * Δ_ψ B`. -/
theorem uncertainty_form_le (A B : E →ₗ[ℂ] E) (ψ : E) :
    |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| ≤ stddev A ψ * stddev B ψ := by
  exact le_trans (Complex.abs_im_le_norm _) (norm_inner_le_norm _ _)

/-- **Robertson–Schrödinger uncertainty inequality**: for symmetric operators `A, B` and any
vector `ψ`, the sum of the squared commutator term and the squared covariance term is bounded by
`(Δ_ψ A * Δ_ψ B)²`. -/
theorem robertson_schrodinger_le {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    ((1 / 2 : ℝ) * ‖⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ‖) ^ 2 +
        (⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).re ^ 2 ≤
      (stddev A ψ * stddev B ψ) ^ 2 := by
  have hcomm := norm_inner_commutator_eq_two_mul_abs_im hA hB ψ
  rw [hcomm]
  have hsq : ((1 / 2 : ℝ) * (2 * |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im|)) ^ 2 =
      (⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im ^ 2 := by
    have : (1 / 2 : ℝ) * (2 * |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im|) =
        |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| := by ring
    rw [this, sq_abs]
  rw [hsq]
  exact im_sq_add_re_sq_le_norm_sq_mul_norm_sq (centeredOp A ψ ψ) (centeredOp B ψ ψ)

/-- **Robertson (commutator) uncertainty inequality** (Teschl, Theorem 8.2): for symmetric
operators `A, B` and any vector `ψ`, `(1/2) * ‖⟪ψ, [A, B] ψ⟫_ℂ‖ ≤ Δ_ψ A * Δ_ψ B`. -/
theorem uncertainty_commutator_le {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E) :
    (1 / 2 : ℝ) * ‖⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ‖ ≤ stddev A ψ * stddev B ψ := by
  rw [norm_inner_commutator_eq_two_mul_abs_im hA hB ψ]
  linarith [uncertainty_form_le A B ψ]

/-- **Saturation criterion for the form uncertainty inequality**: when both standard deviations
are nonzero, equality `|Im ⟪u, v⟫_ℂ| = ‖u‖ * ‖v‖` holds if and only if `u = (μ * I) • v` for
some nonzero real number `μ` (imaginary proportionality). -/
theorem uncertainty_form_eq_iff_exists_im_smul {A B : E →ₗ[ℂ] E} {ψ : E}
    (hA0 : stddev A ψ ≠ 0) (hB0 : stddev B ψ ≠ 0) :
    |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| = stddev A ψ * stddev B ψ ↔
      ∃ μ : ℝ, μ ≠ 0 ∧ centeredOp A ψ ψ = (μ * I : ℂ) • centeredOp B ψ ψ := by
  set u := centeredOp A ψ ψ
  set v := centeredOp B ψ ψ
  have hu : ‖u‖ ≠ 0 := hA0
  have hv : ‖v‖ ≠ 0 := hB0
  constructor
  · intro heq
    have hcs_le : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    have him_le : |(⟪u, v⟫_ℂ).im| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_im_le_norm _
    have hnorm_eq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := le_antisymm hcs_le (heq ▸ him_le)
    have hre0 : (⟪u, v⟫_ℂ).re = 0 := by
      have hsq : (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hsq2 : (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [← sq_abs, heq]
        change (‖u‖ * ‖v‖) ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2
        rw [← hnorm_eq]
      nlinarith
    have hdet0 : (Matrix.gram ℂ ![u, v]).det = 0 := by
      rw [rclike_det_gram_fin_two]
      have : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 = 0 := by
        rw [hnorm_eq, mul_pow, sub_self]
      rw [this]
      simp
    have hnot_li : ¬ LinearIndependent ℂ ![u, v] := by
      intro hli
      exact ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)).2 hli) hdet0
    have hlin : ∃ c : ℂ, c • v = u := by
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨g, hsum, i, hgi⟩ := hnot_li
      rw [Fin.sum_univ_two] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hg0 : g 0 ≠ 0 := by
        intro hg0
        rw [hg0, zero_smul, zero_add] at hsum
        have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv
        have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv_ne
        fin_cases i
        · exact hgi hg0
        · exact hgi hg1
      refine ⟨-(g 0)⁻¹ * g 1, ?_⟩
      have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hsum
      have := congrArg (fun x ↦ (g 0)⁻¹ • x) h1
      simpa [smul_smul, hg0, mul_neg, neg_smul] using this.symm
    obtain ⟨c, hc⟩ := hlin
    have hinner : ⟪u, v⟫_ℂ = starRingEnd ℂ c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hc, inner_smul_left, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hcre : c.re = 0 := by
      have : (⟪u, v⟫_ℂ).re = c.re * ‖v‖ ^ 2 := by
        rw [hinner]
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre0] at this
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
      exact (mul_eq_zero.mp this.symm).resolve_right hv2
    refine ⟨c.im, ?_, ?_⟩
    · intro him0
      have hc0 : c = 0 := Complex.ext hcre him0
      rw [hc0, zero_smul] at hc
      exact hu (by rw [← hc, norm_zero])
    · rw [← hc]
      congr 1
      exact Complex.ext (by simp [hcre]) (by simp)
  · rintro ⟨μ, -, hEq⟩
    change |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖
    rw [hEq, inner_smul_left, norm_smul, Complex.norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hself : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hself, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have him : ((μ : ℂ) * -I * ((‖v‖ ^ 2 : ℝ) : ℂ)).im = -(μ * ‖v‖ ^ 2) := by
      simp only [mul_neg, ofReal_pow, neg_mul, neg_im, mul_im, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, zero_mul, add_zero, zero_add, neg_inj,
        mul_eq_mul_left_iff]
      left; norm_cast
    rw [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    ring

/-- **Real proportionality does not saturate the form inequality** when both standard deviations
are nonzero: if `u = (μ : ℂ) • v` for real `μ`, then `Im ⟪u, v⟫_ℂ = 0 < ‖u‖ * ‖v‖`. -/
theorem abs_im_lt_of_real_smul {A B : E →ₗ[ℂ] E} {ψ : E} {μ : ℝ}
    (hA0 : stddev A ψ ≠ 0) (hB0 : stddev B ψ ≠ 0)
    (hEq : centeredOp A ψ ψ = (μ : ℂ) • centeredOp B ψ ψ) :
    |(⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im| < stddev A ψ * stddev B ψ := by
  have him : (⟪centeredOp A ψ ψ, centeredOp B ψ ψ⟫_ℂ).im = 0 := by
    rw [hEq, inner_smul_left]
    have hself : ⟪centeredOp B ψ ψ, centeredOp B ψ ψ⟫_ℂ =
        ((‖centeredOp B ψ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hself, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [him, abs_zero]
  exact mul_pos (lt_of_le_of_ne (norm_nonneg _) hA0.symm)
    (lt_of_le_of_ne (norm_nonneg _) hB0.symm)

/-- **Homogeneous canonical uncertainty bound**: if symmetric `A, B` satisfy `[A, B] ψ = I • ψ`,
then `(1 / 2) * ‖ψ‖² ≤ ‖A ψ‖ * ‖B ψ‖` (without assuming `‖ψ‖ = 1`). -/
theorem canonical_commutator_bound {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : E}
    (hcan : (A.comp B - B.comp A) ψ = I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖A ψ‖ * ‖B ψ‖ := by
  have h1 : ⟪ψ, (A.comp B - B.comp A) ψ⟫_ℂ = 2 * I * ((⟪A ψ, B ψ⟫_ℂ).im : ℂ) :=
    inner_commutator_eq_two_mul_I_mul_im hA hB ψ
  rw [hcan, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have hnorm := congrArg norm h1
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, RCLike.ofReal_eq_complex_ofReal] at hnorm
  have hcs : |(⟪A ψ, B ψ⟫_ℂ).im| ≤ ‖A ψ‖ * ‖B ψ‖ :=
    le_trans (Complex.abs_im_le_norm _) (norm_inner_le_norm _ _)
  have hnorm2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
  rw [abs_of_nonneg (norm_nonneg _), hnorm2] at hnorm
  linarith

/-- **Eigenvector exclusion for canonical pairs**: if symmetric `A, B` satisfy `[A, B] ψ = I • ψ`
with `ψ ≠ 0`, then `ψ` cannot be an eigenvector of `A`. -/
theorem not_exists_eigenvalue_left_of_canonical_commutator {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : E} (hψ : ψ ≠ 0)
    (hcan : (A.comp B - B.comp A) ψ = I • ψ) :
    ¬ ∃ lam : ℂ, A ψ = lam • ψ := by
  rintro ⟨lam, hlam⟩
  have hlam_real : lam.im = 0 := by
    have h1 := inner_self_eq_expectation hA ψ
    have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hlam, inner_smul_right, hself] at h1
    have h := congrArg Complex.im h1
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im] at h
    have h' : lam.im * ‖ψ‖ ^ 2 = 0 := by linarith
    have hpos : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
    exact (mul_eq_zero.mp h').resolve_right hpos
  have hA' : (A - lam • (LinearMap.id : E →ₗ[ℂ] E)).IsSymmetric := by
    have hEq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [hlam_real])
    rw [hEq]
    exact isSymmetric_sub_real_smul_id hA lam.re
  have hcan' : ((A - lam • LinearMap.id).comp B - B.comp (A - lam • LinearMap.id)) ψ = I • ψ := by
    have : (A - lam • LinearMap.id).comp B - B.comp (A - lam • LinearMap.id) =
        A.comp B - B.comp A := by
      ext x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_smul]
      module
    rw [this, hcan]
  have hbound := canonical_commutator_bound hA' hB hcan'
  have hzero : (A - lam • (LinearMap.id : E →ₗ[ℂ] E)) ψ = 0 := by
    simp [hlam]
  rw [hzero, norm_zero, zero_mul] at hbound
  have hpos : 0 < (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
    have := norm_pos_iff.mpr hψ
    positivity
  linarith

/-- **Eigenvector exclusion for canonical pairs** (right factor): if symmetric `A, B` satisfy
`[A, B] ψ = I • ψ` with `ψ ≠ 0`, then `ψ` cannot be an eigenvector of `B`. -/
theorem not_exists_eigenvalue_right_of_canonical_commutator {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {ψ : E} (hψ : ψ ≠ 0)
    (hcan : (A.comp B - B.comp A) ψ = I • ψ) :
    ¬ ∃ μ : ℂ, B ψ = μ • ψ := by
  have hcan' : (B.comp (-A) - (-A).comp B) ψ = I • ψ := by
    have : B.comp (-A) - (-A).comp B = A.comp B - B.comp A := by
      ext x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
      module
    rw [this, hcan]
  have hAneg : (-A).IsSymmetric := by
    intro x y
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA x y]
  exact not_exists_eigenvalue_left_of_canonical_commutator hB hAneg hψ hcan'

end TauCeti
