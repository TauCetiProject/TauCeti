/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SherringtonKirkpatrick.Basic

import TauCeti.Algebra.BigOperators.Sym
import TauCeti.Data.Matrix.DotProduct.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The energy field of a mixed `p`-spin model from independent couplings

For independent standard Gaussian couplings `g_{i_1 … i_p}`, indexed by the `p`-tuples of sites,
the pure `p`-spin field `N^{-(p-1)/2} Σ_{i_1, …, i_p} g_{i_1 … i_p} σ_{i_1} ⋯ σ_{i_p}` has
covariance `N R^p`. If only finitely many coefficients `β_p` are nonzero, the sum of `β_p` times
these fields, independent over `p`, is therefore a centred Gaussian field of covariance `N ξ(R)`:
it has the law of the energy field of `TauCeti.SherringtonKirkpatrick.disorderLaw`.

Talagrand's Sherrington–Kirkpatrick Hamiltonian is instead the pair field
`(β / √N) Σ_{{i, j}} g_{ij} σ_i σ_j`, with one coupling for each unordered pair `{i, j}` of distinct
sites (indexed by `{e : Sym2 ι // ¬ e.IsDiag}`, so that no order on the sites is needed). Its
covariance `(β² / 2) (N R² - 1)` misses the diagonal terms `i = j` of `N ξ(R) = (β² / 2) N R²`, a
constant `β² / 2`; adding an independent centred Gaussian of that variance, the same for every
configuration, gives the energy field of `Mixture.sherringtonKirkpatrick β`.

## Main results

* `TauCeti.SherringtonKirkpatrick.couplingFieldMatrix_mul_transpose`: if `β_p = 0` outside the
  finite set `s` of orders, the covariance of the coupling field is `N ξ(R)`, because
  `(N R)^p = (σ(x) ⬝ σ(y))^p` is the dot product of the `p`-th tensor powers of the spin vectors
  (`Matrix.dotProduct_pow`).
* `TauCeti.SherringtonKirkpatrick.map_couplingFieldMatrix_stdGaussian`: under the same
  condition, the coupling field has the law `multivariateGaussian 0 (energyCovariance ξ ι)`.
* `TauCeti.SherringtonKirkpatrick.pairFieldMatrix_mul_transpose`: the covariance
  `(β² / 2) (N R² - 1)` of the pair field, for at least one site, from
  `Finset.sq_sum_eq_sum_sq_add_two_mul_sum_sym2`.
* `TauCeti.SherringtonKirkpatrick.map_pairFieldMatrix_stdGaussian`: the law of the pair field.
* `TauCeti.SherringtonKirkpatrick.map_fromCols_pairFieldMatrix_stdGaussian`: for at least one
  site, the pair field plus an independent constant has the law of the energy field of
  the Sherrington–Kirkpatrick mixture.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, 2013,
  (3.2)–(3.3).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, (1.3)–(1.6).
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.SherringtonKirkpatrick

variable {ι : Type*} [Fintype ι]

/-- The matrix of the coupling field of the orders `p ∈ s`: the configuration `x` and the
`p`-tuple of sites `i` give `β_p N^{-(p-1)/2} σ_{i_0}(x) ⋯ σ_{i_{p-1}}(x)`. -/
def couplingFieldMatrix (ξ : Mixture) (s : Finset ℕ) (ι : Type*) [Fintype ι] :
    Matrix (ι → Bool) (Σ p : s, Fin p → ι) ℝ :=
  Matrix.of fun x c ↦ ξ.coeff c.1 / √(Fintype.card ι) ^ ((c.1 : ℕ) - 1) * ∏ k, spin x (c.2 k)

@[simp]
theorem couplingFieldMatrix_apply (ξ : Mixture) (s : Finset ℕ) (x : ι → Bool)
    (c : Σ p : s, Fin p → ι) :
    couplingFieldMatrix ξ s ι x c =
      ξ.coeff c.1 / √(Fintype.card ι) ^ ((c.1 : ℕ) - 1) * ∏ k, spin x (c.2 k) :=
  (rfl)

/-- The covariance of the pure `p`-spin part of the coupling field: summed over the `p`-tuples of
sites, the products of the entries of the matrix of the coupling field at `x` and `y` give
`N β_p² R(x, y)^p`. -/
theorem sum_couplingFieldMatrix_mul_couplingFieldMatrix (ξ : Mixture) {s : Finset ℕ} (p : s)
    (x y : ι → Bool) :
    ∑ i : Fin p → ι, couplingFieldMatrix ξ s ι x ⟨p, i⟩ * couplingFieldMatrix ξ s ι y ⟨p, i⟩ =
      Fintype.card ι * (ξ.coeff p ^ 2 * spinOverlap x y ^ (p : ℕ)) := by
  obtain ⟨p, hp⟩ := p
  simp only [couplingFieldMatrix_apply]
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp [ξ.coeff_zero]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Nonempty (Fin p) := ⟨⟨0, hp0⟩⟩
    simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hgram : ∑ i : Fin p → ι, (∏ k, spin x (i k)) * ∏ k, spin y (i k) =
      (Fintype.card ι * spinOverlap x y) ^ p := by
    rw [spinOverlap_def, mul_div_cancel₀ _ hN, dotProduct_pow, dotProduct]
  have hsq : (√(Fintype.card ι) ^ (p - 1)) ^ 2 = (Fintype.card ι : ℝ) ^ (p - 1) := by
    rw [pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hNp : (Fintype.card ι : ℝ) ^ p = (Fintype.card ι : ℝ) ^ (p - 1) * Fintype.card ι :=
    (pow_sub_one_mul hp0.ne' _).symm
  calc ∑ i : Fin p → ι, ξ.coeff p / √(Fintype.card ι) ^ (p - 1) * (∏ k, spin x (i k)) *
          (ξ.coeff p / √(Fintype.card ι) ^ (p - 1) * ∏ k, spin y (i k))
      = ∑ i : Fin p → ι, ξ.coeff p ^ 2 / (Fintype.card ι : ℝ) ^ (p - 1) *
          ((∏ k, spin x (i k)) * ∏ k, spin y (i k)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hsq]; ring
    _ = ξ.coeff p ^ 2 / (Fintype.card ι : ℝ) ^ (p - 1) *
          (Fintype.card ι * spinOverlap x y) ^ p := by rw [← Finset.mul_sum, hgram]
    _ = Fintype.card ι * (ξ.coeff p ^ 2 * spinOverlap x y ^ p) := by
        rw [mul_pow, hNp]
        field_simp

/-- **The covariance of the coupling field.** If `β_p = 0` outside `s`, the matrix of the
coupling field times its transpose is `N ξ(R)`. -/
theorem couplingFieldMatrix_mul_transpose (ξ : Mixture) {s : Finset ℕ}
    (hs : ∀ p ∉ s, ξ.coeff p = 0) :
    couplingFieldMatrix ξ s ι * (couplingFieldMatrix ξ s ι).transpose = energyCovariance ξ ι := by
  have hξ (t : ℝ) : ξ.covarianceFunction t = ∑ p ∈ s, ξ.coeff p ^ 2 * t ^ p := by
    rw [Mixture.covarianceFunction_def]
    exact tsum_eq_sum fun p hp ↦ by simp [hs p hp]
  ext x y
  calc (couplingFieldMatrix ξ s ι * (couplingFieldMatrix ξ s ι).transpose) x y
      = ∑ p : s, ∑ i : Fin p → ι,
          couplingFieldMatrix ξ s ι x ⟨p, i⟩ * couplingFieldMatrix ξ s ι y ⟨p, i⟩ := by
        simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sigma]
    _ = ∑ p : s, Fintype.card ι * (ξ.coeff p ^ 2 * spinOverlap x y ^ (p : ℕ)) :=
        Finset.sum_congr rfl fun p _ ↦ sum_couplingFieldMatrix_mul_couplingFieldMatrix ξ p x y
    _ = ∑ p ∈ s, Fintype.card ι * (ξ.coeff p ^ 2 * spinOverlap x y ^ p) :=
        Finset.sum_coe_sort s fun p ↦ Fintype.card ι * (ξ.coeff p ^ 2 * spinOverlap x y ^ p)
    _ = energyCovariance ξ ι x y := by rw [energyCovariance_apply, hξ, Finset.mul_sum]

/-- The matrix of the pair field: the configuration `x` and the unordered pair `{i, j}` of distinct
sites give `(β / √N) σ_i(x) σ_j(x)`. -/
def pairFieldMatrix (β : ℝ) (ι : Type*) [Fintype ι] :
    Matrix (ι → Bool) {e : Sym2 ι // ¬ e.IsDiag} ℝ :=
  Matrix.of fun x e ↦ β / √(Fintype.card ι) * Sym2.mul (e.val.map (spin x))

@[simp]
theorem pairFieldMatrix_apply (β : ℝ) (x : ι → Bool) (e : {e : Sym2 ι // ¬ e.IsDiag}) :
    pairFieldMatrix β ι x e = β / √(Fintype.card ι) * Sym2.mul (e.val.map (spin x)) :=
  (rfl)

variable [DecidableEq ι]

/-- **Independent couplings give the energy field.** If `β_p = 0` outside `s`, the coupling field
of independent standard Gaussian couplings has the law of the energy field: the centred Gaussian
law of covariance `N ξ(R)`. -/
theorem map_couplingFieldMatrix_stdGaussian (ξ : Mixture) {s : Finset ℕ}
    (hs : ∀ p ∉ s, ξ.coeff p = 0) :
    (stdGaussian (EuclideanSpace ℝ (Σ p : s, Fin p → ι))).map
        (couplingFieldMatrix ξ s ι).toEuclideanLin =
      multivariateGaussian 0 (energyCovariance ξ ι) := by
  rw [Matrix.map_toEuclideanLin_stdGaussian, couplingFieldMatrix_mul_transpose ξ hs]

/-- **The covariance of the pair field.** For the field `(β / √N) Σ_{{i, j}} g_{ij} σ_i σ_j` of
independent standard Gaussian couplings, one for each unordered pair `{i, j}` of distinct sites, the
covariance of the values at `x` and `y` is `(β² / 2) (N R(x, y)² - 1)`. -/
theorem pairFieldMatrix_mul_transpose [Nonempty ι] (β : ℝ) :
    pairFieldMatrix β ι * (pairFieldMatrix β ι).transpose =
      Matrix.of fun x y ↦ β ^ 2 / 2 * (Fintype.card ι * spinOverlap x y ^ 2 - 1) := by
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, pairFieldMatrix_apply, Matrix.of_apply]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set a : ι → ℝ := fun i ↦ spin x i * spin y i
  have hmem : ∀ z : Sym2 ι, z ∈ {e ∈ (Finset.univ : Finset ι).sym2 | ¬ e.IsDiag} ↔ ¬ z.IsDiag := by
    simp
  have hpair : ∀ z : Sym2 ι, Sym2.mul (z.map (spin x)) * Sym2.mul (z.map (spin y)) =
      Sym2.mul (z.map a) := Sym2.ind fun i j ↦ by simp only [Sym2.map_mk, Sym2.mul_mk, a]; ring
  have hgram : (spin x ⬝ᵥ spin y) ^ 2 =
      Fintype.card ι + 2 * ∑ z : {z : Sym2 ι // ¬ z.IsDiag}, Sym2.mul (z.val.map a) := by
    rw [← Finset.sum_subtype _ hmem fun z ↦ Sym2.mul (z.map a), dotProduct,
      Finset.sq_sum_eq_sum_sq_add_two_mul_sum_sym2]
    congr 1
    simp [sq, mul_mul_mul_comm, spin_mul_spin]
  have hc : (β / √(Fintype.card ι)) ^ 2 = β ^ 2 / Fintype.card ι := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsum : ∑ z : {z : Sym2 ι // ¬ z.IsDiag}, Sym2.mul (z.val.map a) =
      ((spin x ⬝ᵥ spin y) ^ 2 - Fintype.card ι) / 2 := by linarith
  calc ∑ z : {z : Sym2 ι // ¬ z.IsDiag}, β / √(Fintype.card ι) * Sym2.mul (z.val.map (spin x)) *
          (β / √(Fintype.card ι) * Sym2.mul (z.val.map (spin y)))
      = ∑ z : {z : Sym2 ι // ¬ z.IsDiag},
          (β / √(Fintype.card ι)) ^ 2 * Sym2.mul (z.val.map a) :=
        Finset.sum_congr rfl fun z _ ↦ by rw [← hpair]; ring
    _ = β ^ 2 / Fintype.card ι * (((spin x ⬝ᵥ spin y) ^ 2 - Fintype.card ι) / 2) := by
        rw [← Finset.mul_sum, hc, hsum]
    _ = β ^ 2 / 2 * (Fintype.card ι * spinOverlap x y ^ 2 - 1) := by
        rw [spinOverlap_def]
        field_simp

/-- **The law of the pair field.** The field `(β / √N) Σ_{{i, j}} g_{ij} σ_i σ_j` of independent
standard Gaussian couplings, one for each unordered pair `{i, j}` of distinct sites, is the centred
Gaussian field of covariance `(β² / 2) (N R(x, y)² - 1)`. With no sites both sides are the point
mass at `0`: there are no couplings, and `multivariateGaussian` of the matrix `-β² / 2`, which is
not positive semidefinite unless `β = 0`, is a point mass by definition. -/
theorem map_pairFieldMatrix_stdGaussian (β : ℝ) :
    (stdGaussian (EuclideanSpace ℝ {e : Sym2 ι // ¬ e.IsDiag})).map
        (pairFieldMatrix β ι).toEuclideanLin =
      multivariateGaussian 0
        (Matrix.of fun x y ↦ β ^ 2 / 2 * (Fintype.card ι * spinOverlap x y ^ 2 - 1)) := by
  rw [Matrix.map_toEuclideanLin_stdGaussian]
  cases isEmpty_or_nonempty ι
  · have h0 : pairFieldMatrix β ι * (pairFieldMatrix β ι).transpose = 0 := by
      ext x y
      simp [Matrix.mul_apply]
    rcases eq_or_ne β 0 with rfl | hβ
    · congr 1
      ext x y
      simp [h0]
    · rw [h0, TauCeti.Probability.multivariateGaussian_zero_right,
        multivariateGaussian_of_not_posSemidef]
      intro h
      have h1 := h.diag_nonneg (i := isEmptyElim)
      have h2 : 0 < β ^ 2 := by positivity
      simp only [Matrix.of_apply, Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at h1
      linarith
  · rw [pairFieldMatrix_mul_transpose]

/-- **The pair field and the energy field of the Sherrington–Kirkpatrick mixture.** The pair field
plus an independent centred Gaussian of variance `β² / 2`, the same for every configuration, has the
law of the energy field of `Mixture.sherringtonKirkpatrick β`, of covariance `N β² R(x, y)² / 2`. By
`gibbsLaw_add_const`, the constant does not change the Gibbs law. -/
theorem map_fromCols_pairFieldMatrix_stdGaussian [Nonempty ι] (β : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ({e : Sym2 ι // ¬ e.IsDiag} ⊕ Unit))).map
        (Matrix.fromCols (pairFieldMatrix β ι) (Matrix.of fun _ _ ↦ β / √2)).toEuclideanLin =
      multivariateGaussian 0 (energyCovariance (Mixture.sherringtonKirkpatrick β) ι) := by
  rw [Matrix.map_toEuclideanLin_stdGaussian, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, pairFieldMatrix_mul_transpose]
  congr 1
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    energyCovariance_apply, Mixture.covarianceFunction_sherringtonKirkpatrick,
    Fintype.univ_unit, Finset.sum_singleton, div_mul_div_comm,
    Real.mul_self_sqrt zero_le_two]
  ring

end TauCeti.SherringtonKirkpatrick
