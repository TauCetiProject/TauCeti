/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Ring.Finset
public import TauCeti.Analysis.Matrix.DotProduct
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.LinearAlgebra.Matrix.SecularEquation
import TauCeti.Analysis.Matrix.Eigenvalues.Order

/-!
# Outliers of rank-one perturbations of Hermitian matrices

Let `A` be a Hermitian matrix with eigenvalues `λ j` and eigenvector unitary `U`, let `c` be real
and `u` a vector, and write `b = Uᴴ *ᵥ u` for the coordinates of `u` in the eigenbasis of `A`.
This file puts the secular equation of `Matrix.mem_spectrum_add_vecMulVec_iff` for the Hermitian
rank-one perturbation `A + c • u uᴴ` into its classical spectral form: a real `μ` that is not an
eigenvalue of `A` is an eigenvalue of `A + c • u uᴴ` exactly when

`1 + c * ∑ j, ‖b j‖ ^ 2 / (λ j - μ) = 0`.

For a unit eigenvector `x` of `A + c • u uᴴ` at such a `μ`, the squared overlap with `u` is

`‖uᴴ x‖ ^ 2 = (c ^ 2 * ∑ j, ‖b j‖ ^ 2 / (λ j - μ) ^ 2)⁻¹`.

Above the spectrum of `A` the secular sum is strictly increasing
(`Finset.sum_div_sub_lt_sum_div_sub`), so `A + c • u uᴴ` has at most one eigenvalue exceeding every
eigenvalue of `A`, and none when `c ≤ 0`. At a point `x` above the spectrum of `A`, a positive
secular function `1 + c ∑ⱼ ‖b j‖ ^ 2 / (λ j - x)` puts every eigenvalue of `A + c • u uᴴ` below
`x`, and a negative one puts an eigenvalue above `x`, by the intermediate value theorem.

These are the finite-dimensional identities behind the location of the outlier eigenvalues of
spiked random matrices and the limit of the overlap of their eigenvectors with the spike: the
sums are the Stieltjes transform of the spectral measure of `A` in the state `u` and the
derivative of that transform.

## Main results

* `Matrix.IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec` — the spectral expansion
  `uᴴ (A - z • 1)⁻¹ u = ∑ j, ‖b j‖ ^ 2 / (λ j - z)`;
* `Matrix.IsHermitian.star_inv_sub_smul_one_mulVec_dotProduct` — the spectral expansion
  `‖(A - z • 1)⁻¹ u‖ ^ 2 = ∑ j, ‖b j‖ ^ 2 / ‖λ j - z‖ ^ 2`;
* `Matrix.IsHermitian.mem_spectrum_add_smul_vecMulVec_iff` — the secular equation in spectral
  form;
* `Matrix.IsHermitian.norm_star_dotProduct_sq_eq_inv` — the squared overlap of a unit eigenvector
  with the perturbation direction;
* `Matrix.IsHermitian.notMem_spectrum_add_smul_vecMulVec_of_nonpos` — for `c ≤ 0` no eigenvalue
  of `A + c • u uᴴ` lies above the spectrum of `A`;
* `Matrix.IsHermitian.eq_of_mem_spectrum_add_smul_vecMulVec` — at most one eigenvalue of
  `A + c • u uᴴ` lies above the spectrum of `A`;
* `Matrix.IsHermitian.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter` — away
  from the spectrum, `uᴴ (A - z • 1)⁻¹ u` is Lipschitz in `z`;
* `Matrix.IsHermitian.eigenvalues_add_smul_vecMulVec_lt`,
  `Matrix.IsHermitian.exists_lt_eigenvalues_add_smul_vecMulVec` — the sign of the secular
  function at a point above the spectrum of `A` decides whether `A + c • u uᴴ` has an eigenvalue
  beyond it;
* `Matrix.IsHermitian.sq_mul_norm_star_dotProduct_sq_mul_sum_le_one` — an overlap bound for top
  eigenvectors that also covers eigenvalues of `A + c • u uᴴ` lying in the spectrum of `A`.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Lemmas 4.1 and 5.1.
* G. H. Golub, *Some modified matrix eigenvalue problems*, SIAM Review 15 (1973), 318–334, §5.
-/

public section

noncomputable section

open Unitary

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
  (hA : A.IsHermitian)

include hA

/-- The quadratic form of the resolvent of a Hermitian matrix, expanded over the eigenbasis:
`uᴴ (A - z • 1)⁻¹ u = ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - z)`. -/
theorem star_dotProduct_inv_sub_smul_one_mulVec {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (u : n → 𝕜) :
    star u ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u =
      ∑ j, ((‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 : ℝ) : 𝕜) /
        ((hA.eigenvalues j : 𝕜) - z) := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply,
    star_eq_conjTranspose, star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
  simp_rw [inv_mul_eq_div]

/-- The squared norm of the resolvent of a Hermitian matrix applied to `u`, expanded over the
eigenbasis: `‖(A - z • 1)⁻¹ u‖ ^ 2 = ∑ j, ‖(Uᴴ u) j‖ ^ 2 / ‖λ j - z‖ ^ 2`. -/
theorem star_inv_sub_smul_one_mulVec_dotProduct {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (u : n → 𝕜) :
    star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u =
      ∑ j, ((‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        ‖(hA.eigenvalues j : 𝕜) - z‖ ^ 2 : ℝ) : 𝕜) := by
  -- `Rᴴ R = U diag(‖λ j - z‖⁻²) Uᴴ` for the resolvent `R = (A - z • 1)⁻¹`.
  have hRR : (A - z • 1)⁻¹ᴴ * (A - z • 1)⁻¹ = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun j ↦ (((‖(hA.eigenvalues j : 𝕜) - z‖ ^ 2)⁻¹ : ℝ) : 𝕜)) := by
    rw [← star_eq_conjTranspose, hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, ← map_star,
      ← map_mul, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 2
    ext j
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, norm_inv, RCLike.ofReal_inv,
      RCLike.ofReal_pow, inv_pow]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRR, conjStarAlgAut_apply,
    star_eq_conjTranspose, star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
  push_cast
  simp_rw [inv_mul_eq_div]

/-- **The secular equation in spectral form.** For a Hermitian `A`, real `c`, and a real `μ`
that is not an eigenvalue of `A`, `μ` is an eigenvalue of `A + c • u uᴴ` exactly when
`1 + c * ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - μ) = 0`. -/
theorem mem_spectrum_add_smul_vecMulVec_iff (c : ℝ) (u : n → 𝕜) {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) :
    μ ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)) ↔
      1 + c * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) = 0 := by
  rw [← spectrum.algebraMap_mem_iff 𝕜] at hμ ⊢
  rw [← vecMulVec_smul, mem_spectrum_add_vecMulVec_iff hμ, smul_dotProduct,
    hA.star_dotProduct_inv_sub_smul_one_mulVec hμ, ← RCLike.ofReal_eq_zero (K := 𝕜)]
  simp [RCLike.algebraMap_eq_ofReal]

/-- **Overlap of an outlier eigenvector.** Let `A` be Hermitian, `c` real, and `μ` a real number
that is not an eigenvalue of `A`. A unit eigenvector `x` of `A + c • u uᴴ` for `μ` has squared
overlap `‖uᴴ x‖ ^ 2 = (c ^ 2 * ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - μ) ^ 2)⁻¹` with `u`. -/
theorem norm_star_dotProduct_sq_eq_inv (c : ℝ) {u x : n → 𝕜} {μ : ℝ} (hμ : μ ∉ spectrum ℝ A)
    (hx : (A + (c : 𝕜) • vecMulVec u (star u)) *ᵥ x = (μ : 𝕜) • x) (hx₁ : star x ⬝ᵥ x = 1) :
    ‖star u ⬝ᵥ x‖ ^ 2 =
      (c ^ 2 * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) ^ 2)⁻¹ := by
  rw [← spectrum.algebraMap_mem_iff 𝕜, RCLike.algebraMap_eq_ofReal] at hμ
  rw [← vecMulVec_smul] at hx
  have hxw := eq_neg_dotProduct_smul_inv_sub_smul_one_mulVec hμ hx
  rw [smul_dotProduct, smul_eq_mul] at hxw
  have hnorm : star x ⬝ᵥ x = ((‖star u ⬝ᵥ x‖ ^ 2 * (c ^ 2 *
      ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
        (hA.eigenvalues j - μ) ^ 2) : ℝ) : 𝕜) := by
    conv_lhs => rw [hxw]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      RCLike.star_def, RCLike.mul_conj]
    rw [hA.star_inv_sub_smul_one_mulVec_dotProduct hμ]
    have hsub (j : n) : ‖(hA.eigenvalues j : 𝕜) - μ‖ ^ 2 = (hA.eigenvalues j - μ) ^ 2 := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]
    simp only [hsub, norm_neg, norm_mul, RCLike.norm_ofReal, ← RCLike.ofReal_pow, mul_pow, sq_abs]
    push_cast
    ring
  rw [hx₁, eq_comm, ← RCLike.ofReal_one, RCLike.ofReal_inj] at hnorm
  exact eq_inv_of_mul_eq_one_left hnorm

/-- **No outlier above the spectrum for a nonpositive perturbation.** For `c ≤ 0`, no eigenvalue
of `A + c • u uᴴ` exceeds every eigenvalue of the Hermitian matrix `A`. -/
theorem notMem_spectrum_add_smul_vecMulVec_of_nonpos {c : ℝ} (hc : c ≤ 0) (u : n → 𝕜) {μ : ℝ}
    (hμA : ∀ j, hA.eigenvalues j < μ) :
    μ ∉ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)) := by
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)]
  -- Above the spectrum every term of the secular sum is nonpositive.
  have hsum : ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - μ) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ div_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 (hμA j).le)
  intro h
  nlinarith

/-- **At most one outlier above the spectrum.** A real rank-one perturbation `A + c • u uᴴ` of a
Hermitian matrix `A` has at most one eigenvalue that exceeds every eigenvalue of `A`; for `c ≤ 0`
it has none, by `Matrix.IsHermitian.notMem_spectrum_add_smul_vecMulVec_of_nonpos`. -/
theorem eq_of_mem_spectrum_add_smul_vecMulVec (c : ℝ) (u : n → 𝕜) {μ ν : ℝ}
    (hμ : μ ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)))
    (hν : ν ∈ spectrum ℝ (A + (c : 𝕜) • vecMulVec u (star u)))
    (hμA : ∀ j, hA.eigenvalues j < μ) (hνA : ∀ j, hA.eigenvalues j < ν) : μ = ν := by
  rcases le_or_gt c 0 with hc | hc
  · exact absurd hμ (hA.notMem_spectrum_add_smul_vecMulVec_of_nonpos hc u hμA)
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)] at hμ
  rw [hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hνA)] at hν
  have hw (j : n) : 0 ≤ ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 := by positivity
  -- Some weight is positive, since otherwise the secular equation reads `1 = 0`.
  have hw₀ : ∃ j ∈ Finset.univ, 0 < ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 := by
    by_contra! h
    have h0 (j : n) : ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 = 0 :=
      le_antisymm (h j (Finset.mem_univ j)) (hw j)
    simp [h0] at hμ
  rcases lt_trichotomy μ ν with h | h | h
  · have := Finset.sum_div_sub_lt_sum_div_sub (fun j _ ↦ hw j) hw₀ (fun j _ ↦ hμA j) h
    nlinarith
  · exact h
  · have := Finset.sum_div_sub_lt_sum_div_sub (fun j _ ↦ hw j) hw₀ (fun j _ ↦ hνA j) h
    nlinarith

omit hA [Fintype n] [DecidableEq n] in
open scoped ComplexOrder in
/-- A real multiple `c • u uᴴ` of a rank-one projection is Hermitian. -/
theorem _root_.Matrix.isHermitian_ofReal_smul_vecMulVec (c : ℝ) (u : n → 𝕜) :
    ((c : 𝕜) • vecMulVec u (star u)).IsHermitian :=
  (posSemidef_vecMulVec_self_star u).isHermitian.smul (RCLike.conj_ofReal c)

omit hA [DecidableEq n] in
/-- The squared norm `∑ i, ‖x i‖ ^ 2`, cast to `𝕜`, is the dot product `star x ⬝ᵥ x`. -/
theorem _root_.Matrix.ofReal_sum_norm_sq_eq_star_dotProduct (x : n → 𝕜) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : 𝕜) = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

/-- **Parseval's identity in the eigenbasis.** The coordinates `Uᴴ u` of `u` in the eigenbasis of a
Hermitian matrix have the same squared norm as `u`. -/
theorem sum_norm_conjTranspose_eigenvectorUnitary_mulVec_sq (u : n → 𝕜) :
    ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_sum_norm_sq_eq_star_dotProduct, ofReal_sum_norm_sq_eq_star_dotProduct, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose, ← star_eq_conjTranspose,
    mul_star_self_of_mem hA.eigenvectorUnitary.property, one_mulVec]

/-- **The isotropic resolvent is Lipschitz in the spectral parameter away from the spectrum.**
If `z` and `w` both lie at distance at least `δ > 0` from every eigenvalue of the Hermitian matrix
`A`, then `‖uᴴ (A - z • 1)⁻¹ u - uᴴ (A - w • 1)⁻¹ u‖ ≤ (∑ i, ‖u i‖ ^ 2) * ‖z - w‖ / δ ^ 2`. -/
theorem norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter {z w : 𝕜} {δ : ℝ}
    (hδ : 0 < δ)
    (hz : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) (hw : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - w‖)
    (u : n → 𝕜) :
    ‖star u ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u - star u ⬝ᵥ (A - w • 1)⁻¹ *ᵥ u‖ ≤
      (∑ i, ‖u i‖ ^ 2) * ‖z - w‖ / δ ^ 2 := by
  have hz0 (j : n) : (hA.eigenvalues j : 𝕜) - z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hz j))
  have hw0 (j : n) : (hA.eigenvalues j : 𝕜) - w ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hw j))
  have hspec {t : 𝕜} (ht : ∀ j, (hA.eigenvalues j : 𝕜) - t ≠ 0) : t ∉ spectrum 𝕜 A := by
    rw [hA.spectrum_eq_image_range]
    rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ht j (sub_self _)
  set b := (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec (hspec hz0),
    hA.star_dotProduct_inv_sub_smul_one_mulVec (hspec hw0), ← Finset.sum_sub_distrib,
    ← hA.sum_norm_conjTranspose_eigenvectorUnitary_mulVec_sq, Finset.sum_mul, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  -- Each term is `‖b j‖ ^ 2 ‖z - w‖ / (‖λ j - z‖ ‖λ j - w‖)`.
  calc ‖((‖b j‖ ^ 2 : ℝ) : 𝕜) / ((hA.eigenvalues j : 𝕜) - z) -
        ((‖b j‖ ^ 2 : ℝ) : 𝕜) / ((hA.eigenvalues j : 𝕜) - w)‖
      = ‖b j‖ ^ 2 * ‖z - w‖ / (‖(hA.eigenvalues j : 𝕜) - z‖ * ‖(hA.eigenvalues j : 𝕜) - w‖) := by
        rw [div_sub_div _ _ (hz0 j) (hw0 j), norm_div, norm_mul, show ((‖b j‖ ^ 2 : ℝ) : 𝕜) *
          ((hA.eigenvalues j : 𝕜) - w) - ((hA.eigenvalues j : 𝕜) - z) * ((‖b j‖ ^ 2 : ℝ) : 𝕜) =
          ((‖b j‖ ^ 2 : ℝ) : 𝕜) * (z - w) by ring, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (by positivity)]
    _ ≤ ‖b j‖ ^ 2 * ‖z - w‖ / (δ * δ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul (hz j) (hw j) hδ.le (norm_nonneg _))
    _ = ‖b j‖ ^ 2 * ‖z - w‖ / δ ^ 2 := by ring

/-- **Weyl monotonicity for a rank-one perturbation.** Adding `c • u uᴴ` with `c ≥ 0` to a
Hermitian matrix does not decrease any of its eigenvalues. -/
theorem eigenvalues_le_eigenvalues_add_smul_vecMulVec {c : ℝ} (hc : 0 ≤ c) (u : n → 𝕜)
    (hB : (A + (c : 𝕜) • vecMulVec u (star u)).IsHermitian) (i : n) :
    hA.eigenvalues i ≤ hB.eigenvalues i := by
  refine hA.eigenvalues₀_le_eigenvalues₀_of_forall_re_le hB (fun x ↦ ?_) _
  -- The perturbation adds `c ‖uᴴ x‖ ^ 2 ≥ 0` to the quadratic form.
  have hd : star x ⬝ᵥ u = (starRingEnd 𝕜) (star u ⬝ᵥ x) := by
    simp [dotProduct, mul_comm]
  rw [add_mulVec, dotProduct_add, map_add, le_add_iff_nonneg_right, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, hd, smul_eq_mul,
    smul_eq_mul, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  positivity

/-- **No outlier beyond a positive value of the secular function.** If `x` exceeds every
eigenvalue of the Hermitian matrix `A` and `1 + c * ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - x) > 0`, then
every eigenvalue of `A + c • u uᴴ` is less than `x`. -/
theorem eigenvalues_add_smul_vecMulVec_lt (c : ℝ) (u : n → 𝕜) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x)
    (h : 0 < 1 + c * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - x))
    (hB : (A + (c : 𝕜) • vecMulVec u (star u)).IsHermitian) (i : n) :
    hB.eigenvalues i < x := by
  by_contra! hle
  have hμA (j : n) : hA.eigenvalues j < hB.eigenvalues i := (hx j).trans_le hle
  have hsec := (hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)).1 (hB.eigenvalues_mem_spectrum_real i)
  rcases le_or_gt c 0 with hc | hc
  · exact hA.notMem_spectrum_add_smul_vecMulVec_of_nonpos hc u hμA
      (hB.eigenvalues_mem_spectrum_real i)
  -- Above the spectrum of `A` the secular sum is nondecreasing, so it cannot vanish beyond `x`.
  have hmono : ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - x) ≤ ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - hB.eigenvalues i) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← neg_sub x, ← neg_sub (hB.eigenvalues i), div_neg, div_neg, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 (hx j)) (by linarith)
  nlinarith

/-- **An outlier beyond a negative value of the secular function.** If `x` exceeds every
eigenvalue of the Hermitian matrix `A` and `1 + c * ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - x) < 0`, then
`A + c • u uᴴ` has an eigenvalue greater than `x`. -/
theorem exists_lt_eigenvalues_add_smul_vecMulVec (c : ℝ) (u : n → 𝕜) {x : ℝ}
    (hx : ∀ j, hA.eigenvalues j < x)
    (h : 1 + c * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - x) < 0)
    (hB : (A + (c : 𝕜) • vecMulVec u (star u)).IsHermitian) :
    ∃ i, x < hB.eigenvalues i := by
  set w : n → ℝ := fun j ↦ ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2
  set f : ℝ → ℝ := fun y ↦ 1 + c * ∑ j, w j / (hA.eigenvalues j - y)
  have hw (j : n) : 0 ≤ w j := by positivity
  -- Above the spectrum each term of the secular sum is nonpositive, so `c > 0`.
  have hterm {y : ℝ} (hy : x ≤ y) (j : n) : w j / (hA.eigenvalues j - y) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (hw j) (by linarith [hx j])
  have hc : 0 < c := by
    by_contra! hc
    have : 0 ≤ c * ∑ j, w j / (hA.eigenvalues j - x) :=
      mul_nonneg_of_nonpos_of_nonpos hc (Finset.sum_nonpos fun j _ ↦ hterm le_rfl j)
    exact absurd h (not_lt.2 (by linarith))
  -- Far enough out, the secular function is positive: each term is at least `-w j / (y - x)`.
  set W := ∑ j, w j
  set y := x + 2 * c * W + 1
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hw j
  have hxy : x < y := by nlinarith
  have hfy : 0 < 1 + c * ∑ j, w j / (hA.eigenvalues j - y) := by
    have hlow : -(W / (y - x)) ≤ ∑ j, w j / (hA.eigenvalues j - y) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← neg_sub y, div_neg, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (hw j) (sub_pos.2 hxy) (by linarith [hx j])
    have hcW : c * (W / (y - x)) < 1 := by
      rw [← mul_div_assoc, div_lt_one (sub_pos.2 hxy)]
      nlinarith
    nlinarith
  -- The intermediate value theorem gives a zero of the secular function in `(x, y]`.
  have hcont : ContinuousOn f (Set.Icc x y) := by
    refine continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum _
      fun j _ ↦ continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_))
    exact (sub_neg.2 ((hx j).trans_le ht.1)).ne
  obtain ⟨μ, hμ, hfμ⟩ := intermediate_value_Icc hxy.le hcont ⟨h.le, hfy.le⟩
  have hxμ : x < μ := hμ.1.lt_of_ne (by rintro rfl; exact h.ne hfμ)
  have hμA (j : n) : hA.eigenvalues j < μ := (hx j).trans hxμ
  have hspec := (hA.mem_spectrum_add_smul_vecMulVec_iff c u
    (hA.notMem_spectrum_of_forall_eigenvalues_lt hμA)).2 hfμ
  rw [hB.spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  exact ⟨i, hi ▸ hxμ⟩

/-- **Overlap bound at the top of the spectrum.** Let `x` be a unit eigenvector of
`A + c • u uᴴ` for an eigenvalue `μ` that is at least every eigenvalue of the Hermitian matrix `A`.
Then for every `y > μ`,
`c ^ 2 * ‖uᴴ x‖ ^ 2 * ∑ j, ‖(Uᴴ u) j‖ ^ 2 / (λ j - y) ^ 2 ≤ 1`. Unlike the identity
`Matrix.IsHermitian.norm_star_dotProduct_sq_eq_inv`, this allows `μ` to be an eigenvalue of `A`. -/
theorem sq_mul_norm_star_dotProduct_sq_mul_sum_le_one (c : ℝ) {u x : n → 𝕜} {μ y : ℝ}
    (hμA : ∀ j, hA.eigenvalues j ≤ μ) (hμy : μ < y)
    (hx : (A + (c : 𝕜) • vecMulVec u (star u)) *ᵥ x = (μ : 𝕜) • x) (hx₁ : star x ⬝ᵥ x = 1) :
    c ^ 2 * ‖star u ⬝ᵥ x‖ ^ 2 * ∑ j, ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ u) j‖ ^ 2 /
      (hA.eigenvalues j - y) ^ 2 ≤ 1 := by
  set U := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  -- In the eigenbasis of `A`, the eigenvector equation reads `(μ - λ j) x̂ j = c (uᴴ x) (Uᴴ u) j`.
  have hUA : Uᴴ * A = diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply]
    rw [← star_eq_conjTranspose, ← mul_assoc, ← mul_assoc,
      star_mul_self_of_mem hA.eigenvectorUnitary.property, one_mul]
  have hcoord (j : n) : ((μ : 𝕜) - hA.eigenvalues j) * (Uᴴ *ᵥ x) j =
      (c : 𝕜) * (star u ⬝ᵥ x) * (Uᴴ *ᵥ u) j := by
    have hAx : Uᴴ *ᵥ (A *ᵥ x) = diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ (Uᴴ *ᵥ x) := by
      rw [mulVec_mulVec, hUA, ← mulVec_mulVec]
    have h := congrFun (congrArg (Uᴴ *ᵥ ·) hx) j
    simp only [add_mulVec, mulVec_add, hAx, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      mulVec_smul, Pi.add_apply, Pi.smul_apply, mulVec_diagonal, Function.comp_apply,
      smul_eq_mul] at h
    linear_combination -h
  have hsq (j : n) : (μ - hA.eigenvalues j) ^ 2 * ‖(Uᴴ *ᵥ x) j‖ ^ 2 =
      c ^ 2 * ‖star u ⬝ᵥ x‖ ^ 2 * ‖(Uᴴ *ᵥ u) j‖ ^ 2 := by
    have h := congrArg (‖·‖ ^ 2) (hcoord j)
    simp only [norm_mul, mul_pow, ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs] at h
    linear_combination h
  have hnorm : ∑ j, ‖(Uᴴ *ᵥ x) j‖ ^ 2 = 1 := by
    rw [hA.sum_norm_conjTranspose_eigenvectorUnitary_mulVec_sq, ← RCLike.ofReal_inj (K := 𝕜),
      ofReal_sum_norm_sq_eq_star_dotProduct, hx₁, RCLike.ofReal_one]
  rw [Finset.mul_sum, ← hnorm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpos : 0 < (hA.eigenvalues j - y) ^ 2 := by nlinarith [hμA j]
  rw [← mul_div_assoc, ← hsq, div_le_iff₀ hpos]
  have h1 : (μ - hA.eigenvalues j) ^ 2 ≤ (hA.eigenvalues j - y) ^ 2 := by
    nlinarith [hμA j]
  nlinarith [sq_nonneg ‖(Uᴴ *ᵥ x) j‖]

end Matrix.IsHermitian
