/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Count
public import TauCeti.Probability.Determinantal.PolynomialEnsemble
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis

/-!
# The kernel of the Jacobi unitary ensemble

The Jacobi unitary ensemble of size `n` with parameters `α, β > -1` is the law on `(-1, 1) ^ n`
with density proportional to `∏ᵢ (1 - xᵢ) ^ α (1 + xᵢ) ^ β ∏_{i<j} (xᵢ - xⱼ)²` (Forrester,
Chapter 3). Its correlation kernel is built from the orthonormal Jacobi functions

`ψₖ(x) = Pₖ^{(α,β)}(x) √((1 - x) ^ α (1 + x) ^ β) / √hₖ`,

where `hₖ = Polynomial.jacobiNormSq α β k` is the squared norm of the Jacobi polynomial
`Pₖ^{(α,β)}`. These functions are orthonormal in `L²((-1, 1))` for Lebesgue measure by the Jacobi
orthogonality relation (DLMF 18.2.1 with Table 18.3.1). The kernel
`Kₙ(x, y) = ∑_{k<n} ψₖ(x) ψₖ(y)` reproduces itself and has trace `n`. Writing `ℓₖ` for the leading
coefficient of `Pₖ^{(α,β)}`, the determinantal density `det [ψᵢ(xⱼ)]² / n!` is the Jacobi weight
divided by `n! ∏_{k<n} hₖ / ℓₖ²` (`TauCeti.determinantalDensity_eval_mul`), and the normalization
of a finite determinantal ensemble evaluates Selberg's integral at `β = 2` in its Jacobi form:

`∫_{(-1, 1) ^ n} ∏ᵢ (1 - xᵢ) ^ α (1 + xᵢ) ^ β ∏_{i<j} (xᵢ - xⱼ)² dx = n! ∏_{k<n} hₖ / ℓₖ²`.

## Main definitions

* `TauCeti.Probability.jacobiEnsembleFunction α β k`: the orthonormal Jacobi function `ψₖ`.
* `TauCeti.Probability.jacobiKernel α β n`: the Jacobi kernel `∑_{k<n} ψₖ(x) ψₖ(y)`.

## Main results

* `TauCeti.Probability.integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction`: for
  `-1 < α` and `-1 < β` the functions `ψₖ` are orthonormal in `L²((-1, 1))`.
* `TauCeti.Probability.integral_jacobiKernel_mul_jacobiKernel` and
  `TauCeti.Probability.integral_jacobiKernel_mul_jacobiEnsembleFunction`: the kernel reproduces
  itself and fixes each `ψₖ`, `k < n`.
* `TauCeti.Probability.integral_jacobiKernel_self`: `∫_{(-1, 1)} Kₙ(x, x) dx = n`.
* `TauCeti.Probability.jacobiKernel_succ_eq_mul_cdKernel` and
  `TauCeti.Probability.jacobiKernel_succ_of_ne`: the kernel is the Christoffel–Darboux kernel of
  the Jacobi polynomials between square roots of the weight, and its closed form for `x ≠ y`.
* `TauCeti.Probability.jacobiKernel_one`: at `n = 1`,
  `K₁(x, y) = w(x) ^ (1 / 2) w(y) ^ (1 / 2) / h₀` for the weight `w(x) = (1 - x) ^ α (1 + x) ^ β`
  and its total mass `h₀`.
* `TauCeti.Probability.determinantalDensity_jacobiEnsembleFunction` and
  `TauCeti.Probability.det_jacobiKernel`: on `[-1, 1] ^ n` the determinantal density is
  `∏ⱼ w(xⱼ) ∏_{i<j} (xᵢ - xⱼ)² / (n! ∏_{k<n} hₖ / ℓₖ²)`, and the kernel determinant
  `det [Kₙ(xᵢ, xⱼ)]` is `n!` times it.
* `TauCeti.Probability.integral_jacobiWeight_mul_det_vandermonde_sq`: Selberg's integral at
  `β = 2` in its Jacobi form.
* `TauCeti.Probability.determinantalEnsemble_jacobiEnsembleFunction`: the determinantal ensemble
  of the `ψₖ` is Lebesgue measure on `(-1, 1) ^ n` weighted by the normalized density.
* `measureReal_determinantalEnsemble_jacobiEnsembleFunction_particleCount_eq_zero`:
  the probability that no particle lies in `B` is `det (I - [∫_B ψᵢ ψⱼ])`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.2.1.
* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Chapters 3–5.
* M. L. Mehta, *Random Matrices*, 3rd ed., Elsevier (2004), Chapter 17 (Selberg's integral).
* *NIST Digital Library of Mathematical Functions*, 18.2.1 and Table 18.3.1.
-/

public section

noncomputable section

open MeasureTheory Matrix Polynomial Real Set
open scoped Nat

namespace TauCeti.Probability

variable {α β : ℝ} {n : ℕ}

/-! ### The orthonormal Jacobi functions -/

/-- The `k`th **orthonormal Jacobi function** with parameters `α` and `β`,
`ψₖ(x) = Pₖ^{(α,β)}(x) √((1 - x) ^ α (1 + x) ^ β) / √hₖ` for the squared norm
`hₖ = Polynomial.jacobiNormSq α β k`. For `-1 < α` and `-1 < β` these functions are orthonormal
in `L²((-1, 1))` for Lebesgue measure
(`TauCeti.Probability.integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction`); only their
values on `(-1, 1)` matter for the ensemble. -/
def jacobiEnsembleFunction (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (jacobi α β k).eval x * √((1 - x) ^ α * (1 + x) ^ β) / √(jacobiNormSq α β k)

/-- Defining formula for `TauCeti.Probability.jacobiEnsembleFunction`. -/
theorem jacobiEnsembleFunction_def (α β : ℝ) (k : ℕ) (x : ℝ) :
    jacobiEnsembleFunction α β k x =
      (jacobi α β k).eval x * √((1 - x) ^ α * (1 + x) ^ β) / √(jacobiNormSq α β k) :=
  (rfl)

/-- The orthonormal Jacobi functions are the vectors of a Hilbert basis of `L²((-1, 1))`. -/
private theorem exists_hilbertBasis_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))), ∀ k,
      ⇑(b k) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] jacobiEnsembleFunction α β k := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiFunction (𝕜 := ℝ) hα hβ
  refine ⟨b, fun k ↦ (hb k).trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  simp only [jacobiEnsembleFunction_def, Algebra.algebraMap_self, RingHom.id_apply]

/-- The orthonormal Jacobi functions are square integrable on `(-1, 1)`. -/
theorem memLp_two_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    MemLp (jacobiEnsembleFunction α β k) 2 (volume.restrict (Ioo (-1) 1)) := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiEnsembleFunction hα hβ
  exact (Lp.memLp (b k)).ae_eq (hb k)

/-- **Orthonormality** of the Jacobi functions: for `-1 < α` and `-1 < β`,
`∫_{(-1, 1)} ψᵢ ψⱼ = if i = j then 1 else 0`. -/
theorem integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β)
    (i j : ℕ) :
    ∫ x in Ioo (-1) 1, jacobiEnsembleFunction α β i x * jacobiEnsembleFunction α β j x =
      if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiEnsembleFunction hα hβ
  rw [← orthonormal_iff_ite.mp b.orthonormal i j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hb i, hb j] with x hi hj
  simp [hi, hj, mul_comm]

/-- Orthonormality of the first `n` Jacobi functions, in the form taken by the determinantal
ensemble API. -/
private theorem integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction (hα : -1 < α)
    (hβ : -1 < β) (i j : Fin n) :
    ∫ x in Ioo (-1) 1, jacobiEnsembleFunction α β i x * star (jacobiEnsembleFunction α β j x) =
      if i = j then 1 else 0 := by
  simp [integral_jacobiEnsembleFunction_mul_jacobiEnsembleFunction hα hβ, Fin.val_inj]

/-! ### The Jacobi kernel -/

/-- The **Jacobi kernel** of size `n` with parameters `α` and `β`,
`Kₙ(x, y) = ∑_{k<n} ψₖ(x) ψₖ(y)` for the orthonormal Jacobi functions
`ψₖ = TauCeti.Probability.jacobiEnsembleFunction α β k`. For `-1 < α` and `-1 < β` it reproduces
itself in `L²((-1, 1))`, and it is the correlation kernel of the Jacobi unitary ensemble with
reference measure Lebesgue measure on `(-1, 1)`. -/
def jacobiKernel (α β : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y

/-- Defining formula for `TauCeti.Probability.jacobiKernel`. -/
theorem jacobiKernel_def (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y = finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y :=
  (rfl)

/-- The Jacobi kernel as a sum over `k < n`. -/
theorem jacobiKernel_eq_sum (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y =
      ∑ k ∈ Finset.range n, jacobiEnsembleFunction α β k x * jacobiEnsembleFunction α β k y := by
  rw [jacobiKernel_def, finiteRankKernel_def]
  simp only [star_trivial]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ jacobiEnsembleFunction α β k x *
    jacobiEnsembleFunction α β k y) n

/-- The Jacobi kernel is symmetric. -/
theorem jacobiKernel_comm (α β : ℝ) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β n x y = jacobiKernel α β n y x := by
  simpa [jacobiKernel_def] using
    star_finiteRankKernel (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x y

/-- **The reproducing identity** of the Jacobi kernel:
`∫_{(-1, 1)} Kₙ(x, z) Kₙ(z, y) dz = Kₙ(x, y)`. -/
theorem integral_jacobiKernel_mul_jacobiKernel (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x y : ℝ) :
    ∫ z in Ioo (-1) 1, jacobiKernel α β n x z * jacobiKernel α β n z y =
      jacobiKernel α β n x y := by
  simp_rw [jacobiKernel_def]
  exact integral_finiteRankKernel_mul_finiteRankKernel
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) x y

/-- The Jacobi kernel fixes the Jacobi functions it is built from:
`∫_{(-1, 1)} Kₙ(x, y) ψₖ(y) dy = ψₖ(x)` for `k < n`. -/
theorem integral_jacobiKernel_mul_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) {k : ℕ}
    (hk : k < n) (x : ℝ) :
    ∫ y in Ioo (-1) 1, jacobiKernel α β n x y * jacobiEnsembleFunction α β k y =
      jacobiEnsembleFunction α β k x := by
  simp_rw [jacobiKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) x ⟨k, hk⟩

/-- The diagonal of the Jacobi kernel integrates to the number of particles:
`∫_{(-1, 1)} Kₙ(x, x) dx = n`. -/
theorem integral_jacobiKernel_self (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in Ioo (-1) 1, jacobiKernel α β n x x = n := by
  simp_rw [jacobiKernel_def]
  simpa using integral_finiteRankKernel_self
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    fun i ↦ by
      simpa using integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ i i

/-- **The Jacobi kernel of size one** is the rank-one kernel of the normalized weight:
`K₁(x, y) = √w(x) √w(y) / h₀` for the Jacobi weight `w(x) = (1 - x) ^ α (1 + x) ^ β` and its
total mass `h₀ = Polynomial.jacobiNormSq α β 0` (`Polynomial.jacobiNormSq_zero`). -/
theorem jacobiKernel_one (hα : -1 < α) (hβ : -1 < β) (x y : ℝ) :
    jacobiKernel α β 1 x y =
      √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) / jacobiNormSq α β 0 := by
  rw [jacobiKernel_eq_sum, Finset.sum_range_one, jacobiEnsembleFunction_def,
    jacobiEnsembleFunction_def]
  simp only [jacobi_zero, eval_one, one_mul]
  rw [div_mul_div_comm, mul_self_sqrt (jacobiNormSq_pos hα hβ 0).le]

/-- The Jacobi kernel of size `n + 1` is the Christoffel–Darboux kernel of the Jacobi
polynomials for the Jacobi measure, times the square roots of the weight at both points. -/
theorem jacobiKernel_succ_eq_mul_cdKernel (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x y : ℝ) :
    jacobiKernel α β (n + 1) x y =
      √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) *
        OrthogonalPolynomials.cdKernel (jacobiMeasure α β) (jacobi α β) n x y := by
  rw [jacobiKernel_eq_sum, OrthogonalPolynomials.cdKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [OrthogonalPolynomials.normSq_jacobi hα hβ, jacobiEnsembleFunction_def,
    jacobiEnsembleFunction_def, div_mul_div_comm, mul_self_sqrt (jacobiNormSq_pos hα hβ k).le]
  ring

/-- **The Christoffel–Darboux formula for the Jacobi kernel**: for `x ≠ y`,
`Kₙ₊₁(x, y) = (ℓₙ / (hₙ ℓₙ₊₁)) √w(x) √w(y)
(Pₙ₊₁^{(α,β)}(x) Pₙ^{(α,β)}(y) - Pₙ^{(α,β)}(x) Pₙ₊₁^{(α,β)}(y)) / (x - y)`, where `ℓₖ` is the
leading coefficient and `hₖ` the squared norm of `Pₖ^{(α,β)}`. -/
theorem jacobiKernel_succ_of_ne (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    jacobiKernel α β (n + 1) x y =
      (jacobi α β n).leadingCoeff / (jacobiNormSq α β n * (jacobi α β (n + 1)).leadingCoeff) *
        √((1 - x) ^ α * (1 + x) ^ β) * √((1 - y) ^ α * (1 + y) ^ β) *
        (((jacobi α β (n + 1)).eval x * (jacobi α β n).eval y -
          (jacobi α β n).eval x * (jacobi α β (n + 1)).eval y) / (x - y)) := by
  rw [jacobiKernel_succ_eq_mul_cdKernel hα hβ, OrthogonalPolynomials.cdKernel_eq
    (OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure hα hβ)
    (OrthogonalPolynomials.isOrthogonal_jacobi hα hβ) n hxy,
    OrthogonalPolynomials.normSq_jacobi hα hβ]
  ring

/-! ### The determinantal density -/

/-- For `-1 < α` and `-1 < β` the coefficient of `xᵏ` in `Pₖ^{(α,β)}` is its nonzero leading
coefficient. -/
private theorem coeff_jacobi_self_eq_leadingCoeff (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    (jacobi α β k).coeff k = (jacobi α β k).leadingCoeff := by
  rw [leadingCoeff, natDegree_jacobi α β k
    (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) k)]

/-- For `-1 < α` and `-1 < β` the normalization `hₖ / ℓₖ²` is positive. -/
private theorem jacobiNormSq_div_leadingCoeff_sq_pos (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    0 < jacobiNormSq α β k / (jacobi α β k).leadingCoeff ^ 2 := by
  have hc : (jacobi α β k).leadingCoeff ≠ 0 := by
    rw [← coeff_jacobi_self_eq_leadingCoeff hα hβ]
    exact coeff_jacobi_self_ne_zero (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) k)
  exact div_pos (jacobiNormSq_pos hα hβ k) (by positivity)

/-- The normalization `∏_{k<n} hₖ / ℓₖ²` is positive. -/
private theorem prod_jacobiNormSq_div_leadingCoeff_sq_pos (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 :=
  Finset.prod_pos fun i _ ↦ jacobiNormSq_div_leadingCoeff_sq_pos hα hβ i

/-- The Jacobi function as a polynomial of degree `k` times the square root of the weight. -/
private theorem jacobiEnsembleFunction_eq_eval_mul (α β : ℝ) (k : ℕ) :
    jacobiEnsembleFunction α β k = fun x ↦
      (C (√(jacobiNormSq α β k))⁻¹ * jacobi α β k).eval x * √((1 - x) ^ α * (1 + x) ^ β) := by
  funext x
  rw [jacobiEnsembleFunction_def, eval_mul, eval_C]
  ring

/-- **The Jacobi unitary density is determinantal**: on `[-1, 1] ^ n` the determinantal density
`det [ψᵢ(xⱼ)]² / n!` of the orthonormal Jacobi functions is the Jacobi weight
`∏ⱼ (1 - xⱼ) ^ α (1 + xⱼ) ^ β ∏_{i<j} (xᵢ - xⱼ)²` divided by `n! ∏_{k<n} hₖ / ℓₖ²`, where `hₖ`
is the squared norm and `ℓₖ` the leading coefficient of `Pₖ^{(α,β)}`. -/
theorem determinantalDensity_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (-1) 1) :
    determinantalDensity (fun k : Fin n ↦ jacobiEnsembleFunction α β k) x =
      (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
        (n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2) := by
  have hc (i : Fin n) :
      ((C (√(jacobiNormSq α β i))⁻¹ * jacobi α β (i : ℕ)).coeff i) ^ 2 =
        (jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2)⁻¹ := by
    rw [coeff_C_mul, coeff_jacobi_self_eq_leadingCoeff hα hβ, mul_pow, inv_pow,
      sq_sqrt (jacobiNormSq_pos hα hβ i).le, inv_div, div_eq_inv_mul]
  have hg (j : Fin n) :
      √((1 - x j) ^ α * (1 + x j) ^ β) ^ 2 = (1 - x j) ^ α * (1 + x j) ^ β := by
    have h1 : 0 ≤ 1 - x j := by linarith [(hx j).2]
    have h2 : 0 ≤ 1 + x j := by linarith [(hx j).1]
    exact sq_sqrt (mul_nonneg (rpow_nonneg h1 α) (rpow_nonneg h2 β))
  have h := determinantalDensity_eval_mul
    (fun i : Fin n ↦ C (√(jacobiNormSq α β i))⁻¹ * jacobi α β (i : ℕ))
    (fun i ↦ (natDegree_C_mul_le _ _).trans (natDegree_jacobi_le α β i))
    (fun y ↦ √((1 - y) ^ α * (1 + y) ^ β)) x
  beta_reduce at h
  simp_rw [jacobiEnsembleFunction_eq_eval_mul]
  rw [h, ← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦ hc i,
    Finset.prod_congr rfl fun j _ ↦ hg j, Finset.prod_inv_distrib]
  field_simp

/-- The kernel determinants of the Jacobi kernel: on `[-1, 1] ^ n`,
`det [Kₙ(xᵢ, xⱼ)] = ∏ⱼ (1 - xⱼ) ^ α (1 + xⱼ) ^ β ∏_{i<j} (xᵢ - xⱼ)² / ∏_{k<n} hₖ / ℓₖ²`. -/
theorem det_jacobiKernel (hα : -1 < α) (hβ : -1 < β) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Icc (-1) 1) :
    det (Matrix.of fun i j ↦ jacobiKernel α β n (x i) (x j)) =
      (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
        ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 := by
  have hZ := prod_jacobiNormSq_div_leadingCoeff_sq_pos hα hβ n
  have h := determinantalDensity_jacobiEnsembleFunction hα hβ hx
  rw [determinantalDensity_eq_re_det_finiteRankKernel_div_factorial, Fintype.card_fin,
    RCLike.re_to_real, div_eq_div_iff (by positivity) (by positivity)] at h
  simp only [jacobiKernel_def]
  rw [eq_div_iff hZ.ne']
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination h

/-! ### Selberg's integral and the ensemble -/

/-- **Selberg's integral at `β = 2`, Jacobi form**: for `-1 < α` and `-1 < β`,
`∫_{(-1, 1) ^ n} ∏ⱼ (1 - xⱼ) ^ α (1 + xⱼ) ^ β ∏_{i<j} (xᵢ - xⱼ)² dx = n! ∏_{k<n} hₖ / ℓₖ²`, where
`hₖ` is the squared norm and `ℓₖ` the leading coefficient of `Pₖ^{(α,β)}`. -/
theorem integral_jacobiWeight_mul_det_vandermonde_sq (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1,
        (∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 =
      n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2 := by
  have h := integral_determinantalDensity (μ := volume.restrict (Ioo (-1 : ℝ) 1))
    (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
    (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ)
  rw [← Measure.restrict_pi_pi, ← volume_pi, setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    fun x hx ↦ determinantalDensity_jacobiEnsembleFunction hα hβ fun j ↦
      Ioo_subset_Icc_self (hx j trivial),
    integral_div] at h
  have hZ := prod_jacobiNormSq_div_leadingCoeff_sq_pos hα hβ n
  exact (div_eq_one_iff_eq (by positivity)).mp h

/-- **The Jacobi unitary ensemble is determinantal**: the labelled determinantal ensemble of the
orthonormal Jacobi functions `ψₖ`, `k < n`, with reference measure Lebesgue measure on `(-1, 1)`,
is the measure on `(-1, 1) ^ n` with density
`∏ⱼ (1 - xⱼ) ^ α (1 + xⱼ) ^ β ∏_{i<j} (xᵢ - xⱼ)² / (n! ∏_{k<n} hₖ / ℓₖ²)` against Lebesgue
measure. -/
theorem determinantalEnsemble_jacobiEnsembleFunction (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    determinantalEnsemble (volume.restrict (Ioo (-1) 1))
        (fun k : Fin n ↦ jacobiEnsembleFunction α β k) =
      (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal ((∏ j, (1 - x j) ^ α * (1 + x j) ^ β) * det (vandermonde x) ^ 2 /
          (n ! * ∏ i : Fin n, jacobiNormSq α β i / (jacobi α β i).leadingCoeff ^ 2)) := by
  rw [determinantalEnsemble_def, ← Measure.restrict_pi_pi, ← volume_pi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
  rw [determinantalDensity_jacobiEnsembleFunction hα hβ fun j ↦
    Ioo_subset_Icc_self (hx j trivial)]

/-- **Gap probabilities of the Jacobi unitary ensemble**: no particle lies in the window `B` with
probability `det (I - [∫_{B ∩ (-1, 1)} ψᵢ ψⱼ])`, a determinant of size `n`. -/
theorem measureReal_determinantalEnsemble_jacobiEnsembleFunction_particleCount_eq_zero
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {B : Set ℝ}
    (hB : NullMeasurableSet B (volume.restrict (Ioo (-1) 1))) :
    (determinantalEnsemble (volume.restrict (Ioo (-1) 1))
        (fun k : Fin n ↦ jacobiEnsembleFunction α β k)).real {x | particleCount x B = 0} =
      det (1 - Matrix.of fun i j : Fin n ↦ ∫ x in B ∩ Ioo (-1) 1,
        jacobiEnsembleFunction α β i x * jacobiEnsembleFunction α β j x) := by
  simpa [Measure.restrict_restrict' measurableSet_Ioo] using
    measureReal_determinantalEnsemble_particleCount_eq_zero
      (fun k : Fin n ↦ memLp_two_jacobiEnsembleFunction hα hβ k)
      (integral_jacobiEnsembleFunction_mul_star_jacobiEnsembleFunction hα hβ) hB

end TauCeti.Probability
