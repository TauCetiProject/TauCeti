/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.Orthonormal.TangentialPart

/-!
# Recovering an endomorphism from its tangential values and one contraction

Let `w` be a unit vector of `ℝᵐ`, write `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` for the parts of the coordinate
vectors orthogonal to `w`, and let `A` be a matrix with `λ ≤ ⟪A w, w⟫`, `λ > 0`. An endomorphism
`S` which is symmetric between `w` and each `τⱼ` is controlled by its values `S τⱼ` up to its
component `⟪S w, w⟫` (`ContinuousLinearMap.norm_sub_smul_smulRight_le`), and that component is
recovered from the contraction `∑ᵢⱼ Aᵢⱼ ⟪S eᵢ, eⱼ⟫` with `A`:

* `TauCeti.PDE.UniformlyEllipticOn.le_matrixBilinearForm_of_norm_eq_one`: a uniformly elliptic
  coefficient field satisfies `λ ≤ ⟪a(x) w, w⟫` on unit vectors `w`, so `A = a(x)` qualifies;
* `TauCeti.PDE.UniformlyEllipticOn.norm_matrixBilinearForm_sub_le_two_mul`: a matrix whose form
  has norm at most `Λ` is within `2Λ` of the coefficient field;
* `TauCeti.PDE.norm_le_sum_norm_apply_add_abs_contraction`:
  `‖S‖ ≤ (2 + 2 m ‖A‖ / λ) ∑ⱼ ‖S τⱼ‖ + |∑ᵢⱼ Aᵢⱼ ⟪S eᵢ, eⱼ⟫| / λ`;
* `TauCeti.PDE.norm_sq_le_sum_norm_apply_sq_add_contraction_sq`: its squared form, for
  `‖A‖ ≤ Λ`.

For `S` a Hessian at a flat boundary with unit normal `w`, the `S τⱼ` are the tangential columns and
the contraction is the non-divergence-form operator with coefficients `A`, so the equation recovers
the normal-normal second derivative.

Two identities describe the contraction `∑ᵢⱼ Aᵢⱼ ⟪N eᵢ, eⱼ⟫` over any index type:

* `TauCeti.PDE.sum_coefficientSymmetricPart_mul_inner_apply_single`: for a self-adjoint `N`, such as
  a weak Hessian, only the symmetric part `(A + Aᵀ) / 2` of `A` enters;
* `TauCeti.PDE.sum_mul_inner_adjoint_comp_comp_apply_single`: contracting a conjugate `T† N T` with
  `A` is contracting `N` with the matrix of the form `(ξ, η) ↦ ⟪T† ξ, A T† η⟫`, which is how the
  operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` transforms under a linear change of variables.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace PDE

variable {m : ℕ}

/-- **The lower ellipticity bound on a unit vector.** If `a` is uniformly elliptic on `Ω`, then
`λ ≤ a(x)(w, w)` at every `x ∈ Ω` and every unit vector `w`: the hypothesis `λ ≤ ⟪A w, w⟫` of the
estimates below for `A = a(x)`. -/
theorem UniformlyEllipticOn.le_matrixBilinearForm_of_norm_eq_one {X : Type*} {Ω : Set X}
    {a : X → Matrix (Fin m) (Fin m) ℝ} {lam Lam : ℝ} (h : UniformlyEllipticOn Ω a lam Lam) {x : X}
    (hx : x ∈ Ω) {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) :
    lam ≤ matrixBilinearForm (a x) w w := by
  simpa only [hw, one_pow, mul_one, matrixBilinearForm_self] using h.lower_bound hx w

/-- A matrix whose form has norm at most `Λ` is within `2Λ` of a uniformly elliptic one: the
deviation `‖a - A‖` from a frozen matrix is at most `2Λ` wherever both forms are bounded by `Λ`. -/
lemma UniformlyEllipticOn.norm_matrixBilinearForm_sub_le_two_mul {X n : Type*} [Fintype n]
    [DecidableEq n] {Ω : Set X} {a : X → Matrix n n ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) {M : Matrix n n ℝ}
    (hM : ‖matrixBilinearForm M‖ ≤ Lam) :
    ‖matrixBilinearForm M - matrixBilinearForm (a x)‖ ≤ 2 * Lam :=
  (norm_sub_le (matrixBilinearForm M) (matrixBilinearForm (a x))).trans (by
    linarith [h.opNorm_matrixBilinearForm_le hx])

/-- **An endomorphism is controlled by its tangential values and one contraction.** Let `w` be a
unit vector of `ℝᵐ`, write `τⱼ = eⱼ - ⟪eⱼ, w⟫ w` for the parts of the coordinate vectors
orthogonal to `w`, and let `A` be a matrix with `λ ≤ ⟪A w, w⟫`. If `S` is symmetric between `w` and
each `τⱼ`, then `S` is bounded by its values `S τⱼ` and by its contraction `∑ᵢⱼ Aᵢⱼ ⟪S eᵢ, eⱼ⟫`
with `A`: the component `⟪S w, w⟫`, which the `S τⱼ` do not see, is recovered from the
contraction. -/
theorem norm_le_sum_norm_apply_add_abs_contraction
    {A : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} (hlam : 0 < lam)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) (hAw : lam ≤ matrixBilinearForm A w w)
    {τ : Fin m → EuclideanSpace ℝ (Fin m)}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hS : ∀ j, ⟪S w, τ j⟫_ℝ = ⟪S (τ j), w⟫_ℝ) :
    ‖S‖ ≤ (2 + 2 * m * ‖matrixBilinearForm A‖ / lam) * ∑ j, ‖S (τ j)‖ +
      |Matrix.contraction A S| / lam := by
  have hS₁norm := S.norm_sub_smul_smulRight_le (EuclideanSpace.basisFun (Fin m) ℝ) hw
    (fun j => by rw [hτ j, EuclideanSpace.basisFun_apply]) hS
  set Q := ∑ j, ‖S (τ j)‖
  set σ := ⟪S w, w⟫_ℝ
  set N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (innerSL ℝ w).smulRight w with hN
  have hNnorm : ‖N‖ ≤ 1 := by
    rw [hN, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hw, one_mul]
  set S₁ := S - σ • N with hS₁
  -- The contraction with `w ⊗ w` is `⟪A w, w⟫`.
  have hcN : Matrix.contraction A N = matrixBilinearForm A w w := by
    rw [Matrix.contraction_apply, matrixBilinearForm_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hN, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hc : Matrix.contraction A S = Matrix.contraction A S₁ + σ * matrixBilinearForm A w w := by
    rw [← hcN, ← smul_eq_mul, ← map_smul, ← map_add, hS₁, sub_add_cancel]
  have hmb : 0 < matrixBilinearForm A w w := hlam.trans_le hAw
  have hσle : lam * |σ| ≤ |Matrix.contraction A S| + m * ‖matrixBilinearForm A‖ * (2 * Q) := by
    have h1 : |σ| * matrixBilinearForm A w w =
        |Matrix.contraction A S - Matrix.contraction A S₁| := by
      rw [hc, add_sub_cancel_left, abs_mul, abs_of_pos hmb]
    calc lam * |σ| ≤ |σ| * matrixBilinearForm A w w := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hAw (abs_nonneg σ)
      _ ≤ |Matrix.contraction A S| + |Matrix.contraction A S₁| := h1 ▸ abs_sub _ _
      _ ≤ _ := by
          gcongr
          exact (Matrix.abs_contraction_le_mul_norm_matrixBilinearForm_mul_norm A S₁).trans
            (mul_le_mul_of_nonneg_left hS₁norm (by positivity))
  have hSle : ‖S‖ ≤ 2 * Q + |σ| := by
    calc ‖S‖ = ‖S₁ + σ • N‖ := by rw [hS₁, sub_add_cancel]
      _ ≤ ‖S₁‖ + ‖σ • N‖ := norm_add_le _ _
      _ ≤ 2 * Q + |σ| * 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ = 2 * Q + |σ| := by rw [mul_one]
  have hσ' : |σ| ≤ (|Matrix.contraction A S| + m * ‖matrixBilinearForm A‖ * (2 * Q)) / lam :=
    (le_div_iff₀ hlam).2 (by rw [mul_comm]; exact hσle)
  calc ‖S‖ ≤ 2 * Q + (|Matrix.contraction A S| +
        m * ‖matrixBilinearForm A‖ * (2 * Q)) / lam := hSle.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The squared form of `TauCeti.PDE.norm_le_sum_norm_apply_add_abs_contraction`, with
`‖A‖ ≤ Λ`: `‖S‖² ≤ 2 m (2 + 2 m Λ / λ)² ∑ⱼ ‖S τⱼ‖² + 2 / λ² (∑ᵢⱼ Aᵢⱼ ⟪S eᵢ, eⱼ⟫)²`. -/
theorem norm_sq_le_sum_norm_apply_sq_add_contraction_sq
    {A : Matrix (Fin m) (Fin m) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hΛ : ‖matrixBilinearForm A‖ ≤ Lam)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) (hAw : lam ≤ matrixBilinearForm A w w)
    {τ : Fin m → EuclideanSpace ℝ (Fin m)}
    (hτ : ∀ j, τ j = EuclideanSpace.single j 1 - ⟪EuclideanSpace.single j 1, w⟫_ℝ • w)
    (S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hS : ∀ j, ⟪S w, τ j⟫_ℝ = ⟪S (τ j), w⟫_ℝ) :
    ‖S‖ ^ 2 ≤ 2 * m * (2 + 2 * m * Lam / lam) ^ 2 * ∑ j, ‖S (τ j)‖ ^ 2 +
      2 / lam ^ 2 * Matrix.contraction A S ^ 2 := by
  set Q := ∑ j, ‖S (τ j)‖
  have hQ2 : Q ^ 2 ≤ m * ∑ j, ‖S (τ j)‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖S (τ j)‖)
  have h1 : ‖S‖ ≤ (2 + 2 * m * Lam / lam) * Q + |Matrix.contraction A S| / lam :=
    (norm_le_sum_norm_apply_add_abs_contraction hlam hw hAw hτ S hS).trans (by gcongr)
  calc ‖S‖ ^ 2 ≤ ((2 + 2 * m * Lam / lam) * Q + |Matrix.contraction A S| / lam) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * ((2 + 2 * m * Lam / lam) * Q) ^ 2 + 2 * (|Matrix.contraction A S| / lam) ^ 2 := by
        nlinarith [sq_nonneg ((2 + 2 * m * Lam / lam) * Q - |Matrix.contraction A S| / lam)]
    _ = 2 * (2 + 2 * m * Lam / lam) ^ 2 * Q ^ 2 + 2 / lam ^ 2 * Matrix.contraction A S ^ 2 := by
        rw [div_pow, sq_abs]
        ring
    _ ≤ 2 * (2 + 2 * m * Lam / lam) ^ 2 * (m * ∑ j, ‖S (τ j)‖ ^ 2) +
          2 / lam ^ 2 * Matrix.contraction A S ^ 2 := by gcongr
    _ = _ := by ring

/-! ### Contractions over a general index type -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Only the symmetric part of the matrix enters a contraction with a self-adjoint
endomorphism.** For `N = N†`, `∑ᵢⱼ Sᵢⱼ ⟪N eᵢ, eⱼ⟫ = ∑ᵢⱼ Aᵢⱼ ⟪N eᵢ, eⱼ⟫` with `S = (A + Aᵀ) / 2`. -/
theorem sum_coefficientSymmetricPart_mul_inner_apply_single (A : Matrix ι ι ℝ)
    {N : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hN : N.adjoint = N) :
    ∑ i, ∑ j, coefficientSymmetricPart A i j *
        ⟪N (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ i, ∑ j, A i j * ⟪N (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  have hsymm (x y : EuclideanSpace ℝ ι) : ⟪N x, y⟫_ℝ = ⟪N y, x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hN, real_inner_comm]
  have hswap : ∑ i, ∑ j, A j i * ⟪N (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ i, ∑ j, A i j * ⟪N (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
  simp only [coefficientSymmetricPart_apply, add_div, add_mul, Finset.sum_add_distrib,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hswap, add_halves]

/-- **A contraction under conjugation.** For endomorphisms `T` and `N` of `ℝⁿ`, contracting the
conjugate `T† N T` with `A` is contracting `N` with the matrix of the form
`(ξ, η) ↦ ⟪T† ξ, A T† η⟫`:
`∑ᵢⱼ Aᵢⱼ ⟪T† N T eᵢ, eⱼ⟫ = ∑ₖₗ ⟪T† eₖ, A T† eₗ⟫ ⟪N eₖ, eₗ⟫`. This is how the non-divergence-form
operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` transforms under a linear change of variables. -/
theorem sum_mul_inner_adjoint_comp_comp_apply_single (A : Matrix ι ι ℝ)
    (T N : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j *
        ⟪(T.adjoint ∘L N ∘L T) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ∑ k, ∑ l, matrixBilinearForm A (T.adjoint (EuclideanSpace.single k 1))
          (T.adjoint (EuclideanSpace.single l 1)) *
        ⟪N (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ := by
  set c : ι → ι → ℝ := fun i k =>
    ⟪EuclideanSpace.single k 1, T (EuclideanSpace.single i 1)⟫_ℝ
  have hexp (i : ι) : T (EuclideanSpace.single i 1) = ∑ k, c i k • EuclideanSpace.single k 1 := by
    simpa [c, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr' (T (EuclideanSpace.single i 1))).symm
  have hcoord (k i : ι) : (T.adjoint (EuclideanSpace.single k 1)).ofLp i = c i k := by
    have h := EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (T.adjoint (EuclideanSpace.single k 1))
    rw [map_one, one_mul] at h
    rw [← h, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hL (i j : ι) : ⟪(T.adjoint ∘L N ∘L T) (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = ∑ k, ∑ l, c i k * c j l *
        ⟪N (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, hexp, hexp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hR (k l : ι) : matrixBilinearForm A (T.adjoint (EuclideanSpace.single k 1))
      (T.adjoint (EuclideanSpace.single l 1)) = ∑ i, ∑ j, c i k * A i j * c j l := by
    simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcoord, hcoord]
    ring
  simp only [hL, hR, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the four sums `(i, j, k, l) ↦ (k, l, i, j)`.
  set n : ι → ι → ℝ := fun k l =>
    ⟪N (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ
  calc ∑ i, ∑ j, ∑ k, ∑ l, A i j * (c i k * c j l * n k l)
      = ∑ i, ∑ k, ∑ j, ∑ l, A i j * (c i k * c j l * n k l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, A i j * (c i k * c j l * n k l) := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, A i j * (c i k * c j l * n k l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, A i j * (c i k * c j l * n k l) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, c i k * A i j * c j l * n k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end General

end PDE

end TauCeti
