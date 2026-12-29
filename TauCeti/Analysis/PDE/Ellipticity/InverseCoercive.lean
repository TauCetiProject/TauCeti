/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict

import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Inverse-coercive ellipticity

For nonsymmetric matrices, a lower bound on the quadratic form of the inverse is different
from an upper operator bound. This file defines almost-everywhere inverse-coercive
ellipticity and converts it to the operator-bound convention used by the energy estimates.
The forward conversion keeps the upper constant; the reverse conversion changes an operator
bound `M` to `M² / λ`, so a bound `ratio` for the ellipticity ratio becomes `ratio²`
(`TauCeti.PDE.UniformlyEllipticOn.sq_div_le_sq_mul_of_le_mul`). Neither conversion requires
symmetry or coefficient continuity. For symmetric coefficients both predicates are the Loewner
bounds `λ I ≤ a(x) ≤ Λ I`, and a separate conversion keeps the constants
(`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE_of_ae_isSymm`).

The forward conversion changes the field on a null set. The new field is either elliptic everywhere,
agreeing with the old one almost everywhere on the domain
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`), or elliptic on the domain,
agreeing with the old one almost everywhere on the whole space and everywhere off the domain
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn`).

For nonsymmetric coefficients neither general conversion is an identity of constants. In the
plane, with `J = !![0, -1; 1, 0]`, the constant coefficient `1 + k J` has least operator constant
`√(1 + k²)`
(`TauCeti.PDE.isLeast_uniformlyEllipticOn_one_add_smul_skew`) and least inverse-coercive constant
`1 + k²` (`TauCeti.PDE.isLeast_isUniformlyEllipticAE_one_add_smul_skew`), both with lower
constant `1`: the conversion from operator to inverse-coercive constants is exact on it, and the
other one is not when `k ≠ 0`. The variable coefficient `1 + x₀ J` on the disc `B(0, r)` has least
operator constant `√(1 + r²)`
(`TauCeti.PDE.isLeast_uniformlyEllipticOn_one_add_coord_smul_skew_ball`) and least inverse-coercive
constant `1 + r²` (`TauCeti.PDE.isLeast_isUniformlyEllipticAE_one_add_coord_smul_skew_ball`): on
the unit disc, `√2` and `2`.

Inverse coercivity gives `‖A ξ‖² ≤ Λ ξ · A ξ`, so an inverse-coercive matrix `A` is close to a
multiple of the identity: the map `ξ ↦ ξ - Λ⁻¹ A ξ` has norm at most `√(1 - λ / Λ) < 1`
(`TauCeti.PDE.norm_sub_inv_smul_toEuclideanCLM_apply_le`), so the operator `-div (a ∇u)` is a
perturbation of a multiple of the Laplacian.

The inverse-coercive convention and the argument deriving the mixed bound follow
S. Armstrong and J. Kempe, *Formalization of De Giorgi–Nash–Moser theory in Lean*
(arXiv:2604.05984), specifically the `EllipticCoeff`, `quadratic_upper` and `mixed_bound`
construction. No formalization code is copied.
-/

public section

open MeasureTheory Set Matrix
open scoped Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℝ} {lam Lam M : ℝ}

/-- A positive quadratic lower bound makes even a nonsymmetric real matrix invertible. -/
theorem isUnit_of_quadratic_lower_bound (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ)) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hvw
  have hz : A *ᵥ (v - w) = 0 := by simp [mulVec_sub, hvw]
  have h := hA (WithLp.toLp 2 (v - w))
  simp only [hz, dotProduct_zero] at h
  have hn : ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℝ ι)‖ = 0 := by
    have hs := nonpos_of_mul_nonpos_right h hlam
    nlinarith [norm_nonneg (WithLp.toLp 2 (v - w) : EuclideanSpace ℝ ι)]
  have hz' : v - w = 0 := by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp hn)
  exact sub_eq_zero.mp hz'

/-- Inverse coercivity controls the squared norm of the image by its diagonal energy. -/
theorem norm_mulVec_sq_le_of_inverse_lower_bound (hLam : 0 < Lam)
    (hinv : ∀ ξ : EuclideanSpace ℝ ι,
      Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ)) (ξ : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      Lam * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
  have hA := Matrix.isUnit_nonsing_inv_iff.mp
    (isUnit_of_quadratic_lower_bound (inv_pos.mpr hLam) hinv)
  have h := hinv (WithLp.toLp 2 (A *ᵥ ξ))
  rw [WithLp.ofLp_toLp, mulVec_mulVec,
    A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det A).mp hA), one_mulVec,
    dotProduct_comm] at h
  exact (inv_mul_le_iff₀ hLam).mp h

/-- **Inverse-coercive matrices are close to a multiple of the identity.** If a matrix `A`, not
necessarily symmetric, satisfies `λ ‖ξ‖² ≤ ξ · A ξ` and `Λ⁻¹ ‖ξ‖² ≤ ξ · A⁻¹ ξ` for every `ξ`, with
`0 < λ ≤ Λ`, then `‖ξ - Λ⁻¹ A ξ‖ ≤ √(1 - λ / Λ) ‖ξ‖`: inverse coercivity gives
`‖A ξ‖² ≤ Λ ξ · A ξ`, so `‖ξ - Λ⁻¹ A ξ‖² ≤ ‖ξ‖² - Λ⁻¹ ξ · A ξ`. -/
theorem norm_sub_inv_smul_toEuclideanCLM_apply_le (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hlower : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hinv : ∀ ξ : EuclideanSpace ℝ ι, Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))
    (ξ : EuclideanSpace ℝ ι) :
    ‖ξ - Lam⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ≤ √(1 - lam / Lam) * ‖ξ‖ := by
  have hLam : 0 < Lam := hlam.trans_le hle
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ^ 2 ≤ Lam * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
    simpa only [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp] using
      norm_mulVec_sq_le_of_inverse_lower_bound hLam hinv ξ
  have h1 : 0 ≤ 1 - lam / Lam := sub_nonneg.2 ((div_le_one hLam).2 hle)
  rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul h1]
  refine Real.le_sqrt_of_sq_le ?_
  rw [@norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLam.le),
    Matrix.inner_toEuclideanCLM, mul_pow]
  calc ‖ξ‖ ^ 2 - 2 * (Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ))) +
        Lam⁻¹ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ‖ ^ 2
      ≤ ‖ξ‖ ^ 2 - 2 * (Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ))) +
          Lam⁻¹ ^ 2 * (Lam * (ξ ⬝ᵥ (A *ᵥ ξ))) := by gcongr
    _ = ‖ξ‖ ^ 2 - Lam⁻¹ * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
        field_simp
        ring
    _ ≤ ‖ξ‖ ^ 2 - Lam⁻¹ * (lam * ‖ξ‖ ^ 2) := by
        gcongr
        exact hlower ξ
    _ = (1 - lam / Lam) * ‖ξ‖ ^ 2 := by ring

/-- Inverse coercivity implies the mixed bound with the same upper constant. -/
theorem abs_dotProduct_mulVec_le_of_inverse_lower_bound (hLam : 0 < Lam)
    (hinv : ∀ ξ : EuclideanSpace ℝ ι,
      Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ)) (η ξ : EuclideanSpace ℝ ι) :
    |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (A *ᵥ ξ)
  have hcs (ζ : EuclideanSpace ℝ ι) : |ζ ⬝ᵥ (A *ᵥ ξ)| ≤ ‖ζ‖ * ‖v‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, v, dotProduct_comm] using
      abs_real_inner_le_norm ζ v
  have he : ‖v‖ ^ 2 ≤ Lam * (ξ ⬝ᵥ (A *ᵥ ξ)) :=
    norm_mulVec_sq_le_of_inverse_lower_bound hLam hinv ξ
  have hn : ‖v‖ ≤ Lam * ‖ξ‖ := by
    have hc := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hcs ξ)) hLam.le
    by_cases hv : v = 0
    · simpa only [hv, norm_zero] using mul_nonneg hLam.le (norm_nonneg ξ)
    exact le_of_mul_le_mul_left (by nlinarith [he, hc]) (norm_pos_iff.mpr hv)
  exact (hcs η).trans (by nlinarith [norm_nonneg η])

/-- An operator bound and coercivity give inverse coercivity with constant `M² / λ`. -/
theorem inverse_quadratic_lower_bound_of_bounds (hlam : 0 < lam)
    (hlower : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hupper : ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (A *ᵥ ξ)| ≤ M * ‖η‖ * ‖ξ‖) (ξ : EuclideanSpace ℝ ι) :
    (M ^ 2 / lam)⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hM : 0 < M := by
    have hn : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hle := (hlower ξ).trans ((le_abs_self _).trans (hupper ξ ξ))
    have : lam ≤ M := (mul_le_mul_iff_left₀ hn).mp (by nlinarith [hle])
    exact hlam.trans_le this
  have hA := isUnit_of_quadratic_lower_bound hlam hlower
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (A⁻¹ *ᵥ ξ)
  have hav : A *ᵥ v = ξ := by
    simp [v, mulVec_mulVec, A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  have hl := hlower v
  rw [hav, dotProduct_comm] at hl
  have hu := hupper ξ v
  rw [hav] at hu
  have hself : ξ ⬝ᵥ ξ = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_self_eq_norm_sq ξ
  rw [hself, abs_of_nonneg (sq_nonneg _)] at hu
  have hn : ‖ξ‖ ≤ M * ‖v‖ :=
    le_of_mul_le_mul_left (by nlinarith [hu]) (norm_pos_iff.mpr hξ)
  have hs : ‖ξ‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg ξ) hn]
  rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM)]
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg M)
  have hh' := mul_le_mul_of_nonneg_left hs hlam.le
  simpa only [v, WithLp.ofLp_toLp] using le_trans hh' (by nlinarith [hh])

/-- For a symmetric matrix, the Loewner bounds `λ I ≤ A ≤ Λ I` give inverse coercivity with the
same upper constant `Λ`: `ξ · A⁻¹ ξ ≥ Λ⁻¹ ‖ξ‖²`. -/
theorem inverse_quadratic_lower_bound_of_isSymm (hlam : 0 < lam) (hA : A.IsSymm)
    (hlower : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hupper : ∀ ξ : EuclideanSpace ℝ ι, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * ‖ξ‖ ^ 2)
    (ξ : EuclideanSpace ℝ ι) :
    Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hLam : 0 < Lam := by
    have : lam * ‖ξ‖ ^ 2 ≤ Lam * ‖ξ‖ ^ 2 := (hlower ξ).trans (hupper ξ)
    exact hlam.trans_le ((mul_le_mul_iff_left₀ hn).mp this)
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_quadratic_lower_bound hlam hlower)
  have hself : (ξ : ι → ℝ) ⬝ᵥ ξ = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_self_eq_norm_sq ξ
  -- With `v = A⁻¹ ξ` and `c = Λ⁻¹`, the energy of `v - c ξ` is
  -- `ξ · A⁻¹ ξ - 2 c ‖ξ‖² + c² ξ · A ξ ≤ ξ · A⁻¹ ξ - c ‖ξ‖²`, and it is nonnegative.
  set v := A⁻¹ *ᵥ (ξ : ι → ℝ)
  set c := Lam⁻¹
  have hAv : A *ᵥ v = ξ := by simp [v, mulVec_mulVec, A.mul_nonsing_inv hdet]
  have hvA : v ᵥ* A = ξ := by rw [← mulVec_transpose, hA.eq, hAv]
  have henergy := (mul_nonneg hlam.le (sq_nonneg _)).trans
    (hlower (WithLp.toLp 2 (v - c • (ξ : ι → ℝ))))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hAv] at henergy
  rw [dotProduct_mulVec, hvA, dotProduct_comm v, hself] at henergy
  have hc0 : 0 ≤ c := inv_nonneg.2 hLam.le
  have hcLam : c * Lam = 1 := inv_mul_cancel₀ hLam.ne'
  have hc : c * (c * (ξ ⬝ᵥ (A *ᵥ ξ))) ≤ c * ‖ξ‖ ^ 2 :=
    calc c * (c * (ξ ⬝ᵥ (A *ᵥ ξ))) ≤ c * (c * (Lam * ‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hupper ξ) hc0) hc0
      _ = c * ‖ξ‖ ^ 2 := by linear_combination (c * ‖ξ‖ ^ 2) * hcLam
  linarith

variable {X : Type*} [MeasurableSpace X] {mu : Measure X} {Ω Ω' : Set X}
  {a b : X → Matrix ι ι ℝ}

/-- Almost-everywhere inverse-coercive ellipticity: both `a` and its inverse have positive
quadratic lower bounds, with constants `λ` and `Λ⁻¹`. No symmetry is required. -/
def IsUniformlyEllipticAE (mu : Measure X) (Ω : Set X) (a : X → Matrix ι ι ℝ)
    (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ∀ᵐ x ∂mu.restrict Ω,
    (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) ∧
      ∀ ξ : EuclideanSpace ℝ ι, Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ ((a x)⁻¹ *ᵥ ξ)

/-- The two quadratic lower bounds characterize inverse-coercive ellipticity. -/
theorem isUniformlyEllipticAE_iff : IsUniformlyEllipticAE mu Ω a lam Lam ↔
    0 < lam ∧ lam ≤ Lam ∧ ∀ᵐ x ∂mu.restrict Ω,
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) ∧
        ∀ ξ : EuclideanSpace ℝ ι, Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ ((a x)⁻¹ *ᵥ ξ) := Iff.rfl

namespace IsUniformlyEllipticAE

/-- The lower ellipticity constant is positive. -/
@[grind →]
theorem pos (h : IsUniformlyEllipticAE mu Ω a lam Lam) : 0 < lam := h.1

/-- The constants of inverse-coercive ellipticity are ordered. -/
@[grind →]
theorem le (h : IsUniformlyEllipticAE mu Ω a lam Lam) : lam ≤ Lam := h.2.1

/-- Both quadratic lower bounds hold on a common full-measure set, for every vector. -/
theorem ae_bounds (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∀ᵐ x ∂mu.restrict Ω,
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) ∧
        ∀ ξ : EuclideanSpace ℝ ι, Lam⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ ((a x)⁻¹ *ᵥ ξ) := h.2.2

/-- The principal matrix is invertible almost everywhere in the domain. -/
theorem ae_isUnit (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∀ᵐ x ∂mu.restrict Ω, IsUnit (a x) :=
  h.ae_bounds.mono fun _ hx => isUnit_of_quadratic_lower_bound h.pos hx.1

/-- Inverse-coercive ellipticity supplies the mixed bound with the same `Λ`. -/
theorem ae_upper_bound (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∀ᵐ x ∂mu.restrict Ω, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  filter_upwards [h.ae_bounds] with x hx
  exact abs_dotProduct_mulVec_le_of_inverse_lower_bound (h.pos.trans_le h.le) hx.2

/-- Lowering the positive lower constant and raising the upper constant preserves
inverse-coercive ellipticity. -/
theorem mono_constants (h : IsUniformlyEllipticAE mu Ω a lam Lam) {lam' Lam' : ℝ}
    (hlam' : 0 < lam') (hle : lam' ≤ lam) (hLam : Lam ≤ Lam') :
    IsUniformlyEllipticAE mu Ω a lam' Lam' := by
  refine ⟨hlam', hle.trans (h.le.trans hLam), ?_⟩
  filter_upwards [h.ae_bounds] with x hx
  exact ⟨fun ξ => (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hx.1 ξ),
    fun ξ => (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h.pos.trans_le h.le) hLam) (sq_nonneg _)).trans (hx.2 ξ)⟩

/-- Restricting the domain preserves inverse-coercive ellipticity. -/
theorem mono_set (h : IsUniformlyEllipticAE mu Ω a lam Lam) (hΩ : Ω' ⊆ Ω) :
    IsUniformlyEllipticAE mu Ω' a lam Lam :=
  ⟨h.pos, h.le, h.ae_bounds.filter_mono (ae_mono (Measure.restrict_mono hΩ le_rfl))⟩

/-- Changing the coefficient field on a null set preserves inverse-coercive ellipticity. -/
theorem congr_ae (h : IsUniformlyEllipticAE mu Ω a lam Lam)
    (hab : a =ᵐ[mu.restrict Ω] b) : IsUniformlyEllipticAE mu Ω b lam Lam := by
  refine ⟨h.pos, h.le, ?_⟩
  filter_upwards [h.ae_bounds, hab] with x hx habx
  simpa only [← habx] using hx

/-- Multiplying the coefficient field by `c > 0` multiplies both constants of inverse-coercive
ellipticity by `c`, so the ratio `Λ / λ` is unchanged. -/
theorem const_smul (h : IsUniformlyEllipticAE mu Ω a lam Lam) {c : ℝ} (hc : 0 < c) :
    IsUniformlyEllipticAE mu Ω (c • a) (c * lam) (c * Lam) := by
  refine ⟨mul_pos hc h.pos, mul_le_mul_of_nonneg_left h.le hc.le, ?_⟩
  filter_upwards [h.ae_bounds, h.ae_isUnit] with x hx hu
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · simp only [Pi.smul_apply, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    gcongr
    exact hx.1 ξ
  · simp only [Pi.smul_apply, Matrix.inv_smul (a x) c ((isUnit_iff_isUnit_det _).mp hu),
      invOf_eq_inv, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv, mul_assoc]
    gcongr
    exact hx.2 ξ

/-- Transposing the coefficient field preserves inverse-coercive ellipticity with the same
constants: `ξ · aᵀ ξ = ξ · a ξ` and `ξ · (aᵀ)⁻¹ ξ = ξ · a⁻¹ ξ`. -/
theorem transpose (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    IsUniformlyEllipticAE mu Ω (fun x => (a x)ᵀ) lam Lam := by
  refine ⟨h.pos, h.le, h.ae_bounds.mono fun x hx => ?_⟩
  simpa only [← transpose_nonsing_inv, dotProduct_transpose_mulVec] using hx

/-- The principal bilinear form is essentially bounded by the inverse-coercive upper
constant, as required for boundedness of the energy form. -/
theorem ae_opNorm_matrixBilinearForm_le (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∀ᵐ x ∂mu.restrict Ω, ‖matrixBilinearForm (a x)‖ ≤ Lam := by
  filter_upwards [h.ae_upper_bound] with x hx
  exact matrixBilinearForm_opNorm_le_of_upper_bound (a x) (h.pos.le.trans h.le) hx

/-- An inverse-coercive field satisfies the pointwise operator-bound predicate at almost every
point, with the same constants. -/
theorem ae_uniformlyEllipticOn_singleton (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∀ᵐ x ∂mu.restrict Ω, UniformlyEllipticOn {x} a lam Lam := by
  filter_upwards [h.ae_bounds, h.ae_upper_bound] with x hx hu
  rw [uniformlyEllipticOn_iff]
  refine ⟨h.pos, h.le, ?_⟩
  rintro y rfl
  simpa only [Matrix.toQuadraticForm'_apply] using And.intro hx.1 hu

/-- An inverse-coercive field has an almost-everywhere equal representative satisfying
the pointwise operator-bound predicate everywhere, with the same constants. Thus pointwise
energy and regularity estimates can be used without requiring an open full-measure subset. -/
theorem exists_ae_eq_uniformlyEllipticOn (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu.restrict Ω] b ∧
      UniformlyEllipticOn univ b lam Lam :=
  have ⟨b, hb, hab⟩ := exists_uniformlyEllipticOn_univ_and_forall_eq h.pos h.le a
  ⟨b, h.ae_uniformlyEllipticOn_singleton.mono fun x hx => (hab x hx).symm, hb⟩

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

/-- An inverse-coercive field on a set `Ω` agrees almost everywhere, on `Ω` and off it, with a
field satisfying the pointwise operator-bound predicate on `Ω`, with the same constants: the field
only changes on a null subset of `Ω`, and is unchanged off `Ω`. So properties of the field on the
whole space that do not see null sets, such as its mean oscillation, are kept. Compare
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`, whose representative is
elliptic everywhere but only agrees with the field on `Ω`. -/
theorem exists_ae_eq_and_eqOn_compl_and_uniformlyEllipticOn
    (h : IsUniformlyEllipticAE mu Ω a lam Lam) :
    ∃ b : X → Matrix ι ι ℝ, a =ᵐ[mu] b ∧ EqOn a b Ωᶜ ∧ UniformlyEllipticOn Ω b lam Lam := by
  classical
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine ⟨Ω.piecewise b a, ?_, fun x hx => (piecewise_eq_of_notMem Ω b a hx).symm,
    (hb.mono_set (subset_univ Ω)).congr fun x hx => piecewise_eq_of_mem Ω b a hx⟩
  filter_upwards [ae_imp_of_ae_restrict hab] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [piecewise_eq_of_mem Ω b a hxΩ, hx hxΩ]
  · rw [piecewise_eq_of_notMem Ω b a hxΩ]

end IsUniformlyEllipticAE

/-- Pointwise operator-bound ellipticity with constants `(λ, M)` implies almost-everywhere
inverse-coercive ellipticity with constants `(λ, M² / λ)`, not generally `(λ, M)`. -/
theorem UniformlyEllipticOn.isUniformlyEllipticAE (h : UniformlyEllipticOn Ω a lam M)
    (hΩ : NullMeasurableSet Ω mu) :
    IsUniformlyEllipticAE mu Ω a lam (M ^ 2 / lam) := by
  have hconst : lam ≤ M ^ 2 / lam :=
    (le_div_iff₀ h.pos).mpr (by nlinarith [mul_self_le_mul_self h.pos.le h.le])
  refine ⟨h.pos, hconst, ?_⟩
  filter_upwards [ae_restrict_mem₀ hΩ] with x hx
  have hl : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
    simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx
  exact ⟨hl, inverse_quadratic_lower_bound_of_bounds h.pos hl (h.upper_bound hx)⟩

/-- For a coefficient field that is symmetric almost everywhere, pointwise operator-bound
ellipticity with constants `(λ, Λ)` implies almost-everywhere inverse-coercive ellipticity with
the same constants `(λ, Λ)`: for symmetric matrices both predicates are the Loewner bounds
`λ I ≤ a(x) ≤ Λ I`. -/
theorem UniformlyEllipticOn.isUniformlyEllipticAE_of_ae_isSymm
    (h : UniformlyEllipticOn Ω a lam Lam) (hsymm : ∀ᵐ x ∂mu.restrict Ω, (a x).IsSymm)
    (hΩ : NullMeasurableSet Ω mu) :
    IsUniformlyEllipticAE mu Ω a lam Lam := by
  refine ⟨h.pos, h.le, ?_⟩
  filter_upwards [ae_restrict_mem₀ hΩ, hsymm] with x hx hxs
  have hl : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
    simpa only [Matrix.toQuadraticForm'_apply] using h.lower_bound hx
  exact ⟨hl, inverse_quadratic_lower_bound_of_isSymm h.pos hxs hl fun ξ => by
    simpa only [Matrix.toQuadraticForm'_apply] using h.toQuadraticForm'_le hx ξ⟩

omit [MeasurableSpace X] in
/-- If `λ ≤ M ≤ ratio · λ`, the upper inverse-coercive constant `M² / λ` produced by
`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE` is at most `ratio ^ 2 · λ`: a bound
`ratio` for the operator-bound ellipticity ratio gives the bound `ratio ^ 2` for the
inverse-coercive one. -/
theorem UniformlyEllipticOn.sq_div_le_sq_mul_of_le_mul (h : UniformlyEllipticOn Ω a lam M)
    {ratio : ℝ} (hratio : M ≤ ratio * lam) : M ^ 2 / lam ≤ ratio ^ 2 * lam := by
  have hlam := h.pos
  have hM : 0 ≤ M := hlam.le.trans h.le
  rw [div_le_iff₀ hlam]
  nlinarith [mul_le_mul hratio hratio hM (hM.trans hratio)]

/-! ### The planar coefficient `1 + k J`

With `J = !![0, -1; 1, 0]`, the constant coefficient `1 + k J = !![1, -k; k, 1]` has the quadratic
form `ξ ↦ ‖ξ‖²`, operator norm `√(1 + k²)` and inverse `(1 + k²)⁻¹ (1 - k J)`, whose quadratic form
is `ξ ↦ ‖ξ‖² / (1 + k²)`. So its least operator-bound constant with lower constant `1` is
`√(1 + k²)`, and its least inverse-coercive constant is `1 + k²`. The conversion
`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE` from operator constants `(1, M)` to
inverse-coercive constants `(1, M²)` is exact here, while the conversion
`TauCeti.PDE.IsUniformlyEllipticAE.ae_upper_bound` in the other direction keeps `1 + k²`, which
exceeds `√(1 + k²)` when `k ≠ 0`. Neither conversion is an identity of constants. -/

section Skew

variable {X : Type*} {s : Set X}

private theorem dotProduct_mulVec_one_add_smul_skew (k : ℝ) (η ξ : EuclideanSpace ℝ (Fin 2)) :
    η ⬝ᵥ ((1 + k • !![(0 : ℝ), -1; 1, 0]) *ᵥ ξ) =
      η 0 * ξ 0 + η 1 * ξ 1 + k * (η 1 * ξ 0 - η 0 * ξ 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.one_apply]
  ring

/-- The coefficient `1 + k J` has the quadratic form `ξ ↦ ‖ξ‖²`. -/
theorem dotProduct_mulVec_one_add_smul_skew_self (k : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ⬝ᵥ ((1 + k • !![(0 : ℝ), -1; 1, 0]) *ᵥ ξ) = ‖ξ‖ ^ 2 := by
  rw [dotProduct_mulVec_one_add_smul_skew, EuclideanSpace.norm_sq_fin_two]
  ring

/-- The coefficient `1 + k J` satisfies the mixed bound `|η · (1 + k J) ξ| ≤ √(1 + k²) ‖η‖ ‖ξ‖`. -/
theorem abs_dotProduct_mulVec_one_add_smul_skew_le (k : ℝ) (η ξ : EuclideanSpace ℝ (Fin 2)) :
    |η ⬝ᵥ ((1 + k • !![(0 : ℝ), -1; 1, 0]) *ᵥ ξ)| ≤ √(1 + k ^ 2) * ‖η‖ * ‖ξ‖ := by
  rw [dotProduct_mulVec_one_add_smul_skew, mul_assoc, ← Real.sqrt_sq (norm_nonneg η),
    ← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (by positivity), EuclideanSpace.norm_sq_fin_two,
    EuclideanSpace.norm_sq_fin_two]
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_nonneg (k * (η 0 * ξ 0 + η 1 * ξ 1) - (η 1 * ξ 0 - η 0 * ξ 1)),
    sq_nonneg (η 0 * ξ 1 - η 1 * ξ 0), sq_nonneg (η 0 * ξ 0 + η 1 * ξ 1)]

/-- The inverse of `1 + k J` is `(1 + k²)⁻¹ (1 - k J)`. -/
theorem inv_one_add_smul_skew (k : ℝ) :
    (1 + k • !![(0 : ℝ), -1; 1, 0])⁻¹ = (1 + k ^ 2)⁻¹ • (1 - k • !![(0 : ℝ), -1; 1, 0]) := by
  refine Matrix.inv_eq_right_inv ?_
  have hk : (1 + k ^ 2) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The inverse of the coefficient `1 + k J` has the quadratic form `ξ ↦ ‖ξ‖² / (1 + k²)`. -/
theorem dotProduct_mulVec_inv_one_add_smul_skew_self (k : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ⬝ᵥ ((1 + k • !![(0 : ℝ), -1; 1, 0])⁻¹ *ᵥ ξ) = (1 + k ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
  rw [inv_one_add_smul_skew, smul_mulVec, dotProduct_smul, sub_eq_add_neg, ← neg_smul,
    dotProduct_mulVec_one_add_smul_skew_self, smul_eq_mul]

/-- If the inverse of `1 + k J` satisfies the inverse quadratic bound with upper constant `Λ > 0`,
then `1 + k² ≤ Λ`: test it with `ξ = e₀`. -/
private theorem one_add_sq_le_of_inverse_lower_bound {k Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ ((1 + k • !![(0 : ℝ), -1; 1, 0])⁻¹ *ᵥ ξ)) :
    1 + k ^ 2 ≤ Λ := by
  have h := h (EuclideanSpace.single 0 1)
  rw [dotProduct_mulVec_inv_one_add_smul_skew_self] at h
  simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at h
  exact (inv_le_inv₀ hΛ (by positivity)).1 h

/-- **The operator constant of `1 + k J`.** On a nonempty set, the least upper constant `M` for
which the constant coefficient `1 + k J` is uniformly elliptic with constants `(1, M)` in the
operator-bound convention is `√(1 + k²)`, the operator norm of `1 + k J`. -/
theorem isLeast_uniformlyEllipticOn_one_add_smul_skew (hs : s.Nonempty) (k : ℝ) :
    IsLeast {M | UniformlyEllipticOn s (fun _ ↦ 1 + k • !![(0 : ℝ), -1; 1, 0]) 1 M}
      √(1 + k ^ 2) := by
  refine ⟨uniformlyEllipticOn_iff.2 ⟨one_pos, Real.one_le_sqrt.2 (by nlinarith [sq_nonneg k]),
    fun x _ ↦ ⟨fun ξ ↦ ?_, abs_dotProduct_mulVec_one_add_smul_skew_le k⟩⟩, fun M hM ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, dotProduct_mulVec_one_add_smul_skew_self, one_mul]
  -- Test the mixed bound with `ξ = e₀` and `η = (1 + k J) e₀ = (1, k)`.
  obtain ⟨x, hx⟩ := hs
  have h := hM.upper_bound hx (WithLp.toLp 2 ![1, k]) (EuclideanSpace.single 0 1)
  have hη : ‖(WithLp.toLp 2 ![1, k] : EuclideanSpace ℝ (Fin 2))‖ = √(1 + k ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_fin_two]
    simp
  have hsq : √(1 + k ^ 2) * √(1 + k ^ 2) = 1 + k ^ 2 := Real.mul_self_sqrt (by positivity)
  rw [dotProduct_mulVec_one_add_smul_skew, hη] at h
  replace h : |1 + k * k| ≤ M * √(1 + k ^ 2) := by simpa using h
  rw [abs_of_nonneg (by nlinarith [mul_self_nonneg k])] at h
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + k ^ 2))
  nlinarith

/-- **The inverse-coercive constant of `1 + k J`.** On a set of positive measure, the least upper
constant `Λ` for which the constant coefficient `1 + k J` is inverse-coercive with constants
`(1, Λ)` is `1 + k²`. -/
theorem isLeast_isUniformlyEllipticAE_one_add_smul_skew [MeasurableSpace X] {mu : Measure X}
    (hs : mu s ≠ 0) (k : ℝ) :
    IsLeast {Λ | IsUniformlyEllipticAE mu s (fun _ ↦ 1 + k • !![(0 : ℝ), -1; 1, 0]) 1 Λ}
      (1 + k ^ 2) := by
  refine ⟨isUniformlyEllipticAE_iff.2 ⟨one_pos, by nlinarith [sq_nonneg k], .of_forall fun _ ↦
    ⟨fun ξ ↦ by rw [dotProduct_mulVec_one_add_smul_skew_self, one_mul],
      fun ξ ↦ (dotProduct_mulVec_inv_one_add_smul_skew_self k ξ).ge⟩⟩, fun Λ hΛ ↦ ?_⟩
  -- Test the inverse quadratic bound with `ξ = e₀` at some point of `s`.
  have : NeZero (mu.restrict s) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  obtain ⟨_, hx⟩ := hΛ.ae_bounds.exists
  exact one_add_sq_le_of_inverse_lower_bound (one_pos.trans_le hΛ.le) hx.2

end Skew

/-! ### The planar coefficient `1 + x₀ J`

The variable coefficient `1 + x₀ J` is the constant coefficient `1 + k J` at `k = x₀` at each
point, so on a set where `|x₀| ≤ r` it is inverse-coercive with constants `(1, 1 + r²)` and
uniformly elliptic with operator constants `(1, √(1 + r²))`. On the disc `B(0, r)` both are
optimal. On the unit disc the pairs are `(1, 2)` and `(1, √2)`: the ellipticity ratio which the
divergence-form theory under inverse-coercive ellipticity sees is `2`, not `√2`. -/

section CoordSkew

open Metric Filter Topology

/-- A point of the disc `B(0, r)` has `|x₀| ≤ r`. -/
private theorem abs_apply_zero_le_of_mem_ball {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ball 0 r) : |x 0| ≤ r :=
  (PiLp.norm_apply_le x 0).trans (mem_ball_zero_iff.1 hx).le

/-- A continuous `f : ℝ → ℝ` bounded by `C` at every `t` with `t e₀ ∈ B(0, r)`, `r > 0`, is bounded
by `C` at `r`, the limit of such `t`. -/
private theorem le_of_forall_single_zero_mem_ball {f : ℝ → ℝ} (hf : Continuous f) {r C : ℝ}
    (hr : 0 < r)
    (h : ∀ t, EuclideanSpace.single (0 : Fin 2) t ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r →
      f t ≤ C) :
    f r ≤ C := by
  refine le_of_tendsto ((hf.tendsto r).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_self hr)) fun t ht ↦ h t ?_)
  rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
  exact abs_lt.2 ht

/-- On a set where `|x₀| ≤ r` almost everywhere, the variable coefficient `1 + x₀ J` is
inverse-coercive with constants `(1, 1 + r²)`. -/
theorem isUniformlyEllipticAE_one_add_coord_smul_skew {mu : Measure (EuclideanSpace ℝ (Fin 2))}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ} (hs : ∀ᵐ x ∂mu.restrict s, |x 0| ≤ r) :
    IsUniformlyEllipticAE mu s (fun x ↦ 1 + x 0 • !![(0 : ℝ), -1; 1, 0]) 1 (1 + r ^ 2) := by
  refine isUniformlyEllipticAE_iff.2 ⟨one_pos, by nlinarith [sq_nonneg r], ?_⟩
  filter_upwards [hs] with x hx
  refine ⟨fun ξ ↦ by rw [dotProduct_mulVec_one_add_smul_skew_self, one_mul], fun ξ ↦ ?_⟩
  rw [dotProduct_mulVec_inv_one_add_smul_skew_self]
  have hsq : x 0 ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  gcongr ?_ * _
  exact inv_anti₀ (by positivity) (by linarith)

/-- **The inverse-coercive constant of `1 + x₀ J` on a disc.** On the disc `B(0, r)`, `r > 0`, the
least upper constant `Λ` for which the variable coefficient `1 + x₀ J` is inverse-coercive with
constants `(1, Λ)` is `1 + r²`. On the unit disc it is `2`. -/
theorem isLeast_isUniformlyEllipticAE_one_add_coord_smul_skew_ball
    {mu : Measure (EuclideanSpace ℝ (Fin 2))} [mu.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r) :
    IsLeast {Λ | IsUniformlyEllipticAE mu (ball 0 r)
      (fun x ↦ 1 + x 0 • !![(0 : ℝ), -1; 1, 0]) 1 Λ} (1 + r ^ 2) := by
  refine ⟨isUniformlyEllipticAE_one_add_coord_smul_skew
    (ae_restrict_of_forall_mem measurableSet_ball fun _ ↦ abs_apply_zero_le_of_mem_ball),
    fun Λ hΛ ↦ ?_⟩
  -- Testing the inverse quadratic bound with `ξ = e₀` gives `1 + x₀² ≤ Λ` almost everywhere, so
  -- `min (1 + x₀²) Λ = 1 + x₀²` almost everywhere on the open disc, hence everywhere on it.
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (1 + x 0 ^ 2) Λ) =ᵐ[mu.restrict (ball 0 r)]
      fun x ↦ 1 + x 0 ^ 2 := by
    filter_upwards [hΛ.ae_bounds] with x hx
    exact min_eq_left (one_add_sq_le_of_inverse_lower_bound (one_pos.trans_le hΛ.le) hx.2)
  have hpt := mu.eqOn_open_of_ae_eq hae isOpen_ball (by fun_prop) (by fun_prop)
  exact le_of_forall_single_zero_mem_ball (f := fun t ↦ 1 + t ^ 2) (by fun_prop) hr fun t ht ↦ by
    simpa using min_eq_left_iff.1 (hpt ht)

/-- **The operator constant of `1 + x₀ J` on a disc.** On the disc `B(0, r)`, `r > 0`, the least
upper constant `M` for which the variable coefficient `1 + x₀ J` is uniformly elliptic with
constants `(1, M)` in the operator-bound convention is `√(1 + r²)`. On the unit disc it is `√2`,
the square root of the inverse-coercive constant
`TauCeti.PDE.isLeast_isUniformlyEllipticAE_one_add_coord_smul_skew_ball`. -/
theorem isLeast_uniformlyEllipticOn_one_add_coord_smul_skew_ball {r : ℝ} (hr : 0 < r) :
    IsLeast {M | UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin 2)) r)
      (fun x ↦ 1 + x 0 • !![(0 : ℝ), -1; 1, 0]) 1 M} √(1 + r ^ 2) := by
  refine ⟨uniformlyEllipticOn_iff.2 ⟨one_pos, Real.one_le_sqrt.2 (by nlinarith [sq_nonneg r]),
    fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩, fun M hM ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, dotProduct_mulVec_one_add_smul_skew_self, one_mul]
  · have hx0 := abs_apply_zero_le_of_mem_ball hx
    have hsq : x 0 ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hx0).1 (abs_le.1 hx0).2
    refine (abs_dotProduct_mulVec_one_add_smul_skew_le (x 0) η ξ).trans ?_
    gcongr ?_ * _ * _
    exact Real.sqrt_le_sqrt (by linarith)
  -- At the point `t e₀` of the disc, the mixed bound forces `√(1 + t²) ≤ M`; let `t → r`.
  refine le_of_forall_single_zero_mem_ball (f := fun t ↦ √(1 + t ^ 2)) (by fun_prop) hr
    fun t hx ↦ (isLeast_uniformlyEllipticOn_one_add_smul_skew (singleton_nonempty 0) t).2 ?_
  refine uniformlyEllipticOn_iff.2 ⟨one_pos, hM.le, fun _ _ ↦ ?_⟩
  simpa using (uniformlyEllipticOn_iff.1 hM).2.2 hx

end CoordSkew

end TauCeti.PDE
