/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Complex conjugation on the Hilbert-space complexification

For a real inner product space `X`, complex conjugation `x + i y ↦ x - i y` of the complexification
(`TauCeti.Complexification.conj`) is an isometry for the `L²` norm of the Hilbert-space
complexification `X_ℂ = WithLp 2 (Complexification X)`. It is therefore a conjugate-linear
isometric involution of `X_ℂ` (`TauCeti.complexificationConj`), antiunitary for the complex inner
product, `⟪conj z, conj w⟫ = conj ⟪z, w⟫`. It fixes the real vectors `x + i 0`, and a vector
fixed by it is the complexification of its real part.

## Main declarations

* `TauCeti.complexificationConj X : X_ℂ →L⋆[ℂ] X_ℂ`, with `TauCeti.norm_complexificationConj`,
  `TauCeti.complexificationConj_complexificationConj` and `TauCeti.inner_complexificationConj`.
* `TauCeti.complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq`: a vector
  fixed by conjugation is real.
-/

public section

noncomputable section

open WithLp
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Complex conjugation on the Hilbert-space complexification, as a semilinear map. -/
private def complexificationConjₗ :
    WithLp 2 (Complexification X) →ₗ⋆[ℂ] WithLp 2 (Complexification X) where
  toFun z := toLp 2 (Complexification.conj X z.ofLp)
  map_add' z w := by simp only [ofLp_add, map_add, toLp_add]
  map_smul' c z := by simp only [ofLp_smul, map_smulₛₗ, toLp_smul]

private theorem norm_complexificationConjₗ (z : WithLp 2 (Complexification X)) :
    ‖complexificationConjₗ X z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
    complexification_norm_sq_eq]
  simp [complexificationConjₗ]

/-- **Complex conjugation** `x + i y ↦ x - i y` on the Hilbert-space complexification
`WithLp 2 (Complexification X)`, a conjugate-linear isometric involution. -/
def complexificationConj : WithLp 2 (Complexification X) →L⋆[ℂ] WithLp 2 (Complexification X) :=
  (complexificationConjₗ X).mkContinuous 1 fun z ↦ by rw [norm_complexificationConjₗ, one_mul]

variable {X}

theorem complexificationConj_apply (z : WithLp 2 (Complexification X)) :
    complexificationConj X z = toLp 2 (Complexification.conj X z.ofLp) :=
  (rfl)

@[simp]
theorem norm_complexificationConj (z : WithLp 2 (Complexification X)) :
    ‖complexificationConj X z‖ = ‖z‖ :=
  norm_complexificationConjₗ X z

@[simp]
theorem complexificationConj_complexificationConj (z : WithLp 2 (Complexification X)) :
    complexificationConj X (complexificationConj X z) = z := by
  simp [complexificationConj_apply]

@[simp]
theorem complexificationConj_toLp_ofReal (x : X) :
    complexificationConj X (toLp 2 (Complexification.ofReal x)) =
      toLp 2 (Complexification.ofReal x) := by
  simp [complexificationConj_apply]

/-- Conjugation is antiunitary: `⟪conj z, conj w⟫ = conj ⟪z, w⟫`. -/
@[simp]
theorem inner_complexificationConj (z w : WithLp 2 (Complexification X)) :
    ⟪complexificationConj X z, complexificationConj X w⟫_ℂ = conj ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp only [complexificationConj_apply, complexification_re_inner, Complexification.conj_re,
      Complexification.conj_im, inner_neg_right, inner_neg_left, neg_neg, inner_conj_symm,
      real_inner_comm z.ofLp.re, real_inner_comm z.ofLp.im]
  · simp only [complexificationConj_apply, complexification_im_inner, Complexification.conj_re,
      Complexification.conj_im, inner_neg_right, inner_neg_left, sub_neg_eq_add, inner_conj_symm,
      real_inner_comm z.ofLp.im, real_inner_comm z.ofLp.re]
    ring

/-- A vector fixed by conjugation is the complexification of its real part. -/
theorem complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq
    {z : WithLp 2 (Complexification X)} (h : complexificationConj X z = z) :
    complexificationOfRealₗᵢ X (complexificationReCLM X z) = z := by
  have him : z.ofLp.im = 0 := by
    have h' : -z.ofLp.im = z.ofLp.im := by
      simpa [complexificationConj_apply] using
        congrArg (fun w : WithLp 2 (Complexification X) ↦ w.ofLp.im) h
    have h2 : (2 : ℝ) • z.ofLp.im = 0 := by
      rw [two_smul]; nth_rw 1 [← h']; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [complexificationOfRealₗᵢ_apply, complexificationReCLM_apply]
  refine ofLp_injective 2 ?_
  ext <;> simp [him]

end TauCeti
