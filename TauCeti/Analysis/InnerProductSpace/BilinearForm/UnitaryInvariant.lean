/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Real bilinear forms invariant under the unitary group

Let `E` be an inner product space over `𝕜 = ℝ` or `ℂ`, and let `β` be a real bilinear form on
`E` that is invariant under every `𝕜`-linear isometry equivalence `L` of `E`:
`β (L v) (L w) = β v w`. Since these isometries act transitively on each sphere, such a form is
a constant multiple of `‖v‖²` on the diagonal
(`LinearMap.BilinForm.exists_forall_apply_self_eq_mul_norm_sq`), and when it is also symmetric or
alternating it is determined by a single constant.

* If `β` is symmetric, then `β v w = c * re ⟪v, w⟫` for some real `c`
  (`LinearMap.BilinForm.IsSymm.exists_forall_eq_mul_re_inner`).
* Over `ℂ`, if `β` is alternating, then `β v w = c * im ⟪v, w⟫` for some real `c`
  (`LinearMap.BilinForm.IsAlt.exists_forall_eq_mul_im_inner`). Invariance under multiplication
  by `i` makes `β (·, i ·)` symmetric, which reduces this to the symmetric case.

On the complex unit ball the stabilizer of the origin acts on the tangent space there through the
full unitary group. So at the origin an invariant real two-form is a constant multiple of
`Im ⟪v, w⟫`, and an invariant Riemannian metric a constant multiple of `Re ⟪v, w⟫`; this gives the
uniqueness of the invariant Kähler form of the ball up to a constant.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open LinearMap (BilinForm)
open RCLike

namespace LinearMap.BilinForm

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {β : BilinForm ℝ E}

omit [IsScalarTower ℝ 𝕜 E] in
/-- A real bilinear form invariant under the `𝕜`-linear isometries takes the same value on the
diagonal at two vectors of the same norm. -/
theorem apply_self_eq_of_norm_eq (hinv : ∀ (L : E ≃ₗᵢ[𝕜] E) (v w : E), β (L v) (L w) = β v w)
    {v w : E} (h : ‖v‖ = ‖w‖) : β v v = β w w := by
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜 h
  rw [← hL, hinv]

/-- A real bilinear form invariant under the `𝕜`-linear isometries is, on the diagonal, a
constant multiple of the squared norm. -/
theorem exists_forall_apply_self_eq_mul_norm_sq
    (hinv : ∀ (L : E ≃ₗᵢ[𝕜] E) (v w : E), β (L v) (L w) = β v w) :
    ∃ c : ℝ, ∀ v, β v v = c * ‖v‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨β x x / ‖x‖ ^ 2, fun v ↦ ?_⟩
  -- Compare `v` with the multiple `(‖v‖ / ‖x‖) • x` of `x`, which has the same norm.
  have ht : ‖v‖ = ‖(‖v‖ / ‖x‖) • x‖ := by
    rw [real_smul_eq_coe_smul (K := 𝕜), norm_smul, norm_ofReal,
      abs_of_nonneg (div_nonneg (norm_nonneg v) (norm_nonneg x)), div_mul_cancel₀ _ hx0]
  rw [apply_self_eq_of_norm_eq hinv ht]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- **Unitarily invariant symmetric forms.** A symmetric real bilinear form invariant under the
`𝕜`-linear isometries is a constant multiple of the real part of the inner product. -/
theorem IsSymm.exists_forall_eq_mul_re_inner (hβ : β.IsSymm)
    (hinv : ∀ (L : E ≃ₗᵢ[𝕜] E) (v w : E), β (L v) (L w) = β v w) :
    ∃ c : ℝ, ∀ v w, β v w = c * re (inner 𝕜 v w) := by
  obtain ⟨c, hc⟩ := exists_forall_apply_self_eq_mul_norm_sq hinv
  refine ⟨c, fun v w ↦ ?_⟩
  -- Polarization: `β (v + w) (v + w) = β v v + 2 β v w + β w w`.
  have h := hc (v + w)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hc v, hc w, hβ.eq w v, norm_add_sq (𝕜 := 𝕜)] at h
  linear_combination h / 2

end RCLike

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {β : BilinForm ℝ E}

/-- **Unitarily invariant alternating forms.** An alternating real bilinear form on a complex
inner product space that is invariant under the complex linear isometries is a constant multiple
of the imaginary part of the inner product. -/
theorem IsAlt.exists_forall_eq_mul_im_inner (hβ : β.IsAlt)
    (hinv : ∀ (L : E ≃ₗᵢ[ℂ] E) (v w : E), β (L v) (L w) = β v w) :
    ∃ c : ℝ, ∀ v w, β v w = c * (inner ℂ v w).im := by
  -- Multiplication by `i` is a linear isometry, so `β` is invariant under it.
  have hI : ∀ v w : E, β (Complex.I • v) (Complex.I • w) = β v w := by
    let u : unitary ℂ := ⟨Complex.I, Unitary.mem_iff_star_mul_self.2 (by simp)⟩
    intro v w
    simpa [u] using hinv (u • LinearIsometryEquiv.refl ℂ E) v w
  -- The form `γ v w = β v (i w)` is symmetric and invariant.
  let γ : BilinForm ℝ E := β.compl₂ ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
  have hγ : ∀ v w, γ v w = β v (Complex.I • w) := fun v w ↦ rfl
  have hsymm : γ.IsSymm := isSymm_def.2 fun v w ↦ by
    rw [hγ, hγ, ← hI w, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hβ.neg_eq]
  obtain ⟨c, hc⟩ := hsymm.exists_forall_eq_mul_re_inner (𝕜 := ℂ) fun L v w ↦ by
    rw [hγ, hγ, ← L.map_smul, hinv]
  refine ⟨c, fun v w ↦ ?_⟩
  have h := hc v (Complex.I • w)
  rw [hγ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, inner_smul_right, re_to_complex,
    Complex.I_mul_re] at h
  linarith

end Complex

end LinearMap.BilinForm
