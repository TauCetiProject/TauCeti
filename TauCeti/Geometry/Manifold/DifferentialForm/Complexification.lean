/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Complexification of real-valued smooth forms

Complex-valued smooth forms on a real manifold are the scalar extension of real-valued
smooth forms. `TauCeti.SmoothForm.complexificationEquiv` identifies these spaces by sending
`c ⊗ ω` to `c • mapCoeff Complex.ofRealCLM ω`. Its inverse takes real and imaginary parts
of the coefficients. This is an algebraic tensor product: only the two real components
are needed, with no completion or finite-dimensionality assumption on the manifold.

The identification commutes with exterior differentiation, smooth pullback and conjugation.
In particular, closedness and the existence of a smooth primitive can be tested separately
on the real and imaginary parts. These comparisons allow scalar extension of the real
de Rham complex while retaining the same differential-form carrier.

More generally, every real-linear map `T` of real-valued forms has a complexification
`TauCeti.SmoothForm.complexifyLinearMap T`, the complex-linear map acting by `T` on real and
imaginary parts, characterized as the unique complex-linear extension of `T`
(`TauCeti.SmoothForm.eq_complexifyLinearMap_iff`). It is compatible with composition and
conjugation, and the complexifications of the exterior derivative and of pullback are the
exterior derivative and pullback of complex-valued forms.

The scalar extension uses Mathlib's `LinearMap.liftBaseChange`, and the two-component
decomposition of a tensor uses `TauCeti.exists_one_tmul_add_I_tmul`.
-/

public section

noncomputable section

open scoped Manifold TensorProduct ComplexConjugate

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ}

/-- A complex-valued smooth form is the sum of its real part and `I` times its imaginary part,
with both real-valued forms included through the coefficient map. -/
@[simp]
theorem ofReal_realPart_add_I_smul_ofReal_imaginaryPart (ω : SmoothForm I M ℂ k) :
    mapCoeff Complex.ofRealCLM (mapCoeff Complex.reCLM ω) +
      Complex.I • mapCoeff Complex.ofRealCLM (mapCoeff Complex.imCLM ω) = ω := by
  apply Subtype.ext
  funext x
  ext v
  simpa [RoughForm.mapCoeff_apply, smul_eq_mul, mul_comm] using
    Complex.re_add_im (ω.val x v)

/-- Complex-linear maps on smooth forms are determined by their values on real forms. -/
theorem linearMap_ext_ofRealCLM {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : SmoothForm I M ℂ k →ₗ[ℂ] V}
    (h : ∀ a : SmoothForm I M ℝ k,
      f (mapCoeff Complex.ofRealCLM a) = g (mapCoeff Complex.ofRealCLM a)) : f = g := by
  apply LinearMap.ext
  intro φ
  rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart φ]
  simp only [map_add, map_smul, h]

/-- The real part of `α + i β`, for real-valued smooth forms `α` and `β`, is `α`. -/
@[simp]
theorem realPart_ofReal_add_I_smul_ofReal (α β : SmoothForm I M ℝ k) :
    mapCoeff Complex.reCLM
      (mapCoeff Complex.ofRealCLM α + Complex.I • mapCoeff Complex.ofRealCLM β) = α := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.mapCoeff_apply]

/-- The imaginary part of `α + i β`, for real-valued smooth forms `α` and `β`, is `β`. -/
@[simp]
theorem imaginaryPart_ofReal_add_I_smul_ofReal (α β : SmoothForm I M ℝ k) :
    mapCoeff Complex.imCLM
      (mapCoeff Complex.ofRealCLM α + Complex.I • mapCoeff Complex.ofRealCLM β) = β := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.mapCoeff_apply]

private theorem liftBaseChange_ofReal_bijective :
    Function.Bijective
      ((mapCoeff (I := I) (M := M) (k := k) Complex.ofRealCLM).liftBaseChange ℂ) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨α, β, rfl⟩ := exists_one_tmul_add_I_tmul u
    have h : mapCoeff Complex.ofRealCLM α +
        Complex.I • mapCoeff Complex.ofRealCLM β = 0 := by
      simpa using hu
    have hα := realPart_ofReal_add_I_smul_ofReal α β
    have hβ := imaginaryPart_ofReal_add_I_smul_ofReal α β
    rw [h, map_zero] at hα hβ
    simp [← hα, ← hβ]
  · intro ω
    refine ⟨1 ⊗ₜ[ℝ] mapCoeff Complex.reCLM ω +
      Complex.I ⊗ₜ[ℝ] mapCoeff Complex.imCLM ω, ?_⟩
    simp

/-- Complex-valued smooth forms are the complexification of real-valued smooth forms.
The map sends `c ⊗ ω` to the form with values `c * ω`. -/
def complexificationEquiv :
    (ℂ ⊗[ℝ] SmoothForm I M ℝ k) ≃ₗ[ℂ] SmoothForm I M ℂ k :=
  LinearEquiv.ofBijective (mapCoeff Complex.ofRealCLM |>.liftBaseChange ℂ)
    liftBaseChange_ofReal_bijective

/-- The complexification equivalence on pure tensors. -/
@[simp]
theorem complexificationEquiv_tmul (c : ℂ) (ω : SmoothForm I M ℝ k) :
    complexificationEquiv (c ⊗ₜ[ℝ] ω) = c • mapCoeff Complex.ofRealCLM ω :=
  (rfl)

/-- The inverse complexification map separates the real and imaginary coefficients. -/
@[simp]
theorem complexificationEquiv_symm_apply (ω : SmoothForm I M ℂ k) :
    complexificationEquiv.symm ω =
      1 ⊗ₜ[ℝ] mapCoeff Complex.reCLM ω +
        Complex.I ⊗ₜ[ℝ] mapCoeff Complex.imCLM ω := by
  apply complexificationEquiv.injective
  simp

/-- Complexification intertwines conjugation of the scalar tensor factor with conjugation of
form coefficients. -/
theorem complexificationEquiv_tmulConj (u : ℂ ⊗[ℝ] SmoothForm I M ℝ k) :
    complexificationEquiv (tmulConj _ u) =
      mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexificationEquiv u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul c ω =>
    rw [tmulConj_tmul, complexificationEquiv_tmul, complexificationEquiv_tmul,
      mapCoeff_conj_smul]
    congr 1
    apply Subtype.ext
    funext x
    ext v
    simp [RoughForm.mapCoeff_apply]

section ExteriorDerivative

variable [IsManifold I 2 M]

/-- The complexification equivalence commutes with exterior differentiation. -/
theorem complexificationEquiv_baseChange_mextDerivₗ (u : ℂ ⊗[ℝ] SmoothForm I M ℝ k) :
    complexificationEquiv ((mextDerivₗ I (F := ℝ) k).baseChange ℂ u) =
      mextDerivₗ I k (complexificationEquiv u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul c ω => simp

/-- A complex-valued smooth form is closed exactly when its real and imaginary parts are closed. -/
theorem mextDerivₗ_eq_zero_iff_realPart_imaginaryPart (ω : SmoothForm I M ℂ k) :
    mextDerivₗ I k ω = 0 ↔
      mextDerivₗ I k (mapCoeff Complex.reCLM ω) = 0 ∧
        mextDerivₗ I k (mapCoeff Complex.imCLM ω) = 0 := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨hRe, hIm⟩
    have h := ofReal_realPart_add_I_smul_ofReal_imaginaryPart (mextDerivₗ I k ω)
    simpa [← mextDerivₗ_mapCoeff, hRe, hIm] using h.symm

/-- A complex-valued form has a smooth primitive exactly when its real and imaginary parts
both have smooth primitives. -/
theorem exists_mextDerivₗ_eq_iff_realPart_imaginaryPart (ω : SmoothForm I M ℂ (k + 1)) :
    (∃ η : SmoothForm I M ℂ k, mextDerivₗ I k η = ω) ↔
      (∃ α : SmoothForm I M ℝ k, mextDerivₗ I k α = mapCoeff Complex.reCLM ω) ∧
        (∃ β : SmoothForm I M ℝ k, mextDerivₗ I k β = mapCoeff Complex.imCLM ω) := by
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨⟨mapCoeff Complex.reCLM η, mextDerivₗ_mapCoeff _ _⟩,
      ⟨mapCoeff Complex.imCLM η, mextDerivₗ_mapCoeff _ _⟩⟩
  · rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
    refine ⟨mapCoeff Complex.ofRealCLM α + Complex.I • mapCoeff Complex.ofRealCLM β, ?_⟩
    simp [hα, hβ]

end ExteriorDerivative

section Pullback

open scoped ContDiff

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The complexification equivalence is natural for smooth pullback. -/
theorem complexificationEquiv_baseChange_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (u : ℂ ⊗[ℝ] SmoothForm I' M' ℝ k) :
    complexificationEquiv ((mpullback f hf).baseChange ℂ u) =
      mpullback f hf (complexificationEquiv u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul c φ => simp

end Pullback

/-! ### Complexification of real-linear operators on forms -/

section ComplexifyLinearMap

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {l : ℕ}

/-- Complex-valued smooth forms with the same real and imaginary parts are equal. -/
theorem ext_mapCoeff_reCLM_imCLM {ω ω' : SmoothForm I M ℂ k}
    (hre : mapCoeff Complex.reCLM ω = mapCoeff Complex.reCLM ω')
    (him : mapCoeff Complex.imCLM ω = mapCoeff Complex.imCLM ω') : ω = ω' := by
  rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart ω,
    ← ofReal_realPart_add_I_smul_ofReal_imaginaryPart ω', hre, him]

/-- The real part of the conjugate of a complex-valued form is its real part. -/
@[simp]
theorem mapCoeff_reCLM_mapCoeff_conj (ω : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) ω) =
      mapCoeff Complex.reCLM ω := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.mapCoeff_apply]

/-- The imaginary part of the conjugate of a complex-valued form is minus its imaginary part. -/
@[simp]
theorem mapCoeff_imCLM_mapCoeff_conj (ω : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) ω) =
      -mapCoeff Complex.imCLM ω := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.mapCoeff_apply]

/-- Conjugation fixes the real-valued forms. -/
@[simp]
theorem mapCoeff_conj_mapCoeff_ofRealCLM (α : SmoothForm I M ℝ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM α := by
  apply Subtype.ext
  funext x
  ext v
  simp [RoughForm.mapCoeff_apply]

/-- The **complexification** of a real-linear map `T` from real-valued smooth `k`-forms to
real-valued smooth `l`-forms: the complex-linear map of complex-valued forms acting by `T` on the
real and imaginary parts, `α + i β ↦ T α + i T β`. It is the scalar extension of `T`, read through
`TauCeti.SmoothForm.complexificationEquiv` on both sides. -/
def complexifyLinearMap (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I' M' ℂ l :=
  complexificationEquiv.toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ complexificationEquiv.symm.toLinearMap

/-- The complexification equivalence carries the scalar extension of `T` to the complexification
of `T`. -/
theorem complexificationEquiv_baseChange (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l)
    (u : ℂ ⊗[ℝ] SmoothForm I M ℝ k) :
    complexificationEquiv (T.baseChange ℂ u) = complexifyLinearMap T (complexificationEquiv u) := by
  simp [complexifyLinearMap]

/-- The complexification of `T` acts on `ω` through the real and imaginary parts of `ω`. -/
theorem complexifyLinearMap_apply (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l)
    (ω : SmoothForm I M ℂ k) :
    complexifyLinearMap T ω =
      mapCoeff Complex.ofRealCLM (T (mapCoeff Complex.reCLM ω)) +
        Complex.I • mapCoeff Complex.ofRealCLM (T (mapCoeff Complex.imCLM ω)) := by
  simp [complexifyLinearMap]

/-- The complexification of `T` extends `T` from real-valued to complex-valued forms. -/
@[simp]
theorem complexifyLinearMap_mapCoeff_ofRealCLM
    (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l) (α : SmoothForm I M ℝ k) :
    complexifyLinearMap T (mapCoeff Complex.ofRealCLM α) = mapCoeff Complex.ofRealCLM (T α) := by
  simpa using (complexificationEquiv_baseChange T (1 ⊗ₜ[ℝ] α)).symm

/-- The real part of the complexification of `T` at `ω` is `T` applied to the real part of `ω`. -/
@[simp]
theorem mapCoeff_reCLM_complexifyLinearMap
    (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l) (ω : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (complexifyLinearMap T ω) = T (mapCoeff Complex.reCLM ω) := by
  rw [complexifyLinearMap_apply, realPart_ofReal_add_I_smul_ofReal]

/-- The imaginary part of the complexification of `T` at `ω` is `T` applied to the imaginary part
of `ω`. -/
@[simp]
theorem mapCoeff_imCLM_complexifyLinearMap
    (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l) (ω : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (complexifyLinearMap T ω) = T (mapCoeff Complex.imCLM ω) := by
  rw [complexifyLinearMap_apply, imaginaryPart_ofReal_add_I_smul_ofReal]

/-- **The universal property of the complexification**: a complex-linear map of complex-valued
forms is the complexification of `T` exactly when it extends `T` from the real-valued forms. -/
theorem eq_complexifyLinearMap_iff (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l)
    {P : SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I' M' ℂ l} :
    P = complexifyLinearMap T ↔ ∀ α : SmoothForm I M ℝ k,
      P (mapCoeff Complex.ofRealCLM α) = mapCoeff Complex.ofRealCLM (T α) := by
  refine ⟨by rintro rfl α; simp, fun h ↦ LinearMap.ext fun ω ↦ ?_⟩
  rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart ω]
  simp only [map_add, map_smul, h, complexifyLinearMap_mapCoeff_ofRealCLM]

/-- The complexification of the identity is the identity. -/
@[simp]
theorem complexifyLinearMap_id :
    complexifyLinearMap (LinearMap.id : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k) =
      LinearMap.id :=
  ((eq_complexifyLinearMap_iff _).2 fun _ ↦ rfl).symm

/-- Complexification is compatible with composition. -/
theorem complexifyLinearMap_comp {E'' H'' M'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M''] {j : ℕ}
    (T : SmoothForm I' M' ℝ l →ₗ[ℝ] SmoothForm I'' M'' ℝ j)
    (S : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l) :
    complexifyLinearMap (T ∘ₗ S) = complexifyLinearMap T ∘ₗ complexifyLinearMap S :=
  ((eq_complexifyLinearMap_iff _).2 fun _ ↦ by simp).symm

/-- Complexification commutes with complex conjugation of the coefficients. -/
theorem mapCoeff_conj_complexifyLinearMap (T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I' M' ℝ l)
    (ω : SmoothForm I M ℂ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexifyLinearMap T ω) =
      complexifyLinearMap T (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) ω) := by
  obtain ⟨u, rfl⟩ := complexificationEquiv.surjective ω
  rw [← complexificationEquiv_baseChange, ← complexificationEquiv_tmulConj, tmulConj_baseChange,
    complexificationEquiv_baseChange, complexificationEquiv_tmulConj]

/-- The complexification of the exterior derivative of real-valued forms is the exterior
derivative of complex-valued forms. -/
@[simp]
theorem complexifyLinearMap_mextDerivₗ [IsManifold I 2 M] (ω : SmoothForm I M ℂ k) :
    complexifyLinearMap (mextDerivₗ I (F := ℝ) k) ω = mextDerivₗ I k ω := by
  obtain ⟨u, rfl⟩ := complexificationEquiv.surjective ω
  rw [← complexificationEquiv_baseChange, complexificationEquiv_baseChange_mextDerivₗ]

open scoped ContDiff in
/-- The complexification of the pullback of real-valued forms along a smooth map is the pullback
of complex-valued forms. -/
@[simp]
theorem complexifyLinearMap_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' ℂ k) :
    complexifyLinearMap (mpullback (F := ℝ) (k := k) f hf) φ = mpullback f hf φ := by
  obtain ⟨u, rfl⟩ := complexificationEquiv.surjective φ
  rw [← complexificationEquiv_baseChange, complexificationEquiv_baseChange_mpullback]

end ComplexifyLinearMap

end TauCeti.SmoothForm
