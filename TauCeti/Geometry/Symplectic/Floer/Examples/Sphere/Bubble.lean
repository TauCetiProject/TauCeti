/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Floer.ExactBubble
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The Riemann sphere bubbles: weak exactness is needed

In a weakly exact symplectic manifold no sphere bubbles off a sequence of Floer cylinders, because
a pseudoholomorphic sphere, presented by its two hemispheres in the charts `z` and `1 / z`, is
constant (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_disc_pair`). This file shows
that the hypothesis of weak exactness cannot be dropped, on the Riemann sphere `OnePoint ℂ` with its
Fubini–Study form `ω_FS` (`OnePoint.fubiniStudyForm`) and its complex structure, which `ω_FS`
tames (`OnePoint.compatible_fubiniStudyForm`).

The identity of the Riemann sphere is a nonconstant holomorphic sphere. Its hemispheres are the
inverses of the two charts, read on the plane `ℝ × ℝ ≅ ℂ`: the inclusion `z ↦ z` of the affine
chart and the map `w ↦ 1 / w`, `0 ↦ ∞`, of the inverted chart (`OnePoint.invChart`). Both solve
the Cauchy–Riemann equation `∂ₜu = J ∂ₛu` everywhere, since the charts are holomorphic, and on the
unit circle `1 / e^{2πit} = e^{-2πit}`, so their boundary loops agree with opposite orientations.
They are not constant, so the conclusion of the disc-pair theorem fails
(`OnePoint.not_forall_exists_forall_eq_of_disc_pair`), and therefore `ω_FS` is not weakly exact
(`OnePoint.not_isWeaklyExact_fubiniStudyForm`).

The affine hemisphere, extended to the whole plane, is the bubble itself: the holomorphic plane
`w(s, t) = s + it` in the Riemann sphere. Its derivative is the identification of `ℝ × ℝ` with `ℂ`
(`OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm`), so its area density
`ω_FS(∂ₛw, ∂ₜw)` is the Fubini–Study density `1 / (π (1 + |z|²)²)`, which is integrable with total
integral `1` (`OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`): a
nonconstant finite-energy holomorphic plane of area `1`, the total area of the sphere.

## Main results

* `OnePoint.mfderiv_coe_comp_equivRealProdCLM_symm`: the plane `s + it` in the Riemann sphere has
  the identification `ℝ × ℝ ≃ ℂ` as derivative.
* `OnePoint.integrable_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`,
  `OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`: its area density is
  integrable, with integral `1`.
* `OnePoint.not_forall_exists_forall_eq_of_disc_pair`: the disc-pair theorem fails for the
  Fubini–Study form and the complex structure of the Riemann sphere.
* `OnePoint.not_isWeaklyExact_fubiniStudyForm`: the Fubini–Study form is not weakly exact.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (sphere bubbling and the asphericity hypothesis).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbling of holomorphic spheres).
-/

public section

noncomputable section

open Complex hiding cos sin
open MeasureTheory TauCeti
open Real (cos sin)
open scoped Real
open scoped Manifold TauCeti.ComplexManifold

namespace OnePoint

/-- The inverse of a holomorphic chart of the Riemann sphere, read on the plane `ℝ × ℝ ≅ ℂ`,
solves the Cauchy–Riemann equation `∂ₜu = J ∂ₛu` for the complex structure `J` of the sphere. -/
private theorem mfderiv_symm_comp_apply_stdComplexLineImag
    {φ : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 _)
    {z : ℝ × ℝ} (hz : equivRealProdCLM.symm z ∈ φ.target) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ φ.symm (equivRealProdCLM.symm y)) z
        stdComplexLineImag =
      SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
        (φ.symm (equivRealProdCLM.symm z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ φ.symm (equivRealProdCLM.symm y)) z
          stdComplexLineReal) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (equivRealProdCLM.symm z) :=
    by simpa using (mdifferentiableAt_symm_of_mem_maximalAtlas hφ hz).restrictScalars ℝ
  have h := hd.hasMFDerivAt.comp z
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt
  -- The derivative of the composite applies the derivative of the chart inverse to the complex
  -- number `v.1 + i v.2`, which is `1` on `∂ₛ` and `i` on `∂ₜ`.
  have h₁ (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (φ.symm ∘ equivRealProdCLM.symm) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (equivRealProdCLM.symm z) (equivRealProdCLM.symm v) := by
    -- `ContinuousLinearMap.comp_apply` does not rewrite here, because the composite is typed
    -- between tangent spaces; the application of a composite unfolds by definition.
    rw [h.mfderiv]
    rfl
  rw [show (fun y ↦ φ.symm (equivRealProdCLM.symm y)) = φ.symm ∘ equivRealProdCLM.symm from rfl,
    h₁, h₁, equivRealProdCLM_symm_stdComplexLineImag, equivRealProdCLM_symm_stdComplexLineReal]
  exact mfderiv_symm_apply_I_of_mem_maximalAtlas hφ hz

/-! ### The plane `s + it` -/

/-- **The derivative of the plane `s + it`.** The plane `w(s, t) = s + it` in the Riemann sphere,
the inclusion of the affine chart read on `ℝ × ℝ`, has the identification `ℝ × ℝ ≃ ℂ` of the
coordinates as derivative at every point. -/
theorem mfderiv_coe_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z =
      (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ) :=
  ((hasMFDerivAt_coe _).comp z (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasMFDerivAt).mfderiv

/-- The area density `ω_FS(∂ₛw, ∂ₜw)` of the plane `w(s, t) = s + it` in the Riemann sphere is the
Fubini–Study density `1 / (π (1 + |s + it|²)²)`. -/
private theorem eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    SmoothBundleForm.eval₂ fubiniStudyForm ((equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
          stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
          stdComplexLineImag) =
      fubiniStudyDensity (equivRealProdCLM.symm z) := by
  have h (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z v = equivRealProdCLM.symm v := by
    -- The tangent spaces are the model spaces, so this is the application of the derivative.
    rw [mfderiv_coe_comp_equivRealProdCLM_symm]
    rfl
  rw [h, h, equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag,
    eval₂_fubiniStudyForm_coe]
  simp

/-- The integral over the plane of the Fubini–Study density, read in the coordinates `ℝ × ℝ`, is
its integral over `ℂ`, the total area `1` of the Riemann sphere. -/
private theorem integral_fubiniStudyDensity_equivRealProdCLM_symm :
    ∫ z : ℝ × ℝ, fubiniStudyDensity (equivRealProdCLM.symm z) = 1 := by
  have h : ⇑(equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ) = ⇑measurableEquivRealProd.symm :=
    funext fun _ ↦ rfl
  rw [h, volume_preserving_equiv_real_prod.symm.integral_comp' fubiniStudyDensity,
    integral_fubiniStudyDensity]

/-- **The bubble has finite area.** The area density `ω_FS(∂ₛw, ∂ₜw)` of the holomorphic plane
`w(s, t) = s + it` in the Riemann sphere is integrable over the plane. -/
theorem integrable_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm :
    Integrable fun z : ℝ × ℝ ↦ SmoothBundleForm.eval₂ fubiniStudyForm
      ((equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
        stdComplexLineImag) := by
  simp_rw [eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm]
  exact Integrable.of_integral_ne_zero
    (integral_fubiniStudyDensity_equivRealProdCLM_symm.symm ▸ one_ne_zero)

/-- **The bubble has area `1`.** The area `∫ ω_FS(∂ₛw, ∂ₜw)` of the holomorphic plane
`w(s, t) = s + it` in the Riemann sphere is `1`, the total area of the sphere. -/
theorem integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm :
    ∫ z : ℝ × ℝ, SmoothBundleForm.eval₂ fubiniStudyForm
      ((equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
        stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ((equivRealProdCLM.symm y : ℂ) : OnePoint ℂ)) z
        stdComplexLineImag) = 1 := by
  simp_rw [eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm]
  exact integral_fubiniStudyDensity_equivRealProdCLM_symm

/-! ### The two hemispheres of the identity sphere -/

/-- On the unit circle the inverted hemisphere `w ↦ 1 / w` agrees with the affine hemisphere
`z ↦ z` with the opposite orientation: `1 / e^{2πit} = e^{-2πit}`. -/
private theorem invChart_symm_circle (t : ℝ) :
    invChart.symm (equivRealProdCLM.symm (cos (2 * π * t), sin (2 * π * t))) =
      affineChart.symm (equivRealProdCLM.symm (cos (2 * π * t), -sin (2 * π * t))) := by
  have hexp (θ : ℝ) : equivRealProdCLM.symm (cos θ, sin θ) = exp (θ * I) := by
    simp [equivRealProdCLM_symm_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [hexp, invChart_symm_of_ne_zero (Complex.exp_ne_zero _), affineChart_symm_apply, ← exp_neg,
    ← neg_mul, ← ofReal_neg, ← hexp, Real.cos_neg, Real.sin_neg]

/-- **The disc-pair theorem fails on the Riemann sphere.** For the Fubini–Study form and the
complex structure of the Riemann sphere, which the form tames, the hemispheres of a holomorphic
sphere need not be constant: the hemispheres `z ↦ z` and `w ↦ 1 / w` of the identity sphere solve
the Cauchy–Riemann equation and have matching boundary loops, but are not constant. So the
hypothesis of weak exactness in
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_disc_pair` cannot be dropped. -/
theorem not_forall_exists_forall_eq_of_disc_pair :
    ¬ ∀ u₁ u₂ : ℝ × ℝ → OnePoint ℂ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 u₁ →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 u₂ →
      (∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 →
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) u₁ z stdComplexLineImag =
          SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) (u₁ z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) u₁ z stdComplexLineReal)) →
      (∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 →
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) u₂ z stdComplexLineImag =
          SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) (u₂ z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) u₂ z stdComplexLineReal)) →
      (∀ t : ℝ, u₂ (cos (2 * π * t), sin (2 * π * t)) =
        u₁ (cos (2 * π * t), -sin (2 * π * t))) →
      ∃ x : OnePoint ℂ, ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → u₁ z = x ∧ u₂ z = x := by
  intro h
  have he : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 (equivRealProdCLM.symm : (ℝ × ℝ) → ℂ) :=
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contMDiff
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2
      fun y ↦ (affineChart.symm (equivRealProdCLM.symm y) : OnePoint ℂ) := by
    simp_rw [affineChart_symm_apply]
    exact contMDiff_coe_real.comp he
  obtain ⟨x, hx⟩ := h _ _ hu₁ (contMDiff_invChart_symm_real.comp he)
    (fun _ _ ↦ mfderiv_symm_comp_apply_stdComplexLineImag affineChart_mem_maximalAtlas (by simp))
    (fun _ _ ↦ mfderiv_symm_comp_apply_stdComplexLineImag invChart_mem_maximalAtlas (by simp))
    invChart_symm_circle
  -- The affine hemisphere takes the distinct values `0` and `1 / 2` on the unit disc.
  have h₀ := (hx (0, 0) (by norm_num)).1
  have h₁ := (hx (1 / 2, 0) (by norm_num)).1
  simp only [affineChart_symm_apply, equivRealProdCLM_symm_apply] at h₀ h₁
  have := coe_injective (h₀.trans h₁.symm)
  norm_num [Complex.ext_iff] at this

/-- **The Fubini–Study form is not weakly exact**: its integral over some sphere in the Riemann
sphere is nonzero. Together with `OnePoint.not_forall_exists_forall_eq_of_disc_pair`, this shows
that the Riemann sphere lies outside the scope of the disc-pair theorem
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_disc_pair`. -/
theorem not_isWeaklyExact_fubiniStudyForm : ¬ IsWeaklyExact fubiniStudyForm.val := by
  intro hW
  have hT := compatible_fubiniStudyForm.tames
  have hω := hT.isNondegenerate
  have hJ := hω.tames_iff.1 hT
  refine not_forall_exists_forall_eq_of_disc_pair fun u₁ u₂ hu₁ hu₂ hhol₁ hhol₂ hglue ↦
    hω.exists_forall_eq_of_disc_pair hW hu₁ hu₂ _ _ (fun z _ ↦ hJ (u₁ z)) (fun z _ ↦ hJ (u₂ z))
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) hglue
  · simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hhol₁ z hz
  · simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hhol₂ z hz

end OnePoint
