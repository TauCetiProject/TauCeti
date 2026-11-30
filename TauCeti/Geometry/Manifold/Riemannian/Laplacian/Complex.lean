/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# The nonnegative Laplacian on complex functions

On a Riemannian manifold, the nonnegative Laplacian of a complex function `u` is
`Δu = −(Δ_g (Re u) + i Δ_g (Im u))` (`TauCeti.Manifold.complexNegLaplacian`), where
`Δ_g = div ∘ grad` is `TauCeti.Manifold.laplaceBeltrami`. The pointwise Hermitian pairing of the
differentials (`TauCeti.Manifold.gradientPairing`) is
`⟨dv, du⟩_g = g(∇ Re v, ∇ Re u) + g(∇ Im v, ∇ Im u) + i (g(∇ Re v, ∇ Im u) − g(∇ Im v, ∇ Re u))`,
conjugate-linear in `v`.

On a manifold without boundary, Green's formula reads `∫ conj(v) Δu dV = ∫ ⟨dv, du⟩_g dV` for a
`C²` function `u` and a `C¹` function `v`, one of them compactly supported
(`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian`), and hence
`∫ conj(v) Δu dV = ∫ conj(Δv) u dV` when both are `C²`
(`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_eq`).

## Main definitions

* `TauCeti.Manifold.complexNegLaplacian I u`: the nonnegative Laplacian `−div grad` of a complex
  function, applied to its real and imaginary parts.
* `TauCeti.Manifold.gradientPairing I v u`: the pointwise Hermitian pairing `⟨dv, du⟩_g`.

## Main results

* `TauCeti.Manifold.complexNegLaplacian_add`, `complexNegLaplacian_smul`: complex linearity on
  `C²` functions; `complexNegLaplacian_conj`: commutation with complex conjugation;
  `complexNegLaplacian_const`: constants are killed.
* `TauCeti.Manifold.gradientPairing_self`: `⟨du, du⟩_g = |∇ Re u|² + |∇ Im u|²`.
* `TauCeti.Manifold.integral_conj_mul_complexNegLaplacian`: Green's formula.
* `TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_eq`: symmetry of `Δ`.

## References

README §3.1 of the TauCetiRoadmap roadmap `SchrodingerOperatorsAndSpectralTypes`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real part of a `C^n` complex function is `C^n`. -/
theorem _root_.ContMDiff.re {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).re) :=
  Complex.reCLM.contDiff.contMDiff.comp hu

/-- The imaginary part of a `C^n` complex function is `C^n`. -/
theorem _root_.ContMDiff.im {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).im) :=
  Complex.imCLM.contDiff.contMDiff.comp hu

/-- The integral of `F + i G` for integrable real functions `F` and `G`. -/
private theorem integral_ofReal_add_I_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) :
    ∫ x, ((F x : ℂ) + Complex.I * (G x : ℂ)) ∂μ =
      ((∫ x, F x ∂μ : ℝ) : ℂ) + Complex.I * ((∫ x, G x ∂μ : ℝ) : ℂ) := by
  rw [integral_add hF.ofReal (hG.ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]

end Parts

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The nonnegative Laplacian `Δu = −div grad u` of a complex function on a Riemannian manifold:
minus `laplaceBeltrami` applied to the real and imaginary parts. -/
def complexNegLaplacian (u : M → ℂ) (x : M) : ℂ :=
  -((laplaceBeltrami I (fun y ↦ (u y).re) x : ℂ) +
    Complex.I * (laplaceBeltrami I (fun y ↦ (u y).im) x : ℂ))

/-- The pointwise Hermitian pairing `⟨dv, du⟩_g` of the differentials of two complex functions,
conjugate-linear in `v`: `g(∇ Re v, ∇ Re u) + g(∇ Im v, ∇ Im u)` plus `i` times
`g(∇ Re v, ∇ Im u) − g(∇ Im v, ∇ Re u)`. -/
def gradientPairing (v u : M → ℂ) (x : M) : ℂ :=
  ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
      inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) : ℝ) : ℂ) +
    Complex.I *
      ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) : ℝ) : ℂ)

/-- The real part of `Δu` is `−Δ_g (Re u)`. -/
@[simp]
theorem re_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).re = -laplaceBeltrami I (fun y ↦ (u y).re) x := by
  simp [complexNegLaplacian]

/-- The imaginary part of `Δu` is `−Δ_g (Im u)`. -/
@[simp]
theorem im_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).im = -laplaceBeltrami I (fun y ↦ (u y).im) x := by
  simp [complexNegLaplacian]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The real part of `⟨dv, du⟩_g` is `g(∇ Re v, ∇ Re u) + g(∇ Im v, ∇ Im u)`. -/
@[simp]
theorem re_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).re =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) := by
  simp [gradientPairing]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The imaginary part of `⟨dv, du⟩_g` is `g(∇ Re v, ∇ Im u) − g(∇ Im v, ∇ Re u)`. -/
@[simp]
theorem im_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).im =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) := by
  simp [gradientPairing]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing is Hermitian: `conj ⟨du, dv⟩_g = ⟨dv, du⟩_g`. -/
theorem conj_gradientPairing (v u : M → ℂ) (x : M) :
    conj (gradientPairing I u v x) = gradientPairing I v u x := by
  have h₁ := real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (v y).re) x)
  have h₂ := real_inner_comm (mgradient I (fun y ↦ (u y).im) x) (mgradient I (fun y ↦ (v y).im) x)
  have h₃ := real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (v y).im) x)
  have h₄ := real_inner_comm (mgradient I (fun y ↦ (u y).im) x) (mgradient I (fun y ↦ (v y).re) x)
  apply Complex.ext
  · simp only [Complex.conj_re, re_gradientPairing]
    linarith
  · simp only [Complex.conj_im, im_gradientPairing]
    linarith

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- `⟨du, du⟩_g = |∇ Re u|² + |∇ Im u|²`, a nonnegative real number. -/
theorem gradientPairing_self (u : M → ℂ) (x : M) :
    gradientPairing I u u x =
      ((‖mgradient I (fun y ↦ (u y).re) x‖ ^ 2 + ‖mgradient I (fun y ↦ (u y).im) x‖ ^ 2 : ℝ) :
        ℂ) := by
  rw [gradientPairing, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (u y).im) x),
    sub_self, Complex.ofReal_zero, mul_zero, add_zero]

/-- The nonnegative Laplacian vanishes on constants. -/
@[simp]
theorem complexNegLaplacian_const (c : ℂ) (x : M) :
    complexNegLaplacian I (fun _ ↦ c) x = 0 := by
  simp [complexNegLaplacian]

/-- The nonnegative Laplacian is additive on `C²` functions. -/
theorem complexNegLaplacian_add {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexNegLaplacian I (u + v) x = complexNegLaplacian I u x + complexNegLaplacian I v x := by
  have hre := laplaceBeltrami_add I (hu.re I) (hv.re I) x
  have him := laplaceBeltrami_add I (hu.im I) (hv.im I) x
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.add_re, Complex.add_im, Pi.add_apply]
  · rw [show (fun y ↦ (u y).re + (v y).re) = (fun y ↦ (u y).re) + fun y ↦ (v y).re from rfl,
      hre]
    ring
  · rw [show (fun y ↦ (u y).im + (v y).im) = (fun y ↦ (u y).im) + fun y ↦ (v y).im from rfl,
      him]
    ring

/-- The nonnegative Laplacian commutes with multiplication by a complex scalar on `C²`
functions. -/
theorem complexNegLaplacian_smul (c : ℂ) {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (c • u) x = c * complexNegLaplacian I u x := by
  have hre : (fun y ↦ ((c • u) y).re) = c.re • (fun y ↦ (u y).re) - c.im • fun y ↦ (u y).im := by
    funext y; simp
  have him : (fun y ↦ ((c • u) y).im) = c.re • (fun y ↦ (u y).im) + c.im • fun y ↦ (u y).re := by
    funext y; simp
  have hsm (a : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) : ContMDiff I 𝓘(ℝ) 2 (a • f) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hf
  have hsr := laplaceBeltrami_sub I (hsm c.re (hu.re I)) (hsm c.im (hu.im I)) x
  have hsi := laplaceBeltrami_add I (hsm c.re (hu.im I)) (hsm c.im (hu.re I)) x
  apply Complex.ext <;>
    simp only [re_complexNegLaplacian, im_complexNegLaplacian, Complex.mul_re, Complex.mul_im]
  · rw [hre, hsr, laplaceBeltrami_smul I _ (hu.re I), laplaceBeltrami_smul I _ (hu.im I)]
    ring
  · rw [him, hsi, laplaceBeltrami_smul I _ (hu.im I), laplaceBeltrami_smul I _ (hu.re I)]
    ring

/-- The nonnegative Laplacian commutes with complex conjugation on `C²` functions. -/
theorem complexNegLaplacian_conj {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (fun y ↦ conj (u y)) x = conj (complexNegLaplacian I u x) := by
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.conj_re, Complex.conj_im]
  rw [show (fun y ↦ -(u y).im) = -fun y ↦ (u y).im from rfl, laplaceBeltrami_neg I (hu.im I)]

section Green

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Green's first identity for real functions, with compact support on either side, together
with the integrability of both integrands. -/
private theorem real_green {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x ↦ f x * laplaceBeltrami I g x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
        -∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hcont₁ := hf.continuous.mul (continuous_laplaceBeltrami hg)
  have hcont₂ := continuous_inner_mgradient hf (hg.of_le (by norm_num))
  rcases hfg with hfc | hgc
  · exact ⟨hcont₁.integrable_of_hasCompactSupport (hfc.mul_right),
      hcont₂.integrable_of_hasCompactSupport (hfc.inner_mgradient _),
      integral_mul_laplaceBeltrami hf hfc hg⟩
  · have hΔc : HasCompactSupport (laplaceBeltrami I g) :=
      hgc.mono' fun x hx ↦ by_contra fun h ↦ hx (laplaceBeltrami_eq_zero_of_notMem_tsupport I h)
    have hic : HasCompactSupport fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x) := by
      simpa only [real_inner_comm] using hgc.inner_mgradient (mgradient I f)
    refine ⟨hcont₁.integrable_of_hasCompactSupport hΔc.mul_left,
      hcont₂.integrable_of_hasCompactSupport hic, ?_⟩
    simp only [laplaceBeltrami_def, inner_mgradient]
    exact integral_mul_divergence_of_hasCompactSupport_right hf
      (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (hgc.mgradient I)

/-- **Green's formula** for the nonnegative Laplacian on a manifold without boundary: for a `C²`
function `u` and a `C¹` function `v`, one of which has compact support,
`∫ conj(v) Δu dV = ∫ ⟨dv, du⟩_g dV`. -/
theorem integral_conj_mul_complexNegLaplacian {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 1 v) (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, conj (v x) * complexNegLaplacian I u x ∂riemannianVolume I M =
      ∫ x, gradientPairing I v u x ∂riemannianVolume I M := by
  have hc (w : M → ℂ) (hw : HasCompactSupport w) :
      HasCompactSupport (fun y ↦ (w y).re) ∧ HasCompactSupport (fun y ↦ (w y).im) :=
    ⟨hw.comp_left Complex.zero_re, hw.comp_left Complex.zero_im⟩
  have hpair {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ) 2 g)
      (hfv : HasCompactSupport v → HasCompactSupport f)
      (hgu : HasCompactSupport u → HasCompactSupport g) :=
    real_green I hf hg (hvu.imp hfv hgu)
  obtain ⟨h₁, h₁', e₁⟩ := hpair (hv.re I) (hu.re I) (fun h ↦ (hc v h).1) (fun h ↦ (hc u h).1)
  obtain ⟨h₂, h₂', e₂⟩ := hpair (hv.im I) (hu.im I) (fun h ↦ (hc v h).2) (fun h ↦ (hc u h).2)
  obtain ⟨h₃, h₃', e₃⟩ := hpair (hv.re I) (hu.im I) (fun h ↦ (hc v h).1) (fun h ↦ (hc u h).2)
  obtain ⟨h₄, h₄', e₄⟩ := hpair (hv.im I) (hu.re I) (fun h ↦ (hc v h).2) (fun h ↦ (hc u h).1)
  have hL (x : M) : conj (v x) * complexNegLaplacian I u x =
      ((-((v x).re * laplaceBeltrami I (fun y ↦ (u y).re) x +
          (v x).im * laplaceBeltrami I (fun y ↦ (u y).im) x) : ℝ) : ℂ) +
        Complex.I * ((-((v x).re * laplaceBeltrami I (fun y ↦ (u y).im) x -
          (v x).im * laplaceBeltrami I (fun y ↦ (u y).re) x) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [complexNegLaplacian] <;> ring
  have hR (x : M) : gradientPairing I v u x =
      ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) : ℝ) :
        ℂ) + Complex.I *
        ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) : ℝ) :
        ℂ) := rfl
  simp_rw [hL, hR]
  rw [integral_ofReal_add_I_mul (F := fun x ↦ -((v x).re * laplaceBeltrami I (fun y ↦ (u y).re) x +
      (v x).im * laplaceBeltrami I (fun y ↦ (u y).im) x))
      (G := fun x ↦ -((v x).re * laplaceBeltrami I (fun y ↦ (u y).im) x -
      (v x).im * laplaceBeltrami I (fun y ↦ (u y).re) x)) (h₁.add h₂).neg (h₃.sub h₄).neg,
    integral_ofReal_add_I_mul (F := fun x ↦
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x))
      (G := fun x ↦
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x))
      (h₁'.add h₂') (h₃'.sub h₄'), integral_neg, integral_neg,
    integral_add h₁ h₂, integral_sub h₃ h₄, integral_add h₁' h₂', integral_sub h₃' h₄',
    e₁, e₂, e₃, e₄]
  push_cast
  ring

/-- The nonnegative Laplacian is symmetric on a manifold without boundary: for `C²` functions
`u` and `v`, one of which has compact support, `∫ conj(v) Δu dV = ∫ conj(Δv) u dV`. -/
theorem integral_conj_mul_complexNegLaplacian_eq {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, conj (v x) * complexNegLaplacian I u x ∂riemannianVolume I M =
      ∫ x, conj (complexNegLaplacian I v x) * u x ∂riemannianVolume I M := by
  have h₁ := integral_conj_mul_complexNegLaplacian I hu (hv.of_le (by norm_num)) hvu
  have h₂ := integral_conj_mul_complexNegLaplacian I hv (hu.of_le (by norm_num)) hvu.symm
  have h₃ : ∫ x, conj (complexNegLaplacian I v x) * u x ∂riemannianVolume I M =
      conj (∫ x, conj (u x) * complexNegLaplacian I v x ∂riemannianVolume I M) := by
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_conj, mul_comm]
  rw [h₁, h₃, h₂, ← integral_conj]
  simp only [conj_gradientPairing]

end Green

end TauCeti.Manifold
