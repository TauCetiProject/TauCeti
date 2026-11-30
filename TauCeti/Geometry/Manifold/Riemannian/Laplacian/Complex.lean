/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Complex
import TauCeti.Topology.Algebra.Support.Complex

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
`∫ conj(v) Δu dV = ∫ conj(Δv) u dV` when both are `C²` and one of them is compactly supported
(`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_right_eq_left`).

## Main definitions

* `TauCeti.Manifold.complexNegLaplacian I u`: the nonnegative Laplacian `−div grad` of a complex
  function, applied to its real and imaginary parts.
* `TauCeti.Manifold.gradientPairing I v u`: the pointwise Hermitian pairing `⟨dv, du⟩_g`.

## Main results

* `TauCeti.Manifold.complexNegLaplacian_add`, `complexNegLaplacian_smul`,
  `complexNegLaplacian_neg`, `complexNegLaplacian_sub`: complex linearity on `C²` functions;
  `complexNegLaplacian_conj`: commutation with complex conjugation;
  `complexNegLaplacian_const`: constants are killed.
* `TauCeti.Manifold.gradientPairing_add_left`, `gradientPairing_add_right`,
  `gradientPairing_smul_left`, `gradientPairing_smul_right`: the pairing is conjugate-linear in
  `v` and linear in `u` on differentiable functions.
* `TauCeti.Manifold.gradientPairing_self`: `⟨du, du⟩_g = |∇ Re u|² + |∇ Im u|²`.
* `TauCeti.Manifold.integral_conj_mul_complexNegLaplacian`: Green's formula.
* `TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_right_eq_left`: symmetry of `Δ`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3 (the Laplace operator and Green's formula).
-/

public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold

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

/-- Unfolding `complexNegLaplacian` into the Laplace–Beltrami operator of the real and
imaginary parts. -/
theorem complexNegLaplacian_def (u : M → ℂ) (x : M) :
    complexNegLaplacian I u x =
      -((laplaceBeltrami I (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (laplaceBeltrami I (fun y ↦ (u y).im) x : ℂ)) := by
  rw [complexNegLaplacian]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Unfolding `gradientPairing` into inner products of the gradients of the real and imaginary
parts. -/
theorem gradientPairing_def (v u : M → ℂ) (x : M) :
    gradientPairing I v u x =
      ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) : ℝ) :
        ℂ) + Complex.I *
        ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) : ℝ) :
        ℂ) := by
  rw [gradientPairing]

/-- The real part of `Δu` is `−Δ_g (Re u)`. -/
@[simp]
theorem re_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).re = -laplaceBeltrami I (fun y ↦ (u y).re) x := by
  simp [complexNegLaplacian_def]

/-- The imaginary part of `Δu` is `−Δ_g (Im u)`. -/
@[simp]
theorem im_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).im = -laplaceBeltrami I (fun y ↦ (u y).im) x := by
  simp [complexNegLaplacian_def]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The real part of `⟨dv, du⟩_g` is `g(∇ Re v, ∇ Re u) + g(∇ Im v, ∇ Im u)`. -/
@[simp]
theorem re_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).re =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) := by
  simp [gradientPairing_def]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The imaginary part of `⟨dv, du⟩_g` is `g(∇ Re v, ∇ Im u) − g(∇ Im v, ∇ Re u)`. -/
@[simp]
theorem im_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).im =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) := by
  simp [gradientPairing_def]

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
  rw [gradientPairing_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (u y).im) x),
    sub_self, Complex.ofReal_zero, mul_zero, add_zero]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing is additive in its second argument on differentiable functions. -/
theorem gradientPairing_add_right (v : M → ℂ) {u w : M → ℂ} (hu : MDifferentiable I 𝓘(ℝ, ℂ) u)
    (hw : MDifferentiable I 𝓘(ℝ, ℂ) w) (x : M) :
    gradientPairing I v (u + w) x = gradientPairing I v u x + gradientPairing I v w x := by
  have hre : mgradient I (fun y ↦ ((u + w) y).re) x =
      mgradient I (fun y ↦ (u y).re) x + mgradient I (fun y ↦ (w y).re) x :=
    congrFun (mgradient_add (Complex.reCLM.differentiable.comp_mdifferentiable hu)
      (Complex.reCLM.differentiable.comp_mdifferentiable hw)) x
  have him : mgradient I (fun y ↦ ((u + w) y).im) x =
      mgradient I (fun y ↦ (u y).im) x + mgradient I (fun y ↦ (w y).im) x :=
    congrFun (mgradient_add (Complex.imCLM.differentiable.comp_mdifferentiable hu)
      (Complex.imCLM.differentiable.comp_mdifferentiable hw)) x
  apply Complex.ext <;> simp only [re_gradientPairing, im_gradientPairing, Complex.add_re,
    Complex.add_im, hre, him, inner_add_right] <;> ring

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing is linear over `ℂ` in its second argument on differentiable functions. -/
theorem gradientPairing_smul_right (v : M → ℂ) (c : ℂ) {u : M → ℂ}
    (hu : MDifferentiable I 𝓘(ℝ, ℂ) u) (x : M) :
    gradientPairing I v (c • u) x = c * gradientPairing I v u x := by
  have hur : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re) :=
    Complex.reCLM.differentiable.comp_mdifferentiable hu
  have hui : MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im) :=
    Complex.imCLM.differentiable.comp_mdifferentiable hu
  have hre : mgradient I (fun y ↦ ((c • u) y).re) x =
      c.re • mgradient I (fun y ↦ (u y).re) x - c.im • mgradient I (fun y ↦ (u y).im) x := by
    have h : (fun y ↦ ((c • u) y).re) = c.re • (fun y ↦ (u y).re) + (-c.im) • fun y ↦ (u y).im := by
      funext y; simp [sub_eq_add_neg]
    rw [h, mgradient_add (hur.const_smul _) (hui.const_smul _), Pi.add_apply, mgradient_smul,
      mgradient_smul, Pi.smul_apply, Pi.smul_apply, neg_smul, sub_eq_add_neg]
  have him : mgradient I (fun y ↦ ((c • u) y).im) x =
      c.re • mgradient I (fun y ↦ (u y).im) x + c.im • mgradient I (fun y ↦ (u y).re) x := by
    have h : (fun y ↦ ((c • u) y).im) = c.re • (fun y ↦ (u y).im) + c.im • fun y ↦ (u y).re := by
      funext y; simp
    rw [h, mgradient_add (hui.const_smul _) (hur.const_smul _), Pi.add_apply, mgradient_smul,
      mgradient_smul, Pi.smul_apply, Pi.smul_apply]
  apply Complex.ext <;> simp only [re_gradientPairing, im_gradientPairing, Complex.mul_re,
    Complex.mul_im, hre, him, inner_add_right, inner_sub_right, inner_smul_right] <;> ring

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing is additive in its first argument on differentiable functions. -/
theorem gradientPairing_add_left {v w : M → ℂ} (hv : MDifferentiable I 𝓘(ℝ, ℂ) v)
    (hw : MDifferentiable I 𝓘(ℝ, ℂ) w) (u : M → ℂ) (x : M) :
    gradientPairing I (v + w) u x = gradientPairing I v u x + gradientPairing I w u x := by
  rw [← conj_gradientPairing, gradientPairing_add_right I u hv hw, map_add, conj_gradientPairing,
    conj_gradientPairing]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The pairing is conjugate-linear in its first argument on differentiable functions. -/
theorem gradientPairing_smul_left (c : ℂ) {v : M → ℂ} (hv : MDifferentiable I 𝓘(ℝ, ℂ) v)
    (u : M → ℂ) (x : M) :
    gradientPairing I (c • v) u x = conj c * gradientPairing I v u x := by
  rw [← conj_gradientPairing, gradientPairing_smul_right I u c hv, map_mul, conj_gradientPairing]

/-- The nonnegative Laplacian vanishes on constants. -/
@[simp]
theorem complexNegLaplacian_const (c : ℂ) (x : M) :
    complexNegLaplacian I (fun _ ↦ c) x = 0 := by
  simp [complexNegLaplacian_def]

/-- The nonnegative Laplacian is additive on `C²` functions. -/
theorem complexNegLaplacian_add {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexNegLaplacian I (u + v) x = complexNegLaplacian I u x + complexNegLaplacian I v x := by
  have hre : (fun y ↦ ((u + v) y).re) = (fun y ↦ (u y).re) + fun y ↦ (v y).re := by
    funext y; simp
  have him : (fun y ↦ ((u + v) y).im) = (fun y ↦ (u y).im) + fun y ↦ (v y).im := by
    funext y; simp
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.add_re, Complex.add_im, hre, him, laplaceBeltrami_add I (hu.re I) (hv.re I),
    laplaceBeltrami_add I (hu.im I) (hv.im I)] <;> ring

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

/-- The nonnegative Laplacian commutes with negation on `C²` functions. -/
theorem complexNegLaplacian_neg {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (-u) x = -complexNegLaplacian I u x := by
  simpa using complexNegLaplacian_smul I (-1) hu x

/-- The nonnegative Laplacian commutes with subtraction on `C²` functions. -/
theorem complexNegLaplacian_sub {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexNegLaplacian I (u - v) x = complexNegLaplacian I u x - complexNegLaplacian I v x := by
  have hv' : ContMDiff I 𝓘(ℝ, ℂ) 2 (-v) := hv.neg
  rw [sub_eq_add_neg, complexNegLaplacian_add I hu hv', complexNegLaplacian_neg I hv,
    sub_eq_add_neg]

/-- The nonnegative Laplacian commutes with complex conjugation on `C²` functions. -/
theorem complexNegLaplacian_conj {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (fun y ↦ conj (u y)) x = conj (complexNegLaplacian I u x) := by
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.conj_re, Complex.conj_im]
  rw [← Pi.neg_def, laplaceBeltrami_neg I (hu.im I)]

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
  have hcont₁ := hf.continuous.mul (continuous_laplaceBeltrami hg)
  have hcont₂ := continuous_inner_mgradient hf (hg.of_le (by norm_num))
  rcases hfg with hfc | hgc
  · exact ⟨hcont₁.integrable_of_hasCompactSupport hfc.mul_right,
      hcont₂.integrable_of_hasCompactSupport (hfc.inner_mgradient _),
      integral_mul_laplaceBeltrami hf hfc hg⟩
  · have hic : HasCompactSupport fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x) := by
      simpa only [real_inner_comm] using hgc.inner_mgradient (mgradient I f)
    exact ⟨hcont₁.integrable_of_hasCompactSupport (hgc.laplaceBeltrami I).mul_left,
      hcont₂.integrable_of_hasCompactSupport hic,
      integral_mul_laplaceBeltrami_of_hasCompactSupport_right hf hg hgc⟩

/-- **Green's formula** for the nonnegative Laplacian on a manifold without boundary: for a `C²`
function `u` and a `C¹` function `v`, one of which has compact support,
`∫ conj(v) Δu dV = ∫ ⟨dv, du⟩_g dV`. -/
theorem integral_conj_mul_complexNegLaplacian {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 1 v) (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, conj (v x) * complexNegLaplacian I u x ∂riemannianVolume I M =
      ∫ x, gradientPairing I v u x ∂riemannianVolume I M := by
  obtain ⟨h₁, h₁', e₁⟩ := real_green I (hv.re I) (hu.re I) (hvu.imp (·.re) (·.re))
  obtain ⟨h₂, h₂', e₂⟩ := real_green I (hv.im I) (hu.im I) (hvu.imp (·.im) (·.im))
  obtain ⟨h₃, h₃', e₃⟩ := real_green I (hv.re I) (hu.im I) (hvu.imp (·.re) (·.im))
  obtain ⟨h₄, h₄', e₄⟩ := real_green I (hv.im I) (hu.re I) (hvu.imp (·.im) (·.re))
  have hLre (x : M) : (conj (v x) * complexNegLaplacian I u x).re =
      -((v x).re * laplaceBeltrami I (fun y ↦ (u y).re) x +
        (v x).im * laplaceBeltrami I (fun y ↦ (u y).im) x) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_complexNegLaplacian,
      im_complexNegLaplacian]
    ring
  have hLim (x : M) : (conj (v x) * complexNegLaplacian I u x).im =
      -((v x).re * laplaceBeltrami I (fun y ↦ (u y).im) x -
        (v x).im * laplaceBeltrami I (fun y ↦ (u y).re) x) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, re_complexNegLaplacian,
      im_complexNegLaplacian]
    ring
  have hL : Integrable (fun x ↦ conj (v x) * complexNegLaplacian I u x) (riemannianVolume I M) := by
    refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex, hLre]
      exact (h₁.add h₂).neg
    · simp only [RCLike.im_to_complex, hLim]
      exact (h₃.sub h₄).neg
  have hR : Integrable (gradientPairing I v u) (riemannianVolume I M) := by
    refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex, re_gradientPairing]
      exact h₁'.add h₂'
    · simp only [RCLike.im_to_complex, im_gradientPairing]
      exact h₃'.sub h₄'
  apply Complex.ext
  · have hLi := integral_re hL
    have hRi := integral_re hR
    simp only [RCLike.re_to_complex, hLre, re_gradientPairing] at hLi hRi
    rw [← hLi, ← hRi, integral_neg, integral_add h₁ h₂, integral_add h₁' h₂', e₁, e₂]
    ring
  · have hLi := integral_im hL
    have hRi := integral_im hR
    simp only [RCLike.im_to_complex, hLim, im_gradientPairing] at hLi hRi
    rw [← hLi, ← hRi, integral_neg, integral_sub h₃ h₄, integral_sub h₃' h₄', e₃, e₄]
    ring

/-- The nonnegative Laplacian is symmetric on a manifold without boundary: for `C²` functions
`u` and `v`, one of which has compact support, `∫ conj(v) Δu dV = ∫ conj(Δv) u dV`. -/
theorem integral_conj_mul_complexNegLaplacian_right_eq_left {u v : M → ℂ}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v)
    (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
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
