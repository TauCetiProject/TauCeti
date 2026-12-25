/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Lobachevsky
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Reflection

/-!
# The Bloch–Wigner dilogarithm

The Bloch–Wigner function is `D(z) = Im Li₂(z) + arg (1 - z) log |z|`, built from the principal
dilogarithm `TauCeti.Polylog.polylog 2` and Mathlib's principal argument. Classically, unlike
`Li₂` it is single-valued: it is continuous on `ℂ` (and on the Riemann sphere) and satisfies the
five-term relation exactly, which makes it the regulator of weight two, and for `Im z > 0` it is
the volume of the hyperbolic ideal tetrahedron with vertices `∞, 0, 1, z`. This file supplies the
function, its elementary values, its real differential
`dD = log |z| d arg (1 - z) - log |1 - z| d arg z` off `{0, 1}` (including the cut `(1, ∞)`)
and its continuity on `ℂ`, and uses its derivatives along curves to prove Kummer's reduction of
`D(z)` to values on the unit circle. The five-term relation, which rests on the differential,
is in `TauCeti.Analysis.SpecialFunctions.Polylogarithm.FiveTerm`.
Since `D(u / ū) = 2 Λ(arg u)` for Lobachevsky's function `Λ`, Kummer's reduction expresses `D(z)`
through `Λ` at three arguments; for `Im z > 0` these are the angles of the triangle `0, 1, z`,
which gives the formula `D(z) = Λ(α) + Λ(β) + Λ(γ)` underlying the volume computation.

The formula for `TauCeti.Polylog.blochWigner` needs no case distinction at `0` and `1`: there
`Li₂(0) = 0`, `Li₂(1) = π² / 6` is real and `log |1| = 0`, so `D(0) = D(1) = 0`. Its correction
term is the weight-one polylogarithm: `D(z) = Im (Li₂(z) - Li₁(z) log |z|)`, the Bernoulli
form of the single-valued dilogarithm. On the unit circle the correction vanishes, so `D` is
continuous there, equal to `Im Li₂`, with Fourier series `D(e^{it}) = ∑_{k ≥ 1} sin (k t) / k²`;
it is the imaginary part of Mathlib's exponential zeta function `expZeta a 2` at `e^{2πia}`, and
twice Lobachevsky's function at `e^{2iθ}`. At `i` the series is Catalan's constant
`∑_{m ≥ 0} (-1)^m / (2m + 1)²`, which is positive. Off the cut `(1, ∞)` the function is odd under
conjugation, `D(conj z) = -D(z)`, so `D(-i) = -D(i)`.

Everywhere, `D` is odd under `z ↦ 1 - z` and `z ↦ 1 / z`: the first is the imaginary part of
Euler's reflection formula, the second follows from the Lobachevsky form of Kummer's reduction.
These two substitutions generate the six Möbius maps permuting `0, 1, ∞`, and `D` transforms under
each by the sign of the permutation it induces (the sixfold symmetry).

## Main results

* `TauCeti.Polylog.blochWigner`: the Bloch–Wigner dilogarithm.
* `TauCeti.Polylog.blochWigner_eq_zero_of_im_eq_zero`: vanishing on the real axis.
* `TauCeti.Polylog.blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log`:
  `D(z) = Im (Li₂(z) - Li₁(z) log |z|)`.
* `TauCeti.Polylog.continuousOn_blochWigner_sphere`: continuity on the unit circle.
* `TauCeti.Polylog.hasSum_blochWigner_exp_mul_I`: the Fourier series on the unit circle.
* `TauCeti.Polylog.blochWigner_exp_two_pi_mul_I`: `D(e^{2πia}) = Im expZeta a 2`.
* `TauCeti.Polylog.blochWigner_exp_two_mul_I`: `D(e^{2iθ}) = 2 Λ(θ)`.
* `TauCeti.Polylog.hasSum_blochWigner_I`, `TauCeti.Polylog.blochWigner_I`,
  `TauCeti.Polylog.blochWigner_I_pos`: `D(i)` is Catalan's constant `TauCeti.catalanConstant`,
  hence positive.
* `TauCeti.Polylog.blochWigner_conj`: `D(conj z) = -D(z)` everywhere; on the real axis
  this uses `TauCeti.Polylog.blochWigner_eq_zero_of_im_eq_zero`.
* `TauCeti.Polylog.blochWigner_kummer`: `D(z)` is half the sum of its values at
  three conjugate quotients, which lie on the unit circle when `z ≠ 0, 1`.
* `TauCeti.Polylog.blochWigner_div_conj`: `D(u / ū) = 2 Λ(arg u)`.
* `TauCeti.Polylog.blochWigner_eq_lobachevsky_arg`: for every `z`,
  `D(z) = Λ(arg z) + Λ(arg (1 / (1 - z))) + Λ(arg (1 - 1 / z))`.
* `TauCeti.Polylog.blochWigner_lobachevsky`: for `Im z > 0`, `D(z) = Λ(α) + Λ(β) + Λ(γ)` with
  `α, β, γ` the angles of the triangle `0, 1, z`.
* `TauCeti.Polylog.blochWigner_exp_pi_div_three_mul_I`: `D(e^{iπ/3}) = 3 Λ(π/3)`.
* `TauCeti.Polylog.blochWigner_one_sub`, `TauCeti.Polylog.blochWigner_inv`: `D(1 - z) = -D(z)`
  and `D(1 / z) = -D(z)`.
* `TauCeti.Polylog.blochWigner_one_sub_inv`, `TauCeti.Polylog.blochWigner_inv_one_sub`,
  `TauCeti.Polylog.blochWigner_div_sub_one`: the rest of the sixfold symmetry.
* `TauCeti.Polylog.hasFDerivAt_blochWigner`: the real differential of `D` at `z ≠ 0, 1`.
* `HasFDerivAt.blochWigner`, `HasDerivAt.blochWigner`: the chain rule for `D` composed with a
  real-differentiable map, and its form along a curve, at values `≠ 0, 1`.
* `TauCeti.Polylog.continuous_blochWigner`, `TauCeti.Polylog.tendsto_blochWigner_cocompact`: `D` is
  continuous on `ℂ` and tends to `0` at infinity.

## References

* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and
  Geometry II (2007), Part I, §3, pp. 10–11, and §4, (8), p. 13.
* John W. Milnor, *Computation of volume*, Chapter 7 of William P. Thurston, *The Geometry and
  Topology of Three-Manifolds* (1980 notes), §7.1 and Theorem 7.2.1.
* Alexander B. Goncharov, *Geometry of configurations, polylogarithms, and motivic cohomology*,
  Advances in Mathematics 114 (1995), §1.0, (1.2), p. 201.
-/

public section

open Filter Finset Real
open scoped ComplexConjugate Topology

namespace TauCeti.Polylog

/-- The **Bloch–Wigner dilogarithm** `D(z) = Im Li₂(z) + arg (1 - z) log |z|`, with Mathlib's
principal argument. It vanishes on the real axis (`blochWigner_eq_zero_of_im_eq_zero`). -/
noncomputable def blochWigner (z : ℂ) : ℝ :=
  (polylog 2 z).im + Complex.arg (1 - z) * Real.log ‖z‖

theorem blochWigner_def (z : ℂ) :
    blochWigner z = (polylog 2 z).im + Complex.arg (1 - z) * Real.log ‖z‖ := (rfl)

/-- The correction term of the Bloch–Wigner function is the weight-one polylogarithm:
`D(z) = Im (Li₂(z) - Li₁(z) log |z|)`, the single-valued Bernoulli combination in weight two. -/
theorem blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log (z : ℂ) :
    blochWigner z = (polylog 2 z - polylog 1 z * Real.log ‖z‖).im := by
  simp [blochWigner_def, Complex.log_im]

/-- On the unit circle the Bloch–Wigner function is the imaginary part of the dilogarithm. -/
theorem blochWigner_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : blochWigner z = (polylog 2 z).im := by
  simp [blochWigner_def, hz]

/-- The Bloch–Wigner function is continuous on the unit circle. -/
theorem continuousOn_blochWigner_sphere : ContinuousOn blochWigner (Metric.sphere 0 1) :=
  (Complex.continuous_im.comp_continuousOn ((continuousOn_polylog_closedBall le_rfl).mono
    Metric.sphere_subset_closedBall)).congr fun _ hz ↦
      blochWigner_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hz)

/-- **The Bloch–Wigner function and Lobachevsky's function**: `D(e^{2iθ}) = 2 Λ(θ)`. -/
theorem blochWigner_exp_two_mul_I (θ : ℝ) :
    blochWigner (Complex.exp (2 * θ * Complex.I)) = 2 * lobachevsky θ := by
  rw [blochWigner_of_norm_eq_one (by simp [Complex.norm_exp]), lobachevsky_eq_im_polylog_two]
  ring

/-- **Fourier series of the Bloch–Wigner function** on the unit circle:
`D(e^{it}) = ∑_{k ≥ 1} sin (k t) / k²`. -/
theorem hasSum_blochWigner_exp_mul_I (t : ℝ) :
    HasSum (fun k : ℕ ↦ sin ((k + 1) * t) / (k + 1) ^ 2)
      (blochWigner (Complex.exp (t * Complex.I))) := by
  have h := (hasSum_lobachevsky (t / 2)).mul_left 2
  rw [← blochWigner_exp_two_mul_I, show (2 : ℂ) * ((t / 2 : ℝ) : ℂ) = t by push_cast; ring] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show 2 * ((k : ℝ) + 1) * (t / 2) = (k + 1) * t by ring]
  field_simp

/-- **The Bloch–Wigner function and exponential zeta**: `D(e^{2πia}) = Im expZeta a 2`. -/
theorem blochWigner_exp_two_pi_mul_I (a : ℝ) :
    blochWigner (Complex.exp (2 * π * Complex.I * a)) = (HurwitzZeta.expZeta a 2).im := by
  have h := polylog_exp_eq_expZeta (n := 2) le_rfl a
  rw [Int.cast_ofNat] at h
  rw [blochWigner_of_norm_eq_one (by simp [Complex.norm_exp]), h]

/-- **The Bloch–Wigner function at `i` is Catalan's constant**:
`D(i) = ∑_{m ≥ 0} (-1)^m / (2m + 1)²`. -/
theorem hasSum_blochWigner_I :
    HasSum (fun m : ℕ ↦ (-1) ^ m / (2 * m + 1 : ℝ) ^ 2) (blochWigner Complex.I) := by
  have h := hasSum_blochWigner_exp_mul_I (π / 2)
  rw [show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I] at h
  -- Only the odd frequencies `k + 1 = 2m + 1` contribute, with `sin ((2m + 1) π / 2) = (-1)^m`.
  rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff fun k hk ↦ ?_] at h
  · refine h.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 * (m : ℝ) + 1) * (π / 2) = π / 2 + m * π by ring, sin_add_nat_mul_pi,
      sin_pi_div_two, mul_one]
  · obtain ⟨m, rfl⟩ : Odd k := Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp only; omega⟩
    rw [show ((2 * m + 1 : ℕ) + 1 : ℝ) * (π / 2) = (m + 1 : ℕ) * π by push_cast; ring,
      sin_nat_mul_pi, zero_div]

/-- **The Bloch–Wigner function at `i` is Catalan's constant**: `D(i) = G`. -/
theorem blochWigner_I : blochWigner Complex.I = catalanConstant :=
  hasSum_blochWigner_I.unique hasSum_catalanConstant

/-- The Bloch–Wigner function is positive at `i`. -/
theorem blochWigner_I_pos : 0 < blochWigner Complex.I :=
  blochWigner_I ▸ catalanConstant_pos


/-- The Bloch–Wigner dilogarithm vanishes on the real axis, including its branch cut. -/
@[simp] theorem blochWigner_eq_zero_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : blochWigner z = 0 := by
  have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz])
  rw [← he, blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add]
  by_cases hx : z.re ≤ 1
  · rw [polylog_ofReal_im 2 (.inr hx), polylog_ofReal_im 1 (.inr hx), zero_mul, sub_zero]
  · have h₁ : (polylog 1 (z.re : ℂ)).im = -π := by
      simpa using polylog_ofReal_im_of_one_lt (n := 1) le_rfl (lt_of_not_ge hx)
    have h₂ : (polylog 2 (z.re : ℂ)).im = -π * log z.re := by
      simpa using polylog_ofReal_im_of_one_lt (n := 2) (by decide) (lt_of_not_ge hx)
    have hn : ‖(z.re : ℂ)‖ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [h₁, h₂, hn, Complex.ofReal_re, sub_self]

/-- The Bloch–Wigner function `D` satisfies `D(conj z) = -D(z)`, including on the cut. -/
@[simp] theorem blochWigner_conj (z : ℂ) : blochWigner (conj z) = -blochWigner z := by
  by_cases hi : z.im = 0
  · have hc : (conj z).im = 0 := by simp [hi]
    rw [blochWigner_eq_zero_of_im_eq_zero hc, blochWigner_eq_zero_of_im_eq_zero hi, neg_zero]
  have hcut : (1 - z).arg ≠ π := by
    intro h
    exact hi (by simpa using (Complex.arg_eq_pi_iff.mp h).2)
  have hc : 1 - conj z = conj (1 - z) := by simp
  simp only [blochWigner_def, polylog_conj 2 (Or.inr (Or.inl hi)), hc, Complex.arg_conj,
    hcut, ↓reduceIte, Complex.conj_im, Complex.norm_conj]
  ring

/-- The Bloch–Wigner function takes opposite values at `-i` and `i`. -/
theorem blochWigner_neg_I : blochWigner (-Complex.I) = -blochWigner Complex.I := by
  simpa using blochWigner_conj Complex.I

/-- Off the cut `[1, ∞)` and away from `0`, the Bloch–Wigner function has real differential
`v ↦ Im ((log |z| / (z - 1) - log |1 - z| / z) v)`; `TauCeti.Polylog.hasFDerivAt_blochWigner`
extends this to the cut. -/
private lemma hasFDerivAt_blochWigner_of_one_sub_mem_slitPlane {z : ℂ} (h₀ : z ≠ 0)
    (ht : 1 - z ∈ Complex.slitPlane) :
    HasFDerivAt blochWigner (Complex.imCLM.comp
      ((Real.log ‖z‖ / (z - 1) - Real.log ‖1 - z‖ / z : ℂ) • ContinuousLinearMap.id ℝ ℂ)) z := by
  have hl : HasDerivAt (fun w ↦ Complex.log (1 - w)) (1 / (z - 1)) z := by
    refine (((hasDerivAt_id' z).const_sub 1).clog ht).congr_deriv ?_
    rw [neg_div, ← div_neg, neg_sub]
  have hd := (Complex.imCLM.hasFDerivAt.comp z
    ((hasDerivAt_polylog 2 ht h₀).hasFDerivAt.restrictScalars ℝ)).add
    ((Complex.imCLM.hasFDerivAt.comp z (hl.hasFDerivAt.restrictScalars ℝ)).mul
      (TauCeti.hasFDerivAt_log_norm_of_ne h₀))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    by simp [blochWigner_def, Complex.log_im])).congr_fderiv ?_
  ext v
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr h₀).ne'
  have hn' : Complex.normSq (z - 1) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr fun e ↦ by simp [e] at ht)).ne'
  simp [Complex.div_re, Complex.div_im, Complex.log_re, Complex.log_im, Complex.sq_norm,
    norm_sub_rev 1 z]
  field_simp
  ring

/-- Transfer a differential of `blochWigner` of the form `Im (c ·)` at `f x` to `D ∘ f` for a
real-differentiable `f`: the differential becomes `Im (c f'(·))`. -/
private lemma hasFDerivAt_comp_of_hasFDerivAt_blochWigner {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {f' : E →L[ℝ] ℂ} {c : ℂ} {x : E}
    (hD : HasFDerivAt blochWigner (Complex.imCLM.comp (c • ContinuousLinearMap.id ℝ ℂ)) (f x))
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun w ↦ blochWigner (f w)) (Complex.imCLM.comp (c • f')) x :=
  (hD.comp x hf).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)

/-- Turn the differential of `blochWigner` at `f a ∉ {0, 1}` into its derivative along the
curve `f`. -/
private lemma hasDerivAt_comp_of_hasFDerivAt_blochWigner {f : ℝ → ℂ} {a : ℝ} {d : ℂ}
    (hD : HasFDerivAt blochWigner (Complex.imCLM.comp
      ((Real.log ‖f a‖ / (f a - 1) - Real.log ‖1 - f a‖ / f a : ℂ) •
        ContinuousLinearMap.id ℝ ℂ)) (f a))
    (hf : HasDerivAt f d a) (hs : f a ≠ 0) (h₁ : f a ≠ 1) :
    HasDerivAt (fun t ↦ blochWigner (f t))
      ((d / (f a - 1)).im * Real.log ‖f a‖ -
        (d / f a).im * Real.log ‖1 - f a‖) a := by
  refine (hasFDerivAt_comp_of_hasFDerivAt_blochWigner hD hf.hasFDerivAt).hasDerivAt.congr_deriv ?_
  have hn : Complex.normSq (f a) ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have hn' : Complex.normSq (f a - 1) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr h₁)).ne'
  simp [Complex.div_re, Complex.div_im]
  field_simp
  ring

/-- Differentiate `blochWigner` along the circle via the quotient of a nonreal curve
and its conjugate. -/
theorem _root_.HasDerivAt.blochWigner_div_conj {f : ℝ → ℂ} {a : ℝ} {d : ℂ}
    (hf : HasDerivAt f d a) (h : (f a).im ≠ 0) :
    HasDerivAt (fun t ↦ blochWigner (f t / conj (f t)))
      (-2 * (d / f a).im * Real.log ‖1 - f a / conj (f a)‖) a := by
  set z := f a with hz_def
  have hz : z ≠ 0 := by intro e; exact h (by simp [e])
  have hc : conj z ≠ 0 := by simpa using hz
  have hq : z / conj z ≠ 1 := fun e ↦ h (Complex.conj_eq_iff_im.mp
    ((div_eq_one_iff_eq hc).mp e).symm)
  have hr := Complex.re_mul_conj_lt_one (a := z / conj z) (b := 1)
    (Complex.norm_div_conj hz).le (by simp) hq
  have hs : 1 - z / conj z ∈ Complex.slitPlane := .inl (by simpa using hr)
  have hquot : HasDerivAt (fun t ↦ f t / conj (f t))
      ((d / z - conj (d / z)) * (z / conj z)) a := by
    refine (hf.fun_div hf.star hc).congr_deriv ?_
    -- Express the quotient rule with complex conjugation so `map_div₀` applies.
    rw [← hz_def, Complex.star_def]
    rw [map_div₀]
    field_simp
  have hp := (hasDerivAt_polylog 2 hs (div_ne_zero hz hc)).comp a hquot
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hp
  have he : ∀ᶠ t in 𝓝 a, f t ≠ 0 := hf.continuousAt.eventually_ne hz
  refine (hd.congr_of_eventuallyEq (he.mono fun t ht ↦
    blochWigner_of_norm_eq_one (Complex.norm_div_conj ht))).congr_deriv ?_
  norm_num only [Complex.imCLM_apply, polylog_one]
  rw [mul_comm (d / z - conj (d / z)), ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero hz hc)]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.log_re, Complex.sub_im,
    Complex.sub_re, Complex.conj_im, Complex.conj_re]
  ring

private lemma hasDerivAt_kummer_difference {f : ℝ → ℂ} {a : ℝ} {d : ℂ}
    (hf : HasDerivAt f d a) (h : (f a).im ≠ 0) :
    HasDerivAt (fun t ↦ 2 * blochWigner (f t) - blochWigner (f t / conj (f t)) +
      blochWigner ((1 - f t) / conj (1 - f t)) -
      blochWigner (((f t)⁻¹ - 1) / conj ((f t)⁻¹ - 1))) 0 a := by
  set z := f a with hz_def
  have hz : z ≠ 0 := by intro e; exact h (by simp [e])
  have hv : 1 - z ≠ 0 := by intro e; exact h (by simpa using congrArg Complex.im e)
  have he : z⁻¹ - 1 = (1 - z) / z := by field_simp
  have hi : (z⁻¹ - 1).im = -z.im / Complex.normSq z := by simp [Complex.inv_im]
  have hw : (z⁻¹ - 1).im ≠ 0 := by
    rw [hi]
    exact div_ne_zero (neg_ne_zero.mpr h) (ne_of_gt (Complex.normSq_pos.mpr hz))
  have ht : 1 - f a ∈ Complex.slitPlane := .inr (by simpa using h)
  have hd := (((hasDerivAt_comp_of_hasFDerivAt_blochWigner
    (hasFDerivAt_blochWigner_of_one_sub_mem_slitPlane hz ht) hf hz
    (sub_ne_zero.mp hv).symm).const_mul 2).sub
    (hf.blochWigner_div_conj h)).add
    (((hasDerivAt_const a (1 : ℂ)).sub hf).blochWigner_div_conj (by simpa using h))
  refine (hd.sub (((hf.inv hz).sub_const 1).blochWigner_div_conj hw)).congr_deriv ?_
  -- Display the derivative in terms of `z` so the velocity and logarithm identities match.
  simp only [Pi.sub_apply, Pi.inv_apply, ← hz_def]
  have hvel : -d / z ^ 2 / (z⁻¹ - 1) = d / (z - 1) - d / z := by
    rw [he, ← neg_sub (1 : ℂ) z]
    field
  -- For nonreal `w`, express the log norm of `1 - w / conj w` using `|w.im|` and `‖w‖`.
  have hlog {w : ℂ} (hw : w.im ≠ 0) :
      log ‖1 - w / conj w‖ = log (2 * |w.im|) - log ‖w‖ := by
    have hw₀ : w ≠ 0 := by intro e; exact hw (by simp [e])
    rw [Complex.norm_one_sub_div_conj hw₀,
      Real.log_div (by positivity) (norm_ne_zero_iff.mpr hw₀)]
  simp only [zero_sub, hvel, (by rw [neg_div, ← div_neg, neg_sub] : -d / (1 - z) = d / (z - 1)),
    hlog (w := z) h, hlog (w := 1 - z) (by simpa using h), hlog hw]
  rw [hi, abs_div, abs_neg, abs_of_nonneg (Complex.normSq_nonneg z)]
  simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, he, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hz)]
  rw [← mul_div_assoc, Real.log_div (by positivity)
    (ne_of_gt (Complex.normSq_pos.mpr hz)), ← Complex.sq_norm, Real.log_pow]
  ring

/-- The composition `t ↦ blochWigner (u t / conj (u t))` is continuous at a point where
`u` is continuous and nonzero. -/
theorem continuousAt_blochWigner_div_conj {X : Type*} [TopologicalSpace X] {u : X → ℂ} {a : X}
    (hu : ContinuousAt u a) (hu₀ : u a ≠ 0) :
    ContinuousAt (fun t ↦ blochWigner (u t / conj (u t))) a := by
  have hq := hu.div (Complex.continuous_conj.continuousAt.comp hu) (by simpa using hu₀)
  have hm : ∀ᶠ t in 𝓝 a, u t / conj (u t) ∈ Metric.sphere 0 1 :=
    (hu.eventually_ne hu₀).mono fun _ ht ↦ mem_sphere_zero_iff_norm.mpr (Complex.norm_div_conj ht)
  exact ((continuousOn_blochWigner_sphere _
    (mem_sphere_zero_iff_norm.mpr (Complex.norm_div_conj hu₀))).comp
      (f := fun t ↦ u t / conj (u t)) hq.continuousWithinAt
      (Set.mapsTo_preimage _ _)).continuousAt hm

private lemma kummer_difference_eq_zero {z : ℂ} (h : z.im ≠ 0) :
    2 * blochWigner z - blochWigner (z / conj z) + blochWigner ((1 - z) / conj (1 - z)) -
      blochWigner ((z⁻¹ - 1) / conj (z⁻¹ - 1)) = 0 := by
  let f (t : ℝ) : ℂ := z + (t : ℂ) * (1 / 2 - z)
  let G (t : ℝ) : ℝ := 2 * blochWigner (f t) - blochWigner (f t / conj (f t)) +
    blochWigner ((1 - f t) / conj (1 - f t)) -
    blochWigner (((f t)⁻¹ - 1) / conj ((f t)⁻¹ - 1))
  have hf (t : ℝ) : HasDerivAt f (1 / 2 - z) t := by
    simpa [f] using (((hasDerivAt_id t).ofReal_comp.mul_const (1 / 2 - z)).const_add z)
  have hd (t : ℝ) (ht : t < 1) : HasDerivAt G 0 t := by
    apply hasDerivAt_kummer_difference (hf t)
    have hi : (f t).im = (1 - t) * z.im := by simp [f, Complex.mul_im]; ring
    exact hi ▸ mul_ne_zero (sub_ne_zero.mpr ht.ne.symm) h
  have hb : f 1 = 1 / 2 := by simp [f]
  have hn : f 1 ≠ 0 := by rw [hb]; norm_num
  have hc₁ : ContinuousAt (fun t ↦ 1 - f t) 1 := continuousAt_const.sub (hf 1).continuousAt
  have hc : ContinuousAt (fun t ↦ blochWigner (f t)) 1 := by
    exact (hasDerivAt_comp_of_hasFDerivAt_blochWigner
      (hasFDerivAt_blochWigner_of_one_sub_mem_slitPlane hn
        (by rw [hb]; exact .inl (by norm_num)))
      (hf 1) hn (by rw [hb]; norm_num)).continuousAt
  have hu₁ : (f 1)⁻¹ - 1 ≠ 0 := by rw [hb]; norm_num
  have hcont : ContinuousOn G (Set.Icc 0 1) := by
    intro t ht
    rcases ht.2.lt_or_eq with ht | rfl
    · exact (hd t ht).continuousAt.continuousWithinAt
    · exact (((hc.const_mul 2).sub
        (continuousAt_blochWigner_div_conj (hf 1).continuousAt hn)).add
        (continuousAt_blochWigner_div_conj hc₁ (by rw [hb]; norm_num))).sub
        (continuousAt_blochWigner_div_conj
          (((hf 1).continuousAt.inv₀ hn).sub continuousAt_const) hu₁)
        |>.continuousWithinAt
  have hG := constant_of_has_deriv_right_zero hcont
    (fun t ht ↦ (hd t ht.2).hasDerivWithinAt) 1 (by simp)
  have hbase : G 1 = 0 := by
    have hh : (1 - 1 / 2 : ℂ) = 1 / 2 := by norm_num
    simp only [G, hb, hh]
    norm_num [blochWigner_eq_zero_of_im_eq_zero]
  simpa only [G, (by simp [f] : f 0 = z)] using hG.symm.trans hbase

/-- Kummer reduction of `blochWigner` to the three values at `u / conj u` for
`u = z, 1 / (1 - z), 1 - 1 / z` (Zagier, *The dilogarithm function*, §3, (2)).
The equality also holds at `0` and `1` with totalized division. -/
theorem blochWigner_kummer (z : ℂ) :
    blochWigner z = (blochWigner (z / conj z) +
      blochWigner ((1 / (1 - z)) / conj (1 / (1 - z))) +
      blochWigner ((1 - 1 / z) / conj (1 - 1 / z))) / 2 := by
  by_cases hz₀ : z = 0
  · simp [hz₀]
  by_cases hz₁ : z = 1
  · simp [hz₁]
  have hv : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz₁)
  have hw : 1 - z⁻¹ ≠ 0 := one_sub_inv_ne_zero hz₁
  by_cases hi : z.im = 0
  · have hc : conj z = z := Complex.ext (by simp) (by simp [hi])
    simp [blochWigner_eq_zero_of_im_eq_zero hi, map_sub, hc, hz₀, hv, hw]
  have hmid : (1 / (1 - z)) / conj (1 / (1 - z)) =
      conj ((1 - z) / conj (1 - z)) := by simp [div_eq_mul_inv, mul_comm]
  have hlast : (1 - 1 / z) / conj (1 - 1 / z) =
      (z⁻¹ - 1) / conj (z⁻¹ - 1) := by
    rw [one_div, ← neg_sub z⁻¹ 1, map_neg, neg_div_neg_eq]
  rw [hmid, hlast, blochWigner_conj]
  linarith [kummer_difference_eq_zero hi]

/-- The Bloch–Wigner function at the unit-circle point `u / conj u` is twice Lobachevsky's
function at the argument of `u`: `D(u / ū) = 2 Λ(arg u)`. At `u = 0` both sides vanish. -/
theorem blochWigner_div_conj (u : ℂ) :
    blochWigner (u / conj u) = 2 * lobachevsky (Complex.arg u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [Complex.div_conj_eq_exp_two_mul_arg_mul_I hu, blochWigner_exp_two_mul_I]

/-- **The Bloch–Wigner function through Lobachevsky's function**, for every `z`:
`D(z) = Λ(arg z) + Λ(arg (1 / (1 - z))) + Λ(arg (1 - 1 / z))`. This is Kummer's reduction
`TauCeti.Polylog.blochWigner_kummer` with each circle value written as `D(u / ū) = 2 Λ(arg u)`.
In the upper half-plane the three arguments are the angles of the triangle `0, 1, z`
(`TauCeti.Polylog.blochWigner_lobachevsky`). -/
theorem blochWigner_eq_lobachevsky_arg (z : ℂ) :
    blochWigner z = lobachevsky (Complex.arg z) + lobachevsky (Complex.arg (1 / (1 - z))) +
      lobachevsky (Complex.arg (1 - 1 / z)) := by
  rw [blochWigner_kummer, blochWigner_div_conj, blochWigner_div_conj, blochWigner_div_conj]
  ring

/-- **The Bloch–Wigner function as a sum over the angles of a triangle** (Zagier, §4, (8); compare
Milnor, *Computation of volume*, Theorem 7.2.1). For `Im z > 0` let `α = arg z` and
`β = arg (1 / (1 - z))` be the angles at `0` and `1` of the triangle `0, 1, z`, and `γ = π - α - β`
its angle at `z`. Then `D(z) = Λ(α) + Λ(β) + Λ(γ)`. The three angles are positive
(`Complex.arg_pos_of_im_pos`, `Complex.arg_one_div_one_sub_pos`,
`Complex.arg_add_arg_one_div_one_sub_lt_pi`). -/
theorem blochWigner_lobachevsky {z : ℂ} (hz : 0 < z.im) :
    blochWigner z = lobachevsky (Complex.arg z) + lobachevsky (Complex.arg (1 / (1 - z))) +
      lobachevsky (π - Complex.arg z - Complex.arg (1 / (1 - z))) := by
  rw [blochWigner_eq_lobachevsky_arg, Complex.arg_one_sub_one_div_of_im_pos hz]

/-- The Bloch–Wigner function at the vertex `e^{iπ/3}` of the regular ideal tetrahedron:
`D(e^{iπ/3}) = 3 Λ(π/3)`. All three angles of the triangle `0, 1, e^{iπ/3}` are `π / 3`. -/
theorem blochWigner_exp_pi_div_three_mul_I :
    blochWigner (Complex.exp (π / 3 * Complex.I)) = 3 * lobachevsky (π / 3) := by
  set z := Complex.exp (π / 3 * Complex.I) with hz_def
  have harg : Complex.arg z = π / 3 := by
    rw [hz_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.arg_exp_mul_I,
      toIocMod_eq_self]
    constructor <;> linarith [pi_pos]
  have hz : z = 1 / 2 + (√3 / 2 : ℝ) * Complex.I := by
    simpa [hz_def, div_mul_eq_mul_div] using Complex.exp_pi_mul_I_div_three
  -- `z` is a root of `X² - X + 1`, so `1 / (1 - z) = z` and `1 - 1 / z = z`.
  have hq : z * (1 - z) = 1 := by
    rw [hz]
    norm_num [Complex.ext_iff, div_mul_div_comm, mul_comm]
  have h₁ : 1 / (1 - z) = z := by
    rw [one_div, inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hq)]
  have h₂ : 1 - 1 / z = z := by
    rw [one_div, inv_eq_of_mul_eq_one_right hq]
    ring
  rw [blochWigner_eq_lobachevsky_arg, h₁, h₂, harg]
  ring

/-! ### The sixfold symmetry -/

/-- **Reflection symmetry** of the Bloch–Wigner function: `D(1 - z) = -D(z)` for every `z`,
including the cut `(1, ∞)` and its image `(-∞, 0)`. -/
@[simp] theorem blochWigner_one_sub (z : ℂ) : blochWigner (1 - z) = -blochWigner z := by
  have h := congrArg Complex.im (polylog_reflection z)
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.log_re, Complex.log_im,
    Complex.div_ofNat_im, ← Complex.ofReal_pow, Complex.ofReal_im, zero_div] at h
  rw [blochWigner_def, blochWigner_def, sub_sub_cancel]
  linarith

/-- **Inversion symmetry** of the Bloch–Wigner function: `D(1 / z) = -D(z)` for every `z`; at
`z = 0` both sides vanish. -/
@[simp] theorem blochWigner_inv (z : ℂ) : blochWigner z⁻¹ = -blochWigner z := by
  have h₁ : 1 / (1 - z⁻¹) = (1 - 1 / z)⁻¹ := by rw [one_div, one_div]
  have h₂ : 1 - 1 / z⁻¹ = (1 / (1 - z))⁻¹ := by simp
  rw [blochWigner_eq_lobachevsky_arg, blochWigner_eq_lobachevsky_arg, h₁, h₂,
    lobachevsky_arg_inv, lobachevsky_arg_inv, lobachevsky_arg_inv]
  ring

/-- The Bloch–Wigner function is invariant under the order-three substitution `z ↦ 1 - 1 / z`:
`D(1 - 1 / z) = D(z)` for every `z`. -/
theorem blochWigner_one_sub_inv (z : ℂ) : blochWigner (1 - z⁻¹) = blochWigner z := by
  rw [blochWigner_one_sub, blochWigner_inv, neg_neg]

/-- The Bloch–Wigner function is invariant under the order-three substitution `z ↦ 1 / (1 - z)`:
`D(1 / (1 - z)) = D(z)` for every `z`. -/
theorem blochWigner_inv_one_sub (z : ℂ) : blochWigner (1 - z)⁻¹ = blochWigner z := by
  rw [blochWigner_inv, blochWigner_one_sub, neg_neg]

/-- The Bloch–Wigner function changes sign under the involution `z ↦ z / (z - 1)`:
`D(z / (z - 1)) = -D(z)` for every `z`. Together with `TauCeti.Polylog.blochWigner_one_sub`,
`TauCeti.Polylog.blochWigner_inv`, `TauCeti.Polylog.blochWigner_one_sub_inv` and
`TauCeti.Polylog.blochWigner_inv_one_sub` this is the sixfold symmetry of `D`: the six
substitutions permute `0, 1, ∞`, and `D` picks up the sign of that permutation. -/
theorem blochWigner_div_sub_one (z : ℂ) : blochWigner (z / (z - 1)) = -blochWigner z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h : z / (z - 1) = (1 - z⁻¹)⁻¹ := by field_simp
  rw [h, blochWigner_inv, blochWigner_one_sub_inv]

/-! ### The differential and continuity -/

/-- **The differential of the Bloch–Wigner function.** For `z ≠ 0, 1`, including the cut
`(1, ∞)`, `D` is real differentiable at `z` with
`dD(z)[v] = Im ((log |z| / (z - 1) - log |1 - z| / z) v)`, that is
`dD = log |z| d arg (1 - z) - log |1 - z| d arg z`. -/
theorem hasFDerivAt_blochWigner {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    HasFDerivAt blochWigner (Complex.imCLM.comp
      ((Real.log ‖z‖ / (z - 1) - Real.log ‖1 - z‖ / z : ℂ) • ContinuousLinearMap.id ℝ ℂ)) z := by
  by_cases ht : 1 - z ∈ Complex.slitPlane
  · exact hasFDerivAt_blochWigner_of_one_sub_mem_slitPlane h₀ ht
  -- On the cut `z ∈ (1, ∞)` use `D(z) = -D(1 / z)`, where `1 / z ∈ (0, 1)` is off the cut.
  obtain ⟨hre, him⟩ : (1 - z).re ≤ 0 ∧ (1 - z).im = 0 := by
    simpa [Complex.mem_slitPlane_iff, not_or] using ht
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him.symm)
  have hr : 1 < z.re := lt_of_le_of_ne (by simpa using hre) fun e ↦ h₁ (by rw [hz, ← e]; simp)
  have ht' : 1 - z⁻¹ ∈ Complex.slitPlane := by
    rw [hz, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr))
  have h := (hasFDerivAt_comp_of_hasFDerivAt_blochWigner
    (hasFDerivAt_blochWigner_of_one_sub_mem_slitPlane (inv_ne_zero h₀) ht')
    ((hasDerivAt_inv h₀).hasFDerivAt.restrictScalars ℝ)).neg
  rw [show blochWigner = fun w ↦ -blochWigner (w⁻¹) from
    funext fun w ↦ by rw [blochWigner_inv, neg_neg]]
  have h₁' : z - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hc : (Real.log ‖z⁻¹‖ / (z⁻¹ - 1) - Real.log ‖1 - z⁻¹‖ / z⁻¹ : ℂ) * -(z ^ 2)⁻¹ =
      -(Real.log ‖z‖ / (z - 1) - Real.log ‖1 - z‖ / z) := by
    rw [show 1 - z⁻¹ = (z - 1) / z by field_simp, norm_div, norm_inv, Real.log_inv,
      Real.log_div (norm_ne_zero_iff.mpr h₁') (norm_ne_zero_iff.mpr h₀), norm_sub_rev z 1]
    push_cast
    field_simp
    ring
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := congrArg Complex.im (congrArg (v * ·) hc)
  simp at hv ⊢
  linear_combination -hv

/-- **The chain rule for the Bloch–Wigner function**: if `f : E → ℂ` has real differential `f'`
at `x` and `f x ∉ {0, 1}`, the value possibly on the cut `(1, ∞)`, then `D ∘ f` has real
differential `Im ((log |f x| / (f x - 1) - log |1 - f x| / f x) f'(·))` at `x`. -/
theorem _root_.HasFDerivAt.blochWigner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (h₀ : f x ≠ 0)
    (h₁ : f x ≠ 1) :
    HasFDerivAt (fun w ↦ blochWigner (f w)) (Complex.imCLM.comp
      ((Real.log ‖f x‖ / (f x - 1) - Real.log ‖1 - f x‖ / f x : ℂ) • f')) x :=
  hasFDerivAt_comp_of_hasFDerivAt_blochWigner (TauCeti.Polylog.hasFDerivAt_blochWigner h₀ h₁) hf

/-- Differentiate `blochWigner` along a complex curve at a value `f a ∉ {0, 1}`; the value
may lie on the cut `(1, ∞)`. This is `HasFDerivAt.blochWigner` for maps from `ℝ`, with the
derivative written out. -/
theorem _root_.HasDerivAt.blochWigner {f : ℝ → ℂ} {a : ℝ} {d : ℂ}
    (hf : HasDerivAt f d a) (hs : f a ≠ 0) (h₁ : f a ≠ 1) :
    HasDerivAt (fun t ↦ blochWigner (f t))
      ((d / (f a - 1)).im * Real.log ‖f a‖ -
        (d / f a).im * Real.log ‖1 - f a‖) a :=
  hasDerivAt_comp_of_hasFDerivAt_blochWigner (TauCeti.Polylog.hasFDerivAt_blochWigner hs h₁) hf
    hs h₁

/-- The Bloch–Wigner function is continuous at `0`, where it vanishes. -/
private lemma continuousAt_blochWigner_zero : ContinuousAt blochWigner 0 := by
  have hp : Tendsto (fun z ↦ (polylog 2 z).im) (𝓝 0) (𝓝 0) := by
    have h := (Complex.continuous_im.continuousAt.comp
      (continuousAt_polylog (n := 2) (z := 0) (Or.inr le_rfl) (by simp))).tendsto
    rwa [Function.comp_apply, polylog_zero, Complex.zero_im] at h
  have hm : Tendsto (fun z : ℂ ↦ ‖z‖ * Real.log ‖z‖) (𝓝 0) (𝓝 0) :=
    continuous_norm.mul_log.tendsto' (0 : ℂ) 0 (by simp)
  -- Near `0`, `|arg (1 - z)| ≤ ‖log (1 - z)‖ ≤ (3 / 2) ‖z‖`.
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ),
      ‖Complex.arg (1 - z) * Real.log ‖z‖‖ ≤ 3 / 2 * ‖‖z‖ * Real.log ‖z‖‖ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hz : ‖-z‖ ≤ 1 / 2 := by simpa using hz
    have ha : |Complex.arg (1 - z)| ≤ 3 / 2 * ‖z‖ := by
      rw [← Complex.log_im, sub_eq_add_neg]
      simpa using (Complex.abs_im_le_norm _).trans (Complex.norm_log_one_add_half_le_self hz)
    rw [norm_mul, Real.norm_eq_abs, norm_mul, norm_norm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hc : Tendsto (fun z ↦ Complex.arg (1 - z) * Real.log ‖z‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm' hb (by simpa using (hm.norm.const_mul (3 / 2 : ℝ)))
  have h0 : blochWigner 0 = 0 := by simp
  rw [ContinuousAt, h0, funext blochWigner_def]
  simpa using hp.add hc

/-- The Bloch–Wigner function is continuous at `1`, where it vanishes. -/
private lemma continuousAt_blochWigner_one : ContinuousAt blochWigner 1 := by
  rw [show blochWigner = fun z ↦ -blochWigner (1 - z) from
    funext fun z ↦ by rw [blochWigner_one_sub, neg_neg]]
  have h : ContinuousAt blochWigner ((fun z : ℂ ↦ 1 - z) 1) := by
    simpa using continuousAt_blochWigner_zero
  exact (h.comp (continuous_sub_left (1 : ℂ)).continuousAt).neg

/-- **The Bloch–Wigner function is continuous** on all of `ℂ`. -/
@[fun_prop]
theorem continuous_blochWigner : Continuous blochWigner := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | h₀
  · exact continuousAt_blochWigner_zero
  rcases eq_or_ne z 1 with rfl | h₁
  · exact continuousAt_blochWigner_one
  exact (hasFDerivAt_blochWigner h₀ h₁).continuousAt

/-- **The Bloch–Wigner function vanishes at infinity**, by inversion and continuity at `0`. -/
theorem tendsto_blochWigner_cocompact : Tendsto blochWigner (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto blochWigner (𝓝 0) (𝓝 0) := continuous_blochWigner.tendsto' 0 0 (by simp)
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def] using (h.comp tendsto_inv₀_cobounded).neg

end TauCeti.Polylog
