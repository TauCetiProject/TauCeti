/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.HartmanWintner.Elliptic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.RCLike.Basic

/-!
# Holomorphic leading terms of nearly holomorphic maps

Let `W` be a finite-dimensional complex normed space and `u : ℂ → W` a `C²` map vanishing at `z₀`.
Under an elliptic differential inequality, the Hartman–Wintner expansion
(`TauCeti.eventually_eq_zero_or_exists_isLittleO_sub_re_pow_smul`) says that either `u` vanishes
near `z₀`, or `u` has a nonzero leading polynomial `P z = Re ((z - z₀) ^ k • c)` with `k ≥ 1` and
`c` in the complexification of `W`. This polynomial is real homogeneous and harmonic, but it need
not be holomorphic: for `W = ℂ` it can be `Re (z - z₀)`.

This file shows that the leading polynomial is holomorphic as soon as `u` satisfies the
**Cauchy–Riemann coefficient-order estimate**

`‖\bar∂u z‖ ≤ L ‖z - z₀‖ ‖Du z‖ + M ‖u z‖`

near `z₀`, where `\bar∂u` is the conjugate Wirtinger derivative: then `P z = (z - z₀) ^ k • a` with
`a ≠ 0` in `W`, so that

`u z = (z - z₀) ^ k • a + o(‖z - z₀‖ ^ k)`,
`Du z = D ((· - z₀) ^ k • a) z + o(‖z - z₀‖ ^ (k - 1))`

(`TauCeti.eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_norm_conjWirtingerDeriv_le`).
The estimate holds for solutions of a perturbed Cauchy–Riemann equation
`∂ₛu + J(z) ∂ₜu = A(z) u` whose complex structure `J(z)` on `W` agrees with `i` at `z₀` to first
order (`TauCeti.norm_conjWirtingerDeriv_apply_one_le_of_fderiv_apply_one_add_apply_I_eq`). In the
Micallef–White normal form of a pseudoholomorphic curve, the difference of two branches with the
same tangent plane satisfies an equation of this form, and the holomorphic leading term of that
difference is the input to the separation of the branches. The variable-coefficient version
(`eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_elliptic_of_norm_conjWirtingerDeriv_le`)
allows an elliptic principal part `a ∂ₛ² + 2 b ∂ₛ∂ₜ + c ∂ₜ²` with `C^{1,α}` coefficients that is a
positive multiple of the Laplacian at `z₀`.

## The argument

The operator `∂ₛ + i ∂ₜ = 2 \bar∂` applied to `P` gives
`conj (k (z - z₀) ^ (k - 1)) • (Re c - i Im c)`
(`TauCeti.conjWirtingerDeriv_re_sub_pow_smul_apply_one`), whose norm is a positive multiple of
`‖z - z₀‖ ^ (k - 1) ‖Re c - i Im c‖`. The derivative asymptotic of the expansion makes
`\bar∂u - \bar∂P = o(‖z - z₀‖ ^ (k - 1))`, while the coefficient-order estimate makes
`\bar∂u = O(‖z - z₀‖ ^ k)`, because `u = O(‖z - z₀‖ ^ k)` and `Du = O(‖z - z₀‖ ^ (k - 1))`. Hence
`Re c = i Im c` (`TauCeti.re_eq_I_smul_im_of_isLittleO_conjWirtingerDeriv`), and for such `c` the
polynomial is `Re ((z - z₀) ^ k • c) = (z - z₀) ^ k • Re c`, with `Re c ≠ 0` since `c ≠ 0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix E.6.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
* P. Hartman and A. Wintner, *On the local behavior of solutions of non-parabolic partial
  differential equations*, Amer. J. Math. **75** (1953), 449–476.
-/

public section

open Asymptotics Complex Filter Topology
open scoped Laplacian NNReal

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### The leading polynomial -/

section Polynomial

/-- The conjugate Wirtinger derivative of the homogeneous harmonic polynomial
`w ↦ Re ((w - z₀) ^ k • c)`, for `c` in the complexification of a complex space:
`\bar∂P z 1 = conj (k (z - z₀) ^ (k - 1)) / 2 • (Re c - i Im c)`. -/
theorem conjWirtingerDeriv_re_sub_pow_smul_apply_one (k : ℕ) (c : Complexification W)
    (z₀ z : ℂ) :
    conjWirtingerDeriv (fun w ↦ ((w - z₀) ^ k • c).re) z 1 =
      (starRingEnd ℂ ((k : ℂ) * (z - z₀) ^ (k - 1)) / 2) • (c.re - I • c.im) := by
  rw [conjWirtingerDeriv_apply, fderiv_re_sub_pow_smul_apply, fderiv_re_sub_pow_smul_apply]
  generalize (k : ℂ) * (z - z₀) ^ (k - 1) = w
  have hw : starRingEnd ℂ w = (w.re : ℂ) - (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  simp only [smul_eq_mul, mul_one, smul_smul, Complexification.smul_re, Complex.mul_re,
    Complex.mul_im, one_re, one_im, I_re, I_im, ← Complex.coe_smul, hw, div_eq_inv_mul]
  push_cast
  linear_combination (norm := module) I_sq • (-((w.im : ℂ) / 2) • c.im)

/-- For a complex normed space `W`, an element `c` of the complexification with `Re c = i Im c` is
acted on through its real part: `Re (a • c) = a • Re c`. In particular the polynomial
`w ↦ Re ((w - z₀) ^ k • c)` is then the holomorphic polynomial `w ↦ (w - z₀) ^ k • Re c`. -/
theorem Complexification.smul_re_of_re_eq_I_smul_im {c : Complexification W}
    (hc : c.re = I • c.im) (a : ℂ) : (a • c).re = a • c.re := by
  have him : c.im = -(I • c.re) := by
    rw [hc, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [Complexification.smul_re, him, ← Complex.coe_smul, ← Complex.coe_smul, smul_neg,
    sub_neg_eq_add, smul_smul, ← add_smul, Complex.re_add_im]

/-- The leading polynomial is `O(‖z - z₀‖ ^ k)`. -/
private theorem isBigO_re_sub_pow_smul (k : ℕ) (c : Complexification W) (z₀ : ℂ) :
    (fun z ↦ ((z - z₀) ^ k • c).re) =O[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ k :=
  IsBigO.of_bound ‖c‖ <| Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (by positivity), mul_comm, ← norm_pow]
    exact Complexification.norm_smul_re_le _ _

/-- The derivative of the leading polynomial is `O(‖z - z₀‖ ^ (k - 1))`. -/
private theorem isBigO_fderiv_re_sub_pow_smul (k : ℕ) (c : Complexification W) (z₀ : ℂ) :
    (fun z ↦ fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z) =O[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1) :=
  IsBigO.of_bound (k * ‖c‖) <| Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [fderiv_re_sub_pow_smul_apply, smul_smul]
    refine (Complexification.norm_smul_re_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    ring

end Polynomial

/-! ### Holomorphicity of the leading term -/

section Leading

variable {u : ℂ → W} {z₀ : ℂ} {k : ℕ} {c : Complexification W}

/-- If the derivative of `u` agrees with that of `P = Re ((· - z₀) ^ k • c)` up to
`o(‖z - z₀‖ ^ (k - 1))`, so do their conjugate Wirtinger derivatives. -/
private theorem isLittleO_conjWirtingerDeriv_sub
    (hD : (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1)) :
    (fun z ↦ conjWirtingerDeriv u z 1 -
        conjWirtingerDeriv (fun w ↦ ((w - z₀) ^ k • c).re) z 1) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)).trans_isLittleO hD
  set A := fderiv ℝ u z - fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z
  have hA : conjWirtingerDeriv u z 1 - conjWirtingerDeriv (fun w ↦ ((w - z₀) ^ k • c).re) z 1 =
      (2 : ℂ)⁻¹ • (A 1 + I • A I) := by
    simp only [conjWirtingerDeriv_apply, A, sub_apply, smul_eq_mul, mul_one]
    module
  rw [hA, one_mul]
  refine norm_two_inv_smul_add_le ((A.le_opNorm 1).trans (by simp)) ?_
  rw [norm_smul, norm_I, one_mul]
  exact (A.le_opNorm I).trans (by simp)

/-- **The leading term of a nearly holomorphic map has holomorphic coefficient.** Let `u` have the
derivative asymptotic `Du z = D (Re ((· - z₀) ^ k • c)) z + o(‖z - z₀‖ ^ (k - 1))` of a
Hartman–Wintner expansion with `k ≥ 1`. If moreover `\bar∂u z = o(‖z - z₀‖ ^ (k - 1))`, then
`Re c = i Im c`, so the leading polynomial is holomorphic
(`TauCeti.Complexification.smul_re_of_re_eq_I_smul_im`). -/
theorem re_eq_I_smul_im_of_isLittleO_conjWirtingerDeriv (hk : 0 < k)
    (hD : (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1))
    (hu : (fun z ↦ conjWirtingerDeriv u z 1) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ (k - 1)) :
    c.re = I • c.im := by
  have hP := hu.sub (isLittleO_conjWirtingerDeriv_sub hD)
  simp only [sub_sub_cancel] at hP
  rw [← sub_eq_zero]
  by_contra hd
  have hε : (0 : ℝ) < k * ‖c.re - I • c.im‖ / 4 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have := norm_pos_iff.2 hd
    positivity
  -- At a point `z ≠ z₀` where the `o`-bound holds with this constant, the explicit value of
  -- `\bar∂P z 1` violates it.
  obtain ⟨z, hz, hz0⟩ :=
    (((hP.def hε).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ z in 𝓝[≠] z₀, _ ∧ z ≠ z₀).exists
  have hr : 0 < ‖z - z₀‖ ^ (k - 1) := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz0)) _
  rw [conjWirtingerDeriv_re_sub_pow_smul_apply_one, norm_smul, norm_div, RCLike.norm_conj,
    norm_mul, norm_pow, Complex.norm_natCast, RCLike.norm_ofNat,
    Real.norm_of_nonneg hr.le] at hz
  nlinarith [norm_nonneg (c.re - I • c.im)]

/-- **The Cauchy–Riemann coefficient-order estimate.** Let `u` have a Hartman–Wintner expansion
at `z₀` with leading polynomial `Re ((z - z₀) ^ k • c)`, `k ≥ 1`. If near `z₀`
`‖\bar∂u z‖ ≤ L ‖z - z₀‖ ‖Du z‖ + M ‖u z‖`, then `\bar∂u z = o(‖z - z₀‖ ^ (k - 1))`. -/
theorem isLittleO_conjWirtingerDeriv_of_norm_le (hk : 0 < k)
    (h₀ : (fun z ↦ u z - ((z - z₀) ^ k • c).re) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ k)
    (hD : (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1)) {L M : ℝ}
    (hLM : ∀ᶠ z in 𝓝 z₀,
      ‖conjWirtingerDeriv u z 1‖ ≤ L * (‖z - z₀‖ * ‖fderiv ℝ u z‖) + M * ‖u z‖) :
    (fun z ↦ conjWirtingerDeriv u z 1) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
  -- `‖z - z₀‖ → 0`, and `‖z - z₀‖ ^ k = ‖z - z₀‖ * ‖z - z₀‖ ^ (k - 1)`
  have hlin : (fun z ↦ ‖z - z₀‖) =o[𝓝 z₀] fun _ ↦ (1 : ℝ) :=
    isLittleO_one_iff ℝ |>.2 (tendsto_norm_sub_self z₀)
  have hpow : (fun z ↦ ‖z - z₀‖ ^ k) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
    have := hlin.mul_isBigO (isBigO_refl (fun z ↦ ‖z - z₀‖ ^ (k - 1)) (𝓝 z₀))
    simp only [one_mul] at this
    refine this.congr_left fun z ↦ ?_
    rw [← pow_succ', Nat.sub_add_cancel hk]
  -- `u = O(‖z - z₀‖ ^ k)` and `Du = O(‖z - z₀‖ ^ (k - 1))`
  have hu : u =O[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ k :=
    (h₀.isBigO.add (isBigO_re_sub_pow_smul k c z₀)).congr_left fun z ↦ sub_add_cancel _ _
  have hDu : (fun z ↦ fderiv ℝ u z) =O[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ (k - 1) :=
    (hD.isBigO.add (isBigO_fderiv_re_sub_pow_smul k c z₀)).congr_left fun z ↦ sub_add_cancel _ _
  have hsum : (fun z ↦ L * (‖z - z₀‖ * ‖fderiv ℝ u z‖) + M * ‖u z‖) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
    refine IsLittleO.add (IsLittleO.const_mul_left ?_ L) (IsLittleO.const_mul_left ?_ M)
    · simpa using hlin.mul_isBigO hDu.norm_left
    · exact hu.norm_left.trans_isLittleO hpow
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) hsum
  filter_upwards [hLM] with z hz
  exact hz.trans (le_abs_self _)

/-- **Holomorphic leading term from the derivative estimate.** Let `u` have the Hartman–Wintner
expansion at `z₀` with nonzero leading polynomial `Re ((z - z₀) ^ k • c)`, `k ≥ 1`, together with
its derivative asymptotic. If `\bar∂u z = o(‖z - z₀‖ ^ (k - 1))`, then the leading term is the
holomorphic polynomial `(z - z₀) ^ k • Re c`, with `Re c ≠ 0`. -/
theorem isLittleO_sub_pow_smul_re_of_isLittleO_conjWirtingerDeriv (hk : 0 < k) (hc : c ≠ 0)
    (h₀ : (fun z ↦ u z - ((z - z₀) ^ k • c).re) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ k)
    (hD : (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ ((w - z₀) ^ k • c).re) z) =o[𝓝 z₀]
      fun z ↦ ‖z - z₀‖ ^ (k - 1))
    (hu : (fun z ↦ conjWirtingerDeriv u z 1) =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ (k - 1)) :
    c.re ≠ 0 ∧ (fun z ↦ u z - (z - z₀) ^ k • c.re) =o[𝓝 z₀] (fun z ↦ ‖z - z₀‖ ^ k) ∧
      (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ (w - z₀) ^ k • c.re) z) =o[𝓝 z₀]
        fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
  have hre := re_eq_I_smul_im_of_isLittleO_conjWirtingerDeriv hk hD hu
  have hP (w : ℂ) : ((w - z₀) ^ k • c).re = (w - z₀) ^ k • c.re :=
    Complexification.smul_re_of_re_eq_I_smul_im hre _
  refine ⟨fun h0 ↦ hc ?_, by simpa only [hP] using h₀, by simpa only [hP] using hD⟩
  have him : c.im = 0 := by
    rw [h0, eq_comm, smul_eq_zero] at hre
    exact hre.resolve_left I_ne_zero
  exact Complexification.ext h0 him

end Leading

/-! ### The perturbed Cauchy–Riemann equation -/

/-- **A perturbed Cauchy–Riemann equation gives the coefficient-order estimate.** If at `z`
`∂ₛu + J ∂ₜu = A u` for real-linear maps `J` and `A` of `W` with `‖J - i‖ ≤ L ‖z - z₀‖` and
`‖A‖ ≤ M`, then `‖\bar∂u z‖ ≤ (L / 2) ‖z - z₀‖ ‖Du z‖ + (M / 2) ‖u z‖`. -/
theorem norm_conjWirtingerDeriv_apply_one_le_of_fderiv_apply_one_add_apply_I_eq {u : ℂ → W}
    {z z₀ : ℂ} {J A : W →L[ℝ] W} {L M : ℝ}
    (h : fderiv ℝ u z 1 + J (fderiv ℝ u z I) = A (u z))
    (hJ : ‖J - I • ContinuousLinearMap.id ℝ W‖ ≤ L * ‖z - z₀‖) (hA : ‖A‖ ≤ M) :
    ‖conjWirtingerDeriv u z 1‖ ≤
      L / 2 * (‖z - z₀‖ * ‖fderiv ℝ u z‖) + M / 2 * ‖u z‖ := by
  have h2 : (2 : ℂ) • conjWirtingerDeriv u z 1 =
      A (u z) - (J - I • ContinuousLinearMap.id ℝ W) (fderiv ℝ u z I) := by
    rw [← fderiv_apply_one_add_I_smul_fderiv_apply_I, ← h]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hDI : ‖fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z‖ :=
    ((fderiv ℝ u z).le_opNorm I).trans (by simp)
  have hn : 2 * ‖conjWirtingerDeriv u z 1‖ ≤
      M * ‖u z‖ + L * ‖z - z₀‖ * ‖fderiv ℝ u z‖ := by
    have h2n := congrArg norm h2
    rw [norm_smul, RCLike.norm_ofNat] at h2n
    rw [h2n]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    · exact ((J - I • ContinuousLinearMap.id ℝ W).le_opNorm _).trans
        (mul_le_mul hJ hDI (norm_nonneg _) ((norm_nonneg _).trans hJ))
  linarith

/-! ### Expansions of nearly holomorphic maps -/

section Expansion

variable [FiniteDimensional ℂ W]

/-- **The holomorphic Hartman–Wintner alternative.** Let `u : ℂ → W`, into a finite-dimensional
complex normed space, be a `C²` map on an open set `Ω` satisfying `‖Δu‖ ≤ K (‖u‖ + ‖Du‖)` on `Ω`,
and let `z₀ ∈ Ω` be a zero of `u` near which the Cauchy–Riemann coefficient-order estimate
`‖\bar∂u z‖ ≤ L ‖z - z₀‖ ‖Du z‖ + M ‖u z‖` holds. Then either `u` vanishes near `z₀`, or there are
`k ≥ 1` and `a ≠ 0` in `W` with `u z = (z - z₀) ^ k • a + o(‖z - z₀‖ ^ k)` and the corresponding
derivative asymptotic: the leading term of `u` at `z₀` is a nonzero holomorphic monomial. -/
theorem eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_norm_conjWirtingerDeriv_le
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → W} (hu : ContDiffOn ℝ 2 u Ω) {K : ℝ}
    (hK : ∀ z ∈ Ω, ‖Δ u z‖ ≤ K * (‖u z‖ + ‖fderiv ℝ u z‖)) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hu₀ : u z₀ = 0) {L M : ℝ}
    (hLM : ∀ᶠ z in 𝓝 z₀,
      ‖conjWirtingerDeriv u z 1‖ ≤ L * (‖z - z₀‖ * ‖fderiv ℝ u z‖) + M * ‖u z‖) :
    (∀ᶠ z in 𝓝 z₀, u z = 0) ∨ ∃ (k : ℕ) (a : W), 0 < k ∧ a ≠ 0 ∧
      (fun z ↦ u z - (z - z₀) ^ k • a) =o[𝓝 z₀] (fun z ↦ ‖z - z₀‖ ^ k) ∧
      (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ (w - z₀) ^ k • a) z) =o[𝓝 z₀]
        fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
  refine (eventually_eq_zero_or_exists_isLittleO_sub_re_pow_smul hΩ hu hK hz₀ hu₀).imp_right ?_
  rintro ⟨k, c, hk, hc, h₀, hD⟩
  exact ⟨k, c.re, hk, isLittleO_sub_pow_smul_re_of_isLittleO_conjWirtingerDeriv hk hc h₀ hD
    (isLittleO_conjWirtingerDeriv_of_norm_le hk h₀ hD hLM)⟩

/-- The complex structure of the principal part `a (∂ₛ² + ∂ₜ²)`, `a > 0`, is multiplication by
`i`. -/
private theorem ellipticStructure_self_zero_self {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ellipticStructure a 0 a w = I * w := by
  apply Complex.ext <;> simp <;> field_simp <;> rw [Real.sqrt_sq ha.le]

/-- A real-linear map of the plane commuting with multiplication by `i` is multiplication by its
value at `1`. -/
private theorem apply_eq_apply_one_mul {T : ℂ →L[ℝ] ℂ} (hT : ∀ w, T (I * w) = I * T w)
    (w : ℂ) : T w = T 1 * w := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • (I * 1) := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, hT, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im w]
  ring

/-- **The holomorphic Hartman–Wintner alternative for a variable elliptic principal part.** Let
`u : ℂ → W`, into a finite-dimensional complex normed space, be a `C²` map on an open set `Ω`
satisfying `‖a u_ss + 2 b u_st + c u_tt‖ ≤ K (‖u‖ + ‖Du‖)` on `Ω`, with coefficients
`a, b, c : ℂ → ℝ` of class `C^{1,α}` on `Ω` for some `0 < α < 1`, whose principal part at the zero
`z₀ ∈ Ω` of `u` is a positive multiple of the Laplacian: `b z₀ = 0` and `a z₀ = c z₀ > 0`. If
the Cauchy–Riemann coefficient-order estimate `‖\bar∂u z‖ ≤ L ‖z - z₀‖ ‖Du z‖ + M ‖u z‖` holds
near `z₀`, then either `u` vanishes near `z₀`, or there are `k ≥ 1` and `a' ≠ 0` in `W` with
`u z = (z - z₀) ^ k • a' + o(‖z - z₀‖ ^ k)` and the corresponding derivative asymptotic. -/
theorem
    eventually_eq_zero_or_exists_isLittleO_sub_pow_smul_of_elliptic_of_norm_conjWirtingerDeriv_le
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a b c : ℂ → ℝ} {α Ha Hb Hc : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : ContDiffOn ℝ 1 a Ω) (haH : HolderOnWith Ha α (fderiv ℝ a) Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hbH : HolderOnWith Hb α (fderiv ℝ b) Ω)
    (hc : ContDiffOn ℝ 1 c Ω) (hcH : HolderOnWith Hc α (fderiv ℝ c) Ω)
    {u : ℂ → W} (hu : ContDiffOn ℝ 2 u Ω) {K : ℝ}
    (hK : ∀ z ∈ Ω, ‖a z • fderiv ℝ (fderiv ℝ u) z 1 1 + (2 * b z) • fderiv ℝ (fderiv ℝ u) z 1 I +
      c z • fderiv ℝ (fderiv ℝ u) z I I‖ ≤ K * (‖u z‖ + ‖fderiv ℝ u z‖))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hb₀ : b z₀ = 0) (hac : a z₀ = c z₀) (ha₀ : 0 < a z₀)
    (hu₀ : u z₀ = 0) {L M : ℝ}
    (hLM : ∀ᶠ z in 𝓝 z₀,
      ‖conjWirtingerDeriv u z 1‖ ≤ L * (‖z - z₀‖ * ‖fderiv ℝ u z‖) + M * ‖u z‖) :
    (∀ᶠ z in 𝓝 z₀, u z = 0) ∨ ∃ (k : ℕ) (a' : W), 0 < k ∧ a' ≠ 0 ∧
      (fun z ↦ u z - (z - z₀) ^ k • a') =o[𝓝 z₀] (fun z ↦ ‖z - z₀‖ ^ k) ∧
      (fun z ↦ fderiv ℝ u z - fderiv ℝ (fun w ↦ (w - z₀) ^ k • a') z) =o[𝓝 z₀]
        fun z ↦ ‖z - z₀‖ ^ (k - 1) := by
  have hell : 0 < a z₀ * c z₀ - b z₀ ^ 2 := by
    rw [hb₀, ← hac]
    nlinarith
  refine (eventually_eq_zero_or_exists_isLittleO_sub_re_pow_smul_of_elliptic hΩ hα0 hα1 ha haH
    hb hbH hc hcH hu hK hz₀ hell hu₀).imp_right ?_
  rintro ⟨k, c', T, hk, hc', hT, h₀, hD⟩
  -- The frozen structure is multiplication by `i`, so `T` is multiplication by `T 1 ≠ 0` and the
  -- leading polynomial `Re ((T (z - z₀)) ^ k • c')` is `Re ((z - z₀) ^ k • (T 1 ^ k • c'))`.
  rw [hb₀, ← hac] at hT
  have hT' (w : ℂ) : T w = T 1 * w :=
    apply_eq_apply_one_mul (T := (T : ℂ →L[ℝ] ℂ)) (fun w ↦ by
      simpa [ellipticStructure_self_zero_self ha₀] using hT w) w
  have hT1 : T 1 ≠ 0 := fun h ↦ one_ne_zero (T.injective (h.trans T.map_zero.symm))
  have hP (w : ℂ) : ((T (w - z₀)) ^ k • c').re = ((w - z₀) ^ k • (T 1 ^ k • c')).re := by
    rw [hT', mul_pow, mul_comm, mul_smul]
  have hc'' : T 1 ^ k • c' ≠ 0 := smul_ne_zero (pow_ne_zero _ hT1) hc'
  simp only [hP] at h₀ hD
  exact ⟨k, (T 1 ^ k • c').re, hk, isLittleO_sub_pow_smul_re_of_isLittleO_conjWirtingerDeriv hk
    hc'' h₀ hD (isLittleO_conjWirtingerDeriv_of_norm_le hk h₀ hD hLM)⟩

end Expansion

end TauCeti
