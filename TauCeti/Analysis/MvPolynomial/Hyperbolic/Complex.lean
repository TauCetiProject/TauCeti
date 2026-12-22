/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.MvPolynomial.Complexification.Basic
public import TauCeti.Analysis.MvPolynomial.Hyperbolic
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.MvPolynomial.Homogeneous.Dilation
import TauCeti.Analysis.Polynomial.RootLocation

/-!
# Hyperbolic complex polynomials

A complex polynomial `P` in the variables `ι` of total degree `m`, with principal part
`P_m = homogeneousComponent m P`, is *hyperbolic with respect to* a real direction `θ`
(`MvPolynomial.IsHyperbolicWrt`, Gårding 1951) if `P_m(θ) ≠ 0` and there is `τ₀` such that
`P(ξ + iτθ) ≠ 0` for every real `ξ` and every `τ < -τ₀`. By Gårding's theorem, through `P(D)`,
`D = -i∂`, these are the symbols of the constant-coefficient operators whose Cauchy problem with
data on the hyperplanes orthogonal to `θ` is well-posed in `C^∞`. For instance the wave polynomial
`-ξ₀² + |ξ'|²` is hyperbolic with respect to `(1, 0, …, 0)`, while the heat polynomial
`iξ₀ + |ξ'|²` is not, since its principal part vanishes there.

For real `ξ`, the restriction `z ↦ P(ξ + zθ)` is a polynomial of degree `m` with leading
coefficient `P_m(θ)`. Since the real part of `z` only moves `ξ` along `θ`, the condition says
that `P(ξ + zθ) ≠ 0` whenever `Im z < -τ₀` (`MvPolynomial.eval_add_mul_ne_zero_of_im_lt`,
`MvPolynomial.IsHyperbolicWrt.exists_eval_add_mul_ne_zero`): the complex roots of the restriction
have imaginary part at least `-τ₀`. Factoring the restriction over `ℂ` gives
*Gårding's lower bound* (`MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`):

`|P_m(θ)| (-Im z - τ₀)^m ≤ |P(ξ + zθ)|` for `Im z < -τ₀`,

which at `z = iτ` is the bound `|P(ξ + iτθ)| ≥ |P_m(θ)| (-τ - τ₀)^m` behind the forward
fundamental solution and the weighted `L²` estimates of the constant-coefficient Cauchy problem.

Applying the lower bound at the points `r(ξ + zθ)` and letting `r → ∞`, along which
`P(r w) / r^m → P_m(w)` (`MvPolynomial.tendsto_eval_smul_div_pow`), shows that
`|P_m(θ)| (-Im z)^m ≤ |P_m(ξ + zθ)|` for `Im z < 0`, so the principal part is itself hyperbolic,
with `τ₀ = 0` (`MvPolynomial.IsHyperbolicWrt.homogeneousComponent_totalDegree`). Since
`P_m(-w) = (-1)^m P_m(w)`, the roots of `z ↦ P_m(ξ + zθ)` are then real
(`MvPolynomial.IsHyperbolicWrt.im_eq_zero_of_eval_homogeneousComponent_eq_zero`), so
`P_m(ξ) / P_m(θ)`, the product of the negated roots, is real for real `ξ`
(`MvPolynomial.IsHyperbolicWrt.exists_eval_homogeneousComponent_eq_ofReal_mul`). Hence `P_m` is
`P_m(θ)` times the complexification of a real polynomial that is hyperbolic of degree `m` in the
direction `θ` in the sense of `MvPolynomial.IsHyperbolic`
(`MvPolynomial.IsHyperbolicWrt.exists_isHyperbolic`).

## Main definitions

* `MvPolynomial.IsHyperbolicWrt P θ`: the complex polynomial `P` is hyperbolic with respect to
  the real direction `θ`.

## Main results

* `MvPolynomial.IsHyperbolicWrt.exists_eval_add_mul_ne_zero`: a hyperbolic polynomial does not
  vanish at `ξ + zθ` for real `ξ` and `Im z < -τ₀`.
* `MvPolynomial.norm_eval_homogeneousComponent_mul_im_sub_pow_le`: the lower bound
  `|P_m(u)| (Im τ - a)^m ≤ |P(w + τ • u)|` when `P` has no zero `w + τ • u` with `Im τ > a`.
* `MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`: Gårding's lower bound.
* `MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le_norm_eval_homogeneousComponent`: the
  lower bound for the principal part, with `τ₀ = 0`.
* `MvPolynomial.IsHyperbolicWrt.homogeneousComponent_totalDegree`: the principal part of a
  hyperbolic polynomial is hyperbolic.
* `MvPolynomial.IsHyperbolicWrt.im_eq_zero_of_eval_homogeneousComponent_eq_zero`: on real lines
  in the direction `θ`, the principal part has only real roots.
* `MvPolynomial.IsHyperbolicWrt.exists_isHyperbolic`: the principal part of a hyperbolic
  polynomial is `P_m(θ)` times the complexification of a real hyperbolic polynomial.
* `MvPolynomial.IsHyperbolicWrt.rename`: hyperbolicity is preserved by renaming the variables.
* `MvPolynomial.isHomogeneous_of_homogeneousComponent_eq`: if the principal part does not vanish
  at `θ` and is `c • p` for a real `p`, then `p` is homogeneous of degree `m`, `p(θ) ≠ 0` and
  `c ≠ 0`.
* `MvPolynomial.isHyperbolicWrt_X`: the symbol `ξᵢ` of `Dᵢ` is hyperbolic with respect to every
  direction with nonzero `i`-th coordinate.

## References

* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. 85 (1951), 1–62.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.3.
-/

public section

open Filter Topology

namespace MvPolynomial

variable {ι : Type*}

/-- A complex polynomial `P` of total degree `m` is *hyperbolic with respect to* the real
direction `θ` if its principal part `P_m = homogeneousComponent m P` does not vanish at `θ` and,
for some `τ₀`, `P(ξ + iτθ) ≠ 0` for every real `ξ` and every `τ < -τ₀`. -/
structure IsHyperbolicWrt (P : MvPolynomial ι ℂ) (θ : ι → ℝ) : Prop where
  /-- The principal part of a hyperbolic polynomial does not vanish at the direction. -/
  eval_homogeneousComponent_ne_zero :
    eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) ≠ 0
  /-- A hyperbolic polynomial does not vanish at `ξ + iτθ` for real `ξ` and `τ` below some
  `-τ₀`. -/
  exists_eval_ne_zero : ∃ τ₀ : ℝ, ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ →
    eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0

variable {P : MvPolynomial ι ℂ} {θ : ι → ℝ} {τ₀ : ℝ}

/-- If `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, then `P(ξ + zθ) ≠ 0` for all real `ξ`
and complex `z` with `Im z < -τ₀`: the real part of `z` moves `ξ` along `θ`. -/
theorem eval_add_mul_ne_zero_of_im_lt
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : ι → ℝ) {z : ℂ} (hz : z.im < -τ₀) : eval (fun i ↦ (ξ i : ℂ) + z * θ i) P ≠ 0 := by
  convert h (fun i ↦ ξ i + z.re * θ i) z.im hz using 1
  refine congrArg (fun x ↦ eval x P) ?_
  funext i
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  ring

/-- If the complex polynomial `P`, of total degree `m` and principal part `P_m`, has no zero
`w + τ • u` with `Im τ > a`, then `|P_m(u)| (Im τ - a)^m ≤ |P(w + τ • u)|` for `Im τ ≥ a`: the
roots of `τ ↦ P(w + τ • u)` have imaginary part at most `a`. -/
theorem norm_eval_homogeneousComponent_mul_im_sub_pow_le {P : MvPolynomial ι ℂ} (w u : ι → ℂ)
    {a : ℝ} (h : ∀ τ : ℂ, a < τ.im → eval (w + τ • u) P ≠ 0) {τ : ℂ} (hτ : a ≤ τ.im) :
    ‖eval u (homogeneousComponent P.totalDegree P)‖ * (τ.im - a) ^ P.totalDegree ≤
      ‖eval (w + τ • u) P‖ := by
  set Q := aeval (fun i ↦ Polynomial.C (w i) + Polynomial.C (u i) * Polynomial.X) P
  by_cases hu : eval u (homogeneousComponent P.totalDegree P) = 0
  · simp [hu]
  -- `Q(τ) = P(w + τ • u)` has degree `m` and leading coefficient `P_m(u)`.
  rw [← eval_aeval_C_add_C_mul_X,
    ← leadingCoeff_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero P w hu,
    ← natDegree_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero P w hu]
  refine (IsAlgClosed.splits Q).norm_leadingCoeff_mul_pow_le_norm_eval (sub_nonneg.2 hτ)
    fun r hr ↦ ?_
  have hr : r.im ≤ a := not_lt.1 fun hr' ↦ h r hr' <| by
    rw [← eval_aeval_C_add_C_mul_X]
    exact (Polynomial.mem_roots'.1 hr).2
  calc τ.im - a ≤ (τ - r).im := by rw [Complex.sub_im]; linarith
    _ ≤ ‖τ - r‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- **Gårding's lower bound.** If `P(ξ + iτθ) ≠ 0` for every real `ξ` and every `τ < -τ₀`, then
`|P_m(θ)| (-Im z - τ₀)^m ≤ |P(ξ + zθ)|` for every real `ξ` and every complex `z` with
`Im z < -τ₀`, where `m` is the total degree of `P` and `P_m` its principal part. At `z = iτ` this
is `|P(ξ + iτθ)| ≥ |P_m(θ)| (-τ - τ₀)^m`. -/
theorem norm_eval_homogeneousComponent_mul_pow_le
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : ι → ℝ) {z : ℂ} (hz : z.im < -τ₀) :
    ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ *
        (-z.im - τ₀) ^ P.totalDegree ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + z * θ i) P‖ := by
  -- Apply the half-plane bound on the line through `ξ` in the direction `-θ`, at `-z`.
  have hpt (τ : ℂ) : (fun i ↦ (ξ i : ℂ)) + τ • -(fun i ↦ (θ i : ℂ)) =
      fun i ↦ (ξ i : ℂ) + -τ * θ i := by
    funext i
    simp
  have hb := norm_eval_homogeneousComponent_mul_im_sub_pow_le (fun i ↦ (ξ i : ℂ))
    (-fun i ↦ (θ i : ℂ)) (a := τ₀) (τ := -z) (fun τ hτ ↦ by
      rw [hpt]
      exact eval_add_mul_ne_zero_of_im_lt h ξ (by simpa using hτ)) (by simp; linarith)
  rw [hpt, neg_neg, (homogeneousComponent_isHomogeneous _ _).eval_neg] at hb
  simpa using hb

/-- **Gårding's lower bound for the principal part.** If `P(ξ + iτθ) ≠ 0` for every real `ξ` and
every `τ < -τ₀`, then `|P_m(θ)| (-Im z)^m ≤ |P_m(ξ + zθ)|` for every real `ξ` and every complex
`z` with `Im z < 0`, where `m` is the total degree of `P` and `P_m` its principal part. -/
theorem norm_eval_homogeneousComponent_mul_pow_le_norm_eval_homogeneousComponent
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : ι → ℝ) {z : ℂ} (hz : z.im < 0) :
    ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ * (-z.im) ^ P.totalDegree ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P)‖ := by
  set m := P.totalDegree
  set c := eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent m P)
  set w : ι → ℂ := fun i ↦ (ξ i : ℂ) + z * θ i
  -- Gårding's lower bound at `r w` reads `|P_m(θ)| (-Im z - τ₀ / r)^m ≤ |P(r w) / r^m|` for
  -- large `r`, and `P(r w) / r^m → P_m(w)` as `r → ∞`.
  have hlimP : Tendsto (fun r : ℝ ↦ ‖eval ((r : ℂ) • w) P / (r : ℂ) ^ m‖) atTop
      (𝓝 ‖eval w (homogeneousComponent m P)‖) :=
    ((tendsto_eval_smul_div_pow le_rfl w).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).norm
  have hlimc : Tendsto (fun r : ℝ ↦ ‖c‖ * (-z.im - τ₀ * r⁻¹) ^ m) atTop
      (𝓝 (‖c‖ * (-z.im) ^ m)) := by
    have : Tendsto (fun r : ℝ ↦ -z.im - τ₀ * r⁻¹) atTop (𝓝 (-z.im - τ₀ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simpa using (this.pow m).const_mul _
  refine le_of_tendsto_of_tendsto hlimc hlimP ?_
  have hev : ∀ᶠ r : ℝ in atTop, r * z.im < -τ₀ :=
    (tendsto_id.atTop_mul_const_of_neg hz).eventually (eventually_lt_atBot _)
  filter_upwards [hev, eventually_gt_atTop 0] with r hrz hr
  have hpt : (fun i ↦ ((r * ξ i : ℝ) : ℂ) + (r * z) * θ i) = (r : ℂ) • w := by
    funext i
    simp only [w, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hb := norm_eval_homogeneousComponent_mul_pow_le h (fun i ↦ r * ξ i) (z := r * z)
    (by simpa using hrz)
  rw [hpt] at hb
  have him : -((r : ℂ) * z).im - τ₀ = r * (-z.im - τ₀ * r⁻¹) := by
    rw [Complex.im_ofReal_mul]
    field_simp
  calc ‖c‖ * (-z.im - τ₀ * r⁻¹) ^ m = ‖c‖ * (-((r : ℂ) * z).im - τ₀) ^ m / r ^ m := by
        rw [him, mul_pow, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero m hr.ne')]
    _ ≤ ‖eval ((r : ℂ) • w) P‖ / r ^ m := by gcongr
    _ = ‖eval ((r : ℂ) • w) P / (r : ℂ) ^ m‖ := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- If the principal part `P_m` of `P` does not vanish at the real point `θ` and is `c • p` for a
real polynomial `p`, then `p` is homogeneous of the total degree of `P`, `p(θ) ≠ 0` and
`c ≠ 0`. -/
theorem isHomogeneous_of_homogeneousComponent_eq
    (hθ : eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) ≠ 0) {c : ℂ}
    {p : MvPolynomial ι ℝ}
    (hPp : homogeneousComponent P.totalDegree P = c • p.map Complex.ofRealHom) :
    p.IsHomogeneous P.totalDegree ∧ eval θ p ≠ 0 ∧ c ≠ 0 := by
  rw [hPp, smul_eval, eval_map_ofReal] at hθ
  obtain ⟨hc, hpθ⟩ := mul_ne_zero_iff.1 hθ
  refine ⟨IsHomogeneous.of_map Complex.ofRealHom.injective ?_, Complex.ofReal_ne_zero.1 hpθ, hc⟩
  rw [show p.map Complex.ofRealHom = c⁻¹ • homogeneousComponent P.totalDegree P by
    rw [hPp, smul_smul, inv_mul_cancel₀ hc, one_smul], smul_eq_C_mul]
  exact (homogeneousComponent_isHomogeneous _ _).C_mul c⁻¹

namespace IsHyperbolicWrt

/-- A hyperbolic polynomial is nonzero. -/
theorem ne_zero (hP : IsHyperbolicWrt P θ) : P ≠ 0 := by
  rintro rfl
  exact hP.eval_homogeneousComponent_ne_zero (by simp)

/-- A hyperbolic polynomial `P` does not vanish at `ξ + zθ` for real `ξ` and complex `z` with
`Im z` below some `-τ₀`. -/
theorem exists_eval_add_mul_ne_zero (hP : IsHyperbolicWrt P θ) :
    ∃ τ₀ : ℝ, ∀ (ξ : ι → ℝ) (z : ℂ), z.im < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + z * θ i) P ≠ 0 := by
  obtain ⟨τ₀, h⟩ := hP.exists_eval_ne_zero
  exact ⟨τ₀, fun ξ _ hz ↦ eval_add_mul_ne_zero_of_im_lt h ξ hz⟩

/-- The principal part of a hyperbolic polynomial `P` does not vanish at `ξ + zθ` for real `ξ`
and complex `z` with `Im z < 0`. -/
theorem eval_homogeneousComponent_ne_zero_of_im_neg (hP : IsHyperbolicWrt P θ) (ξ : ι → ℝ)
    {z : ℂ} (hz : z.im < 0) :
    eval (fun i ↦ (ξ i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P) ≠ 0 := by
  obtain ⟨τ₀, h⟩ := hP.exists_eval_ne_zero
  intro h0
  have hb := norm_eval_homogeneousComponent_mul_pow_le_norm_eval_homogeneousComponent h ξ hz
  rw [h0, norm_zero] at hb
  exact (mul_pos (norm_pos_iff.2 hP.eval_homogeneousComponent_ne_zero)
    (pow_pos (neg_pos.2 hz) _)).not_ge hb

/-- **The principal part of a hyperbolic polynomial is hyperbolic**, with `τ₀ = 0`. -/
theorem homogeneousComponent_totalDegree (hP : IsHyperbolicWrt P θ) :
    IsHyperbolicWrt (homogeneousComponent P.totalDegree P) θ := by
  have hdeg : (homogeneousComponent P.totalDegree P).totalDegree = P.totalDegree :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree fun h0 ↦
      hP.eval_homogeneousComponent_ne_zero (by rw [h0, map_zero])
  refine ⟨?_, 0, fun ξ τ hτ ↦
    hP.eval_homogeneousComponent_ne_zero_of_im_neg ξ (by simpa using hτ)⟩
  rw [hdeg, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)]
  exact hP.eval_homogeneousComponent_ne_zero

/-- For a hyperbolic polynomial `P` and real `ξ`, the roots of `z ↦ P_m(ξ + zθ)` are real. -/
theorem im_eq_zero_of_eval_homogeneousComponent_eq_zero (hP : IsHyperbolicWrt P θ)
    (ξ : ι → ℝ) {z : ℂ}
    (hz : eval (fun i ↦ (ξ i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P) = 0) :
    z.im = 0 := by
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact absurd hz (hP.eval_homogeneousComponent_ne_zero_of_im_neg ξ hlt)
  · exact heq
  · -- `P_m(-ξ - zθ) = (-1)^m P_m(ξ + zθ)`, and `Im (-z) < 0`.
    refine absurd ?_ (hP.eval_homogeneousComponent_ne_zero_of_im_neg (-ξ) (z := -z)
      (by simpa using hgt))
    have := (homogeneousComponent_isHomogeneous P.totalDegree P).eval_neg
      (fun i ↦ (ξ i : ℂ) + z * θ i)
    rw [hz, mul_zero] at this
    rw [← this]
    refine congrArg (fun x ↦ eval x _) ?_
    funext i
    simp only [Pi.neg_apply, Complex.ofReal_neg]
    ring

/-- For a hyperbolic polynomial `P` and real `x`, the ratio `P_m(x) / P_m(θ)` is real: it is the
product of the negated roots of `z ↦ P_m(x + zθ)`, which are real. -/
theorem exists_eval_homogeneousComponent_eq_ofReal_mul (hP : IsHyperbolicWrt P θ) (x : ι → ℝ) :
    ∃ r : ℝ, eval (fun i ↦ (x i : ℂ)) (homogeneousComponent P.totalDegree P) =
      r * eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) := by
  set Q := aeval (fun i ↦ Polynomial.C (x i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X)
    (homogeneousComponent P.totalDegree P)
  have h0 := (IsAlgClosed.splits Q).eval_eq_prod_roots 0
  rw [eval_aeval_ofReal_add_mul_X, leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous
    (homogeneousComponent_isHomogeneous _ _) _ hP.eval_homogeneousComponent_ne_zero] at h0
  simp only [zero_mul, add_zero, zero_sub] at h0
  refine ⟨(Q.roots.map fun r ↦ -r.re).prod, ?_⟩
  rw [h0, mul_comm, ← Complex.ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
  refine congrArg (· * _) (congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_))
  have : r.im = 0 := hP.im_eq_zero_of_eval_homogeneousComponent_eq_zero x <| by
    rw [← eval_aeval_ofReal_add_mul_X]
    exact (Polynomial.mem_roots'.1 hr).2
  simp [Complex.ext_iff, this]

/-- **The principal part of a hyperbolic polynomial is real hyperbolic.** If `P` of total
degree `m` is hyperbolic with respect to `θ`, then its principal part `P_m` is `P_m(θ)` times the
complexification of a real polynomial that is hyperbolic of degree `m` in the direction `θ` in the
sense of `MvPolynomial.IsHyperbolic`. -/
theorem exists_isHyperbolic (hP : IsHyperbolicWrt P θ) :
    ∃ p : MvPolynomial ι ℝ, p.IsHyperbolic P.totalDegree θ ∧
      homogeneousComponent P.totalDegree P =
        eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) •
          p.map Complex.ofRealHom := by
  set Pm := homogeneousComponent P.totalDegree P
  set c := eval (fun i ↦ (θ i : ℂ)) Pm
  have hc : c ≠ 0 := hP.eval_homogeneousComponent_ne_zero
  -- `P_m / P_m(θ)` takes real values at real points, so it is the complexification of some `p`.
  obtain ⟨p, hp⟩ := (exists_map_ofReal_eq_iff (q := c⁻¹ • Pm)).2 fun x ↦ by
    obtain ⟨r, hr⟩ := hP.exists_eval_homogeneousComponent_eq_ofReal_mul x
    rw [smul_eval, hr, mul_left_comm, inv_mul_cancel₀ hc, mul_one, Complex.conj_ofReal]
  have hPp : Pm = c • p.map Complex.ofRealHom := by
    rw [hp, smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨p, ⟨(isHomogeneous_of_homogeneousComponent_eq hc hPp).1, ?_, fun x ↦ ?_⟩, hPp⟩
  · have h1 : (eval θ p : ℂ) = 1 := by
      rw [← eval_map_ofReal, hp, smul_eval]
      exact inv_mul_cancel₀ hc
    rw [Complex.ofReal_eq_one.1 h1]
    exact one_pos
  · -- The complex roots of the line restriction of `p` are roots of `z ↦ P_m(x + zθ)`, hence
    -- real.
    refine Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha ↦ ?_
    have hroot := (Polynomial.mem_roots'.1 ha).2
    rw [Polynomial.IsRoot, eval_map_aeval_C_add_C_mul_X, hp, smul_eval, mul_eq_zero, inv_eq_zero,
      or_iff_right hc] at hroot
    have him : a.im = 0 := hP.im_eq_zero_of_eval_homogeneousComponent_eq_zero x <| by
      rw [← hroot]
      refine congrArg (fun y ↦ eval y Pm) ?_
      funext i
      simp
    exact ⟨a.re, Complex.ext (by simp) (by simp [him])⟩

/-- Hyperbolicity is preserved by renaming the variables along any `f : κ → ι`: if `P` is
hyperbolic with respect to `θ ∘ f`, then `rename f P` is hyperbolic with respect to `θ`. The
renaming keeps the total degree, since the principal part `P_m` does not vanish at `θ ∘ f`. -/
theorem rename {κ : Type*} {f : κ → ι} {P : MvPolynomial κ ℂ} (hP : IsHyperbolicWrt P (θ ∘ f)) :
    IsHyperbolicWrt (MvPolynomial.rename f P) θ := by
  obtain ⟨τ₀, h⟩ := hP.exists_eval_ne_zero
  have hm : eval (fun i ↦ (θ i : ℂ))
      (homogeneousComponent P.totalDegree (MvPolynomial.rename f P)) ≠ 0 := by
    rw [← rename_homogeneousComponent, eval_rename]
    exact hP.eval_homogeneousComponent_ne_zero
  have hdeg : (MvPolynomial.rename f P).totalDegree = P.totalDegree :=
    (totalDegree_rename_le f P).antisymm <| not_lt.1 fun hlt ↦
      hm (by rw [homogeneousComponent_eq_zero _ _ hlt, map_zero])
  refine ⟨by rw [hdeg]; exact hm, τ₀, fun ξ τ hτ ↦ ?_⟩
  rw [eval_rename]
  exact h (ξ ∘ f) τ hτ

end IsHyperbolicWrt

/-- The symbol `ξᵢ` of `Dᵢ` is hyperbolic with respect to every direction `θ` with `θᵢ ≠ 0`. -/
theorem isHyperbolicWrt_X {i : ι} (hθ : θ i ≠ 0) :
    IsHyperbolicWrt (X i : MvPolynomial ι ℂ) θ where
  eval_homogeneousComponent_ne_zero := by
    rw [totalDegree_X, homogeneousComponent_eq_self (isHomogeneous_X ℂ i), eval_X]
    exact_mod_cast hθ
  exists_eval_ne_zero := ⟨0, fun ξ τ hτ h0 ↦ by
    have := congrArg Complex.im h0
    simp only [eval_X, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.zero_im, mul_zero, mul_one, zero_add,
      mul_eq_zero] at this
    exact this.elim (fun h ↦ by linarith) hθ⟩

end MvPolynomial
