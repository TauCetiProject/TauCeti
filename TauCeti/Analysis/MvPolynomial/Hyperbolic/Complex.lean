/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.Analysis.MvPolynomial.Complexification.Basic
public import TauCeti.Analysis.MvPolynomial.Hyperbolic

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
coefficient `P_m(θ)`, and the condition says that its complex roots have imaginary part at least
`-τ₀`. Factoring it over `ℂ` gives *Gårding's lower bound*
(`MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`):

`|P_m(θ)| (-Im z - τ₀)^m ≤ |P(ξ + zθ)|` for `Im z < -τ₀`,

which at `z = iτ` is the bound `|P(ξ + iτθ)| ≥ |P_m(θ)| (-τ - τ₀)^m` behind the forward
fundamental solution and the weighted `L²` estimates of the constant-coefficient Cauchy problem.

Applying the lower bound at the points `r(ξ + zθ)` and letting `r → ∞` shows that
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

* `MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le`: Gårding's lower bound.
* `MvPolynomial.norm_eval_homogeneousComponent_mul_pow_le_norm_eval_homogeneousComponent`: the
  lower bound for the principal part, with `τ₀ = 0`.
* `MvPolynomial.IsHyperbolicWrt.homogeneousComponent_totalDegree`: the principal part of a
  hyperbolic polynomial is hyperbolic.
* `MvPolynomial.IsHyperbolicWrt.im_eq_zero_of_eval_homogeneousComponent_eq_zero`: on real lines
  in the direction `θ`, the principal part has only real roots.
* `MvPolynomial.IsHyperbolicWrt.exists_isHyperbolic`: the principal part of a hyperbolic
  polynomial is `P_m(θ)` times the complexification of a real hyperbolic polynomial.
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

/-- Evaluating the restriction of `P` to the complex line through the real point `ξ` in the
real direction `θ` at `z` is evaluating `P` at `ξ + zθ`. -/
private theorem eval_aeval_ofReal_add_mul_X (P : MvPolynomial ι ℂ) (ξ θ : ι → ℝ) (z : ℂ) :
    (aeval (fun i ↦ Polynomial.C (ξ i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X) P).eval z =
      eval (fun i ↦ (ξ i : ℂ) + z * θ i) P := by
  rw [eval_aeval_C_add_C_mul_X]
  refine congrArg (fun x ↦ eval x P) ?_
  funext i
  simp

/-- If `P(ξ + iτθ) ≠ 0` for all real `ξ` and `τ < -τ₀`, then `P(ξ + zθ) ≠ 0` for all real `ξ`
and complex `z` with `Im z < -τ₀`: the real part of `z` moves `ξ` along `θ`. -/
private theorem eval_add_mul_ne_zero
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : ι → ℝ) {z : ℂ} (hz : z.im < -τ₀) : eval (fun i ↦ (ξ i : ℂ) + z * θ i) P ≠ 0 := by
  convert h (fun i ↦ ξ i + z.re * θ i) z.im hz using 1
  refine congrArg (fun x ↦ eval x P) ?_
  funext i
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  ring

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
  set Q := aeval (fun i ↦ Polynomial.C (ξ i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X) P
  by_cases hθ : eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) = 0
  · simp [hθ]
  -- `Q(z) = P(ξ + zθ)` has degree `m` and leading coefficient `P_m(θ)`.
  have hcoeff : Q.coeff P.totalDegree =
      eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P) := by
    simpa [Q, aeval_def, Polynomial.algebraMap_eq] using
      P.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id ℂ) (fun i ↦ (ξ i : ℂ))
        (fun i ↦ (θ i : ℂ)) le_rfl
  have hle : Q.natDegree ≤ P.totalDegree := by
    simpa [Q, aeval_def, Polynomial.algebraMap_eq] using
      P.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id ℂ) (fun i ↦ (ξ i : ℂ)) (fun i ↦ (θ i : ℂ))
  have hdeg : Q.natDegree = P.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ hθ)
  -- Every root `r` of `Q` has `Im r ≥ -τ₀`, so `|z - r| ≥ Im r - Im z ≥ -Im z - τ₀`.
  have hroots (r : ℂ) (hr : r ∈ Q.roots) : -z.im - τ₀ ≤ ‖z - r‖ := by
    have hr' : -τ₀ ≤ r.im := by
      by_contra! hlt
      refine eval_add_mul_ne_zero h ξ hlt ?_
      rw [← eval_aeval_ofReal_add_mul_X]
      exact (Polynomial.mem_roots'.1 hr).2
    calc -z.im - τ₀ ≤ |(z - r).im| := by
          rw [Complex.sub_im, abs_sub_comm]
          exact (by linarith : -z.im - τ₀ ≤ r.im - z.im).trans (le_abs_self _)
      _ ≤ ‖z - r‖ := Complex.abs_im_le_norm _
  have hsplit := IsAlgClosed.splits Q
  rw [← eval_aeval_ofReal_add_mul_X, hsplit.eval_eq_prod_roots, norm_mul,
    Multiset.norm_prod_map, Polynomial.leadingCoeff, hdeg, hcoeff]
  gcongr
  rw [← hdeg, hsplit.natDegree_eq_card_roots, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by linarith) hroots

/-- **Gårding's lower bound for the principal part.** If `P(ξ + iτθ) ≠ 0` for every real `ξ` and
every `τ < -τ₀`, then `|P_m(θ)| (-Im z)^m ≤ |P_m(ξ + zθ)|` for every real `ξ` and every complex
`z` with `Im z < 0`, where `m` is the total degree of `P` and `P_m` its principal part. -/
theorem norm_eval_homogeneousComponent_mul_pow_le_norm_eval_homogeneousComponent
    (h : ∀ (ξ : ι → ℝ) (τ : ℝ), τ < -τ₀ → eval (fun i ↦ (ξ i : ℂ) + τ * Complex.I * θ i) P ≠ 0)
    (ξ : ι → ℝ) {z : ℂ} (hz : z.im < 0) :
    ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent P.totalDegree P)‖ * (-z.im) ^ P.totalDegree ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + z * θ i) (homogeneousComponent P.totalDegree P)‖ := by
  set m := P.totalDegree
  set w : ι → ℂ := fun i ↦ (ξ i : ℂ) + z * θ i
  -- `R(r) = P(r w)` has coefficients `P_k(w)`, so its reflection `S` in degree `m` satisfies
  -- `S(r⁻¹) r^m = P(r w)` and `S(0) = P_m(w)`.
  set R := aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X) P
  have hR : R.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
    simp [R, homogeneousComponent_eq_zero k P (by exact_mod_cast hk)]
  set S := Polynomial.reflect m R
  have hS0 : S.eval 0 = eval w (homogeneousComponent m P) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_aeval_C_mul_X]
  have hSr (r : ℝ) (hr : r ≠ 0) :
      S.eval ((r : ℂ)⁻¹) * (r : ℂ) ^ m = eval (fun i ↦ ((r * ξ i : ℝ) : ℂ) + r * z * θ i) P := by
    let : Invertible (r : ℂ) := invertibleOfNonzero (by exact_mod_cast hr)
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) (r : ℂ) m R hR
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, eval_aeval_C_mul_X] at this
    rw [this]
    refine congrArg (fun x ↦ eval x P) ?_
    funext i
    simp [w]
    ring
  -- For large `r`, Gårding's lower bound at `r w` gives
  -- `|P_m(θ)| (-Im z - τ₀ / r)^m ≤ |S(r⁻¹)|`; let `r → ∞`.
  have hlimS : Tendsto (fun r : ℝ ↦ ‖S.eval ((r : ℂ)⁻¹)‖) atTop (𝓝 ‖S.eval 0‖) := by
    have h0 : Tendsto (fun r : ℝ ↦ ((r : ℂ)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    exact ((S.continuous.tendsto 0).comp h0).norm
  have hlimg : Tendsto (fun r : ℝ ↦ ‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent m P)‖ *
      (-z.im - τ₀ * r⁻¹) ^ m) atTop
      (𝓝 (‖eval (fun i ↦ (θ i : ℂ)) (homogeneousComponent m P)‖ * (-z.im) ^ m)) := by
    have : Tendsto (fun r : ℝ ↦ -z.im - τ₀ * r⁻¹) atTop (𝓝 (-z.im - τ₀ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simpa using (this.pow m).const_mul _
  rw [← hS0]
  refine le_of_tendsto_of_tendsto hlimg hlimS ?_
  have hev : ∀ᶠ r : ℝ in atTop, r * z.im < -τ₀ :=
    (tendsto_id.atTop_mul_const_of_neg hz).eventually (eventually_lt_atBot _)
  filter_upwards [hev, eventually_gt_atTop 0] with r hrz hr
  have hb := norm_eval_homogeneousComponent_mul_pow_le h (fun i ↦ r * ξ i) (z := (r : ℂ) * z)
    (by simpa using hrz)
  rw [← hSr r hr.ne', norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.im_ofReal_mul,
    show -(r * z.im) - τ₀ = r * (-z.im - τ₀ * r⁻¹) by field_simp, mul_pow,
    mul_left_comm, mul_comm ‖S.eval _‖] at hb
  exact le_of_mul_le_mul_left hb (pow_pos hr m)

namespace IsHyperbolicWrt

/-- A hyperbolic polynomial is nonzero. -/
theorem ne_zero (hP : IsHyperbolicWrt P θ) : P ≠ 0 := by
  rintro rfl
  exact hP.eval_homogeneousComponent_ne_zero (by simp)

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
  refine ⟨p, ⟨?_, ?_, fun x ↦ ?_⟩, by rw [hp, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  · refine IsHomogeneous.of_map Complex.ofRealHom.injective ?_
    rw [hp, smul_eq_C_mul]
    exact (homogeneousComponent_isHomogeneous _ _).C_mul c⁻¹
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
