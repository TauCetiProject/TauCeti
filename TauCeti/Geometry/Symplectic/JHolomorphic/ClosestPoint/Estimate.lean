/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The Laplacian estimate at a closest point of two pseudoholomorphic maps

Let `J` be an almost complex structure on a finite-dimensional real vector space `V`, and let `Q` be
a field of `J`-invariant inner products. For two `J`-holomorphic maps `u`, `φ` from a neighbourhood
of `0` in `ℂ`, this file bounds the Laplacian of a function `ψ` that touches the logarithm of the
squared distance `log Q(u)(φ - u, φ - u)` from below at `0`, under the assumption that the
derivative of `φ - u` at `0` is a complex multiple of `φ 0 - u 0`: `Δψ ≤ C (m² + m |∇ψ|)`, with `m`
the sum of the speeds of `u` and `φ`.

If `J` and `Q` are constant, `F = φ - u` is holomorphic, and the Laplacian of `log Q(F, F)` at `0`
is four times the squared norm of the part of `F'(0)` orthogonal to the complex line through `F(0)`,
divided by `Q(F(0), F(0))`. The condition on the derivative makes it vanish, so `Δψ ≤ 0`. For
variable `J` and `Q` every error term is proportional to the squared distance `|φ 0 - u 0|²`, and so
stays bounded after division by it.

The condition on the derivative is what real dimension four provides, when `u` and `φ` are
reparametrized: see `TauCeti.exists_forall_not_eventually_le` in
`TauCeti.Geometry.Symplectic.JHolomorphic.ClosestPoint.Basic`.

## Main results

* `TauCeti.exists_forall_laplacian_le`: the estimate, with a constant that is uniform near a point.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Appendix E, for the local comparison of two
  pseudoholomorphic curves.
-/

public section

open Filter Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Algebra of a form and a complex structure at a point -/

/-- For a symmetric `J`-invariant form `q`, the vectors `J f` and `f` are orthogonal. -/
private theorem apply_rotate_self {J : V →L[ℝ] V} {q : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : ∀ v w, q v w = q w v) (hinv : ∀ v w, q (J v) (J w) = q v w)
    (hsq : ∀ v, J (J v) = -v) (f : V) : q (J f) f = 0 := by
  have h1 := hinv (J f) f
  rw [hsq, hs _ (J f)] at h1
  simp only [map_neg] at h1
  linarith

/-- **First order.** If the derivative of `f` is `c₁ f + c₂ J f + r` with a small error `r`, the
derivative of `q f f` is `2 c₁ q f f` up to a controlled error. Here `m` bounds the speed at which
the symmetric `J`-invariant form `q` varies. -/
private theorem jet_first {J : V →L[ℝ] V} {q q₁ : V →L[ℝ] V →L[ℝ] ℝ} {f r : V} {K m c₁ c₂ : ℝ}
    (hK : 1 ≤ K) (hm : 0 ≤ m) (hq : ‖q‖ ≤ K) (hq₁ : ‖q₁‖ ≤ K * m) (hr : ‖r‖ ≤ K * ‖f‖ * m)
    (hs : ∀ v w, q v w = q w v) (hinv : ∀ v w, q (J v) (J w) = q v w)
    (hsq : ∀ v, J (J v) = -v) :
    |q₁ f f + q (c₁ • f + c₂ • J f + r) f + q f (c₁ • f + c₂ • J f + r) - 2 * c₁ * q f f| ≤
      3 * K ^ 2 * m * ‖f‖ ^ 2 := by
  have h0 := apply_rotate_self hs hinv hsq f
  have e : q₁ f f + q (c₁ • f + c₂ • J f + r) f + q f (c₁ • f + c₂ • J f + r) - 2 * c₁ * q f f
      = q₁ f f + 2 * q r f := by
    rw [hs f]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0]
    ring
  rw [e]
  have h1 := abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq₁ (le_refl ‖f‖) (le_refl ‖f‖))
  have h2 := abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq hr (le_refl ‖f‖))
  have h3 : K * m * ‖f‖ ^ 2 ≤ K ^ 2 * m * ‖f‖ ^ 2 := by
    have : K ≤ K ^ 2 := by nlinarith
    gcongr
  rw [abs_le]
  constructor <;> nlinarith

/-- The norm of a complex multiple `(a + b J) f` of `f`. -/
private theorem norm_rotate_le {J : V →L[ℝ] V} {K : ℝ} (hK : 1 ≤ K) (hJ : ‖J‖ ≤ K) (f : V)
    (a b : ℝ) : ‖a • f + b • J f‖ ≤ K * (|a| + |b|) * ‖f‖ := by
  have h1 : ‖J f‖ ≤ K * ‖f‖ := J.le_of_opNorm_le hJ f
  calc ‖a • f + b • J f‖ ≤ |a| * ‖f‖ + |b| * ‖J f‖ := by
        simpa [norm_smul] using norm_add_le (a • f) (b • J f)
    _ ≤ |a| * (K * ‖f‖) + |b| * (K * ‖f‖) := by
        have : ‖f‖ ≤ K * ‖f‖ := le_mul_of_one_le_left (norm_nonneg f) hK
        gcongr
    _ = _ := by ring

/-- **Second order.** The sum of the second derivatives of `q f f` in two orthogonal directions, in
which `f` has derivatives `c₁ f + c₂ J f` and `-c₂ f + c₁ J f + r`, is at most
`4 (c₁² + c₂²) q f f` up to a controlled error: the two rotated derivatives contribute equally. -/
private theorem jet_second {J : V →L[ℝ] V} {q qₛ qₜ q₂ : V →L[ℝ] V →L[ℝ] ℝ} {f f₂ r : V}
    {K m c₁ c₂ : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hJ : ‖J‖ ≤ K) (hq : ‖q‖ ≤ K)
    (hqₛ : ‖qₛ‖ ≤ K * m) (hqₜ : ‖qₜ‖ ≤ K * m) (hq₂ : ‖q₂‖ ≤ K * m ^ 2)
    {fₛ fₜ : V} (hfₛ : fₛ = c₁ • f + c₂ • J f) (hfₜ : fₜ = -c₂ • f + c₁ • J f + r)
    (hr : ‖r‖ ≤ K * ‖f‖ * m) (hf₂ : ‖f₂‖ ≤ K * (‖f‖ * m ^ 2 + m * ‖fₛ‖))
    (hs : ∀ v w, q v w = q w v) (hinv : ∀ v w, q (J v) (J w) = q v w)
    (hsq : ∀ v, J (J v) = -v) :
    q₂ f f + 2 * (qₛ fₛ f + qₛ f fₛ) + 2 * (qₜ fₜ f + qₜ f fₜ) + (q f₂ f + q f f₂) +
      2 * q fₛ fₛ + 2 * q fₜ fₜ ≤
      4 * (c₁ ^ 2 + c₂ ^ 2) * q f f + 14 * K ^ 3 * ‖f‖ ^ 2 * (m ^ 2 + m * (|c₁| + |c₂|)) := by
  have h0 := apply_rotate_self hs hinv hsq f
  have hrot := norm_rotate_le hK hJ f
  have hqq : ∀ a b : ℝ, q (a • f + b • J f) (a • f + b • J f) = (a ^ 2 + b ^ 2) * q f f :=
    fun a b ↦ by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0, hinv, hs f (J f)]
      ring
  set n := ‖f‖
  set k := |c₁| + |c₂|
  set g := -c₂ • f + c₁ • J f with hg
  have hgn : ‖g‖ ≤ K * k * n := by
    have := hrot (-c₂) c₁
    rwa [abs_neg, add_comm |c₂|] at this
  have hfₛn : ‖fₛ‖ ≤ K * k * n := hfₛ ▸ hrot c₁ c₂
  have hfₜn : ‖fₜ‖ ≤ K * k * n + K * n * m := by
    rw [hfₜ]
    exact (norm_add_le _ _).trans (add_le_add hgn hr)
  have hf₂n : ‖f₂‖ ≤ K * (n * m ^ 2 + m * (K * k * n)) := hf₂.trans (by gcongr)
  have hss : q fₛ fₛ = (c₁ ^ 2 + c₂ ^ 2) * q f f := by rw [hfₛ, hqq]
  have htt : q fₜ fₜ = (c₁ ^ 2 + c₂ ^ 2) * q f f + 2 * q g r + q r r := by
    have h1 : q g g = (c₁ ^ 2 + c₂ ^ 2) * q f f := by rw [hg, hqq]; ring
    rw [hfₜ]
    simp only [map_add, add_apply, hs r g, h1]
    ring
  have b1 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq₂ (le_refl n) (le_refl n))).2
  have b2 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hqₛ hfₛn (le_refl n))).2
  have b3 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hqₛ (le_refl n) hfₛn)).2
  have b4 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hqₜ hfₜn (le_refl n))).2
  have b5 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hqₜ (le_refl n) hfₜn)).2
  have b6 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq hf₂n (le_refl n))).2
  have b7 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq (le_refl n) hf₂n)).2
  have b8 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq hgn hr)).2
  have b9 := (abs_le.1 (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hq hr hr)).2
  rw [hss, htt]
  have hA : 0 ≤ m ^ 2 * n ^ 2 := by positivity
  have hB : 0 ≤ m * k * n ^ 2 := by positivity
  have hK1 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hK2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have e1 := mul_le_mul_of_nonneg_right hK1 hA
  have e2 := mul_le_mul_of_nonneg_right hK2 hA
  have e3 := mul_le_mul_of_nonneg_right hK2 hB
  have e4 : 0 ≤ K ^ 3 * (m ^ 2 * n ^ 2) := by positivity
  nlinarith

/-- If `d = q g` is within `3 K² m n²` of `2 t q`, where `n² ≤ K q`, then `2 |t| ≤ |g| + 3 K³ m`. -/
private theorem two_mul_abs_le {K q n m d g t : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hq0 : 0 < q)
    (hq : n ^ 2 ≤ K * q) (hd : d = q * g) (h : |d - 2 * t * q| ≤ 3 * K ^ 2 * m * n ^ 2) :
    2 * |t| ≤ |g| + 3 * K ^ 3 * m := by
  have h1 : d - 2 * t * q = q * (g - 2 * t) := by rw [hd]; ring
  rw [h1, abs_mul, abs_of_pos hq0] at h
  have h2 : 3 * K ^ 2 * m * n ^ 2 ≤ q * (3 * K ^ 3 * m) := by
    calc 3 * K ^ 2 * m * n ^ 2 ≤ 3 * K ^ 2 * m * (K * q) := by gcongr
      _ = q * (3 * K ^ 3 * m) := by ring
  have h3 := le_of_mul_le_mul_left (h.trans h2) hq0
  have h4 := abs_sub_abs_le_abs_sub (2 * t) g
  rw [abs_sub_comm, abs_mul, abs_two] at h4
  linarith

/-- The numerical estimate behind `combine`: with `2 |cᵢ| ≤ |gᵢ| + 3 K³ m`, the squares of the `gᵢ`
cancel and only terms of order `m² + m (|g₁| + |g₂|)` remain. -/
private theorem le_of_two_mul_abs_le {K m c₁ c₂ g₁ g₂ L : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m)
    (t1 : 2 * |c₁| ≤ |g₁| + 3 * K ^ 3 * m) (t2 : 2 * |c₂| ≤ |g₂| + 3 * K ^ 3 * m)
    (h3 : L + (g₁ ^ 2 + g₂ ^ 2) ≤
      4 * (c₁ ^ 2 + c₂ ^ 2) + 14 * K ^ 4 * (m ^ 2 + m * (|c₁| + |c₂|))) :
    L ≤ 200 * K ^ 7 * (m ^ 2 + m * (|g₁| + |g₂|)) := by
  set e := 3 * K ^ 3 * m
  have he0 : 0 ≤ e := by positivity
  have hk : |c₁| + |c₂| ≤ (|g₁| + |g₂|) + 2 * e := by
    have := abs_nonneg g₁; have := abs_nonneg g₂; linarith
  have s1 : 4 * c₁ ^ 2 ≤ (|g₁| + e) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) t1 2
    rwa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have s2 : 4 * c₂ ^ 2 ≤ (|g₂| + e) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) t2 2
    rwa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have h4 : 14 * K ^ 4 * (m ^ 2 + m * (|c₁| + |c₂|)) ≤
      14 * K ^ 4 * (m ^ 2 + m * ((|g₁| + |g₂|) + 2 * e)) := by gcongr
  set g := |g₁| + |g₂|
  have h5 : L ≤ 2 * e * g + 2 * e ^ 2 + 14 * K ^ 4 * (m ^ 2 + m * (g + 2 * e)) := by
    have := sq_abs g₁; have := sq_abs g₂
    nlinarith
  refine h5.trans ?_
  have p3 : K ^ 3 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
  have p4 : K ^ 4 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
  have p6 : K ^ 6 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
  have hA : 0 ≤ m ^ 2 := by positivity
  have hB : 0 ≤ m * g := by positivity
  have r1 := mul_le_mul_of_nonneg_right p3 hB
  have r2 := mul_le_mul_of_nonneg_right p4 hB
  have r3 := mul_le_mul_of_nonneg_right p4 hA
  have r4 := mul_le_mul_of_nonneg_right p6 hA
  have r5 : 0 ≤ K ^ 7 * (m * g) := by positivity
  nlinarith

/-- Combine the first and second order conditions along the two coordinate directions: bounds for
the coefficients `c₁`, `c₂` and for the Laplacian `L` of the weight. -/
private theorem combine {K q n m c₁ c₂ g₁ g₂ L S a b : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hn : 0 < n)
    (hq : n ^ 2 ≤ K * q) (ha : |a - 2 * c₁ * q| ≤ 3 * K ^ 2 * m * n ^ 2)
    (hb : |b - 2 * (-c₂) * q| ≤ 3 * K ^ 2 * m * n ^ 2)
    (hag : a = q * g₁) (hbg : b = q * g₂)
    (hS : S ≤ 4 * (c₁ ^ 2 + c₂ ^ 2) * q + 14 * K ^ 3 * n ^ 2 * (m ^ 2 + m * (|c₁| + |c₂|)))
    (hL : q * (L + (g₁ ^ 2 + g₂ ^ 2)) ≤ S) :
    |c₁| + |c₂| ≤ (|g₁| + |g₂|) + 6 * K ^ 3 * m ∧
      L ≤ 200 * K ^ 7 * (m ^ 2 + m * (|g₁| + |g₂|)) := by
  have hq0 : 0 < q := by
    have : 0 < K * q := lt_of_lt_of_le (by positivity) hq
    exact pos_of_mul_pos_right this (by linarith)
  have t1 := two_mul_abs_le hK hm hq0 hq hag ha
  have t2 := two_mul_abs_le hK hm hq0 hq hbg hb
  rw [abs_neg] at t2
  have hKm : 0 ≤ K ^ 3 * m := by positivity
  refine ⟨by linarith [abs_nonneg g₁, abs_nonneg g₂], le_of_two_mul_abs_le hK hm t1 t2 ?_⟩
  refine le_of_mul_le_mul_left ((hL.trans hS).trans ?_) hq0
  have : 14 * K ^ 3 * n ^ 2 * (m ^ 2 + m * (|c₁| + |c₂|)) ≤
      14 * K ^ 3 * (K * q) * (m ^ 2 + m * (|c₁| + |c₂|)) := by gcongr
  linarith

/-- The first two derivatives of a `C²` map along the line `s ↦ s w` through `0`. -/
private theorem hasDerivAt_line {u : ℂ → W} (hu : ContDiffAt ℝ 2 u 0) (w : ℂ) :
    (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ ↦ u (s • w)) (fderiv ℝ u (s • w) w) s) ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (s • w) w) (fderiv ℝ (fderiv ℝ u) 0 w w) 0 := by
  have h : ContDiffAt ℝ 2 u (0 + (0 : ℝ) • w) := by simpa using hu
  simpa only [zero_add, zero_smul] using h.hasDerivAt_comp_add_smul_and_fderiv_apply

/-- **The minimum test along a line.** If `A s (f s) (f s) ≥ A 0 (f 0) (f 0) e^{ψ s}` near `s = 0`,
with `ψ 0 = 0`, then the first derivatives of both sides agree at `0`, and their second derivatives
are ordered. -/
private theorem line_test {A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {A₂ : V →L[ℝ] V →L[ℝ] ℝ}
    {f f' : ℝ → V} {f₂ : V} {ψ ψ' : ℝ → ℝ} {ψ₂ : ℝ}
    (hA : ∀ᶠ s in 𝓝 0, HasDerivAt A (A' s) s) (hA₂ : HasDerivAt A' A₂ 0)
    (hf : ∀ᶠ s in 𝓝 0, HasDerivAt f (f' s) s) (hf₂ : HasDerivAt f' f₂ 0)
    (hψ : ∀ᶠ s in 𝓝 0, HasDerivAt ψ (ψ' s) s) (hψ₂ : HasDerivAt ψ' ψ₂ 0) (hψ0 : ψ 0 = 0)
    (hmin : ∀ᶠ s in 𝓝 0, A 0 (f 0) (f 0) * Real.exp (ψ s) ≤ A s (f s) (f s)) :
    A' 0 (f 0) (f 0) + A 0 (f' 0) (f 0) + A 0 (f 0) (f' 0) = A 0 (f 0) (f 0) * ψ' 0 ∧
      A 0 (f 0) (f 0) * (ψ₂ + ψ' 0 ^ 2) ≤
        A₂ (f 0) (f 0) + 2 * (A' 0 (f' 0) (f 0) + A' 0 (f 0) (f' 0)) +
          (A 0 f₂ (f 0) + A 0 (f 0) f₂) + 2 * A 0 (f' 0) (f' 0) := by
  set q := A 0 (f 0) (f 0) with hq
  let G : ℝ → ℝ := fun s ↦ A s (f s) (f s) - q * Real.exp (ψ s)
  let G' : ℝ → ℝ := fun s ↦ ((A' s) (f s) + A s (f' s)) (f s) + A s (f s) (f' s) -
    q * (Real.exp (ψ s) * ψ' s)
  have hG : ∀ᶠ s in 𝓝 0, HasDerivAt G (G' s) s := by
    filter_upwards [hA, hf, hψ] with s hA hf hψ
    exact ((hA.clm_apply hf).clm_apply hf).sub (hψ.exp.const_mul q)
  have hmin' : IsLocalMin G 0 := by
    filter_upwards [hmin] with s hs
    simpa [G, hψ0, ← hq] using hs
  have hG0 : G' 0 = 0 := hmin'.hasDerivAt_eq_zero hG.self_of_nhds
  have a1 := hA.self_of_nhds
  have a2 := hf.self_of_nhds
  have hG2 := ((((hA₂.clm_apply a2).add (a1.clm_apply hf₂)).clm_apply a2).add
    ((a1.clm_apply a2).clm_apply hf₂)).sub ((hψ.self_of_nhds.exp.mul hψ₂).const_mul q)
  have hnn := deriv_deriv_nonneg_of_isLocalMin hG.self_of_nhds.continuousAt hmin'
  have hd : deriv G =ᶠ[𝓝 0] G' := hG.mono fun s hs ↦ hs.deriv
  rw [hd.deriv_eq] at hnn
  have h2 := hG2.deriv
  constructor
  · simp only [G', hψ0, Real.exp_zero, one_mul, add_apply] at hG0
    linarith
  · have h3 : deriv G' 0 = _ := h2
    rw [h3] at hnn
    simp only [hψ0, Real.exp_zero, one_mul, add_apply, Pi.add_apply] at hnn
    nlinarith

/-- For a `J`-holomorphic map, differentiating the equation `∂ₜu = J(u) ∂ₛu` expresses the Laplacian
`∂ₛ²u + ∂ₜ²u` through first derivatives. -/
private theorem sum_second_deriv {J : V → V →L[ℝ] V} {u : ℂ → V} (hu : ContDiffAt ℝ 2 u 0)
    (hJ : DifferentiableAt ℝ J (u 0)) (hsq : ∀ v, J (u 0) (J (u 0) v) = -v)
    (hCR : ∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) :
    fderiv ℝ (fderiv ℝ u) 0 1 1 + fderiv ℝ (fderiv ℝ u) 0 Complex.I Complex.I =
      fderiv ℝ J (u 0) (J (u 0) (fderiv ℝ u 0 1)) (fderiv ℝ u 0 1) +
        J (u 0) (fderiv ℝ J (u 0) (fderiv ℝ u 0 1) (fderiv ℝ u 0 1)) := by
  have h1 := ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h0 := (hu.differentiableAt two_ne_zero).hasFDerivAt
  have hl := h1.clm_apply (hasFDerivAt_const Complex.I (0 : ℂ))
  have hr := (hJ.hasFDerivAt.comp (0 : ℂ) h0).clm_apply
    (h1.clm_apply (hasFDerivAt_const (1 : ℂ) (0 : ℂ)))
  have e := (hl.congr_of_eventuallyEq
    (show (fun z ↦ J (u z) (fderiv ℝ u z 1)) =ᶠ[𝓝 0] _ from hCR.mono fun _ h ↦ h.symm)).unique hr
  have eI := DFunLike.congr_fun e Complex.I
  have e1 := DFunLike.congr_fun e 1
  have hsymm := (hu.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply] at eI e1
  rw [hsymm] at e1
  rw [eI, e1, hCR.self_of_nhds]
  simp only [map_add, hsq]
  abel

/-- A `C²` map, its first two derivatives, and a `C²` field of endomorphisms with its derivative are
bounded near a point. -/
private theorem exists_eventually_jet_le {g : V → W} {J : V → V →L[ℝ] V} {x₀ : V}
    (hg : ContDiffAt ℝ 2 g x₀) (hJ : ContDiffAt ℝ 2 J x₀) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M ∧
      ‖J x‖ ≤ M ∧ ‖fderiv ℝ J x‖ ≤ M ∧ ‖g x‖ ≤ M := by
  have c1 := ((hg.fderiv_right (m := 1) le_rfl).continuousAt.norm).eventually_lt_const
    (lt_add_one _)
  have c2 := (((hg.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
    (by simp)).continuousAt.norm).eventually_lt_const (lt_add_one _)
  have c3 := (hJ.continuousAt.norm).eventually_lt_const (lt_add_one _)
  have c4 := ((hJ.fderiv_right (m := 1) le_rfl).continuousAt.norm).eventually_lt_const
    (lt_add_one _)
  have c5 := hg.continuousAt.norm.eventually_lt_const (lt_add_one _)
  refine ⟨(‖g x₀‖ + 1) + (‖fderiv ℝ g x₀‖ + 1) + (‖fderiv ℝ (fderiv ℝ g) x₀‖ + 1) + (‖J x₀‖ + 1) +
    (‖fderiv ℝ J x₀‖ + 1), ?_, ?_⟩
  · have := norm_nonneg (fderiv ℝ g x₀); have := norm_nonneg (fderiv ℝ (fderiv ℝ g) x₀)
    have := norm_nonneg (J x₀); have := norm_nonneg (fderiv ℝ J x₀)
    have := norm_nonneg (g x₀)
    linarith
  · filter_upwards [c1, c2, c3, c4, c5] with x h1 h2 h3 h4 h5
    have := norm_nonneg (fderiv ℝ g x₀); have := norm_nonneg (fderiv ℝ (fderiv ℝ g) x₀)
    have := norm_nonneg (J x₀); have := norm_nonneg (fderiv ℝ J x₀)
    have := norm_nonneg (g x₀)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The bound for the sum of the second derivatives of `g ∘ u` along `1` and `i`, in terms of
bounds `M ≥ 1` for the jets of `g` and `J`. -/
private theorem norm_sum_second_deriv_le {J₀ : V →L[ℝ] V} {dJ : V →L[ℝ] V →L[ℝ] V} {g₁ : V →L[ℝ] W}
    {g₂ : V →L[ℝ] V →L[ℝ] W} {ξ : V} {M : ℝ} (hM : 1 ≤ M) (b1 : ‖g₁‖ ≤ M) (b2 : ‖g₂‖ ≤ M)
    (b3 : ‖J₀‖ ≤ M) (b4 : ‖dJ‖ ≤ M) :
    ‖g₂ ξ ξ + g₂ (J₀ ξ) (J₀ ξ) + g₁ (dJ (J₀ ξ) ξ + J₀ (dJ ξ ξ))‖ ≤ 4 * M ^ 3 * ‖ξ‖ ^ 2 := by
  have hJξ : ‖J₀ ξ‖ ≤ M * ‖ξ‖ := J₀.le_of_opNorm_le b3 ξ
  have p1 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have t1 : ‖g₂ ξ ξ‖ ≤ M * ‖ξ‖ * ‖ξ‖ :=
    ContinuousLinearMap.le_of_opNorm_le _
      (g₂.le_of_opNorm_le b2 ξ) ξ
  have t2 : ‖g₂ (J₀ ξ) (J₀ ξ)‖ ≤
      M * (M * ‖ξ‖) * (M * ‖ξ‖) :=
    ContinuousLinearMap.le_of_opNorm_le_of_le _
      (g₂.le_of_opNorm_le_of_le b2 hJξ) hJξ
  have t3 : ‖dJ (J₀ ξ) ξ‖ ≤ M * (M * ‖ξ‖) * ‖ξ‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (dJ.le_of_opNorm_le_of_le b4 hJξ) ξ
  have t4 : ‖J₀ (dJ ξ ξ)‖ ≤ M * (M * ‖ξ‖ * ‖ξ‖) :=
    J₀.le_of_opNorm_le_of_le b3
      (ContinuousLinearMap.le_of_opNorm_le _ (dJ.le_of_opNorm_le b4 ξ) ξ)
  have t5 := g₁.le_of_opNorm_le_of_le b1 (norm_add_le_of_le t3 t4)
  refine (norm_add_le_of_le (norm_add_le_of_le t1 t2) t5).trans ?_
  have := mul_le_mul_of_nonneg_right p1 (sq_nonneg ‖ξ‖)
  nlinarith

/-- **Second order data of a `C²` map along a `J`-holomorphic map.** Near `x₀` there is a uniform
constant `K` such that, for every `J`-holomorphic `u` with `u 0 = x`, the first derivatives of
`g ∘ u` at `0` along the lines through `1` and `i` are at most `K |∂ₛu|`, and the sum of the second
derivatives is at most `K |∂ₛu|²`, since the Cauchy–Riemann equation controls `Δu`. The derivatives
are given as functions `G w`, `G₂ w` of the direction `w`. -/
private theorem comp_bounds {g : V → W} {J : V → V →L[ℝ] V} {x₀ : V} (hg : ContDiffAt ℝ 2 g x₀)
    (hJ : ContDiffAt ℝ 2 J x₀) (hsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ x in 𝓝 x₀, ‖g x‖ ≤ K ∧ ∀ u : ℂ → V, u 0 = x → ContDiffAt ℝ 2 u 0 →
      (∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) →
      ∃ (G : ℂ → ℝ → W) (G₂ : ℂ → W),
        (∀ w, (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ ↦ g (u (s • w))) (G w s) s) ∧
          HasDerivAt (G w) (G₂ w) 0) ∧
        ‖G 1 0‖ ≤ K * ‖fderiv ℝ u 0 1‖ ∧ ‖G Complex.I 0‖ ≤ K * ‖fderiv ℝ u 0 1‖ ∧
        ‖G₂ 1 + G₂ Complex.I‖ ≤ K * ‖fderiv ℝ u 0 1‖ ^ 2 := by
  obtain ⟨M, hM, hb⟩ := exists_eventually_jet_le hg hJ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨4 * M ^ 3, by nlinarith [one_le_pow₀ hM (n := 3)], ?_⟩
  filter_upwards [hb, hg.eventually (by simp), hJ.eventually (by simp), hsq]
    with x ⟨b1, b2, b3, b4, b5⟩ hg hJ hsq
  have p1 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  refine ⟨by linarith [pow_nonneg hM0 3], fun u hux hu hCR ↦ ?_⟩
  subst hux
  set ξ := fderiv ℝ u 0 1
  have hI : fderiv ℝ u 0 Complex.I = J (u 0) ξ := hCR.self_of_nhds
  have hJξ : ‖J (u 0) ξ‖ ≤ M * ‖ξ‖ := (J (u 0)).le_of_opNorm_le b3 ξ
  have hgu := hg.comp (0 : ℂ) hu
  have hd0 : fderiv ℝ (g ∘ u) 0 = (fderiv ℝ g (u 0)).comp (fderiv ℝ u 0) :=
    fderiv_comp (0 : ℂ) (hg.differentiableAt two_ne_zero) (hu.differentiableAt two_ne_zero)
  have p2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  refine ⟨fun w s ↦ fderiv ℝ (g ∘ u) (s • w) w, fun w ↦ fderiv ℝ (fderiv ℝ (g ∘ u)) 0 w w,
    fun w ↦ hasDerivAt_line hgu w, ?_, ?_, ?_⟩
  · simp only [zero_smul]
    rw [hd0]
    calc ‖fderiv ℝ g (u 0) ξ‖ ≤ M * ‖ξ‖ := (fderiv ℝ g (u 0)).le_of_opNorm_le b1 ξ
      _ ≤ 4 * M ^ 3 * ‖ξ‖ := by gcongr; linarith
  · simp only [zero_smul]
    rw [hd0, ContinuousLinearMap.comp_apply, hI]
    calc ‖fderiv ℝ g (u 0) (J (u 0) ξ)‖ ≤ M * (M * ‖ξ‖) :=
          (fderiv ℝ g (u 0)).le_of_opNorm_le_of_le b1 hJξ
      _ = M ^ 2 * ‖ξ‖ := by ring
      _ ≤ 4 * M ^ 3 * ‖ξ‖ := by gcongr; linarith
  · have hsum : fderiv ℝ (fderiv ℝ (g ∘ u)) 0 1 1 +
        fderiv ℝ (fderiv ℝ (g ∘ u)) 0 Complex.I Complex.I =
        fderiv ℝ (fderiv ℝ g) (u 0) ξ ξ + fderiv ℝ (fderiv ℝ g) (u 0) (J (u 0) ξ) (J (u 0) ξ) +
        fderiv ℝ g (u 0) (fderiv ℝ J (u 0) (J (u 0) ξ) ξ + J (u 0) (fderiv ℝ J (u 0) ξ ξ)) := by
      rw [fderiv_fderiv_comp_apply hg hu, fderiv_fderiv_comp_apply hg hu,
        ← sum_second_deriv hu (hJ.differentiableAt two_ne_zero) hsq hCR, map_add, hI]
      abel
    rw [hsum]
    exact norm_sum_second_deriv_le hM b1 b2 b3 b4

/-- The Laplacians of two `J`-holomorphic maps, expressed through their first derivatives `ξ`, `η`
as in `sum_second_deriv`, differ by at most `4 M² (n m² + m |η - ξ|)`, where `n` is the distance of
the base points and `m = |ξ| + |η|`. -/
private theorem second_diff {J₀ J₁ : V →L[ℝ] V} {d₀ d₁ : V →L[ℝ] V →L[ℝ] V} {ξ η : V} {M n m : ℝ}
    (hJ₀ : ‖J₀‖ ≤ M) (hJ₁ : ‖J₁‖ ≤ M) (hd₀ : ‖d₀‖ ≤ M) (hd₁ : ‖d₁‖ ≤ M)
    (hJ : ‖J₁ - J₀‖ ≤ M * n) (hd : ‖d₁ - d₀‖ ≤ M * n) (hm : ‖ξ‖ + ‖η‖ = m) :
    ‖(d₁ (J₁ η) η + J₁ (d₁ η η)) - (d₀ (J₀ ξ) ξ + J₀ (d₀ ξ ξ))‖ ≤
      4 * M ^ 2 * (n * m ^ 2 + m * ‖η - ξ‖) := by
  set F := ‖η - ξ‖
  have hη : ‖η‖ ≤ m := by linarith [norm_nonneg ξ]
  have hξ : ‖ξ‖ ≤ m := by linarith [norm_nonneg η]
  have ap {U : Type _} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : V →L[ℝ] U} {a : V} {t A : ℝ}
      (hT : ‖T‖ ≤ t) (ha : ‖a‖ ≤ A) : ‖T a‖ ≤ t * A := T.le_of_opNorm_le_of_le hT ha
  have e : (d₁ (J₁ η) η + J₁ (d₁ η η)) - (d₀ (J₀ ξ) ξ + J₀ (d₀ ξ ξ)) =
      ((d₁ - d₀) (J₁ η) η + d₀ ((J₁ - J₀) η) η + (d₀ (J₀ (η - ξ)) η + d₀ (J₀ ξ) (η - ξ))) +
      ((J₁ - J₀) (d₁ η η) + J₀ ((d₁ - d₀) η η) + (J₀ (d₀ (η - ξ) η) + J₀ (d₀ ξ (η - ξ)))) := by
    simp only [sub_apply, map_sub]
    abel
  rw [e]
  have a1 := ap (ap hd (ap hJ₁ hη)) hη
  have a2 := ap (ap hd₀ (ap hJ hη)) hη
  have a3 := ap (ap hd₀ (ap hJ₀ (le_refl F))) hη
  have a4 := ap (ap hd₀ (ap hJ₀ hξ)) (le_refl F)
  have b1 := ap hJ (ap (ap hd₁ hη) hη)
  have b2 := ap hJ₀ (ap (ap hd hη) hη)
  have b3 := ap hJ₀ (ap (ap hd₀ (le_refl F)) hη)
  have b4 := ap hJ₀ (ap (ap hd₀ hξ) (le_refl F))
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le a1 a2)
    (norm_add_le_of_le a3 a4)) (norm_add_le_of_le (norm_add_le_of_le b1 b2)
    (norm_add_le_of_le b3 b4))).trans (le_of_eq ?_)
  ring

/-- A `C²` map is close to its value at `x₀` near `x₀`. -/
private theorem eventually_norm_sub_le {g : V → W} {x₀ : V} (hg : ContDiffAt ℝ 2 g x₀) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ‖g x - g x₀‖ ≤ ε := by
  filter_upwards [hg.continuousAt (Metric.ball_mem_nhds _ hε)] with x hx
  exact (mem_ball_iff_norm.1 hx).le

/-- A continuous family of forms which is positive definite at `x₀` is uniformly positive definite
near `x₀`. -/
private theorem eventually_coercive [FiniteDimensional ℝ V] {Q : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : V}
    (hQ : ContDiffAt ℝ 2 Q x₀) (hpos : ∀ v, v ≠ 0 → 0 < Q x₀ v v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, κ * ‖v‖ ^ 2 ≤ Q x v v := by
  obtain ⟨κ, hκ, hle⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ v ∈ Metric.sphere (0 : V) 1, κ ≤ Q x₀ v v := by
    have hc : ContinuousOn (fun v ↦ Q x₀ v v) (Metric.sphere (0 : V) 1) := by fun_prop
    obtain h | h := (Metric.sphere (0 : V) 1).eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn h hc
      exact ⟨_, hpos v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩), fun w hw ↦ hmin hw⟩
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  filter_upwards [eventually_norm_sub_le hQ (half_pos hκ)] with x hx' v
  have h1 := (abs_le.1 ((Q x - Q x₀).le_of_opNorm₂_le_of_le hx' (le_refl ‖v‖) (le_refl ‖v‖))).1
  have h2 : κ * ‖v‖ ^ 2 ≤ Q x₀ v v := by
    obtain rfl | hv := eq_or_ne v 0
    · simp
    have h3 := hle (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
    simp only [map_smul, smul_apply, smul_eq_mul] at h3
    calc κ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * Q x₀ v v)) * ‖v‖ ^ 2 := by gcongr
      _ = Q x₀ v v := by field_simp
  simp only [sub_apply] at h1
  nlinarith

/-- For a small distance `n` the error term in the bound for the speed `η` is absorbed. -/
private theorem absorb {K n ξ η g k : ℝ} (hK : 1 ≤ K) (hn : 0 ≤ n) (hξ : 0 ≤ ξ) (hg : 0 ≤ g)
    (hnK : n < (12 * K ^ 4)⁻¹) (hη : η ≤ ξ + K * k * n) (hk : k ≤ g + 6 * K ^ 3 * (ξ + η)) :
    η ≤ 200 * K ^ 7 * (ξ + n * g) := by
  have hn' : 12 * (K ^ 4 * n) ≤ 1 := by
    have := (mul_lt_mul_iff_right₀ (show 0 < 12 * K ^ 4 by positivity)).2 hnK
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  have h1 : K * k * n ≤ K * (g + 6 * K ^ 3 * (ξ + η)) * n := by gcongr
  have h5 : 0 ≤ n * g := by positivity
  have h6 : 0 ≤ K * (n * g) := by positivity
  have h4 : η ≤ 3 * ξ + 2 * (K * (n * g)) := by
    by_contra! h
    have : 0 ≤ ξ + η := by linarith
    nlinarith
  have p7 : K ≤ K ^ 7 := le_self_pow₀ hK (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right p7 h5
  have h7 := mul_le_mul_of_nonneg_right (one_le_pow₀ hK (n := 7)) hξ
  linarith

/-! ### Uniform bounds near a point -/

/-- The uniform bounds used at a pair of points `x`, `p` near `x₀`: `J` squares to `-1` at both,
`Q x` is a symmetric `J`-invariant form with `|v|² ≤ M Q x v v`, the jets of `J` and `Q` are bounded
by `M`, and `J` and its derivative are `M`-Lipschitz between `x` and `p`. -/
private structure PairBounds (J : V → V →L[ℝ] V) (Q : V → V →L[ℝ] V →L[ℝ] ℝ) (M : ℝ) (x p : V) :
    Prop where
  contDiffAt_left : ContDiffAt ℝ 2 J x
  contDiffAt_right : ContDiffAt ℝ 2 J p
  sq_left : ∀ v, J x (J x v) = -v
  sq_right : ∀ v, J p (J p v) = -v
  symm : ∀ v w, Q x v w = Q x w v
  invariant : ∀ v w, Q x (J x v) (J x w) = Q x v w
  le_apply : ∀ v, ‖v‖ ^ 2 ≤ M * Q x v v
  norm_form : ‖Q x‖ ≤ M
  norm_left : ‖J x‖ ≤ M
  norm_right : ‖J p‖ ≤ M
  norm_fderiv_left : ‖fderiv ℝ J x‖ ≤ M
  norm_fderiv_right : ‖fderiv ℝ J p‖ ≤ M
  norm_sub : ‖J p - J x‖ ≤ M * ‖p - x‖
  norm_fderiv_sub : ‖fderiv ℝ J p - fderiv ℝ J x‖ ≤ M * ‖p - x‖
  exists_curve : ∀ u : ℂ → V, u 0 = x → ContDiffAt ℝ 2 u 0 →
      (∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) →
      ∃ (G : ℂ → ℝ → V →L[ℝ] V →L[ℝ] ℝ) (G₂ : ℂ → V →L[ℝ] V →L[ℝ] ℝ),
        (∀ w, (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ ↦ Q (u (s • w))) (G w s) s) ∧
          HasDerivAt (G w) (G₂ w) 0) ∧
        ‖G 1 0‖ ≤ M * ‖fderiv ℝ u 0 1‖ ∧ ‖G Complex.I 0‖ ≤ M * ‖fderiv ℝ u 0 1‖ ∧
        ‖G₂ 1 + G₂ Complex.I‖ ≤ M * ‖fderiv ℝ u 0 1‖ ^ 2

/-- A `C²` map and its derivative are bounded and Lipschitz near a point. -/
private theorem exists_eventually_norm_le {g : V → W} {x₀ : V} (hg : ContDiffAt ℝ 2 g x₀) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ y : V × V in 𝓝 (x₀, x₀), ‖g y.1‖ ≤ M ∧ ‖g y.2‖ ≤ M ∧
      ‖fderiv ℝ g y.1‖ ≤ M ∧ ‖fderiv ℝ g y.2‖ ≤ M ∧ ‖g y.2 - g y.1‖ ≤ M * ‖y.2 - y.1‖ ∧
      ‖fderiv ℝ g y.2 - fderiv ℝ g y.1‖ ≤ M * ‖y.2 - y.1‖ := by
  have hd := hg.fderiv_right (m := 1) le_rfl
  obtain ⟨L₁, t₁, ht₁, hL₁⟩ := (hg.of_le one_le_two).exists_lipschitzOnWith
  obtain ⟨L₂, t₂, ht₂, hL₂⟩ := hd.exists_lipschitzOnWith
  have c2 := hg.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have c3 := hd.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have n2 := norm_nonneg (g x₀)
  have n3 := norm_nonneg (fderiv ℝ g x₀)
  have n4 : (0 : ℝ) ≤ L₁ := L₁.coe_nonneg
  have n5 : (0 : ℝ) ≤ L₂ := L₂.coe_nonneg
  have hfst : Tendsto Prod.fst (𝓝 (x₀, x₀)) (𝓝 x₀) := continuous_fst.tendsto (x₀, x₀)
  have hsnd : Tendsto Prod.snd (𝓝 (x₀, x₀)) (𝓝 x₀) := continuous_snd.tendsto (x₀, x₀)
  refine ⟨L₁ + L₂ + (‖g x₀‖ + 1) + (‖fderiv ℝ g x₀‖ + 1), by linarith, ?_⟩
  filter_upwards [hfst.eventually c2, hsnd.eventually c2, hfst.eventually c3, hsnd.eventually c3,
    hfst.eventually ht₁, hsnd.eventually ht₁, hfst.eventually ht₂, hsnd.eventually ht₂]
    with y h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    (hL₁.norm_sub_le h6 h5).trans ?_, (hL₂.norm_sub_le h8 h7).trans ?_⟩ <;>
  · gcongr
    linarith

/-- The bounds `PairBounds` hold with one constant for all pairs of points near `x₀`. -/
private theorem PairBounds.exists_eventually [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V}
    {Q : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : V} (hJ : ContDiffAt ℝ 2 J x₀) (hQ : ContDiffAt ℝ 2 Q x₀)
    (hsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) (hs : ∀ᶠ x in 𝓝 x₀, ∀ v w, Q x v w = Q x w v)
    (hinv : ∀ᶠ x in 𝓝 x₀, ∀ v w, Q x (J x v) (J x w) = Q x v w)
    (hpos : ∀ v, v ≠ 0 → 0 < Q x₀ v v) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ y : V × V in 𝓝 (x₀, x₀), PairBounds J Q M y.1 y.2 := by
  obtain ⟨K₁, hK₁, hb₁⟩ := comp_bounds hQ hJ hsq
  obtain ⟨κ, hκ, hlow⟩ := eventually_coercive hQ hpos
  obtain ⟨L, hL, hb⟩ := exists_eventually_norm_le hJ
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  have hfst : Tendsto Prod.fst (𝓝 (x₀, x₀)) (𝓝 x₀) := continuous_fst.tendsto (x₀, x₀)
  have hsnd : Tendsto Prod.snd (𝓝 (x₀, x₀)) (𝓝 x₀) := continuous_snd.tendsto (x₀, x₀)
  have hJ' := hJ.eventually (by simp)
  have l1 : K₁ ≤ K₁ + L + κ⁻¹ := by linarith
  have l2 : L ≤ K₁ + L + κ⁻¹ := by linarith
  refine ⟨K₁ + L + κ⁻¹, by linarith, ?_⟩
  filter_upwards [hb, hfst.eventually hb₁, hfst.eventually hlow, hfst.eventually hs,
    hfst.eventually hinv, hfst.eventually hsq, hsnd.eventually hsq, hfst.eventually hJ',
    hsnd.eventually hJ'] with y ⟨b1, b2, b3, b4, b5, b6⟩ ⟨q1, q2⟩ hlow hs hinv hsq hsq' hJ hJ'
  refine ⟨hJ, hJ', hsq, hsq', hs, hinv, fun v ↦ ?_, q1.trans l1, b1.trans l2, b2.trans l2,
    b3.trans l2, b4.trans l2, b5.trans (by gcongr), b6.trans (by gcongr), fun u hu0 hu hCR ↦ ?_⟩
  · have h1 := hlow v
    have h2 : 0 ≤ Q y.1 v v := le_trans (by positivity) h1
    calc ‖v‖ ^ 2 = κ⁻¹ * (κ * ‖v‖ ^ 2) := by field_simp
      _ ≤ κ⁻¹ * Q y.1 v v := by gcongr
      _ ≤ (K₁ + L + κ⁻¹) * Q y.1 v v := by gcongr; linarith
  · obtain ⟨G, G₂, hG, g1, g2, g3⟩ := q2 u hu0 hu hCR
    exact ⟨G, G₂, hG, g1.trans (by gcongr), g2.trans (by gcongr), g3.trans (by gcongr)⟩

/-- The `2`-jet of the difference of two `J`-holomorphic maps. -/
private theorem PairBounds.sub_jet {J : V → V →L[ℝ] V} {Q : V → V →L[ℝ] V →L[ℝ] ℝ} {M : ℝ}
    {u φ : ℂ → V} (h : PairBounds J Q M (u 0) (φ 0)) (hu : ContDiffAt ℝ 2 u 0)
    (hφ : ContDiffAt ℝ 2 φ 0)
    (hCRu : ∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    (hCRφ : ∀ᶠ z in 𝓝 0, fderiv ℝ φ z Complex.I = J (φ z) (fderiv ℝ φ z 1)) {c₁ c₂ : ℝ}
    (hc : fderiv ℝ φ 0 1 - fderiv ℝ u 0 1 = c₁ • (φ 0 - u 0) + c₂ • J (u 0) (φ 0 - u 0)) :
    fderiv ℝ (fun z ↦ φ z - u z) 0 1 = c₁ • (φ 0 - u 0) + c₂ • J (u 0) (φ 0 - u 0) ∧
    fderiv ℝ (fun z ↦ φ z - u z) 0 Complex.I = -c₂ • (φ 0 - u 0) + c₁ • J (u 0) (φ 0 - u 0) +
      (J (φ 0) - J (u 0)) (fderiv ℝ φ 0 1) ∧
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ φ z - u z)) 0 1 1 +
      fderiv ℝ (fderiv ℝ (fun z ↦ φ z - u z)) 0 Complex.I Complex.I‖ ≤
      4 * M ^ 2 * (‖φ 0 - u 0‖ * (‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) ^ 2 +
        (‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) * ‖fderiv ℝ (fun z ↦ φ z - u z) 0 1‖) := by
  have hFd : fderiv ℝ (fun z ↦ φ z - u z) =ᶠ[𝓝 0] fun z ↦ fderiv ℝ φ z - fderiv ℝ u z := by
    filter_upwards [hu.eventually (by simp), hφ.eventually (by simp)] with z h1 h2
    exact fderiv_fun_sub (h2.differentiableAt two_ne_zero) (h1.differentiableAt two_ne_zero)
  have hFdd : fderiv ℝ (fderiv ℝ (fun z ↦ φ z - u z)) 0 =
      fderiv ℝ (fderiv ℝ φ) 0 - fderiv ℝ (fderiv ℝ u) 0 :=
    fderiv_fderiv_sub hφ hu
  have hF0 := hFd.self_of_nhds
  refine ⟨by rw [hF0, sub_apply, hc], ?_, ?_⟩
  · have : J (u 0) (fderiv ℝ φ 0 1 - fderiv ℝ u 0 1) =
        -c₂ • (φ 0 - u 0) + c₁ • J (u 0) (φ 0 - u 0) := by
      rw [hc, map_add, map_smul, map_smul, h.sq_left]
      module
    rw [hF0, sub_apply, hCRφ.self_of_nhds, hCRu.self_of_nhds, sub_apply, ← this, map_sub]
    abel
  · have e1 := sum_second_deriv hu (h.contDiffAt_left.differentiableAt two_ne_zero) h.sq_left hCRu
    have e2 := sum_second_deriv hφ (h.contDiffAt_right.differentiableAt two_ne_zero)
      h.sq_right hCRφ
    have e : fderiv ℝ (fderiv ℝ (fun z ↦ φ z - u z)) 0 1 1 +
        fderiv ℝ (fderiv ℝ (fun z ↦ φ z - u z)) 0 Complex.I Complex.I =
        (fderiv ℝ (fderiv ℝ φ) 0 1 1 + fderiv ℝ (fderiv ℝ φ) 0 Complex.I Complex.I) -
        (fderiv ℝ (fderiv ℝ u) 0 1 1 + fderiv ℝ (fderiv ℝ u) 0 Complex.I Complex.I) := by
      rw [hFdd]
      simp only [sub_apply]
      abel
    rw [e, e1, e2, hF0, sub_apply]
    exact second_diff h.norm_left h.norm_right h.norm_fderiv_left h.norm_fderiv_right
      h.norm_sub h.norm_fderiv_sub rfl

/-- The pointwise differential inequality at a minimum, before absorbing the error. -/
private theorem PairBounds.le_of_eventually_le {J : V → V →L[ℝ] V} {Q : V → V →L[ℝ] V →L[ℝ] ℝ}
    {M : ℝ} {u φ : ℂ → V} {ψ : ℂ → ℝ} (h : PairBounds J Q M (u 0) (φ 0)) (hM : 1 ≤ M)
    (hne : u 0 ≠ φ 0) (hψ0 : ψ 0 = 0) (hu : ContDiffAt ℝ 2 u 0) (hφ : ContDiffAt ℝ 2 φ 0)
    (hψ : ContDiffAt ℝ 2 ψ 0)
    (hCRu : ∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    (hCRφ : ∀ᶠ z in 𝓝 0, fderiv ℝ φ z Complex.I = J (φ z) (fderiv ℝ φ z 1)) {c₁ c₂ : ℝ}
    (hc : fderiv ℝ φ 0 1 - fderiv ℝ u 0 1 = c₁ • (φ 0 - u 0) + c₂ • J (u 0) (φ 0 - u 0))
    (hmin : ∀ᶠ z in 𝓝 0, Q (u 0) (φ 0 - u 0) (φ 0 - u 0) * Real.exp (ψ z) ≤
      Q (u z) (φ z - u z) (φ z - u z)) :
    |c₁| + |c₂| ≤ (|fderiv ℝ ψ 0 1| + |fderiv ℝ ψ 0 Complex.I|) +
        6 * (4 * M ^ 2) ^ 3 * (‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) ∧
      fderiv ℝ (fderiv ℝ ψ) 0 1 1 + fderiv ℝ (fderiv ℝ ψ) 0 Complex.I Complex.I ≤
        200 * (4 * M ^ 2) ^ 7 * ((‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) ^ 2 +
          (‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) *
            (|fderiv ℝ ψ 0 1| + |fderiv ℝ ψ 0 Complex.I|)) := by
  obtain ⟨hF1, hFI, hf₂⟩ := h.sub_jet hu hφ hCRu hCRφ hc
  obtain ⟨G, G₂, hG, q1, qI, q2⟩ := h.exists_curve u rfl hu hCRu
  set K := 4 * M ^ 2
  have hMK : M ≤ K := by nlinarith
  have hK1 : 1 ≤ K := hM.trans hMK
  set m := ‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖
  have hm0 : 0 ≤ m := by positivity
  have hξm : ‖fderiv ℝ u 0 1‖ ≤ m := by linarith [norm_nonneg (fderiv ℝ φ 0 1)]
  have hηm : ‖fderiv ℝ φ 0 1‖ ≤ m := by linarith [norm_nonneg (fderiv ℝ u 0 1)]
  have bQ : ‖Q (u 0)‖ ≤ K := h.norm_form.trans hMK
  have hr : ‖(J (φ 0) - J (u 0)) (fderiv ℝ φ 0 1)‖ ≤ K * ‖φ 0 - u 0‖ * m :=
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ h.norm_sub hηm).trans (by gcongr)
  have T (w : ℂ) := line_test (hG w).1 (hG w).2 (hasDerivAt_line (hφ.sub hu) w).1
    (hasDerivAt_line (hφ.sub hu) w).2 (hasDerivAt_line hψ w).1 (hasDerivAt_line hψ w).2
    (by simpa using hψ0) (by
      have ht : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ w)
      filter_upwards [ht.eventually hmin] with s hs
      simpa using hs)
  simp only [zero_smul] at T
  have hq1 : ‖G 1 0‖ ≤ K * m := q1.trans (by gcongr)
  have hqI : ‖G Complex.I 0‖ ≤ K * m := qI.trans (by gcongr)
  have S := jet_second hK1 hm0 (h.norm_left.trans hMK) bQ hq1 hqI
    (q2.trans (by gcongr : _ ≤ K * m ^ 2)) hF1 hFI hr hf₂ h.symm h.invariant h.sq_left
  have F1 := jet_first (c₁ := c₁) (c₂ := c₂) (r := 0) (f := φ 0 - u 0) hK1 hm0 bQ hq1
    (by rw [norm_zero]; positivity) h.symm h.invariant h.sq_left
  have F2 := jet_first (c₁ := -c₂) (c₂ := c₁) (f := φ 0 - u 0) hK1 hm0 bQ hqI hr h.symm
    h.invariant h.sq_left
  rw [add_zero, ← hF1] at F1
  rw [← hFI] at F2
  have hlow := h.le_apply (φ 0 - u 0)
  have hQ0 : 0 ≤ Q (u 0) (φ 0 - u 0) (φ 0 - u 0) :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hlow) (by linarith)
  refine combine hK1 hm0 (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
    (hlow.trans (by gcongr)) F1 F2 (T 1).1 (T Complex.I).1 S ?_
  have t1 := (T 1).2
  have t2 := (T Complex.I).2
  simp only [map_add, add_apply]
  linarith

/-- **The Laplacian estimate at a closest point.** Let `J` be a `C²` almost complex structure near
`x₀` on a finite-dimensional space and `Q` a `C²` field of `J`-invariant inner products. There is a
constant `C` such that the following holds for distinct points `x`, `p` near `x₀`. Let `u`, `φ` be
`J`-holomorphic maps with `u 0 = x` and `φ 0 = p`, whose derivatives `∂ₛφ` and `∂ₛu` at `0` differ
by a complex multiple of `p - x`, and let `ψ` be a real function with `ψ 0 = 0` such that
`log Q(u)(φ - u, φ - u) - ψ` has a local minimum at `0`. Then `∂ₛφ` is controlled by `∂ₛu` and the
gradient of `ψ`, and `Δψ` is at most quadratic in the speeds of `u` and `φ` and linear in the
gradient of `ψ`; no negative power of the distance `|p - x|` appears. -/
theorem exists_forall_laplacian_le [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V}
    {Q : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : V} (hJ : ContDiffAt ℝ 2 J x₀) (hQ : ContDiffAt ℝ 2 Q x₀)
    (hsq : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) (hs : ∀ᶠ x in 𝓝 x₀, ∀ v w, Q x v w = Q x w v)
    (hinv : ∀ᶠ x in 𝓝 x₀, ∀ v w, Q x (J x v) (J x w) = Q x v w)
    (hpos : ∀ v, v ≠ 0 → 0 < Q x₀ v v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y : V × V in 𝓝 (x₀, x₀), y.1 ≠ y.2 → ∀ (u φ : ℂ → V) (ψ : ℂ → ℝ),
      u 0 = y.1 → φ 0 = y.2 → ψ 0 = 0 →
      ContDiffAt ℝ 2 u 0 → ContDiffAt ℝ 2 φ 0 → ContDiffAt ℝ 2 ψ 0 →
      (∀ᶠ z in 𝓝 0, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1)) →
      (∀ᶠ z in 𝓝 0, fderiv ℝ φ z Complex.I = J (φ z) (fderiv ℝ φ z 1)) →
      (∃ c₁ c₂ : ℝ, fderiv ℝ φ 0 1 - fderiv ℝ u 0 1 =
        c₁ • (y.2 - y.1) + c₂ • J y.1 (y.2 - y.1)) →
      (∀ᶠ z in 𝓝 0, Q y.1 (y.2 - y.1) (y.2 - y.1) * Real.exp (ψ z) ≤
        Q (u z) (φ z - u z) (φ z - u z)) →
      ‖fderiv ℝ φ 0 1‖ ≤ C * (‖fderiv ℝ u 0 1‖ +
          ‖y.2 - y.1‖ * (|fderiv ℝ ψ 0 1| + |fderiv ℝ ψ 0 Complex.I|)) ∧
        fderiv ℝ (fderiv ℝ ψ) 0 1 1 + fderiv ℝ (fderiv ℝ ψ) 0 Complex.I Complex.I ≤
          C * ((‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) ^ 2 +
            (‖fderiv ℝ u 0 1‖ + ‖fderiv ℝ φ 0 1‖) *
              (|fderiv ℝ ψ 0 1| + |fderiv ℝ ψ 0 Complex.I|)) := by
  obtain ⟨M, hM, hb⟩ := PairBounds.exists_eventually hJ hQ hsq hs hinv hpos
  set K := 4 * M ^ 2 with hK
  have hMK : M ≤ K := by nlinarith
  have hK1 : 1 ≤ K := hM.trans hMK
  refine ⟨200 * K ^ 7, by nlinarith [one_le_pow₀ hK1 (n := 7)], ?_⟩
  have hsmall : ∀ᶠ y : V × V in 𝓝 (x₀, x₀), ‖y.2 - y.1‖ < (12 * K ^ 4)⁻¹ := by
    have : Tendsto (fun y : V × V ↦ ‖y.2 - y.1‖) (𝓝 (x₀, x₀)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hsmall, hb] with ⟨x, p⟩ hn h hne u φ ψ hu0 hφ0 hψ0 hu hφ hψ hCRu hCRφ
    ⟨c₁, c₂, hc⟩ hmin
  dsimp only at hn h hne hu0 hφ0 hc hmin ⊢
  subst hu0 hφ0
  obtain ⟨R1, R2⟩ := h.le_of_eventually_le hM hne hψ0 hu hφ hψ hCRu hCRφ hc hmin
  refine ⟨?_, R2⟩
  rw [← hK] at R1
  have hηle : ‖fderiv ℝ φ 0 1‖ ≤ ‖fderiv ℝ u 0 1‖ + K * (|c₁| + |c₂|) * ‖φ 0 - u 0‖ := by
    have h1 := norm_rotate_le hK1 (h.norm_left.trans hMK) (φ 0 - u 0) c₁ c₂
    rw [← hc] at h1
    linarith [norm_sub_norm_le (fderiv ℝ φ 0 1) (fderiv ℝ u 0 1)]
  exact absorb hK1 (norm_nonneg _) (norm_nonneg _) (by positivity) hn hηle R1

end TauCeti
