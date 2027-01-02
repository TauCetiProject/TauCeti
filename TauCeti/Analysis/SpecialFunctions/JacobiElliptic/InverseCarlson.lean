/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.FirstKindCuts
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.FirstKindSine
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative

/-!
# Inversion of Jacobi's `sn` by Carlson's integral

Let `0 < τ.im` and let `k = thetaModulus τ` be the modulus of the Jacobian elliptic functions
`sn(·|τ)`, `cn(·|τ)`, `dn(·|τ)`. The function

`g(x) = x R_F(1 - x², 1 - k² x², 1)`

is a right inverse of `sn(·|τ)` on the whole complex plane: `sn(g(x)|τ) = x` for every complex `x`
(DLMF 19.25.33 with `p = n`, and 22.15.11 for real arguments). Moreover `cn(g(x)|τ)` and
`dn(g(x)|τ)` are the principal square roots of `1 - x²` and `1 - k² x²`. No path of integration has
to be chosen: `R_F` with principal powers selects one inverse of `sn(·|τ)`.

## The proof

Let `D` be the domain on which `1 - x²` and `1 - k² x²` lie in the slit plane; it is open and
star-shaped about `0`. Near `u = 0` the function `g(sn(u|τ))` has derivative
`cn · dn · (cn²)^(-1/2) (dn²)^(-1/2) = 1`, so `g(sn(u|τ)) = u`. As `sn(·|τ)` maps neighbourhoods of
`0` to neighbourhoods of `0`, this gives `sn(g(x)|τ) = x` near `0`, that is,
`θ_s(g(x)|τ) = x θ_n(g(x)|τ)` for Neville's theta functions. Both sides are holomorphic on `D`,
and the identity theorem extends the equation to `D`. A point outside `D` is the limit of the
points `x e^(-iε)` of `D`, and `g` is continuous along this path
(`Complex.tendsto_carlsonRF_one_sub_mul_exp`). Since `θ_s` and `θ_n` have no common zero, the
equation implies `θ_n(g(x)|τ) ≠ 0`, and division by `θ_n` gives `sn(g(x)|τ) = x`.

## Main results

* `TauCeti.nevilleTheta_n_mul_carlsonRF_ne_zero`: `g(x)` is not a pole of `sn(·|τ)`.
* `TauCeti.jacobiSnTau_mul_carlsonRF`: `sn(g(x)|τ) = x`.
* `TauCeti.jacobiCnTau_mul_carlsonRF`, `TauCeti.jacobiDnTau_mul_carlsonRF`:
  `cn(g(x)|τ) = (1 - x²)^(1/2)` and `dn(g(x)|τ) = (1 - k² x²)^(1/2)`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §8.14, p. 238.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.11, p. 492.
* NIST *Digital Library of Mathematical Functions*, §19.25(v) and §22.15(ii),
  <https://dlmf.nist.gov/19.25.v> and <https://dlmf.nist.gov/22.15.ii>.
-/

public section

open Complex Filter Set
open scoped Topology

namespace TauCeti

/-- The domain on which `1 - x²` and `1 - k² x²` lie in the slit plane. -/
private def carlsonSineDomain (k : ℂ) : Set ℂ :=
  {x | 1 - x ^ 2 ∈ slitPlane ∧ 1 - k ^ 2 * x ^ 2 ∈ slitPlane}

private theorem zero_mem_carlsonSineDomain (k : ℂ) : 0 ∈ carlsonSineDomain k := by
  simp [carlsonSineDomain]

private theorem isPreconnected_carlsonSineDomain (k : ℂ) : IsPreconnected (carlsonSineDomain k) :=
  ((starConvex_zero_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane
    k).isPathConnected (zero_mem_carlsonSineDomain k)).isConnected.isPreconnected

/-! ### The inversion near `0` -/

/-- Near `u = 0`, `g(sn(u|τ)) = u`. -/
private theorem eventually_carlsonRF_jacobiSnTau {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ u in 𝓝 0, jacobiSnTau τ u * carlsonRF (1 - jacobiSnTau τ u ^ 2)
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) 1 = u := by
  have hn0 : nevilleTheta .n τ 0 ≠ 0 := by simp [hτ]
  have hev : ∀ᶠ u in 𝓝 0, nevilleTheta .n τ u ≠ 0 ∧ 0 < (jacobiCnTau τ u).re ∧
      0 < (jacobiDnTau τ u).re :=
    ((differentiable_nevilleTheta .n τ 0).continuousAt.eventually_ne hn0).and
      (((continuous_re.continuousAt.comp
        (hasDerivAt_jacobiCnTau hn0).continuousAt).eventually_const_lt (by simp [hτ])).and
      ((continuous_re.continuousAt.comp
        (hasDerivAt_jacobiDnTau hn0).continuousAt).eventually_const_lt (by simp [hτ])))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsq {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane :=
    pow_two w ▸ mul_mem_slitPlane_of_re_pos hw hw
  have hhalf {w : ℂ} (hw : 0 < w.re) : w * (w ^ 2) ^ (-1 / 2 : ℂ) = 1 := by
    rw [neg_div, cpow_neg, one_div, sq_cpow_two_inv hw, mul_inv_cancel₀ (ne_zero_of_re_pos hw)]
  have hderiv : ∀ u ∈ Metric.ball (0 : ℂ) δ,
      HasDerivAt (fun u ↦ jacobiSnTau τ u * carlsonRF (1 - jacobiSnTau τ u ^ 2)
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) 1) 1 u := by
    intro u hu
    obtain ⟨hn, hc, hd⟩ := hball u hu
    have hc' : 1 - jacobiSnTau τ u ^ 2 = jacobiCnTau τ u ^ 2 := by
      linear_combination -jacobiSnTau_sq_add_jacobiCnTau_sq hn
    have hd' : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 = jacobiDnTau τ u ^ 2 := by
      linear_combination -jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hn
    refine ((hasDerivAt_mul_carlsonRF (k := thetaModulus τ) (hc' ▸ hsq hc) (hd' ▸ hsq hd)).comp u
      (hasDerivAt_jacobiSnTau hn)).congr_deriv ?_
    rw [hc', hd']
    linear_combination jacobiDnTau τ u * (jacobiDnTau τ u ^ 2) ^ (-1 / 2 : ℂ) * hhalf hc + hhalf hd
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with u hu
  refine Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) δ).isPreconnected
    (fun v hv ↦ (hderiv v hv).differentiableAt.differentiableWithinAt) differentiableOn_id
    (fun v hv ↦ ?_) (Metric.mem_ball_self hδ) (by simp) hu
  rw [(hderiv v hv).deriv, deriv_id]

/-- The inversion near `0`, in terms of Neville's theta functions. -/
private theorem eventually_nevilleTheta_mul_carlsonRF (τ : ℂ) :
    ∀ᶠ x in 𝓝 0, nevilleTheta .s τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) =
      x * nevilleTheta .n τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have hn0 : nevilleTheta .n τ 0 ≠ 0 := by simp [hτ]
  have hsn : HasStrictDerivAt (jacobiSnTau τ) 1 0 := by
    have hA : AnalyticAt ℂ (jacobiSnTau τ) 0 :=
      (((differentiable_nevilleTheta .s τ).analyticAt 0).div
        ((differentiable_nevilleTheta .n τ).analyticAt 0) hn0).congr
          (.of_forall fun u ↦ (jacobiGlaisherTau_def .s .n τ u).symm)
    simpa [(hasDerivAt_jacobiSnTau hn0).deriv, hτ] using hA.hasStrictDerivAt
  have hmap := hsn.map_nhds_eq one_ne_zero
  rw [jacobiSnTau_zero] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [eventually_carlsonRF_jacobiSnTau hτ,
    (differentiable_nevilleTheta .n τ 0).continuousAt.eventually_ne hn0] with u hu hn
  rw [hu]
  simp only [jacobiGlaisherTau_def]
  rw [div_mul_cancel₀ _ hn]

/-! ### Extension to the complex plane -/

/-- `x ↦ x R_F(1 - x², 1 - k² x², 1)` is continuous along the path `x e^(-iε)`, `ε → 0+`, and the
path lies in the domain `carlsonSineDomain k` for small `ε`, if `k² ≠ 1`. -/
private theorem exists_tendsto_mul_carlsonRF {k : ℂ} (hk : k ^ 2 ≠ 1) (x : ℂ) :
    ∃ y : ℝ → ℂ, (∀ ε, y ε ^ 2 = x ^ 2 * exp (-(ε * I))) ∧ Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      (∀ᶠ ε in 𝓝[>] 0, y ε ∈ carlsonSineDomain k) ∧
      Tendsto (fun ε ↦ y ε * carlsonRF (1 - y ε ^ 2) (1 - k ^ 2 * y ε ^ 2) 1) (𝓝[>] 0)
        (𝓝 (x * carlsonRF (1 - x ^ 2) (1 - k ^ 2 * x ^ 2) 1)) := by
  have hy (ε : ℝ) : (x * exp (-(ε / 2 * I))) ^ 2 = x ^ 2 * exp (-(ε * I)) := by
    rw [mul_pow, ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ x * exp (-(ε / 2 * I))) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun ε : ℝ ↦ x * exp (-(ε / 2 * I)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨fun ε ↦ x * exp (-(ε / 2 * I)), hy, hlim, ?_, ?_⟩
  · filter_upwards [eventually_one_sub_mul_exp_mem_slitPlane (x ^ 2),
      eventually_one_sub_mul_exp_mem_slitPlane (k ^ 2 * x ^ 2)] with ε h₁ h₂
    exact ⟨by rwa [hy], by rwa [hy, ← mul_assoc]⟩
  · refine hlim.mul ?_
    simp only [hy, ← mul_assoc (k ^ 2)]
    refine tendsto_carlsonRF_one_sub_mul_exp ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact Or.inl fun h ↦ hk (mul_right_cancel₀ (pow_ne_zero 2 hx) (by rw [← h, one_mul]))

/-- The inversion on the complex plane, in terms of Neville's theta functions. -/
private theorem nevilleTheta_s_mul_carlsonRF (τ x : ℂ) :
    nevilleTheta .s τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) =
      x * nevilleTheta .n τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) := by
  have hθ (p : JacobiLetter) : AnalyticOnNhd ℂ (nevilleTheta p τ) univ := fun z _ ↦
    (differentiable_nevilleTheta p τ).analyticAt z
  have hg := analyticOnNhd_mul_carlsonRF (thetaModulus τ)
  have hD := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hθ .s).comp hg (mapsTo_univ _ _)) (analyticOnNhd_id.mul ((hθ .n).comp hg (mapsTo_univ _ _)))
    (isPreconnected_carlsonSineDomain _) (zero_mem_carlsonSineDomain _)
    (eventually_nevilleTheta_mul_carlsonRF τ)
  obtain ⟨y, -, hyx, hyD, hgy⟩ := exists_tendsto_mul_carlsonRF (thetaModulus_sq_ne_one τ) x
  refine tendsto_nhds_unique_of_eventuallyEq
    (((differentiable_nevilleTheta .s τ).continuous.tendsto _).comp hgy)
    (hyx.mul (((differentiable_nevilleTheta .n τ).continuous.tendsto _).comp hgy)) ?_
  filter_upwards [hyD] with ε hε using hD hε

/-- For `0 < τ.im` and every complex `x`, the value `x R_F(1 - x², 1 - k² x², 1)` of Carlson's
integral, with `k = thetaModulus τ`, is not a zero of `θ_n(·|τ)`, that is, not a pole of the
Jacobian elliptic functions `sn(·|τ)`, `cn(·|τ)`, `dn(·|τ)`. -/
theorem nevilleTheta_n_mul_carlsonRF_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    nevilleTheta .n τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) ≠ 0 := by
  intro h
  refine nevilleTheta_ne_zero_of_eq_zero hτ (q := .s) (by decide) h ?_
  rw [nevilleTheta_s_mul_carlsonRF τ, h, mul_zero]

/-- **Carlson's integral inverts `sn`** (DLMF 19.25.33): for `0 < τ.im`, `k = thetaModulus τ` and
every complex `x`, `sn(x R_F(1 - x², 1 - k² x², 1)|τ) = x`. The arguments `1 - x²` and `1 - k² x²`
may lie on the cut `(-∞, 0]` of the principal powers. -/
theorem jacobiSnTau_mul_carlsonRF {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    jacobiSnTau τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) = x := by
  simp only [jacobiGlaisherTau_def]
  rw [nevilleTheta_s_mul_carlsonRF τ,
    mul_div_cancel_right₀ _ (nevilleTheta_n_mul_carlsonRF_ne_zero hτ x)]

/-! ### The values of `cn` and `dn` -/

/-- The values of `cn` and `dn` at `g(x) = x R_F(1 - x², 1 - k² x², 1)`, treated together: `qn` is
`cn` with `c = 1`, or `dn` with `c = k²`. -/
private theorem jacobiGlaisherTau_mul_carlsonRF {τ : ℂ} (hτ : 0 < τ.im) {q : JacobiLetter} {c : ℂ}
    (hq : q = .c ∧ c = 1 ∨ q = .d ∧ c = thetaModulus τ ^ 2) (x : ℂ) :
    jacobiGlaisherTau q .n τ
        (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) =
      (1 - c * x ^ 2) ^ (1 / 2 : ℂ) := by
  set k := thetaModulus τ
  set g : ℂ → ℂ := fun x ↦ x * carlsonRF (1 - x ^ 2) (1 - k ^ 2 * x ^ 2) 1
  have hn (x : ℂ) : nevilleTheta .n τ (g x) ≠ 0 := nevilleTheta_n_mul_carlsonRF_ne_zero hτ x
  have hcont (x : ℂ) : ContinuousAt (jacobiGlaisherTau q .n τ) (g x) :=
    (hasDerivAt_jacobiGlaisherTau q .n (hn x)).continuousAt
  have hsq (x : ℂ) : jacobiGlaisherTau q .n τ (g x) ^ 2 = 1 - c * x ^ 2 := by
    have hs : jacobiSnTau τ (g x) = x := jacobiSnTau_mul_carlsonRF hτ x
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linear_combination jacobiSnTau_sq_add_jacobiCnTau_sq (hn x) -
        (jacobiSnTau τ (g x) + x) * hs
    · linear_combination jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq (hn x) -
        k ^ 2 * (jacobiSnTau τ (g x) + x) * hs
  have hhalf (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [one_div]
    exact cpow_nat_inv_pow z two_ne_zero
  have hslit {x : ℂ} (hx : x ∈ carlsonSineDomain k) : 1 - c * x ^ 2 ∈ slitPlane := by
    rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simpa using hx.1
    · exact hx.2
  -- on the domain both sides are continuous square roots that agree at `0`
  have hD := (isPreconnected_carlsonSineDomain k).eq_of_sq_eq
    (f := jacobiGlaisherTau q .n τ ∘ g) (g := fun x ↦ (1 - c * x ^ 2) ^ (1 / 2 : ℂ))
    (fun x hx ↦ ((hcont x).comp
      (analyticOnNhd_mul_carlsonRF k x hx).continuousAt).continuousWithinAt)
    (fun x hx ↦ ((by fun_prop : ContinuousAt (fun x ↦ 1 - c * x ^ 2) x).cpow continuousAt_const
      (hslit hx)).continuousWithinAt)
    (fun x _ ↦ by simp only [Pi.pow_apply, Function.comp_apply, hsq, hhalf])
    (fun {x} hx h ↦ slitPlane_ne_zero (hslit hx) (by rw [← hhalf (1 - c * x ^ 2), h]; simp))
    (zero_mem_carlsonSineDomain k) (by rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [g, hτ])
  obtain ⟨y, hy, -, hyD, hgy⟩ := exists_tendsto_mul_carlsonRF (thetaModulus_sq_ne_one τ) x
  refine tendsto_nhds_unique_of_eventuallyEq ((hcont x).tendsto.comp hgy)
    (g := fun ε : ℝ ↦ (1 - c * x ^ 2 * exp (-(ε * I))) ^ (1 / 2 : ℂ)) ?_ ?_
  · simpa using tendsto_ofReal_sub_mul_exp_cpow (c := 1) (a := c * x ^ 2) (w := 1 / 2) zero_le_one
      (Or.inr (by norm_num))
  · filter_upwards [hyD] with ε hε
    rw [mul_assoc, ← hy]
    exact hD hε

/-- For `0 < τ.im`, `k = thetaModulus τ` and every complex `x`, the value of `cn(·|τ)` at
`x R_F(1 - x², 1 - k² x², 1)` is the principal square root of `1 - x²`. -/
theorem jacobiCnTau_mul_carlsonRF {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    jacobiCnTau τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) =
      (1 - x ^ 2) ^ (1 / 2 : ℂ) := by
  simpa only [one_mul] using jacobiGlaisherTau_mul_carlsonRF hτ (Or.inl ⟨rfl, rfl⟩) x

/-- For `0 < τ.im`, `k = thetaModulus τ` and every complex `x`, the value of `dn(·|τ)` at
`x R_F(1 - x², 1 - k² x², 1)` is the principal square root of `1 - k² x²`. -/
theorem jacobiDnTau_mul_carlsonRF {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    jacobiDnTau τ (x * carlsonRF (1 - x ^ 2) (1 - thetaModulus τ ^ 2 * x ^ 2) 1) =
      (1 - thetaModulus τ ^ 2 * x ^ 2) ^ (1 / 2 : ℂ) :=
  jacobiGlaisherTau_mul_carlsonRF hτ (Or.inr ⟨rfl, rfl⟩) x

end TauCeti
