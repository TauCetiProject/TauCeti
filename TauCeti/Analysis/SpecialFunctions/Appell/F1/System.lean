/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.Appell.Derivative

/-!
# The differential system of the Appell function `F₁`

For all complex parameters, the principal branch `F = 𝐅₁(α; β, β′; γ; ·, ·)` of the regularized
Appell function satisfies on `Complex.appellDomain1 = {1 - x ∈ slitPlane, 1 - y ∈ slitPlane}` the
three second-order partial differential equations

```text
x(1 − x) ∂ₓ²F + y(1 − x) ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0,
y(1 − y) ∂ᵧ²F + x(1 − y) ∂ₓ∂ᵧF + (γ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0,
(x − y) ∂ₓ∂ᵧF − β′ ∂ₓF + β ∂ᵧF = 0.
```

The first two are DLMF 16.14.1. The third does not follow from them for all parameters
(Matsumoto, Remark 3.5.5(1)). Off `appellDomain1` the principal branch is `0` by convention, and
all the derivatives in the equations are `0` there too. So the theorems below need no hypothesis
on `(x, y)`, but they have content on `appellDomain1` only. The equations are linear and
homogeneous, so they hold for the classical `F₁ = Γ(γ) 𝐅₁` as well.

With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, the first and the third equation read
`(γ + ϑₓ + ϑᵧ) ∂ₓF = (β + ϑₓ)(α + ϑₓ + ϑᵧ) F` and `(β + ϑₓ) ∂ᵧF = (β′ + ϑᵧ) ∂ₓF`. On the bidisc
`max(‖x‖, ‖y‖) < 1` both sides are double power series, and the equality of their coefficients is
`Complex.appellF1Coeff_recurrence_left` and `Complex.appellF1Coeff_recurrence_mixed`. The left
sides of the equations are analytic on `appellDomain1`, so the equations extend to it by the
identity theorem. The second equation is the first one with the variables exchanged.

## Main results

* `Complex.deriv_deriv_regularizedAppellF1_comm`: `∂ₓ∂ᵧ𝐅₁ = ∂ᵧ∂ₓ𝐅₁`.
* `Complex.regularizedAppellF1_pde_fst`, `Complex.regularizedAppellF1_pde_snd`,
  `Complex.regularizedAppellF1_pde_mixed`: the system of `𝐅₁`.
* `Complex.appellF1_pde_fst`, `Complex.appellF1_pde_snd`, `Complex.appellF1_pde_mixed`: the system
  of the classical `F₁`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.1, <https://dlmf.nist.gov/16.14.E1>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Def. 3.5.1, Table 3.1 and Remark 3.5.5, pp. 85–87.
* K. Iwasaki, H. Kimura, S. Shimomura and M. Yoshida, *From Gauss to Painlevé: A Modern Theory of
  Special Functions*, Vieweg, 1991, Prop. 9.1.2 and Cor. 9.1.3, pp. 247–249.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
  `DLMF/GeneralizedHypergeometric/Appell/Series.lean` (`DLMF.Hypergeometric.appellF1_pde`), whose
  route from the coefficient recurrence to the equations on the bidisc is followed here; there the
  first two equations are proved for the classical series with a regular lower parameter.
-/

public section

open Filter Topology

namespace Complex

/-! ### The function and its partial derivatives on the principal domain -/

private theorem analyticOnNhd_regularizedAppellF1 (a b b' c : ℂ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedAppellF1 a b b' c p.1 p.2) appellDomain1 :=
  (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd

/-- The complement of `appellDomain1` has no isolated point on a horizontal line: a point off the
principal domain is a limit of other such points with the same `y`. -/
private theorem frequently_notMem_appellDomain1 {x y : ℂ} (h : (x, y) ∉ appellDomain1) :
    ∃ᶠ s in 𝓝[≠] x, (s, y) ∉ appellDomain1 := by
  have hlim : Tendsto (fun r : ℝ => x + r) (𝓝[>] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun r : ℝ => x + (r : ℂ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (Set.mem_Ioi.1 hr).ne'
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr h'
  refine h (mem_appellDomain1.2 ⟨?_, (mem_appellDomain1.1 h').2⟩)
  have h₁ := (mem_appellDomain1.1 h').1
  rw [mem_slitPlane_iff] at h₁ ⊢
  simp only [sub_re, one_re, add_re, ofReal_re, sub_im, one_im, add_im, ofReal_im,
    add_zero] at h₁ ⊢
  exact h₁.imp_left fun h₂ => by linarith [Set.mem_Ioi.1 hr]

/-- If `G` is `0` off `appellDomain1`, so is `∂ₓG`. -/
private theorem deriv_fst_eq_zero_of_notMem {G : ℂ → ℂ → ℂ}
    (hG : ∀ s t, (s, t) ∉ appellDomain1 → G s t = 0) (s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun s' => G s' t) s = 0 :=
  deriv_zero_of_frequently_const
    ((frequently_notMem_appellDomain1 h).mono fun s' h' => hG s' t h')

/-- If `G` is `0` off `appellDomain1`, so is `∂ᵧG`. -/
private theorem deriv_snd_eq_zero_of_notMem {G : ℂ → ℂ → ℂ}
    (hG : ∀ s t, (s, t) ∉ appellDomain1 → G s t = 0) (s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun t' => G s t') t = 0 :=
  deriv_fst_eq_zero_of_notMem (G := fun t' s' => G s' t')
    (fun _ _ h' => hG _ _ fun h₁ => h' (mem_appellDomain1_swap h₁)) t s
    fun h₁ => h (mem_appellDomain1_swap h₁)

/-- Off `appellDomain1`, `∂ₓ𝐅₁ = 0`. -/
private theorem deriv_left_eq_zero_of_notMem (a b b' c s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun s' => regularizedAppellF1 a b b' c s' t) s = 0 :=
  deriv_fst_eq_zero_of_notMem (fun _ _ => regularizedAppellF1_of_notMem_appellDomain1) s t h

/-- Off `appellDomain1`, `∂ᵧ𝐅₁ = 0`. -/
private theorem deriv_right_eq_zero_of_notMem (a b b' c s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun t' => regularizedAppellF1 a b b' c s t') t = 0 :=
  deriv_snd_eq_zero_of_notMem (fun _ _ => regularizedAppellF1_of_notMem_appellDomain1) s t h

/-- The mixed second derivatives of the principal branch agree: `∂ₓ∂ᵧ𝐅₁ = ∂ᵧ∂ₓ𝐅₁`, for all
parameters and all `x` and `y`. Off `appellDomain1` both are `0`, because `𝐅₁` is `0` there by
convention. -/
theorem deriv_deriv_regularizedAppellF1_comm (a b b' c x y : ℂ) :
    deriv (fun s => deriv (fun t => regularizedAppellF1 a b b' c s t) y) x =
      deriv (fun t => deriv (fun s => regularizedAppellF1 a b b' c s t) x) y := by
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · rw [deriv_fst_eq_zero_of_notMem (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_snd_eq_zero_of_notMem (deriv_left_eq_zero_of_notMem a b b' c) x y h]
  simpa only [fderiv_apply_one_eq_deriv] using TauCeti.fderiv_fderiv_slice_apply_comm
    (analyticOnNhd_regularizedAppellF1 a b b' c _ h).contDiffAt 1 1

/-- An analytic function on `appellDomain1` that vanishes on the bidisc vanishes. -/
private theorem eq_zero_of_eqOn_appellBidisc {P : ℂ × ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P appellDomain1) (h₀ : ∀ p ∈ appellBidisc, P p = 0) {p : ℂ × ℂ}
    (hp : p ∈ appellDomain1) : P p = 0 :=
  hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_appellDomain1.isPreconnected
    zero_mem_appellDomain1
    (eventually_of_mem (isOpen_appellBidisc.mem_nhds (by simp)) h₀) hp

/-! ### The power series on the bidisc -/

/-- `∂ₓ𝐅₁ = ∑ (m + 1) c_{m+1,n} xᵐ yⁿ` on the bidisc. -/
private theorem deriv_left_eq_tsum (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    deriv (fun s => regularizedAppellF1 a b b' c s y) x = ∑' p : ℕ × ℕ,
      ((p.1 + 1) * appellF1Coeff a b b' c (p.1 + 1) p.2) * x ^ p.1 * y ^ p.2 := by
  have hev : (fun s => regularizedAppellF1 a b b' c s y) =ᶠ[𝓝 x]
      fun s => regularizedAppellF1Series a b b' c s y := by
    filter_upwards [(isOpen_appellBidisc.preimage
      (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds h] with s hs
    exact regularizedAppellF1_eq_series a b b' c hs
  rw [hev.deriv_eq, deriv_regularizedAppellF1Series_left a b b' c h, regularizedAppellF1Series_def,
    ← tsum_mul_left]
  simp only [add_one_mul_appellF1Coeff_add_one_left, mul_assoc]

/-- `∂ᵧ𝐅₁ = ∑ (n + 1) c_{m,n+1} xᵐ yⁿ` on the bidisc. -/
private theorem deriv_right_eq_tsum (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    deriv (fun t => regularizedAppellF1 a b b' c x t) y = ∑' p : ℕ × ℕ,
      ((p.2 + 1) * appellF1Coeff a b b' c p.1 (p.2 + 1)) * x ^ p.1 * y ^ p.2 := by
  simp_rw [regularizedAppellF1_swap a b b' c x]
  rw [deriv_left_eq_tsum a b' b c (mem_appellBidisc_swap h), tsum_mul_pow_mul_pow_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, appellF1Coeff_swap a b' b c]

/-- The series of `∂ₓ𝐅₁` converges absolutely on the bidisc. -/
private theorem summable_norm_deriv_left (a b b' c : ℂ) : ∀ q ∈ appellBidisc,
    Summable fun p : ℕ × ℕ =>
      ‖((p.1 + 1) * appellF1Coeff a b b' c (p.1 + 1) p.2) * q.1 ^ p.1 * q.2 ^ p.2‖ :=
  summable_norm_of_eq_affine_mul isOpen_appellBidisc
    (fun _ hq => summable_norm_appellF1Coeff (a + 1) (b + 1) b' (c + 1) hq)
    (α := a * b) (β := 0) (γ := 0) fun p => by
      rw [add_one_mul_appellF1Coeff_add_one_left]; ring

/-- The series of `∂ᵧ𝐅₁` converges absolutely on the bidisc. -/
private theorem summable_norm_deriv_right (a b b' c : ℂ) : ∀ q ∈ appellBidisc,
    Summable fun p : ℕ × ℕ =>
      ‖((p.2 + 1) * appellF1Coeff a b b' c p.1 (p.2 + 1)) * q.1 ^ p.1 * q.2 ^ p.2‖ :=
  summable_norm_of_eq_affine_mul isOpen_appellBidisc
    (fun _ hq => summable_norm_appellF1Coeff (a + 1) b (b' + 1) (c + 1) hq)
    (α := a * b') (β := 0) (γ := 0) fun p => by
      rw [add_one_mul_appellF1Coeff_add_one_right]; ring

/-- The first equation of the system of `𝐅₁` in the factored form
`(γ + ϑₓ + ϑᵧ) ∂ₓF = (β + ϑₓ) L` with `L = (α + ϑₓ + ϑᵧ) F`. On the bidisc it is a recurrence of the
coefficients; it extends to `appellDomain1` by the identity theorem, and off `appellDomain1` every
term is `0`. -/
private theorem regularizedAppellF1_euler_fst (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    let L : ℂ → ℂ → ℂ := fun s t =>
      a * F s t + s * deriv (fun s' => F s' t) s + t * deriv (fun t' => F s t') t
    c * deriv (fun s => F s y) x + x * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * deriv (fun t => deriv (fun s => F s t) x) y =
      b * L x y + x * deriv (fun s => L s y) x := by
  intro F L
  have hL₀ (s t : ℂ) (h : (s, t) ∉ appellDomain1) : L s t = 0 := by
    simp only [L, F, regularizedAppellF1_of_notMem_appellDomain1 h,
      deriv_left_eq_zero_of_notMem a b b' c s t h, deriv_right_eq_zero_of_notMem a b b' c s t h,
      mul_zero, add_zero]
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · simp only [F, deriv_left_eq_zero_of_notMem a b b' c x y h,
      deriv_fst_eq_zero_of_notMem (deriv_left_eq_zero_of_notMem a b b' c) x y h,
      deriv_snd_eq_zero_of_notMem (deriv_left_eq_zero_of_notMem a b b' c) x y h, hL₀ x y h,
      deriv_fst_eq_zero_of_notMem hL₀ x y h, mul_zero, add_zero]
  have hF := analyticOnNhd_regularizedAppellF1 a b b' c
  rw [← sub_eq_zero]
  refine eq_zero_of_eqOn_appellBidisc (P := fun p =>
    c * deriv (fun s => F s p.2) p.1 + p.1 * deriv (fun s => deriv (fun s' => F s' p.2) s) p.1 +
      p.2 * deriv (fun t => deriv (fun s => F s t) p.1) p.2 -
      (b * L p.1 p.2 + p.1 * deriv (fun s => L s p.2) p.1)) (fun p hp => ?_) ?_ h
  · have h₁ : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p := analyticAt_snd
    have h₀ := hF p hp
    have hx := h₀.deriv_fst
    have hy := h₀.deriv_snd
    have hxx := hx.deriv_fst
    have hxy := hx.deriv_snd
    have hL : AnalyticAt ℂ (fun q : ℂ × ℂ => L q.1 q.2) p := by
      simp only [L]
      fun_prop
    have hLx := hL.deriv_fst
    fun_prop
  rintro ⟨x, y⟩ h
  dsimp only
  rw [sub_eq_zero]
  have hD := isOpen_appellBidisc
  have hc : ∀ q ∈ appellBidisc, _ := fun _ hq => summable_norm_appellF1Coeff a b b' c hq
  have hF : ∀ q ∈ appellBidisc, F q.1 q.2 = _ := fun q hq =>
    (regularizedAppellF1_eq_series a b b' c hq).trans (regularizedAppellF1Series_def ..)
  have hL : ∀ q ∈ appellBidisc, L q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L]; ring) (eq_tsum_of_eq_affine_mul hD hc hF
      (α := a) (β := 1) (γ := 1) (fun _ => rfl) hq))
  have hcL := summable_norm_of_eq_affine_mul hD hc (α := a) (β := 1) (γ := 1) (fun _ => rfl)
  have h₁ := eq_tsum_of_eq_affine_mul hD (summable_norm_deriv_left a b b' c)
    (f := fun s t => deriv (fun s' => F s' t) s) (fun _ hq => deriv_left_eq_tsum a b b' c hq)
    (α := c) (β := 1) (γ := 1) (fun _ => rfl) h
  have h₂ := eq_tsum_of_eq_affine_mul hD hcL hL (α := b) (β := 1) (γ := 0) (fun _ => rfl) h
  simp only [one_mul, zero_mul, add_zero] at h₁ h₂
  rw [h₁, h₂]
  refine tsum_congr fun p => ?_
  linear_combination x ^ p.1 * y ^ p.2 * appellF1Coeff_recurrence_left a b b' c p.1 p.2

/-! ### The system -/

/-- The first equation of the system of `𝐅₁` (DLMF 16.14.1), for all parameters:
`x(1 − x) ∂ₓ²F + y(1 − x) ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0`.
Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_fst (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * (1 - x) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  intro F
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · simp only [F, deriv_fst_eq_zero_of_notMem (deriv_left_eq_zero_of_notMem a b b' c) x y h,
      deriv_fst_eq_zero_of_notMem (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_left_eq_zero_of_notMem a b b' c x y h, deriv_right_eq_zero_of_notMem a b b' c x y h,
      regularizedAppellF1_of_notMem_appellDomain1 h, mul_zero, sub_zero, add_zero]
  have hF := analyticOnNhd_regularizedAppellF1 a b b' c
  have hFx := (hF _ h).deriv_fst
  have hx : HasDerivAt (fun s => F s y) _ x := (hF _ h).curry_left.differentiableAt.hasDerivAt
  have hxx := hFx.curry_left.differentiableAt.hasDerivAt
  have hyx := (hF _ h).deriv_snd.curry_left.differentiableAt.hasDerivAt
  have hLx := ((hx.const_mul a).fun_add ((hasDerivAt_id' x).fun_mul hxx)).fun_add
    (hyx.const_mul y)
  have key := regularizedAppellF1_euler_fst a b b' c x y
  dsimp only at key hLx ⊢
  rw [hLx.deriv, ← deriv_deriv_regularizedAppellF1_comm a b b' c x y] at key
  linear_combination key

/-- The second equation of the system of `𝐅₁` (DLMF 16.14.1), for all parameters:
`y(1 − y) ∂ᵧ²F + x(1 − y) ∂ₓ∂ᵧF + (γ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0`.
Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_snd (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * (1 - y) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  intro _
  have key := regularizedAppellF1_pde_fst a b' b c y x
  simp only [regularizedAppellF1_swap a b' b c] at key
  rwa [← deriv_deriv_regularizedAppellF1_comm a b b' c x y] at key

/-- The third equation of the system of `𝐅₁`, for all parameters:
`(x − y) ∂ₓ∂ᵧF − β′ ∂ₓF + β ∂ᵧF = 0`. Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_mixed (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    (x - y) * deriv (fun s => deriv (fun t => F s t) y) x - b' * deriv (fun s => F s y) x +
        b * deriv (fun t => F x t) y = 0 := by
  intro F
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · simp only [F, deriv_fst_eq_zero_of_notMem (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_left_eq_zero_of_notMem a b b' c x y h, deriv_right_eq_zero_of_notMem a b b' c x y h,
      mul_zero, sub_zero, add_zero]
  have hF := analyticOnNhd_regularizedAppellF1 a b b' c
  refine eq_zero_of_eqOn_appellBidisc (P := fun p =>
    (p.1 - p.2) * deriv (fun s => deriv (fun t => F s t) p.2) p.1 -
      b' * deriv (fun s => F s p.2) p.1 + b * deriv (fun t => F p.1 t) p.2) (fun p hp => ?_) ?_ h
  · have h₁ : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p := analyticAt_snd
    have hx := (hF p hp).deriv_fst
    have hy := (hF p hp).deriv_snd
    have hyx := hy.deriv_fst
    fun_prop
  · rintro ⟨x, y⟩ hp
    -- `(β + ϑₓ) ∂ᵧF = (β′ + ϑᵧ) ∂ₓF`, compared coefficient by coefficient
    have h₁ := eq_tsum_of_eq_affine_mul isOpen_appellBidisc (summable_norm_deriv_right a b b' c)
      (f := fun s t => deriv (fun t' => F s t') t) (fun _ hq => deriv_right_eq_tsum a b b' c hq)
      (α := b) (β := 1) (γ := 0) (fun _ => rfl) hp
    have h₂ := eq_tsum_of_eq_affine_mul isOpen_appellBidisc (summable_norm_deriv_left a b b' c)
      (f := fun s t => deriv (fun s' => F s' t) s) (fun _ hq => deriv_left_eq_tsum a b b' c hq)
      (α := b') (β := 0) (γ := 1) (fun _ => rfl) hp
    have key := h₁.trans (Eq.trans (tsum_congr fun p => by
      linear_combination x ^ p.1 * y ^ p.2 * appellF1Coeff_recurrence_mixed a b b' c p.1 p.2)
      h₂.symm)
    dsimp only at key ⊢
    rw [← deriv_deriv_regularizedAppellF1_comm a b b' c x y] at key
    linear_combination key

/-! ### The classical `F₁` -/

/-- The first equation of the system of the classical `F₁` (DLMF 16.14.1). It is trivial off
`appellDomain1` and for `γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_fst (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * (1 - x) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_fst a b b' c x y

/-- The second equation of the system of the classical `F₁` (DLMF 16.14.1). It is trivial off
`appellDomain1` and for `γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_snd (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * (1 - y) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_snd a b b' c x y

/-- The third equation of the system of the classical `F₁`:
`(x − y) ∂ₓ∂ᵧF₁ − β′ ∂ₓF₁ + β ∂ᵧF₁ = 0`. It is trivial off `appellDomain1` and for
`γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_mixed (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    (x - y) * deriv (fun s => deriv (fun t => F s t) y) x - b' * deriv (fun s => F s y) x +
        b * deriv (fun t => F x t) y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_mixed a b b' c x y

end Complex
