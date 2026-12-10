/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Derivatives of the principal branch of the generalized hypergeometric function

Let `p = a.card` and `q = b.card` with `p ≤ q + 1`. The regularized function
`𝐅(𝐚; 𝐛; ·) = Complex.regularizedGeneralizedHypergeometric a b` is holomorphic on its domain
`Complex.hgDomain a b`: the cut plane `{z | 1 - z ∈ slitPlane}` when `p = q + 1`, and the whole
plane otherwise. On this domain its derivatives are again regularized functions, for all
parameters (DLMF 16.3.1 in regularized form):

```text
dⁿ/dzⁿ 𝐅(𝐚; 𝐛; z) = (a₁)ₙ ⋯ (a_p)ₙ 𝐅(𝐚 + n; 𝐛 + n; z),
```

and the operator `ϑ + c`, `ϑ = z d/dz` (`Complex.thetaShift c`), raises an upper parameter and
lowers a lower one (Duverney (3.40)–(3.41)):

```text
(ϑ + a₀) 𝐅(a₀, 𝐚; 𝐛; z) = a₀ 𝐅(a₀ + 1, 𝐚; 𝐛; z),
(ϑ + b₀ - 1) 𝐅(𝐚; b₀, 𝐛; z) = 𝐅(𝐚; b₀ - 1, 𝐛; z).
```

The second relation gives the derivatives of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` on the slit plane
(DLMF 16.3.4 in regularized form):

```text
dⁿ/dzⁿ (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-n-1} 𝐅(𝐚; γ - n, 𝐛; z).
```

Each identity is a relation between the coefficients of Mathlib's series on the unit disk (from
Mathlib's `Complex.mul_regularizedHGFunCoeff` and `Complex.mul_regularizedHGFunCoeff_of_mem_right`),
and extends to the domain by the identity theorem, since both sides are holomorphic there. No
parameter needs to avoid the poles of `Γ`, because the functions are regularized.

## Main definitions

* `Complex.hgDomain a b`: the domain of `𝐅(𝐚; 𝐛; ·)`.
* `Complex.thetaShift c g`: the function `z ↦ z g′(z) + c g(z)`, that is `(ϑ + c) g`.

## Main results

* `Complex.analyticOnNhd_regularizedGeneralizedHypergeometric`: `𝐅(𝐚; 𝐛; ·)` is holomorphic on
  its domain.
* `Complex.hasDerivAt_regularizedGeneralizedHypergeometric`: its derivative,
  `𝐅′(𝐚; 𝐛; z) = a₁ ⋯ a_p 𝐅(𝐚 + 1; 𝐛 + 1; z)`.
* `Complex.iteratedDeriv_regularizedGeneralizedHypergeometric`: DLMF 16.3.1 in regularized form.
* `Complex.thetaShift_regularizedGeneralizedHypergeometric_top`,
  `Complex.thetaShift_regularizedGeneralizedHypergeometric_bottom`: the first-order relations in
  an upper and in a lower parameter.
* `Complex.hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric`,
  `Complex.iteratedDeriv_cpow_mul_16_3_4`: DLMF 16.3.4 in regularized form.

## References

* NIST Digital Library of Mathematical Functions, §16.3, equations 16.3.1 and 16.3.4,
  <https://dlmf.nist.gov/16.3>.
* D. Duverney, *An Introduction to Hypergeometric Functions*, Birkhäuser, 2024, Theorem 3.5,
  p. 74, and (3.40)–(3.41), p. 81.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/GeneralizedHypergeometric/Derivatives.lean`, whose formal proofs of DLMF 16.3.1 and 16.3.4
  these proofs follow in outline: the identity on the unit disk, extended by the identity theorem.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Complex

/-- The domain of `𝐅(𝐚; 𝐛; ·)`: the cut plane `{z | 1 - z ∈ slitPlane}` when there is exactly one
more upper than lower parameter, and the whole plane otherwise. -/
def hgDomain (a b : Multiset ℂ) : Set ℂ :=
  {z | a.card = b.card + 1 → 1 - z ∈ slitPlane}

/-- The defining formula of `Complex.hgDomain`. -/
theorem hgDomain_def (a b : Multiset ℂ) :
    hgDomain a b = {z | a.card = b.card + 1 → 1 - z ∈ slitPlane} :=
  (rfl)

/-- The operator `ϑ + c`, `ϑ = z d/dz`: the function `z ↦ z g′(z) + c g(z)`. -/
def thetaShift (c : ℂ) (g : ℂ → ℂ) : ℂ → ℂ := fun z => z * deriv g z + c * g z

/-- The defining formula of `Complex.thetaShift`. -/
theorem thetaShift_def (c : ℂ) (g : ℂ → ℂ) :
    thetaShift c g = fun z => z * deriv g z + c * g z :=
  (rfl)

/-- For exactly one more upper than lower parameter, the domain of `𝐅(𝐚; 𝐛; ·)` is the cut
plane. -/
theorem hgDomain_of_card_eq {a b : Multiset ℂ} (h : a.card = b.card + 1) :
    hgDomain a b = {z | 1 - z ∈ slitPlane} := by
  simp [hgDomain, h]

/-- Unless there is exactly one more upper than lower parameter, the domain of `𝐅(𝐚; 𝐛; ·)` is
the whole plane. -/
theorem hgDomain_of_card_ne {a b : Multiset ℂ} (h : a.card ≠ b.card + 1) : hgDomain a b = univ := by
  simp [hgDomain, h]

/-- The domain of `𝐅(𝐚; 𝐛; ·)` depends only on the numbers of parameters. -/
theorem hgDomain_congr_card {a b a' b' : Multiset ℂ} (ha : a'.card = a.card)
    (hb : b'.card = b.card) : hgDomain a' b' = hgDomain a b := by
  simp only [hgDomain, ha, hb]

/-- The domain of `𝐅(𝐚; 𝐛; ·)` is open. -/
theorem isOpen_hgDomain (a b : Multiset ℂ) : IsOpen (hgDomain a b) := by
  by_cases h : a.card = b.card + 1
  · rw [hgDomain_of_card_eq h]
    exact isOpen_setOf_one_sub_mem_slitPlane
  · rw [hgDomain_of_card_ne h]
    exact isOpen_univ

/-- The open unit disk lies in the domain of `𝐅(𝐚; 𝐛; ·)`. -/
theorem ball_subset_hgDomain (a b : Multiset ℂ) : Metric.ball 0 1 ⊆ hgDomain a b :=
  fun _ hz _ => one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1 hz)

/-- When there is at most one more upper than lower parameter, `𝐅(𝐚; 𝐛; ·)` is holomorphic on
its domain. -/
theorem analyticOnNhd_regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) :
    AnalyticOnNhd ℂ (regularizedGeneralizedHypergeometric a b) (hgDomain a b) := by
  rcases h.lt_or_eq with h | h
  · rw [hgDomain_of_card_ne h.ne, funext (regularizedGeneralizedHypergeometric_of_card_ne h.ne)]
    exact analyticOnNhd_regularizedHGFun_of_card_le (Nat.lt_succ_iff.mp h)
  · rw [hgDomain_of_card_eq h]
    exact (isPrincipalContinuation_regularizedGeneralizedHypergeometric h.le).differentiableOn
      |>.analyticOnNhd isOpen_setOf_one_sub_mem_slitPlane

/-- Two functions holomorphic on the domain of `𝐅(𝐚; 𝐛; ·)` that agree on the unit disk agree on
the domain: the domain is connected. -/
private theorem eqOn_hgDomain_of_eqOn_ball {a b : Multiset ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (hgDomain a b)) (hg : AnalyticOnNhd ℂ g (hgDomain a b))
    (h : EqOn f g (Metric.ball 0 1)) : EqOn f g (hgDomain a b) := by
  by_cases hc : a.card = b.card + 1
  · rw [hgDomain_of_card_eq hc] at hf hg ⊢
    exact eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball hf hg h
  · rw [hgDomain_of_card_ne hc] at hf hg ⊢
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ 0)
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) h)

/-- Near a point of the open unit disk, `𝐅(𝐚; 𝐛; ·)` is Mathlib's series. -/
private theorem regularizedGeneralizedHypergeometric_eventuallyEq {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGeneralizedHypergeometric a b =ᶠ[𝓝 z] regularizedHGFun a b :=
  eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
    (isPrincipalContinuation_regularizedGeneralizedHypergeometric h).eqOn_ball

/-- **The derivative of `𝐅(𝐚; 𝐛; ·)`** on its domain, for all parameters with at most one more
upper than lower parameter: `𝐅′(𝐚; 𝐛; z) = a₁ ⋯ a_p 𝐅(𝐚 + 1; 𝐛 + 1; z)`. -/
theorem hasDerivAt_regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : z ∈ hgDomain a b) :
    HasDerivAt (regularizedGeneralizedHypergeometric a b)
      (a.prod * regularizedGeneralizedHypergeometric (a.map (· + 1)) (b.map (· + 1)) z) z := by
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric h
  have h' : (a.map (· + 1)).card ≤ (b.map (· + 1)).card + 1 := by simpa using h
  have hA' := analyticOnNhd_regularizedGeneralizedHypergeometric h'
  rw [hgDomain_congr_card (Multiset.card_map _ _) (Multiset.card_map _ _)] at hA'
  have heq : EqOn (deriv (regularizedGeneralizedHypergeometric a b))
      (fun w => a.prod * regularizedGeneralizedHypergeometric (a.map (· + 1)) (b.map (· + 1)) w)
      (hgDomain a b) := by
    refine eqOn_hgDomain_of_eqOn_ball hA.deriv (analyticOnNhd_const.mul hA') fun w hw => ?_
    rw [mem_ball_zero_iff] at hw
    have hw' : ‖w‖ₑ < (regularizedHGFunSeries a b).radius :=
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hw : ‖w‖ₑ < 1).trans_le
        (radius_regularizedHGFunSeries_ge_one_of_card_le_add_one h)
    rw [(regularizedGeneralizedHypergeometric_eventuallyEq h hw).deriv_eq,
      deriv_regularizedHGFun hw',
      (regularizedGeneralizedHypergeometric_eventuallyEq h' hw).eq_of_nhds]
  exact (hA z hz).differentiableAt.hasDerivAt.congr_deriv (heq hz)

/-- **DLMF 16.3.1** in regularized form: on the domain of `𝐅(𝐚; 𝐛; ·)`, for all parameters with
at most one more upper than lower parameter,
`dⁿ/dzⁿ 𝐅(𝐚; 𝐛; z) = (a₁)ₙ ⋯ (a_p)ₙ 𝐅(𝐚 + n; 𝐛 + n; z)`. -/
theorem iteratedDeriv_regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) (n : ℕ) {z : ℂ} (hz : z ∈ hgDomain a b) :
    iteratedDeriv n (regularizedGeneralizedHypergeometric a b) z =
      (a.map fun x => (ascPochhammer ℂ n).eval x).prod *
        regularizedGeneralizedHypergeometric (a.map (· + n)) (b.map (· + n)) z := by
  -- `(x)ₖ (x + k) = (x)ₖ₊₁`, and shifting by `k` and then by `1` is shifting by `k + 1`.
  have hshift (s : Multiset ℂ) (k : ℕ) :
      (s.map (· + (k : ℂ))).map (· + 1) = s.map (· + ((k + 1 : ℕ) : ℂ)) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have htower := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n) (isOpen_hgDomain a b)
    (F := fun k w => (a.map fun x => (ascPochhammer ℂ k).eval x).prod *
      regularizedGeneralizedHypergeometric (a.map (· + k)) (b.map (· + k)) w)
    fun k _ w hw => by
      have hk : (a.map (· + (k : ℂ))).card ≤ (b.map (· + (k : ℂ))).card + 1 := by simpa using h
      refine ((hasDerivAt_regularizedGeneralizedHypergeometric hk ?_).const_mul _).congr_deriv ?_
      · rwa [hgDomain_congr_card (Multiset.card_map _ _) (Multiset.card_map _ _)]
      rw [hshift, hshift, ← mul_assoc, ← Multiset.prod_map_mul]
      simp only [ascPochhammer_succ_eval]
  simpa using htower hz

/-- On the open unit disk, `z 𝐅′(z)` is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are the
coefficients of Mathlib's series. -/
private theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  have h' : (a.map (· + 1)).card ≤ (b.map (· + 1)).card + 1 := by simpa using h
  have hz' : ‖z‖ₑ < (regularizedHGFunSeries a b).radius :=
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz : ‖z‖ₑ < 1).trans_le
      (radius_regularizedHGFunSeries_ge_one_of_card_le_add_one h)
  rw [deriv_regularizedHGFun hz']
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
  rw [← mul_assoc]
  refine ((hasSum_regularizedHGFun_of_card_le_add_one h' hz).mul_left (z * a.prod)).congr_fun
    fun n => ?_
  push_cast
  linear_combination z ^ (n + 1) * mul_regularizedHGFunCoeff (a := a) (b := b) n

/-- A first-order relation `(ϑ + c) 𝐅(𝐚; 𝐛; ·) = d 𝐅(𝐚′; 𝐛′; ·)` on the domain, from the relation
`(n + c) cₙ = d c′ₙ` between the coefficients of Mathlib's series. -/
private theorem thetaShift_regularizedGeneralizedHypergeometric_of_coeff {a b a' b' : Multiset ℂ}
    (h : a.card ≤ b.card + 1) (ha : a'.card = a.card) (hb : b'.card = b.card) {c d : ℂ}
    (hcoeff : ∀ n : ℕ, (n + c) * regularizedHGFunCoeff a b n = d * regularizedHGFunCoeff a' b' n)
    {z : ℂ} (hz : z ∈ hgDomain a b) :
    thetaShift c (regularizedGeneralizedHypergeometric a b) z =
      d * regularizedGeneralizedHypergeometric a' b' z := by
  have h' : a'.card ≤ b'.card + 1 := by omega
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric h
  have hA' := analyticOnNhd_regularizedGeneralizedHypergeometric h'
  rw [hgDomain_congr_card ha hb] at hA'
  refine eqOn_hgDomain_of_eqOn_ball (g := fun w => d * regularizedGeneralizedHypergeometric a' b' w)
    ((analyticOnNhd_id.mul hA.deriv).add (analyticOnNhd_const.mul hA))
    (analyticOnNhd_const.mul hA') (fun w hw => ?_) hz
  rw [mem_ball_zero_iff] at hw
  have e := regularizedGeneralizedHypergeometric_eventuallyEq h hw
  simp only [Pi.add_apply]
  rw [e.deriv_eq, e.eq_of_nhds,
    (regularizedGeneralizedHypergeometric_eventuallyEq h' hw).eq_of_nhds]
  refine ((hasSum_mul_deriv_regularizedHGFun h hw).add
    ((hasSum_regularizedHGFun_of_card_le_add_one h hw).mul_left c)).unique
    (((hasSum_regularizedHGFun_of_card_le_add_one h' hw).mul_left d).congr_fun fun n => ?_)
  linear_combination w ^ n * hcoeff n

/-- **The first-order relation in an upper parameter**: on the domain, for all parameters with at
most one more upper than lower parameter, `(ϑ + a₀) 𝐅(a₀, 𝐚; 𝐛; z) = a₀ 𝐅(a₀ + 1, 𝐚; 𝐛; z)`. -/
theorem thetaShift_regularizedGeneralizedHypergeometric_top {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : z ∈ hgDomain (a₀ ::ₘ a) b) :
    thetaShift a₀ (regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b) z =
      a₀ * regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a) b z := by
  refine thetaShift_regularizedGeneralizedHypergeometric_of_coeff (by simpa using h) (by simp) rfl
    (fun n => ?_) hz
  -- `(n + a₀) (a₀)ₙ = a₀ (a₀ + 1)ₙ`, both being `(a₀)ₙ₊₁`.
  have hpoch : (n + a₀) * (ascPochhammer ℂ n).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
    have h₁ := ascPochhammer_succ_eval n a₀
    have h₂ : (ascPochhammer ℂ (n + 1)).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    linear_combination h₂ - h₁
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * hpoch

/-- **The first-order relation in a lower parameter**: on the domain, for all parameters with at
most one more upper than lower parameter, `(ϑ + b₀ - 1) 𝐅(𝐚; b₀, 𝐛; z) = 𝐅(𝐚; b₀ - 1, 𝐛; z)`. -/
theorem thetaShift_regularizedGeneralizedHypergeometric_bottom {b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 2) {z : ℂ} (hz : z ∈ hgDomain a (b₀ ::ₘ b)) :
    thetaShift (b₀ - 1) (regularizedGeneralizedHypergeometric a (b₀ ::ₘ b)) z =
      regularizedGeneralizedHypergeometric a ((b₀ - 1) ::ₘ b) z := by
  rw [← one_mul (regularizedGeneralizedHypergeometric a ((b₀ - 1) ::ₘ b) z)]
  refine thetaShift_regularizedGeneralizedHypergeometric_of_coeff (by simpa using h) rfl (by simp)
    (fun n => ?_) hz
  rw [one_mul, ← Multiset.erase_cons_head b₀ b, ← mul_regularizedHGFunCoeff_of_mem_right a n
    (Multiset.mem_cons_self b₀ b), Multiset.erase_cons_head]
  ring

/-- The derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` on the slit plane and the domain:
`d/dz (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-2} 𝐅(𝐚; γ - 1, 𝐛; z)`, for all parameters with at most one
more upper than lower parameter. -/
theorem hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric {γ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 2) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain a (γ ::ₘ b)) :
    HasDerivAt (fun w => w ^ (γ - 1) * regularizedGeneralizedHypergeometric a (γ ::ₘ b) w)
      (z ^ (γ - 1 - 1) * regularizedGeneralizedHypergeometric a ((γ - 1) ::ₘ b) z) z := by
  have hF := hasDerivAt_regularizedGeneralizedHypergeometric (by simpa using h) hz'
  have hθ := thetaShift_regularizedGeneralizedHypergeometric_bottom h hz'
  simp only [thetaShift_def] at hθ
  rw [hF.deriv] at hθ
  have hq : z ^ (γ - 1) = z ^ (γ - 1 - 1) * z := by
    conv_lhs => rw [show γ - 1 = γ - 1 - 1 + 1 by ring]
    rw [cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]
  refine (((hasDerivAt_id z).cpow_const hz).mul hF).congr_deriv ?_
  rw [id, hq, ← hθ]
  ring

/-- **DLMF 16.3.4** in regularized form: on the slit plane and the domain, for all parameters with
at most one more upper than lower parameter,
`dⁿ/dzⁿ (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-n-1} 𝐅(𝐚; γ - n, 𝐛; z)`. -/
theorem iteratedDeriv_cpow_mul_16_3_4 {γ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card + 2)
    (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain a (γ ::ₘ b)) :
    iteratedDeriv n (fun w => w ^ (γ - 1) * regularizedGeneralizedHypergeometric a (γ ::ₘ b) w) z =
      z ^ (γ - n - 1) * regularizedGeneralizedHypergeometric a ((γ - n) ::ₘ b) z := by
  have htower := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (isOpen_slitPlane.inter (isOpen_hgDomain a (γ ::ₘ b)))
    (F := fun k w => w ^ (γ - k - 1) * regularizedGeneralizedHypergeometric a ((γ - k) ::ₘ b) w)
    fun k _ w hw => by
      refine (hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric h hw.1 ?_).congr_deriv ?_
      · rw [hgDomain_congr_card (b' := (γ - k) ::ₘ b) (a := a) (b := γ ::ₘ b) rfl (by simp)]
        exact hw.2
      rw [show γ - k - 1 = γ - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  simpa using htower ⟨hz, hz'⟩

end Complex
