/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Eulerian
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
public import TauCeti.Analysis.Calculus.EulerDeriv.OfScalars
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative

/-!
# Derivatives of the principal branch of the generalized hypergeometric function

Let `p = a.card` and `q = b.card` with `p ≤ q + 1`. The regularized function
`𝐅(𝐚; 𝐛; ·) = Complex.regularizedGeneralizedHypergeometric a b` is holomorphic on its domain
`Complex.hgDomain a b`: the cut plane `{z | 1 - z ∈ slitPlane}` when `p = q + 1`, and the whole
plane when `p ≤ q`. On this domain its derivatives are again regularized functions, for all
parameters (DLMF 16.3.1 in regularized form):

```text
dⁿ/dzⁿ 𝐅(𝐚; 𝐛; z) = (a₁)ₙ ⋯ (a_p)ₙ 𝐅(𝐚 + n; 𝐛 + n; z),
```

and the operator `ϑ + c`, `ϑ = z d/dz` (`TauCeti.shiftedEulerOp c`), raises an upper parameter and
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
Mathlib's `Complex.mul_regularizedHGFunCoeff` and `Complex.mul_regularizedHGFunCoeff_of_mem_right`,
and `Complex.mul_regularizedHGFunCoeff_cons_left`),
and extends to the domain by the identity theorem, since both sides are holomorphic there. No
parameter needs to avoid the poles of `Γ`, because the functions are regularized.

## Main definitions

* `TauCeti.shiftedEulerOp c g`: the function `z ↦ z g′(z) + c g(z)`, that is `(ϑ + c) g`.

## Main results

* `HasFPowerSeriesOnBall.shiftedEulerOp`, `HasFPowerSeriesOnBall.foldr_shiftedEulerOp`: on a
  power series
  `ϑ + c` multiplies the `n`-th coefficient by `c + n`, and `(ϑ + c₁) ⋯ (ϑ + c_k)` by
  `(c₁ + n) ⋯ (c_k + n)`.
* `Filter.EventuallyEq.foldr_shiftedEulerOp`: products of shifts depend only on the germ.
* `TauCeti.shiftedEulerOp_const_mul`, `AnalyticOnNhd.shiftedEulerOp` and their `foldr` forms: these
  operators commute with constants and preserve analyticity.
* `Complex.analyticOnNhd_regularizedGeneralizedHypergeometric`: `𝐅(𝐚; 𝐛; ·)` is holomorphic on
  its domain.
* `Complex.hasDerivAt_regularizedGeneralizedHypergeometric`: its derivative,
  `𝐅′(𝐚; 𝐛; z) = a₁ ⋯ a_p 𝐅(𝐚 + 1; 𝐛 + 1; z)`.
* `Complex.iteratedDeriv_regularizedGeneralizedHypergeometric`: DLMF 16.3.1 in regularized form.
* `TauCeti.shiftedEulerOp_regularizedGeneralizedHypergeometric_top`,
  `TauCeti.shiftedEulerOp_regularizedGeneralizedHypergeometric_bottom`: the first-order relations in
  an upper and in a lower parameter.
* `Complex.hasDerivAt_mul_cpow_mul_regularizedGeneralizedHypergeometric`,
  `Complex.iterate_cpow_mul_16_3_3`: DLMF 16.3.3 in regularized form.
* `Complex.hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric`,
  `Complex.iteratedDeriv_cpow_mul_16_3_4`: DLMF 16.3.4 in regularized form.

## References

* NIST Digital Library of Mathematical Functions, §16.3, equations 16.3.1, 16.3.3 and 16.3.4,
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
open FormalMultilinearSeries (ofScalars)
open scoped ENNReal Topology

namespace Complex

/-! ### The hypergeometric function -/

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
    rw [(regularizedGeneralizedHypergeometric_eventuallyEq hw).deriv_eq,
      deriv_regularizedHGFun (enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h hw),
      (regularizedGeneralizedHypergeometric_eventuallyEq hw).eq_of_nhds]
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

/-- A first-order relation `(ϑ + c) 𝐅(𝐚; 𝐛; ·) = d 𝐅(𝐚′; 𝐛′; ·)` on the domain, from the relation
`(n + c) cₙ = d c′ₙ` between the coefficients of Mathlib's series. -/
private theorem shiftedEulerOp_regularizedGeneralizedHypergeometric_of_coeff
    {a b a' b' : Multiset ℂ}
    (h : a.card ≤ b.card + 1) (ha : a'.card = a.card) (hb : b'.card = b.card) {c d : ℂ}
    (hcoeff : ∀ n : ℕ, (n + c) * regularizedHGFunCoeff a b n = d * regularizedHGFunCoeff a' b' n)
    {z : ℂ} (hz : z ∈ hgDomain a b) :
    TauCeti.shiftedEulerOp c (regularizedGeneralizedHypergeometric a b) z =
      d * regularizedGeneralizedHypergeometric a' b' z := by
  have h' : a'.card ≤ b'.card + 1 := by omega
  have hA := analyticOnNhd_regularizedGeneralizedHypergeometric h
  have hA' := analyticOnNhd_regularizedGeneralizedHypergeometric h'
  rw [hgDomain_congr_card ha hb] at hA'
  refine eqOn_hgDomain_of_eqOn_ball (g := fun w => d * regularizedGeneralizedHypergeometric a' b' w)
    (hA.shiftedEulerOp c) (analyticOnNhd_const.mul hA') (fun w hw => ?_) hz
  rw [mem_ball_zero_iff] at hw
  have hr := enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h hw
  have e := (regularizedGeneralizedHypergeometric_eventuallyEq
    (a := a) (b := b) hw).foldr_shiftedEulerOp [c]
  simp only [List.foldr_cons, List.foldr_nil] at e
  simp only [e.eq_of_nhds, (regularizedGeneralizedHypergeometric_eventuallyEq hw).eq_of_nhds]
  refine (((hasFPowerSeriesOnBall_regularizedHGFun (bot_le.trans_lt hr)).shiftedEulerOp
    c).hasSum_ofScalars hr).unique
    (((hasSum_regularizedHGFun_of_card_le_add_one h' hw).mul_left d).congr_fun fun n => ?_)
  linear_combination w ^ n * hcoeff n

/-- **The first-order relation in an upper parameter**: on the domain, for all parameters with at
most one more upper than lower parameter, `(ϑ + a₀) 𝐅(a₀, 𝐚; 𝐛; z) = a₀ 𝐅(a₀ + 1, 𝐚; 𝐛; z)`. -/
theorem shiftedEulerOp_regularizedGeneralizedHypergeometric_top {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : z ∈ hgDomain (a₀ ::ₘ a) b) :
    TauCeti.shiftedEulerOp a₀ (regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b) z =
      a₀ * regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a) b z := by
  exact shiftedEulerOp_regularizedGeneralizedHypergeometric_of_coeff
    (by simpa using h) (by simp) rfl
    (mul_regularizedHGFunCoeff_cons_left a₀ a b) hz

/-- **The first-order relation in a lower parameter**: on the domain, for all parameters with at
most one more upper than lower parameter, `(ϑ + b₀ - 1) 𝐅(𝐚; b₀, 𝐛; z) = 𝐅(𝐚; b₀ - 1, 𝐛; z)`. -/
theorem shiftedEulerOp_regularizedGeneralizedHypergeometric_bottom {b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 2) {z : ℂ} (hz : z ∈ hgDomain a (b₀ ::ₘ b)) :
    TauCeti.shiftedEulerOp (b₀ - 1) (regularizedGeneralizedHypergeometric a (b₀ ::ₘ b)) z =
      regularizedGeneralizedHypergeometric a ((b₀ - 1) ::ₘ b) z := by
  rw [← one_mul (regularizedGeneralizedHypergeometric a ((b₀ - 1) ::ₘ b) z)]
  refine shiftedEulerOp_regularizedGeneralizedHypergeometric_of_coeff
    (by simpa using h) rfl (by simp)
    (fun n => ?_) hz
  rw [one_mul, ← Multiset.erase_cons_head b₀ b, ← mul_regularizedHGFunCoeff_of_mem_right a n
    (Multiset.mem_cons_self b₀ b), Multiset.erase_cons_head]
  ring

/-- The first step of DLMF 16.3.3 in regularized form:
`(d/dz)(z · z^{γ − 1} 𝐅(γ, 𝐚; 𝐛; z)) = γ z^{γ − 1} 𝐅(γ + 1, 𝐚; 𝐛; z)`
on the intersection of the slit plane and the principal domain, with at most one more
upper parameter than lower parameters. -/
theorem hasDerivAt_mul_cpow_mul_regularizedGeneralizedHypergeometric {γ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain (γ ::ₘ a) b) :
    HasDerivAt (fun w => w * (w ^ (γ - 1) * regularizedGeneralizedHypergeometric (γ ::ₘ a) b w))
      (γ * z ^ (γ - 1) * regularizedGeneralizedHypergeometric ((γ + 1) ::ₘ a) b z) z := by
  have hF := hasDerivAt_regularizedGeneralizedHypergeometric (by simpa using h) hz'
  have hθ := shiftedEulerOp_regularizedGeneralizedHypergeometric_top h hz'
  rw [TauCeti.shiftedEulerOp_apply, hF.deriv] at hθ
  refine ((hasDerivAt_id z).mul (((hasDerivAt_id z).cpow_const (c := γ - 1) hz).mul
    hF)).congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination
    (γ - 1) * regularizedGeneralizedHypergeometric (γ ::ₘ a) b z *
      mul_cpow_sub_one (slitPlane_ne_zero hz) (γ - 1) + z ^ (γ - 1) * hθ

/-- **DLMF 16.3.3** in regularized form:
`(z d/dz z)ⁿ (z^{γ − 1} 𝐅(γ, 𝐚; 𝐛; z)) = (γ)ₙ z^{γ + n − 1} 𝐅(γ + n, 𝐚; 𝐛; z)`
on the intersection of the slit plane and the principal domain, with at most one more
upper parameter than lower parameters. Here `(γ)ₙ` is the rising factorial. -/
theorem iterate_cpow_mul_16_3_3 {γ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain (γ ::ₘ a) b) :
    (fun g : ℂ → ℂ => fun w => w * deriv (fun v => v * g v) w)^[n]
        (fun w => w ^ (γ - 1) * regularizedGeneralizedHypergeometric (γ ::ₘ a) b w) z =
      (ascPochhammer ℂ n).eval γ * z ^ (γ + n - 1) *
        regularizedGeneralizedHypergeometric ((γ + n) ::ₘ a) b z := by
  have ht := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => t)
    (F := fun k t => (ascPochhammer ℂ k).eval γ *
      (t ^ (γ + k - 1) * regularizedGeneralizedHypergeometric ((γ + k) ::ₘ a) b t))
    (isOpen_slitPlane.inter (isOpen_hgDomain (γ ::ₘ a) b)) (fun k _ x hx => by
      have hd : x ∈ hgDomain ((γ + k) ::ₘ a) b := by
        rw [hgDomain_congr_card (a := γ ::ₘ a) (a' := (γ + k) ::ₘ a) (b := b) (by simp) rfl]
        exact hx.2
      refine (TauCeti.weight_smul_deriv_smul_const_smul (fun t => t) _
        (hasDerivAt_mul_cpow_mul_regularizedGeneralizedHypergeometric h hx.1 hd)).trans ?_
      rw [smul_eq_mul, smul_eq_mul, ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc,
        add_sub_cancel_right, ← mul_cpow_sub_one (slitPlane_ne_zero hx.1) (γ + k)]
      ring) ⟨hz, hz'⟩
  simpa [mul_assoc] using ht

/-- The derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` on the slit plane and the domain:
`d/dz (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-2} 𝐅(𝐚; γ - 1, 𝐛; z)`, for all parameters with at most one
more upper than lower parameter. -/
theorem hasDerivAt_cpow_mul_regularizedGeneralizedHypergeometric {γ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 2) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain a (γ ::ₘ b)) :
    HasDerivAt (fun w => w ^ (γ - 1) * regularizedGeneralizedHypergeometric a (γ ::ₘ b) w)
      (z ^ (γ - 1 - 1) * regularizedGeneralizedHypergeometric a ((γ - 1) ::ₘ b) z) z := by
  have hF := hasDerivAt_regularizedGeneralizedHypergeometric (by simpa using h) hz'
  have hθ := shiftedEulerOp_regularizedGeneralizedHypergeometric_bottom h hz'
  rw [TauCeti.shiftedEulerOp_apply] at hθ
  rw [hF.deriv] at hθ
  have hq : z ^ (γ - 1) = z ^ (γ - 1 - 1) * z := by
    -- Write the exponent as a sum `(γ - 1 - 1) + 1`, so that `cpow_add` splits off `z ^ 1`.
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
      -- The derivative of the `k`-th member has exponent `γ - k - 1`; the tower states it with
      -- the cast index `γ - ↑(k + 1)` of the `(k + 1)`-st member, so align the two.
      rw [show γ - k - 1 = γ - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
  simpa using htower ⟨hz, hz'⟩

end Complex
