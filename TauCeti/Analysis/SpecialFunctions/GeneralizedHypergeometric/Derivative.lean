/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Eulerian
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import Mathlib.Topology.Algebra.Order.Floor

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

and the operator `ϑ + c`, `ϑ = z d/dz` (`Complex.thetaShift c`), raises an upper parameter and
lowers a lower one (Duverney (3.40)–(3.41)):

```text
(ϑ + a₀) 𝐅(a₀, 𝐚; 𝐛; z) = a₀ 𝐅(a₀ + 1, 𝐚; 𝐛; z),
(ϑ + b₀ - 1) 𝐅(𝐚; b₀, 𝐛; z) = 𝐅(𝐚; b₀ - 1, 𝐛; z).
```

The second relation gives the derivatives of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` on the slit plane
(DLMF 16.3.4 in regularized form), which hold for all `p` and `q`:

```text
dⁿ/dzⁿ (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-n-1} 𝐅(𝐚; γ - n, 𝐛; z).
```

Each identity is a relation between the coefficients of Mathlib's series on the unit disk (from
Mathlib's `Complex.mul_regularizedHGFunCoeff` and `Complex.mul_regularizedHGFunCoeff_of_mem_right`,
and `Complex.mul_regularizedHGFunCoeff_cons_left`),
and extends to the domain by the identity theorem, since both sides are holomorphic there. No
parameter needs to avoid the poles of `Γ`, because the functions are regularized.

## Main definitions

* `Complex.thetaShift c g`: the function `z ↦ z g′(z) + c g(z)`, that is `(ϑ + c) g`.

## Main results

* `HasFPowerSeriesOnBall.thetaShift`, `HasFPowerSeriesOnBall.foldr_thetaShift`: on a power series
  `ϑ + c` multiplies the `n`-th coefficient by `c + n`, and `(ϑ + c₁) ⋯ (ϑ + c_k)` by
  `(c₁ + n) ⋯ (c_k + n)`.
* `TauCeti.shiftedEulerOp_eq_thetaShift`: the shifted Euler operator `TauCeti.shiftedEulerOp c`
  is `ϑ + c`.
* `Filter.EventuallyEq.foldr_thetaShift`: products of shifts depend only on the germ.
* `Complex.thetaShift_const_mul`, `AnalyticOnNhd.thetaShift` and their `foldr` forms: these
  operators commute with constants and preserve analyticity.
* `Complex.analyticOnNhd_regularizedGeneralizedHypergeometric`: `𝐅(𝐚; 𝐛; ·)` is holomorphic on
  its domain.
* `Complex.hasDerivAt_regularizedGeneralizedHypergeometric`: its derivative,
  `𝐅′(𝐚; 𝐛; z) = a₁ ⋯ a_p 𝐅(𝐚 + 1; 𝐛 + 1; z)`.
* `Complex.iteratedDeriv_regularizedGeneralizedHypergeometric`: DLMF 16.3.1 in regularized form.
* `Complex.thetaShift_regularizedGeneralizedHypergeometric_top`,
  `Complex.thetaShift_regularizedGeneralizedHypergeometric_bottom`: the first-order relations in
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
open scoped ENNReal NNReal Nat Topology

namespace Complex

/-- The operator `ϑ + c`, `ϑ = z d/dz`: the function `z ↦ z g′(z) + c g(z)`. -/
def thetaShift (c : ℂ) (g : ℂ → ℂ) : ℂ → ℂ := fun z => z * deriv g z + c * g z

/-- The defining formula of `Complex.thetaShift`. -/
theorem thetaShift_def (c : ℂ) (g : ℂ → ℂ) :
    thetaShift c g = fun z => z * deriv g z + c * g z :=
  (rfl)

/-- The value of `(ϑ + c) g` at `z`: `z g′(z) + c g(z)`. -/
@[simp]
theorem thetaShift_apply (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    thetaShift c g z = z * deriv g z + c * g z :=
  (rfl)

/-- The shifted Euler operator `TauCeti.shiftedEulerOp c` is the operator `ϑ + c`. -/
theorem _root_.TauCeti.shiftedEulerOp_eq_thetaShift (c : ℂ) :
    TauCeti.shiftedEulerOp c = thetaShift c := by
  funext g z
  rw [TauCeti.shiftedEulerOp_apply, thetaShift_apply]

/-! ### The operators `ϑ + c` on power series and analytic functions -/

/-- The operator `ϑ + s` on a power series: if `f(z) = ∑ cₙ zⁿ` on the ball of radius `r` about
`0`, then `(ϑ + s) f(z) = ∑ (s + n) cₙ zⁿ` there. -/
theorem _root_.HasFPowerSeriesOnBall.thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (s : ℂ) :
    HasFPowerSeriesOnBall (Complex.thetaShift s f) (ofScalars ℂ fun n => (s + n) * c n) 0 r := by
  have hs {y : ℂ} (hy : ‖y‖ₑ < r) :
      HasSum (fun n : ℕ => (s + n) * c n * y ^ n) (Complex.thetaShift s f y) := by
    rw [thetaShift_apply]
    refine ((hf.hasSum_mul_deriv_ofScalars hy).add
      ((hf.hasSum_ofScalars hy).mul_left s)).congr_fun fun n => ?_
    ring
  exact TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow hf.r_pos fun _ hy =>
    hs (mem_eball_zero_iff.mp hy)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` on a power series: it multiplies the `n`-th coefficient by
`(s₁ + n) ⋯ (s_k + n)`. -/
theorem _root_.HasFPowerSeriesOnBall.foldr_thetaShift {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (l : List ℂ) :
    HasFPowerSeriesOnBall (l.foldr Complex.thetaShift f)
      (ofScalars ℂ fun n => (l.map (· + (n : ℂ))).prod * c n) 0 r := by
  induction l with
  | nil => simpa using hf
  | cons s l ih => simpa only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc] using
      ih.thetaShift s

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` depends only on the germ of the function. -/
theorem _root_.Filter.EventuallyEq.foldr_thetaShift {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) (l : List ℂ) :
    l.foldr Complex.thetaShift f =ᶠ[𝓝 z] l.foldr Complex.thetaShift g := by
  induction l with
  | nil => exact h
  | cons s l ih =>
    simpa only [List.foldr_cons, Function.iterate_one, TauCeti.shiftedEulerOp_eq_thetaShift] using
      ih.iterate_shiftedEulerOp s 1

/-- The operator `ϑ + s` commutes with multiplication by constants. -/
theorem thetaShift_const_mul (s k : ℂ) (f : ℂ → ℂ) :
    thetaShift s (fun z => k * f z) = fun z => k * thetaShift s f z := by
  funext z
  simp only [thetaShift_apply, deriv_const_mul_field]
  ring

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` commutes with multiplication by constants. -/
theorem foldr_thetaShift_const_mul (k : ℂ) (f : ℂ → ℂ) (l : List ℂ) :
    l.foldr thetaShift (fun z => k * f z) = fun z => k * l.foldr thetaShift f z := by
  exact List.foldr_hom (fun g : ℂ → ℂ => fun z => k * g z)
    (g₁ := thetaShift) (g₂ := thetaShift) (fun s => thetaShift_const_mul s k)

/-- The operator `ϑ + s` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (s : ℂ) : AnalyticOnNhd ℂ (Complex.thetaShift s f) U := by
  rw [thetaShift_def]
  exact (analyticOnNhd_id.mul hf.deriv).add (analyticOnNhd_const.mul hf)

/-- The operator `(ϑ + s₁) ⋯ (ϑ + s_k)` preserves analyticity on a set. -/
theorem _root_.AnalyticOnNhd.foldr_thetaShift {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (l : List ℂ) : AnalyticOnNhd ℂ (l.foldr Complex.thetaShift f) U := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact ih.thetaShift s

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
    (hA.thetaShift c) (analyticOnNhd_const.mul hA') (fun w hw => ?_) hz
  rw [mem_ball_zero_iff] at hw
  have hr := enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h hw
  have e := (regularizedGeneralizedHypergeometric_eventuallyEq
    (a := a) (b := b) hw).foldr_thetaShift [c]
  simp only [List.foldr_cons, List.foldr_nil] at e
  simp only [e.eq_of_nhds, (regularizedGeneralizedHypergeometric_eventuallyEq hw).eq_of_nhds]
  refine (((hasFPowerSeriesOnBall_regularizedHGFun (bot_le.trans_lt hr)).thetaShift
    c).hasSum_ofScalars hr).unique
    (((hasSum_regularizedHGFun_of_card_le_add_one h' hw).mul_left d).congr_fun fun n => ?_)
  linear_combination w ^ n * hcoeff n

/-- **The first-order relation in an upper parameter**: on the domain, for all parameters with at
most one more upper than lower parameter, `(ϑ + a₀) 𝐅(a₀, 𝐚; 𝐛; z) = a₀ 𝐅(a₀ + 1, 𝐚; 𝐛; z)`. -/
theorem thetaShift_regularizedGeneralizedHypergeometric_top {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : z ∈ hgDomain (a₀ ::ₘ a) b) :
    thetaShift a₀ (regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b) z =
      a₀ * regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a) b z := by
  exact thetaShift_regularizedGeneralizedHypergeometric_of_coeff (by simpa using h) (by simp) rfl
    (mul_regularizedHGFunCoeff_cons_left a₀ a b) hz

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

/-- The first step of DLMF 16.3.3 in regularized form:
`(d/dz)(z · z^{γ − 1} 𝐅(γ, 𝐚; 𝐛; z)) = γ z^{γ − 1} 𝐅(γ + 1, 𝐚; 𝐛; z)`
on the intersection of the slit plane and the principal domain, with at most one more
upper parameter than lower parameters. -/
theorem hasDerivAt_mul_cpow_mul_regularizedGeneralizedHypergeometric {γ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : z ∈ slitPlane) (hz' : z ∈ hgDomain (γ ::ₘ a) b) :
    HasDerivAt (fun w => w * (w ^ (γ - 1) * regularizedGeneralizedHypergeometric (γ ::ₘ a) b w))
      (γ * z ^ (γ - 1) * regularizedGeneralizedHypergeometric ((γ + 1) ::ₘ a) b z) z := by
  have hF := hasDerivAt_regularizedGeneralizedHypergeometric (by simpa using h) hz'
  have hθ := thetaShift_regularizedGeneralizedHypergeometric_top h hz'
  rw [thetaShift_apply, hF.deriv] at hθ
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
  have hθ := thetaShift_regularizedGeneralizedHypergeometric_bottom h hz'
  rw [thetaShift_apply] at hθ
  rw [hF.deriv] at hθ
  have hq : z ^ (γ - 1) = z ^ (γ - 1 - 1) * z := by
    -- Write the exponent as a sum `(γ - 1 - 1) + 1`, so that `cpow_add` splits off `z ^ 1`.
    conv_lhs => rw [show γ - 1 = γ - 1 - 1 + 1 by ring]
    rw [cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]
  refine (((hasDerivAt_id z).cpow_const hz).mul hF).congr_deriv ?_
  rw [id, hq, ← hθ]
  ring

/-- If a function vanishes on the ray `[1, ∞)`, then so do all its derivatives, with the convention
that the derivative is `0` where it does not exist. -/
private theorem iteratedDeriv_eq_zero_of_one_sub_notMem_slitPlane {f : ℂ → ℂ}
    (hf : ∀ w, 1 - w ∉ slitPlane → f w = 0) (n : ℕ) :
    ∀ w, 1 - w ∉ slitPlane → iteratedDeriv n f w = 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    by_cases hd : DifferentiableAt ℂ (iteratedDeriv n f) w
    swap
    · exact deriv_zero_of_not_differentiableAt hd
    have hw' : 1 ≤ w.re ∧ w.im = 0 := by simpa [mem_slitPlane_iff] using hw
    have hwr : w = (w.re : ℂ) := ext rfl (by simp [hw'.2])
    rw [hwr] at hd ⊢
    refine (uniqueDiffWithinAt_Ici w.re).eq_deriv _ hd.hasDerivAt.comp_ofReal.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ 0).congr (fun t ht => ih t ?_) (ih _ (hwr ▸ hw)))
    simpa [mem_slitPlane_iff] using hw'.1.trans ht

/-- The derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)` when the series terminates. -/
private theorem hasDerivAt_cpow_mul_regularizedHGFun_of_neg_natCast_mem {a b : Multiset ℂ} {k : ℕ}
    (ha : -(k : ℂ) ∈ a) (γ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (γ - 1) * regularizedHGFun a (γ ::ₘ b) w)
      (z ^ (γ - 1 - 1) * regularizedHGFun a ((γ - 1) ::ₘ b) z) z := by
  simp only [regularizedHGFun_eq_sum_range_of_neg_natCast_mem ha]
  refine (((hasDerivAt_id z).cpow_const hz).mul (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pow i z).const_mul (regularizedHGFunCoeff a (γ ::ₘ b) i))).congr_deriv ?_
  rw [id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (γ - 1), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := mul_regularizedHGFunCoeff_of_mem_right a i (Multiset.mem_cons_self γ b)
  rw [Multiset.erase_cons_head] at hc
  rw [← hc]
  cases i with
  | zero => simp; ring
  | succ i => rw [add_tsub_cancel_right]; push_cast; ring

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, the regularized hypergeometric series has radius of convergence `0`. -/
private theorem radius_regularizedHGFunSeries_of_card_add_one_lt {a b : Multiset ℂ}
    (h : b.card + 1 < a.card) (ha : ∀ j ∈ a, ∀ k : ℕ, j ≠ -k) :
    (regularizedHGFunSeries a b).radius = 0 := by
  by_contra h₀
  obtain ⟨r, hr₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 h₀)
  obtain ⟨C, hC₀, hC⟩ := (regularizedHGFunSeries a b).norm_mul_pow_le_of_lt_radius hr
  have hr₀' : (0 : ℝ) < r := mod_cast hr₀
  -- With `k ≥ 1` further lower parameters `1` there is one more upper than lower parameter, and
  -- the coefficients are divided by `(n!)ᵏ`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  let b' := b + Multiset.replicate (k + 1) 1
  have hcoeff (n : ℕ) : regularizedHGFunCoeff a b' n =
      regularizedHGFunCoeff a b n / (n ! : ℂ) ^ (k + 1) := by
    simp only [regularizedHGFunCoeff, b', Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, add_comm (1 : ℂ), Gamma_nat_eq_factorial,
      div_div, mul_assoc]
  have h₁ : (regularizedHGFunSeries a b').radius = 1 :=
    radius_regularizedHGFunSeries_eq_one (by simp [b', hk]; ring) ha
  have h₂ : ((2 : ℝ≥0) : ENNReal) ≤ (regularizedHGFunSeries a b').radius := by
    refine (regularizedHGFunSeries a b').le_radius_of_tendsto (l := 0) ?_
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 / r : ℝ)).const_mul C)
    have hn : (1 : ℝ) ≤ n ! := mod_cast n.factorial_pos
    have hCn := hC n
    simp only [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm] at hCn ⊢
    rw [hcoeff, norm_div, norm_pow, norm_natCast]
    calc _ = ‖regularizedHGFunCoeff a b n‖ * r ^ n * ((2 / r : ℝ) ^ n / (n ! : ℝ) ^ (k + 1)) := by
          rw [div_pow]; push_cast; field_simp
      _ ≤ C * ((2 / r : ℝ) ^ n / n !) := by
          gcongr
          exact le_self_pow₀ hn k.succ_ne_zero
  rw [h₁] at h₂
  norm_num at h₂

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, the regularized hypergeometric series diverges at every `z ≠ 0`, and
`regularizedHGFun a b z` is the junk value `0` there. -/
private theorem regularizedHGFun_of_card_add_one_lt {a b : Multiset ℂ}
    (h : b.card + 1 < a.card) (ha : ∀ j ∈ a, ∀ k : ℕ, j ≠ -k) {z : ℂ} (hz : z ≠ 0) :
    regularizedHGFun a b z = 0 := by
  rw [regularizedHGFun_eq_tsum]
  refine tsum_eq_zero_of_not_summable fun hs => ?_
  refine (regularizedHGFunSeries a b).not_summable_norm_of_radius_lt_nnNorm (x := z) ?_ ?_
  · simpa [radius_regularizedHGFunSeries_of_card_add_one_lt h ha] using hz
  · simpa [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm] using hs.norm

/-- **DLMF 16.3.4** in regularized form: on the slit plane, for all parameters,
`dⁿ/dzⁿ (z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)) = z^{γ-n-1} 𝐅(𝐚; γ - n, 𝐛; z)`. (Both sides take the junk value `0`
at real `z ≥ 1` when there is one more upper than lower parameter, and at every `z` when there are
at least two more and the series does not terminate.) -/
theorem iteratedDeriv_cpow_mul_16_3_4 {γ : ℂ} {a b : Multiset ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ (γ - 1) * regularizedGeneralizedHypergeometric a (γ ::ₘ b) w) z =
      z ^ (γ - n - 1) * regularizedGeneralizedHypergeometric a ((γ - n) ::ₘ b) z := by
  by_cases hz' : z ∈ hgDomain a (γ ::ₘ b)
  swap
  · obtain ⟨hc, hz₁⟩ := by simpa [mem_hgDomain] using hz'
    rw [iteratedDeriv_eq_zero_of_one_sub_notMem_slitPlane (fun w hw => ?_) n z hz₁,
      regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane (by simpa using hc) hz₁,
      mul_zero]
    rw [regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane (by simpa using hc) hw,
      mul_zero]
  rcases le_or_gt a.card (b.card + 2) with h | h
  · have htower := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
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
  have h' (c : ℂ) : a.card ≠ (c ::ₘ b).card + 1 := by simpa using h.ne'
  simp only [regularizedGeneralizedHypergeometric_of_card_ne (h' _)]
  by_cases! ha : ∀ j ∈ a, ∀ k : ℕ, j ≠ -k
  · -- the series diverge off `0`, so both sides are `0`
    have h₀ (c : ℂ) {w : ℂ} (hw : w ≠ 0) : regularizedHGFun a (c ::ₘ b) w = 0 :=
      regularizedHGFun_of_card_add_one_lt (by simpa using h) ha hw
    have hev : (fun w => w ^ (γ - 1) * regularizedHGFun a (γ ::ₘ b) w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_ne.mem_nhds (slitPlane_ne_zero hz)] with w hw
      rw [h₀ γ hw, mul_zero]
    simp [hev.iteratedDeriv_eq, h₀ _ (slitPlane_ne_zero hz)]
  · obtain ⟨_, hk, k, rfl⟩ := ha
    have htower := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n) isOpen_slitPlane
      (F := fun m w => w ^ (γ - m - 1) * regularizedHGFun a ((γ - m) ::ₘ b) w) fun m _ w hw => by
        refine (hasDerivAt_cpow_mul_regularizedHGFun_of_neg_natCast_mem hk _ hw).congr_deriv ?_
        rw [show γ - m - 1 = γ - ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    simpa using htower hz

end Complex
