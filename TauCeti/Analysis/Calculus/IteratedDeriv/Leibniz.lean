/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Leibniz's rule at a zero of a power, and for continuous bilinear maps

The `n`-th derivative of `z ↦ (z - a) ^ n • h z` at `a` is `n! • h a`: in Leibniz's rule every
other term differentiates `(z - a) ^ n` fewer than `n` times and so vanishes at `a`. If an
analytic function `f` factors as `f z = (z - a) ^ n • h z` (for instance through
`AnalyticOnNhd.exists_eq_prod_pow_smul`), this recovers its first possibly nonzero derivative at
`a` from the value of the quotient `h`.

More generally, multiplying by `(z - a) ^ p` shifts the Taylor coefficients at `a` up by `p`
without changing them.

For a continuous bilinear map `B` and functions `f` and `g` that are `Cⁿ` at a point (within a
set with unique derivatives), Leibniz's rule
`(B (f ·) (g ·))⁽ⁿ⁾ = ∑ᵢ (n choose i) B f⁽ⁱ⁾ g⁽ⁿ⁻ⁱ⁾` holds there. Taking `B` to be
`ContinuousLinearMap.compL` gives the rule for pointwise compositions of continuous linear maps.

## Main results

* `TauCeti.iteratedDeriv_pow_sub_smul`: the `n`-th derivative of `z ↦ (z - a) ^ p • h z` at `a`
  equals `n.descFactorial p • iteratedDeriv (n - p) h a`, unconditionally for all `n p : ℕ`
  (vanishing automatically when `n < p`).
* `TauCeti.iteratedDeriv_pow_sub_smul_iteratedDeriv`: the `k`-th derivative of
  `z ↦ (z - a) ^ p • iteratedDeriv q h z` at `a` equals
  `k.descFactorial p • iteratedDeriv (k + q - p) h a`, unconditionally for all `k p q : ℕ`.
* `TauCeti.iteratedDeriv_pow_sub_smul_self`: the `n = p` specialization.
* `TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul`: the `(p + i)`-th Taylor coefficient of
  `z ↦ (z - a) ^ p • h z` at `a` is the `i`-th Taylor coefficient of `h`.
* `ContDiffAt.iteratedDeriv_pow_sub_smul_eq_zero` and
  `TauCeti.iteratedDeriv_prod_pow_sub_smul_eq_zero`: derivatives of order `< m a` at `a` vanish
  when a `C^k` function is multiplied by `(z - a) ^ n` or `∏ b ∈ S, (z - b) ^ m b`.
* `TauCeti.iteratedDeriv_smul_eq_zero`: multiplying a function whose derivatives of order at most
  `k` vanish at a point by a `C^k` function, with values in the scalars or in a normed algebra,
  preserves the vanishing of the `k`-th derivative.
* `Finset.norm_iteratedDeriv_prod_sub_le`: a bound for the derivatives of `y ↦ ∏ i ∈ s, (y - r i)`
  at a point whose distance to every root `r i` is at most `h`.
* `TauCeti.iteratedDeriv_two_fun_mul`: the second-order case of Leibniz's rule,
  `(f g)'' = f'' g + 2 f' g' + f g''` for `f`, `g` that are `C²` at `x`.
* `TauCeti.iteratedDeriv_two_fun_sq`: `(f ²)'' = 2 f f'' + 2 f' ²` for `f` that is `C²` at `x`.
* `TauCeti.iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero`,
  `TauCeti.iteratedDeriv_two_const_mul_sq_sub_const_mul_sq`: the second derivative of
  `b g ² - c h ²` at a point where `g′` and `h` vanish, `2 b g g'' - 2 c h' ²`.
* `TauCeti.iteratedDeriv_two_div_sub_of_sq_identity`: from `f x ² g ² = g x ² f ² - c h ²` near
  `x`, with `f′ x = g′ x = h x = 0` and `f x`, `g x` nonzero, the quotient identity
  `f'' x / f x - g'' x / g x = c (h′ x) ² / (f x ² g x ²)`.
* `TauCeti.iteratedDeriv_three_fun_mul`, `TauCeti.iteratedDeriv_four_fun_mul`: the third- and
  fourth-order cases.
* `TauCeti.iteratedDeriv_succ_id_smul`: Leibniz's rule for `z ↦ z • h z`,
  `(z • h z)⁽ⁿ⁺¹⁾ = x • h⁽ⁿ⁺¹⁾ + (n + 1) • h⁽ⁿ⁾`.
* `TauCeti.inv_factorial_smul_iteratedDeriv_succ_pow_smul`: Leibniz's rule for `z ↦ zⁿ • h z`
  at order `n + 1`, `(1/n!) (zⁿ • h z)⁽ⁿ⁺¹⁾ = ∑_{k ≤ n} (n + 1 choose k + 1) (xᵏ/k!) • h⁽ᵏ⁺¹⁾`.
* `ContinuousLinearMap.iteratedDerivWithin_of_bilinear`: Leibniz's rule within a set for a
  continuous bilinear map.
* `ContinuousLinearMap.iteratedDeriv_of_bilinear`: the same rule for the plain iterated
  derivative.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : 𝕜}

/-- The `n`-th derivative of `z ↦ (z - a) ^ p • h z` at `a` is
`n.descFactorial p • iteratedDeriv (n - p) h a`: in Leibniz's rule every term other than `j = p`
differentiates `(z - a) ^ p` the wrong number of times and vanishes at `a`. When `n < p`,
`n.descFactorial p = 0`, so both sides vanish with no `p ≤ n` hypothesis. -/
theorem iteratedDeriv_pow_sub_smul (n p : ℕ) {h : 𝕜 → E} (hh : ContDiffAt 𝕜 n h a) :
    iteratedDeriv n (fun z ↦ (z - a) ^ p • h z) a =
      n.descFactorial p • iteratedDeriv (n - p) h a := by
  have hpow (j : ℕ) : iteratedDeriv j (fun z : 𝕜 ↦ (z - a) ^ p) a =
      if j = p then (p.factorial : 𝕜) else 0 := by
    simpa only [sub_self, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero] using
      congrFun (iteratedDeriv_comp_sub_const j (fun w : 𝕜 ↦ w ^ p) a) a
  have hL := iteratedDerivWithin_smul (Set.mem_univ a) uniqueDiffOn_univ (n := n)
    (f := fun z : 𝕜 ↦ (z - a) ^ p) (by fun_prop) hh.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ (z - a) ^ p • h z) = (fun z : 𝕜 ↦ (z - a) ^ p) • h := by
    ext z
    simp only [Pi.smul_apply']
  rw [hfun, hL]
  rcases lt_or_ge n p with hnp | hpn
  · rw [Nat.descFactorial_of_lt hnp, zero_smul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjp : j ≠ p := by
      have := Finset.mem_range.mp hj
      omega
    simp [hpow j, hjp]
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))
      fun j _ hj ↦ by simp [hpow j, hj]]
    simp only [hpow, ↓reduceIte, Nat.cast_smul_eq_nsmul, smul_smul,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm (n.choose p)]

/-- The `k`-th derivative of `z ↦ (z - a) ^ p • iteratedDeriv q h z` at `a` equals
`k.descFactorial p • iteratedDeriv (k + q - p) h a`, unconditionally for all `k p q : ℕ`.
When `k < p`, `k.descFactorial p = 0`, so both sides vanish automatically. -/
theorem iteratedDeriv_pow_sub_smul_iteratedDeriv (k p q : ℕ) {h : 𝕜 → E}
    (hh : ContDiffAt 𝕜 k (iteratedDeriv q h) a) :
    iteratedDeriv k (fun z ↦ (z - a) ^ p • iteratedDeriv q h z) a =
      k.descFactorial p • iteratedDeriv (k + q - p) h a := by
  rw [iteratedDeriv_pow_sub_smul k p hh]
  rcases lt_or_ge k p with hkp | hpk
  · simp [Nat.descFactorial_of_lt hkp]
  · congr 1
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [Nat.sub_add_comm hpk]

/-- The `n`-th derivative of `z ↦ (z - a) ^ n • h z` at `a` is `n! • h a`: in Leibniz's rule
every other term differentiates `(z - a) ^ n` fewer than `n` times and so vanishes at `a`. -/
theorem iteratedDeriv_pow_sub_smul_self {h : 𝕜 → E} {n : ℕ} (hh : ContDiffAt 𝕜 n h a) :
    iteratedDeriv n (fun z ↦ (z - a) ^ n • h z) a = n.factorial • h a := by
  simpa [Nat.descFactorial_self] using iteratedDeriv_pow_sub_smul n n hh

/-- **Taylor-shift invariance.** Multiplying `h` by `(z - a) ^ p` shifts its Taylor coefficients at
`a` up by `p` without changing them: the `(p + i)`-th Taylor coefficient at `a` of
`z ↦ (z - a) ^ p • h z` is the `i`-th Taylor coefficient of `h`. In Leibniz's rule only the term
that differentiates `(z - a) ^ p` exactly `p` times survives at `a`. -/
theorem inv_factorial_smul_iteratedDeriv_pow_sub_smul [CharZero 𝕜] (p i : ℕ) {h : 𝕜 → E}
    (hh : ContDiffAt 𝕜 (p + i) h a) :
    ((p + i).factorial : 𝕜)⁻¹ • iteratedDeriv (p + i) (fun z ↦ (z - a) ^ p • h z) a =
      (i.factorial : 𝕜)⁻¹ • iteratedDeriv i h a := by
  rw [iteratedDeriv_pow_sub_smul (p + i) p hh, Nat.add_sub_cancel_left,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p i)
  rw [Nat.add_sub_cancel_left, mul_comm ((p + i).choose p),
    ← Nat.descFactorial_eq_factorial_mul_choose] at h
  have hd : ((p + i).descFactorial p : 𝕜) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero p.factorial_ne_zero
      (Nat.choose_pos (Nat.le_add_right p i)).ne')
  rw [← h]
  push_cast
  field_simp

/-- All derivatives of order `k < n` of `z ↦ (z - a) ^ n • h z` vanish at `a` whenever `h` is
`C^k` at `a`. -/
theorem _root_.ContDiffAt.iteratedDeriv_pow_sub_smul_eq_zero {h : 𝕜 → E} {n k : ℕ}
    (hh : ContDiffAt 𝕜 k h a) (hk : k < n) :
    iteratedDeriv k (fun z ↦ (z - a) ^ n • h z) a = 0 := by
  rw [iteratedDeriv_pow_sub_smul k n hh, Nat.descFactorial_of_lt hk, zero_smul]

/-- Multiplying a function `C^k` at `a ∈ S` by `∏ b ∈ S, (z - b) ^ m b` annihilates all
derivatives of order `k < m a` at `a`. -/
theorem iteratedDeriv_prod_pow_sub_smul_eq_zero (S : Finset 𝕜) (m : 𝕜 → ℕ) {r : 𝕜 → E}
    {a : 𝕜} (ha : a ∈ S) {k : ℕ} (hra : ContDiffAt 𝕜 k r a) (hk : k < m a) :
    iteratedDeriv k (fun z ↦ (∏ b ∈ S, (z - b) ^ m b) • r z) a = 0 := by
  classical
  have hfactor : (fun z ↦ (∏ b ∈ S, (z - b) ^ m b) • r z) =
      fun z ↦ (z - a) ^ m a • ((∏ b ∈ S.erase a, (z - b) ^ m b) • r z) := by
    ext z
    rw [← Finset.mul_prod_erase S (fun b ↦ (z - b) ^ m b) ha, mul_smul]
  rw [hfactor]
  have hr' : ContDiffAt 𝕜 k (fun z ↦ (∏ b ∈ S.erase a, (z - b) ^ m b) • r z) a :=
    (by fun_prop : ContDiffAt 𝕜 k (fun z : 𝕜 ↦ ∏ b ∈ S.erase a, (z - b) ^ m b) a).smul hra
  exact hr'.iteratedDeriv_pow_sub_smul_eq_zero hk

/-- If the derivatives of order at most `k` of `v` vanish at `x`, then so does the derivative of
order `k` of `z ↦ u z • v z`, for `u` and `v` which are `C^k` at `x`. The values of `u` may lie in
any normed algebra acting on those of `v`. In particular, multiplying a function which is flat at
`x` by a smooth function gives a function which is flat at `x`. -/
theorem iteratedDeriv_smul_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [Module A E]
    [IsBoundedSMul A E] [IsScalarTower 𝕜 A E] {u : 𝕜 → A} {v : 𝕜 → E} {x : 𝕜} {k : ℕ}
    (hu : ContDiffAt 𝕜 k u x) (hv : ContDiffAt 𝕜 k v x) (h : ∀ i ≤ k, iteratedDeriv i v x = 0) :
    iteratedDeriv k (fun z ↦ u z • v z) x = 0 := by
  have := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ hu.contDiffWithinAt
    hv.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at this
  refine this.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [h _ (Nat.sub_le k i), smul_zero, smul_zero]

/-- If `‖x - r i‖ ≤ h` for every `i ∈ s`, then the `m`-th derivative of `y ↦ ∏ i ∈ s, (y - r i)` at
`x` has norm at most `(#s).descFactorial m * h ^ (#s - m)`. The `r i` need not be distinct. -/
theorem _root_.Finset.norm_iteratedDeriv_prod_sub_le {ι : Type*} (s : Finset ι) (r : ι → 𝕜)
    {x : 𝕜} {h : ℝ} (hr : ∀ i ∈ s, ‖x - r i‖ ≤ h) (m : ℕ) :
    ‖iteratedDeriv m (fun y ↦ ∏ i ∈ s, (y - r i)) x‖ ≤
      s.card.descFactorial m * h ^ (s.card - m) := by
  classical
  induction m generalizing s with
  | zero => simpa [norm_prod] using Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (x - r i)) hr
  | succ m ih =>
    have hd : deriv (fun y ↦ ∏ i ∈ s, (y - r i)) = fun y ↦ ∑ i ∈ s, ∏ l ∈ s.erase i, (y - r l) :=
      funext fun y ↦ by rw [deriv_fun_finsetProd fun i _ ↦ by fun_prop]; simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
    calc _ ≤ ∑ _i ∈ s, ((s.card - 1).descFactorial m * h ^ (s.card - 1 - m) : ℝ) :=
          norm_sum_le_of_le _ fun i hi ↦ by
            simpa only [Finset.card_erase_of_mem hi] using
              ih (s.erase i) fun l hl ↦ hr l (Finset.mem_of_mem_erase hl)
      _ = _ := by cases hs : s.card <;> simp [hs, Nat.zero_descFactorial_succ, mul_assoc,
          Nat.succ_descFactorial_succ, -Nat.descFactorial_succ]

/-- **The second-order product rule**: for `f`, `g` that are `C²` at `x`,
`(f g)'' = f'' g + 2 f' g' + f g''` at `x`. -/
theorem iteratedDeriv_two_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    iteratedDeriv 2 (fun t => f t * g t) x =
      iteratedDeriv 2 f x * g x + 2 * (deriv f x * deriv g x) + f x * iteratedDeriv 2 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  abel

/-- **The second derivative of a square**: for `f` that is `C²` at `x`,
`(f ²)'' = 2 f f'' + 2 f' ²` at `x`. -/
theorem iteratedDeriv_two_fun_sq {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A] {f : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) :
    iteratedDeriv 2 (fun t ↦ f t ^ 2) x = 2 * f x * iteratedDeriv 2 f x + 2 * deriv f x ^ 2 := by
  simp only [pow_two]
  rw [iteratedDeriv_two_fun_mul hf hf]
  ring

/-- At a critical point `x` of a function `f` that is `C²` at `x`, the second derivative of
`a f ²` is `2 a f f''`. -/
theorem iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero {A : Type*} [NormedCommRing A]
    [NormedAlgebra 𝕜 A] {f : 𝕜 → A} {x : 𝕜} (a : A)
    (hf : ContDiffAt 𝕜 2 f x) (hf' : deriv f x = 0) :
    iteratedDeriv 2 (fun t ↦ a * f t ^ 2) x = 2 * a * f x * iteratedDeriv 2 f x := by
  rw [iteratedDeriv_const_mul _ (hf.pow 2), iteratedDeriv_two_fun_sq hf, hf']
  ring

/-- If `g` has a critical point at `x` and `h` vanishes at `x`, both `C²` there, the second
derivative of `b g ² - c h ²` at `x` is `2 b g g'' - 2 c h' ²`. This extracts the second-order
Taylor coefficient of a quadratic identity between even and odd functions, such as the theta
addition formulas at `z = 0`. -/
theorem iteratedDeriv_two_const_mul_sq_sub_const_mul_sq {A : Type*} [NormedCommRing A]
    [NormedAlgebra 𝕜 A] {g h : 𝕜 → A} {x : 𝕜} (b c : A)
    (hg : ContDiffAt 𝕜 2 g x) (hh : ContDiffAt 𝕜 2 h x) (hg' : deriv g x = 0)
    (hhx : h x = 0) :
    iteratedDeriv 2 (fun t ↦ b * g t ^ 2 - c * h t ^ 2) x =
      2 * b * g x * iteratedDeriv 2 g x - 2 * c * deriv h x ^ 2 := by
  have hb : ContDiffAt 𝕜 2 (fun t ↦ b * g t ^ 2) x := by fun_prop
  have hc : ContDiffAt 𝕜 2 (fun t ↦ c * h t ^ 2) x := by fun_prop
  rw [iteratedDeriv_fun_sub hb hc, iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero b hg hg',
    iteratedDeriv_const_mul _ (hh.pow 2), iteratedDeriv_two_fun_sq hh, hhx]
  ring

/-- **A second-order consequence of a quadratic identity**: if `f x ² g ² = g x ² f ² - c h ²`
holds near `x`, with `f′ x = h x = 0` and `f x`, `g x` nonzero, then
`f'' x / f x - g'' x / g x = c (h′ x) ² / (f x ² g x ²)`. Differentiating the identity once shows
that `g′ x = 0` as well, so that hypothesis is not assumed. -/
theorem iteratedDeriv_two_div_sub_of_sq_identity [CharZero 𝕜]
    {f g h : 𝕜 → 𝕜} {c x : 𝕜}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) (hh : ContDiffAt 𝕜 2 h x)
    (hf' : deriv f x = 0) (hhx : h x = 0)
    (hfx : f x ≠ 0) (hgx : g x ≠ 0)
    (hEq : (fun z ↦ f x ^ 2 * g z ^ 2) =ᶠ[nhds x]
      fun z ↦ g x ^ 2 * f z ^ 2 - c * h z ^ 2) :
    iteratedDeriv 2 f x / f x - iteratedDeriv 2 g x / g x =
      c * deriv h x ^ 2 / (f x ^ 2 * g x ^ 2) := by
  have hdf : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdg : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hdh : HasDerivAt h (deriv h x) x := (hh.differentiableAt (by norm_num)).hasDerivAt
  have hg' : deriv g x = 0 := by
    have hL := (HasDerivAt.pow hdg 2).const_mul (f x ^ 2)
    have hR := ((HasDerivAt.pow hdf 2).const_mul (g x ^ 2)).sub
      ((HasDerivAt.pow hdh 2).const_mul c)
    have hone := hL.unique (hR.congr_of_eventuallyEq hEq)
    rw [hf', hhx] at hone
    simpa [hfx, hgx, pow_succ] using hone
  have hderiv := hEq.iteratedDeriv_eq 2
  rw [iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero _ hg hg',
    iteratedDeriv_two_const_mul_sq_sub_const_mul_sq _ _ hf hh hf' hhx] at hderiv
  field_simp [hfx, hgx]
  linear_combination -hderiv / 2

/-- **The third-order product rule**: for `f`, `g` that are `C³` at `x`,
`(f g)''' = f''' g + 3 f'' g' + 3 f' g'' + f g'''` at `x`. -/
theorem iteratedDeriv_three_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 3 f x) (hg : ContDiffAt 𝕜 3 g x) :
    iteratedDeriv 3 (fun t => f t * g t) x =
      iteratedDeriv 3 f x * g x + 3 * (iteratedDeriv 2 f x * deriv g x) +
        3 * (deriv f x * iteratedDeriv 2 g x) + f x * iteratedDeriv 3 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  norm_num [Nat.choose]
  abel

/-- **The fourth-order product rule**: for `f`, `g` that are `C⁴` at `x`,
`(f g)⁽⁴⁾ = f⁽⁴⁾ g + 4 f''' g' + 6 f'' g'' + 4 f' g''' + f g⁽⁴⁾` at `x`. -/
theorem iteratedDeriv_four_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 4 f x) (hg : ContDiffAt 𝕜 4 g x) :
    iteratedDeriv 4 (fun t => f t * g t) x =
      iteratedDeriv 4 f x * g x + 4 * (iteratedDeriv 3 f x * deriv g x) +
        6 * (iteratedDeriv 2 f x * iteratedDeriv 2 g x) +
        4 * (deriv f x * iteratedDeriv 3 g x) + f x * iteratedDeriv 4 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  norm_num [Nat.choose]
  abel

/-- **Leibniz's rule for multiplication by the variable**: for `h` that is `Cⁿ⁺¹` at `x`,
`(z • h z)⁽ⁿ⁺¹⁾ = x • h⁽ⁿ⁺¹⁾ + (n + 1) • h⁽ⁿ⁾` at `x`. -/
theorem iteratedDeriv_succ_id_smul (n : ℕ) {h : 𝕜 → E} {x : 𝕜}
    (hh : ContDiffAt 𝕜 (n + 1) h x) :
    iteratedDeriv (n + 1) (fun z ↦ z • h z) x =
      x • iteratedDeriv (n + 1) h x + (n + 1) • iteratedDeriv n h x := by
  have hL := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ (n := n + 1)
    (f := fun z : 𝕜 ↦ z) (by fun_prop) (by exact_mod_cast hh.contDiffWithinAt)
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ z • h z) = (fun z : 𝕜 ↦ z) • h := by
    ext z
    simp only [Pi.smul_apply']
  -- only the terms differentiating `z` zero times and once survive
  rw [hfun, hL, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ ↦ by simp [iteratedDeriv_fun_id]]
  simp [iteratedDeriv_fun_id, add_comm]

/-- **Leibniz's rule for multiplication by `zⁿ`, in Li's normalization**: for `h` that is `Cⁿ⁺¹`
at `x`, `(1/n!) (zⁿ • h z)⁽ⁿ⁺¹⁾ = ∑_{k ≤ n} (n + 1 choose k + 1) (xᵏ/k!) • h⁽ᵏ⁺¹⁾` at `x`. The
term differentiating `zⁿ` more than `n` times vanishes, and `h` itself never appears
undifferentiated. -/
theorem inv_factorial_smul_iteratedDeriv_succ_pow_smul [CharZero 𝕜] (n : ℕ) {h : 𝕜 → E}
    {x : 𝕜} (hh : ContDiffAt 𝕜 (n + 1) h x) :
    (n.factorial : 𝕜)⁻¹ • iteratedDeriv (n + 1) (fun z ↦ z ^ n • h z) x =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) * x ^ k / k.factorial : 𝕜) • iteratedDeriv (k + 1) h x := by
  have hL := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ (n := n + 1)
    (f := fun z : 𝕜 ↦ z ^ n) (by fun_prop) hh.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ z ^ n • h z) = (fun z : 𝕜 ↦ z ^ n) • h := by
    ext z
    simp only [Pi.smul_apply']
  -- `zⁿ` differentiated `n + 1` times vanishes
  have htop : iteratedDeriv (n + 1) (fun z : 𝕜 ↦ z ^ n) x = 0 := by
    simp [iteratedDeriv_pow]
  -- drop the term `i = n + 1`, then reindex `i = n - k`
  rw [hfun, hL, Finset.sum_range_succ, htop]
  simp only [zero_smul, smul_zero, add_zero]
  rw [← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi : n + 1 - 1 - k = n - k := by omega
  have hj : n + 1 - (n - k) = k + 1 := by omega
  have hc : (n + 1).choose (n - k) = (n + 1).choose (k + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  -- `(zⁿ)⁽ⁿ⁻ᵏ⁾ = n!/k! zᵏ`
  have hd : (n.descFactorial (n - k) : 𝕜) = n.factorial / k.factorial := by
    have hk0 : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hf := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
    rw [Nat.sub_sub_self hkn] at hf
    rw [eq_div_iff hk0, ← hf]
    push_cast
    ring
  rw [hi, hj, hc, iteratedDeriv_pow, Nat.sub_sub_self hkn, hd]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  congr 1
  have hn0 : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

end TauCeti

namespace ContinuousLinearMap

section Bilinear

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Leibniz's rule for a continuous bilinear map** within a set. If `f` and `g` are `Cⁿ` at `x`
within a set `s` with unique derivatives, the `n`-th derivative within `s` at `x` of
`y ↦ B (f y) (g y)` is `∑ᵢ (n choose i) B (f⁽ⁱ⁾ x) (g⁽ⁿ⁻ⁱ⁾ x)`. -/
theorem iteratedDerivWithin_of_bilinear (B : E →L[𝕜] F →L[𝕜] G) {s : Set 𝕜} {f : 𝕜 → E}
    {g : 𝕜 → F} {n : ℕ} {x : 𝕜} (hx : x ∈ s) (h : UniqueDiffOn 𝕜 s)
    (hf : ContDiffWithinAt 𝕜 n f s x) (hg : ContDiffWithinAt 𝕜 n g s x) :
    iteratedDerivWithin n (fun y ↦ B (f y) (g y)) s x =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i • B (iteratedDerivWithin i f s x) (iteratedDerivWithin (n - i) g s x) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf' : ContDiffWithinAt 𝕜 n (derivWithin f s) s x := hf.derivWithin h le_rfl hx
    have hg' : ContDiffWithinAt 𝕜 n (derivWithin g s) s x := hg.derivWithin h le_rfl hx
    have hle : (n : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by norm_cast; omega
    -- Near `x` within `s`, the derivative of `y ↦ B (f y) (g y)` is given by the product rule.
    rw [iteratedDerivWithin_succ', Filter.EventuallyEq.iteratedDerivWithin_eq_of_nhds_insert
        (g := (fun y ↦ B (derivWithin f s y) (g y)) + fun y ↦ B (f y) (derivWithin g s y))]
    · have hB {u : 𝕜 → E} {v : 𝕜 → F} (hu : ContDiffWithinAt 𝕜 n u s x)
          (hv : ContDiffWithinAt 𝕜 n v s x) : ContDiffWithinAt 𝕜 n (fun y ↦ B (u y) (v y)) s x :=
        (B.contDiff.comp_contDiffWithinAt hu).clm_apply hv
      rw [iteratedDerivWithin_add hx h (hB hf' (hg.of_le hle)) (hB (hf.of_le hle) hg'),
        ih hf' (hg.of_le hle), ih (hf.of_le hle) hg']
      simp only [← iteratedDerivWithin_succ']
      refine Eq.trans ?_ (Finset.sum_choose_succ_nsmul
        (fun i k ↦ B (iteratedDerivWithin i f s x) (iteratedDerivWithin k g s x)) n).symm
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show n - i + 1 = n + 1 - i by omega]
    · filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
      rw [Pi.add_apply, derivWithin_of_bilinear (hfy.differentiableWithinAt (by simp))
        (hgy.differentiableWithinAt (by simp)), add_comm]

/-- **Leibniz's rule for a continuous bilinear map.** If `f` and `g` are `Cⁿ` at `x`, the `n`-th
derivative at `x` of `y ↦ B (f y) (g y)` is `∑ᵢ (n choose i) B (f⁽ⁱ⁾ x) (g⁽ⁿ⁻ⁱ⁾ x)`. -/
theorem iteratedDeriv_of_bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : 𝕜 → E} {g : 𝕜 → F} {n : ℕ}
    {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    iteratedDeriv n (fun y ↦ B (f y) (g y)) x =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i • B (iteratedDeriv i f x) (iteratedDeriv (n - i) g x) := by
  simpa only [iteratedDerivWithin_univ] using B.iteratedDerivWithin_of_bilinear (Set.mem_univ x)
    uniqueDiffOn_univ hf.contDiffWithinAt hg.contDiffWithinAt

end Bilinear

end ContinuousLinearMap
