/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The principal branch of the generalized hypergeometric function

Mathlib's `Complex.regularizedHGFun a b z` is the sum of the regularized hypergeometric series
`𝐅(𝐚; 𝐛; z) = ∑ₙ (a₁)ₙ ⋯ (a_p)ₙ zⁿ/(Γ(b₁ + n) ⋯ Γ(b_q + n) n!)`, where `p = a.card` and
`q = b.card`. It converges on the whole plane when `p ≤ q`. When `p = q + 1` a series that does not
terminate has radius of convergence `1`, and outside the closed disk Mathlib's value is that of a
divergent sum. For `p = q + 1` the
function `𝐅(𝐚; 𝐛; ·)` is instead the principal branch: the holomorphic function on the cut plane
`ℂ \ [1, ∞) = {z | 1 - z ∈ slitPlane}` that equals the series on the unit disk.

This file defines that notion, `Complex.IsPrincipalContinuation a b f`, and the functions
`Complex.regularizedGeneralizedHypergeometric a b` (`𝐅`) and `Complex.generalizedHypergeometric a b`
(`F = Γ(b₁) ⋯ Γ(b_q) 𝐅`). A principal continuation is unique on the cut plane, since the cut plane
is open, connected and contains the disk. For `p = q + 1`, `𝐅(𝐚; 𝐛; z)` is the value at `z` of a
chosen principal continuation when one exists and `1 - z ∈ slitPlane`, and the junk value `0`
otherwise; for `p ≠ q + 1` it is Mathlib's series.

It also shows that `₁F₀(a; ; z) = (1 - z)^{-a}` is a principal continuation, and that the two
shift relations of `TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Shift.lean` carry
principal continuations with raised parameters to one with the original parameters, keeping the
numbers of upper and lower parameters fixed. Constructing principal continuations for every
`p = q + 1` also needs Euler's integral, which raises `q`; that is done in
`TauCeti/Analysis/SpecialFunctions/GeneralizedHypergeometric/EulerIntegral.lean`.

## Main definitions

* `Complex.IsPrincipalContinuation a b f`: `f` is holomorphic on the cut plane and equals
  `regularizedHGFun a b` on the unit disk.
* `Complex.regularizedGeneralizedHypergeometric a b z`: the regularized function `𝐅(𝐚; 𝐛; z)`
  (DLMF 16.2.5).
* `Complex.generalizedHypergeometric a b z`: the function `F(𝐚; 𝐛; z)` (DLMF 16.2.1).
* `Complex.hgDomain a b`: the domain of `𝐅(𝐚; 𝐛; ·)`, the cut plane when `p = q + 1` and the
  whole plane when `p ≤ q`.

## Main results

* `Complex.IsPrincipalContinuation.eqOn`: two principal continuations agree on the cut plane.
* `Complex.IsPrincipalContinuation.eqOn_regularizedGeneralizedHypergeometric`: for `p = q + 1`,
  `𝐅(𝐚; 𝐛; ·)` agrees with every principal continuation on the cut plane.
* `Complex.isPrincipalContinuation_regularizedHGFun_of_card_le`: for `p ≤ q`, Mathlib's series is a
  principal continuation.
* `Complex.isPrincipalContinuation_singleton_zero`,
  `Complex.regularizedGeneralizedHypergeometric_singleton_zero`: `𝐅(a; ; z) = (1 - z)^{-a}` on the
  cut plane.
* `Complex.IsPrincipalContinuation.shift_bottom`, `Complex.IsPrincipalContinuation.shift_top`: the
  shift relations build a principal continuation from principal continuations with a raised
  lower, respectively upper, parameter.
* `Complex.not_isPrincipalContinuation_regularizedHGFun_singleton_one_zero`: Mathlib's series
  `regularizedHGFun {1} 0` is not a principal continuation.
* `Complex.isPreconnected_slitPlane_inter_hgDomain`: the domain cut along `(-∞, 0]` is preconnected.
* `Complex.eqOn_hgDomain_of_eqOn_ball`: two functions holomorphic on `Complex.hgDomain a b` that
  agree on the unit disk agree on the domain.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1.
* NIST Digital Library of Mathematical Functions, §16.2, equations 16.2.1 and 16.2.5.
-/

public section

noncomputable section

open Set

namespace Complex

/-- `f` is a principal continuation of the regularized hypergeometric series
`∑ₙ regularizedHGFunCoeff a b n zⁿ`: it is holomorphic on the cut plane `ℂ \ [1, ∞)`, written
`{z | 1 - z ∈ slitPlane}`, and equals Mathlib's sum `regularizedHGFun a b` of the series on the
open unit disk. Such a function is unique on the cut plane (`IsPrincipalContinuation.eqOn`). -/
structure IsPrincipalContinuation (a b : Multiset ℂ) (f : ℂ → ℂ) : Prop where
  /-- A principal continuation is holomorphic on the cut plane. -/
  differentiableOn : DifferentiableOn ℂ f {z | 1 - z ∈ slitPlane}
  /-- A principal continuation equals the series on the open unit disk. -/
  eqOn_ball : EqOn f (regularizedHGFun a b) (Metric.ball 0 1)

namespace IsPrincipalContinuation

variable {a b : Multiset ℂ} {f g : ℂ → ℂ}

/-- Uniqueness of the principal continuation: two principal continuations of the same series
agree on the cut plane. -/
theorem eqOn (hf : IsPrincipalContinuation a b f) (hg : IsPrincipalContinuation a b g) :
    EqOn f g {z | 1 - z ∈ slitPlane} :=
  eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (hf.differentiableOn.analyticOnNhd isOpen_setOf_one_sub_mem_slitPlane)
    (hg.differentiableOn.analyticOnNhd isOpen_setOf_one_sub_mem_slitPlane)
    (hf.eqOn_ball.trans hg.eqOn_ball.symm)

/-- A function that agrees with a principal continuation on the cut plane is a principal
continuation. -/
theorem congr (hf : IsPrincipalContinuation a b f) (h : EqOn f g {z | 1 - z ∈ slitPlane}) :
    IsPrincipalContinuation a b g where
  differentiableOn := hf.differentiableOn.congr fun _ hz => (h hz).symm
  eqOn_ball _ hz :=
    (h (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1 hz))).symm.trans
      (hf.eqOn_ball hz)

end IsPrincipalContinuation

/-- `IsPrincipalContinuation a b f` unfolds to the conjunction of its two fields: `f` is
holomorphic on the cut plane and equals `regularizedHGFun a b` on the open unit disk. -/
theorem isPrincipalContinuation_iff {a b : Multiset ℂ} {f : ℂ → ℂ} :
    IsPrincipalContinuation a b f ↔
      DifferentiableOn ℂ f {z | 1 - z ∈ slitPlane} ∧
        EqOn f (regularizedHGFun a b) (Metric.ball 0 1) :=
  ⟨fun h => ⟨h.differentiableOn, h.eqOn_ball⟩, fun h => ⟨h.1, h.2⟩⟩

/-- If the regularized hypergeometric series has infinite radius of convergence, its sum is a
principal continuation of itself. This is the case when `a.card ≤ b.card`
(`Complex.isPrincipalContinuation_regularizedHGFun_of_card_le`) and when the series terminates
(`Complex.radius_regularizedHGFunSeries_eq_top_of_finite`). -/
theorem isPrincipalContinuation_regularizedHGFun {a b : Multiset ℂ}
    (h : (regularizedHGFunSeries a b).radius = ⊤) :
    IsPrincipalContinuation a b (regularizedHGFun a b) where
  differentiableOn z _ :=
    ((regularizedHGFunSeries a b).analyticOnNhd z (by simp [h])).differentiableAt
      |>.differentiableWithinAt
  eqOn_ball := eqOn_refl _ _

/-- When there are at most as many upper as lower parameters, the entire function
`regularizedHGFun a b` is a principal continuation of its series. -/
theorem isPrincipalContinuation_regularizedHGFun_of_card_le {a b : Multiset ℂ}
    (h : a.card ≤ b.card) : IsPrincipalContinuation a b (regularizedHGFun a b) :=
  isPrincipalContinuation_regularizedHGFun (radius_regularizedHGFunSeries_eq_top h)

open scoped Classical in
/-- The regularized generalized hypergeometric function `𝐅(𝐚; 𝐛; z)` (DLMF 16.2.5), with
`p = a.card` upper and `q = b.card` lower parameters. For `p ≠ q + 1` it is Mathlib's series
`regularizedHGFun a b z`, which for `p ≤ q` converges everywhere and for `p > q + 1` is the
classical function only when the series terminates. For `p = q + 1` it is the principal branch:
on the cut plane `1 - z ∈ slitPlane` it is the value of a principal continuation of the series
(see `Complex.IsPrincipalContinuation.eqOn_regularizedGeneralizedHypergeometric`), which always
exists (`Complex.exists_isPrincipalContinuation`). Off the cut plane it takes the junk value `0`. -/
def regularizedGeneralizedHypergeometric (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  if a.card = b.card + 1 then
    if h : ∃ f, IsPrincipalContinuation a b f then
      if 1 - z ∈ slitPlane then h.choose z else 0
    else 0
  else regularizedHGFun a b z

/-- The generalized hypergeometric function `F(𝐚; 𝐛; z) = Γ(b₁) ⋯ Γ(b_q) 𝐅(𝐚; 𝐛; z)`
(DLMF 16.2.1). When some lower parameter lies in `{0, -1, -2, …}` it is `0`, Mathlib's junk value
of `Γ` at its poles; the classical function does not exist there. -/
def generalizedHypergeometric (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  (b.map Gamma).prod * regularizedGeneralizedHypergeometric a b z

/-- `F(𝐚; 𝐛; z) = Γ(b₁) ⋯ Γ(b_q) 𝐅(𝐚; 𝐛; z)`, the defining formula. -/
theorem generalizedHypergeometric_def (a b : Multiset ℂ) (z : ℂ) :
    generalizedHypergeometric a b z =
      (b.map Gamma).prod * regularizedGeneralizedHypergeometric a b z :=
  (rfl)

/-- Unless there is exactly one more upper than lower parameter, `𝐅(𝐚; 𝐛; z)` is Mathlib's
series `regularizedHGFun a b z`. -/
@[simp]
theorem regularizedGeneralizedHypergeometric_of_card_ne {a b : Multiset ℂ}
    (h : a.card ≠ b.card + 1) (z : ℂ) :
    regularizedGeneralizedHypergeometric a b z = regularizedHGFun a b z := by
  simp [regularizedGeneralizedHypergeometric, h]

/-- For `p = q + 1`, `𝐅(𝐚; 𝐛; z)` takes the junk value `0` off the cut plane, that is, for
real `z ≥ 1`. -/
theorem regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : 1 - z ∉ slitPlane) :
    regularizedGeneralizedHypergeometric a b z = 0 := by
  simp [regularizedGeneralizedHypergeometric, h, hz]

/-- For `p = q + 1`, `𝐅(𝐚; 𝐛; ·)` agrees on the cut plane with every principal continuation of
the series. -/
theorem IsPrincipalContinuation.eqOn_regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    {f : ℂ → ℂ} (hf : IsPrincipalContinuation a b f) (h : a.card = b.card + 1) :
    EqOn (regularizedGeneralizedHypergeometric a b) f {z | 1 - z ∈ slitPlane} := by
  have he : ∃ f, IsPrincipalContinuation a b f := ⟨f, hf⟩
  intro z hz
  have hz' : 1 - z ∈ slitPlane := hz
  simp only [regularizedGeneralizedHypergeometric, h, he, hz', ↓reduceIte, ↓reduceDIte]
  exact he.choose_spec.eqOn hf hz

/-- For `p = q + 1`, if the series has a principal continuation then `𝐅(𝐚; 𝐛; ·)` is one. -/
theorem IsPrincipalContinuation.regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    {f : ℂ → ℂ} (hf : IsPrincipalContinuation a b f) (h : a.card = b.card + 1) :
    IsPrincipalContinuation a b (regularizedGeneralizedHypergeometric a b) :=
  hf.congr (hf.eqOn_regularizedGeneralizedHypergeometric h).symm

/-! ### The binomial case `₁F₀` -/

/-- The binomial case of the principal branch: `z ↦ (1 - z)^{-a}`, with the principal power, is the
principal continuation of the binomial series `₁F₀(a; ; z) = ∑ₙ (a)ₙ zⁿ/n!`. -/
theorem isPrincipalContinuation_singleton_zero (a : ℂ) :
    IsPrincipalContinuation {a} 0 fun z => (1 - z) ^ (-a) where
  differentiableOn _ hz :=
    ((differentiableAt_const _).sub differentiableAt_id |>.cpow_const hz).differentiableWithinAt
  eqOn_ball _ hz := (regularizedHGFun_singleton_zero a (mem_ball_zero_iff.1 hz)).symm

/-- `𝐅(a; ; z) = (1 - z)^{-a}` on the cut plane, with the principal power. -/
theorem regularizedGeneralizedHypergeometric_singleton_zero (a : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric {a} 0 z = (1 - z) ^ (-a) :=
  (isPrincipalContinuation_singleton_zero a).eqOn_regularizedGeneralizedHypergeometric (by simp) hz

/-- `F(a; ; z) = (1 - z)^{-a}` on the cut plane, with the principal power. -/
theorem generalizedHypergeometric_singleton_zero (a : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    generalizedHypergeometric {a} 0 z = (1 - z) ^ (-a) := by
  simp [generalizedHypergeometric_def, regularizedGeneralizedHypergeometric_singleton_zero a hz]

/-! ### The shift relations -/

/-- The shift relation raising a lower parameter, for principal continuations: when there is at
most one more upper than lower parameter (`a.card ≤ b.card + 1`), if `f` and `g` are principal
continuations of `𝐅(a₁, 𝐚; b₀ + 1, 𝐛; ·)` and `𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; ·)`, then
`(b₀ - a₁) f + a₁ g` is a principal continuation of `𝐅(a₁, 𝐚; b₀, 𝐛; ·)`. -/
theorem IsPrincipalContinuation.shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {f g : ℂ → ℂ}
    (hf : IsPrincipalContinuation (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) f)
    (hg : IsPrincipalContinuation ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) g) :
    IsPrincipalContinuation (a₁ ::ₘ a) (b₀ ::ₘ b) fun z => (b₀ - a₁) * f z + a₁ * g z where
  differentiableOn := (hf.differentiableOn.const_mul _).add (hg.differentiableOn.const_mul _)
  eqOn_ball z hz := by
    dsimp only
    rw [hf.eqOn_ball hz, hg.eqOn_ball hz]
    exact (regularizedHGFun_shift_bottom h (mem_ball_zero_iff.1 hz)).symm

/-- The shift relation raising an upper parameter, for principal continuations: when there is at
most one more upper than lower parameter (`a.card ≤ b.card + 1`), if `f` and `g` are principal
continuations of `𝐅(a₀ + 1, 𝐚; b₀, 𝐛; ·)` and
`𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; ·)`, then `z ↦ f z - z (𝐚)₁ g z`, where `(𝐚)₁ = a.prod`, is a
principal continuation of `𝐅(a₀, 𝐚; b₀, 𝐛; ·)`. -/
theorem IsPrincipalContinuation.shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {f g : ℂ → ℂ}
    (hf : IsPrincipalContinuation ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) f)
    (hg : IsPrincipalContinuation ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1)) g) :
    IsPrincipalContinuation (a₀ ::ₘ a) (b₀ ::ₘ b) fun z => f z - z * a.prod * g z where
  differentiableOn :=
    hf.differentiableOn.sub ((differentiableOn_id.mul_const _).mul hg.differentiableOn)
  eqOn_ball z hz := by
    dsimp only
    rw [hf.eqOn_ball hz, hg.eqOn_ball hz]
    exact (regularizedHGFun_shift_top h (mem_ball_zero_iff.1 hz)).symm

/-! ### Mathlib's series is not the principal branch -/

/-- Mathlib's `regularizedHGFun {1} 0` equals `1/(1 - z)` on the unit disk, but at `z = -2` it is
the value `0` of the divergent sum `∑ₙ (-2)ⁿ`, while `𝐅(1; ; -2) = 1/3`. So it is not a principal
continuation of its own series. -/
theorem not_isPrincipalContinuation_regularizedHGFun_singleton_one_zero :
    ¬ IsPrincipalContinuation {1} 0 (regularizedHGFun {1} 0) := by
  intro hp
  have hmem : 1 - (-2 : ℂ) ∈ slitPlane := by norm_num [mem_slitPlane_iff]
  have heq := hp.eqOn (isPrincipalContinuation_singleton_zero 1) hmem
  -- The series of `regularizedHGFun {1} 0` at `-2` is `∑ₙ (-2)ⁿ`, which diverges.
  have hns : ¬ Summable fun n : ℕ => regularizedHGFunCoeff {1} 0 n * (-2 : ℂ) ^ n := by
    have h1 (n : ℕ) : (n.factorial : ℂ) / n.factorial = 1 :=
      div_self (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      ascPochhammer_eval_one, Multiset.map_zero, Multiset.prod_zero, mul_one, h1, one_mul]
    rw [summable_geometric_iff_norm_lt_one]
    norm_num
  have h0 : regularizedHGFun {1} 0 (-2) = 0 :=
    (regularizedHGFun_eq_tsum _ _ _).trans (tsum_eq_zero_of_not_summable hns)
  rw [h0, cpow_neg_one] at heq
  norm_num at heq

/-! ### The domain of the principal branch -/

/-- The standard domain of the principal branch `𝐅(𝐚; 𝐛; ·)` when `a.card ≤ b.card + 1`. It is
the cut plane `{z | 1 - z ∈ slitPlane}` when there is exactly one more upper than lower parameter,
and the whole plane when there are at most as many upper as lower parameters. When
`a.card ≥ b.card + 2` the series generally diverges off `0`, and the set is the whole plane by
convention. -/
def hgDomain (a b : Multiset ℂ) : Set ℂ :=
  {z | a.card = b.card + 1 → 1 - z ∈ slitPlane}

/-- The defining formula of `Complex.hgDomain`. -/
theorem hgDomain_def (a b : Multiset ℂ) :
    hgDomain a b = {z | a.card = b.card + 1 → 1 - z ∈ slitPlane} :=
  (rfl)

/-- Membership in `Complex.hgDomain`. -/
@[simp]
theorem mem_hgDomain {a b : Multiset ℂ} {z : ℂ} :
    z ∈ hgDomain a b ↔ (a.card = b.card + 1 → 1 - z ∈ slitPlane) :=
  Iff.rfl

/-- For exactly one more upper than lower parameter, the domain of `𝐅(𝐚; 𝐛; ·)` is the cut
plane. -/
theorem hgDomain_of_card_eq {a b : Multiset ℂ} (h : a.card = b.card + 1) :
    hgDomain a b = {z | 1 - z ∈ slitPlane} := by
  simp [hgDomain, h]

/-- Unless there is exactly one more upper than lower parameter, `Complex.hgDomain a b` is the
whole plane; it is the domain of `𝐅(𝐚; 𝐛; ·)` when `a.card ≤ b.card`. -/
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

/-- The slit domain, that is the domain of `𝐅(𝐚; 𝐛; ·)` without the ray `(-∞, 0]`, is
preconnected. -/
theorem isPreconnected_slitPlane_inter_hgDomain (a b : Multiset ℂ) :
    IsPreconnected (slitPlane ∩ hgDomain a b) := by
  by_cases h : a.card = b.card + 1
  · rw [hgDomain_of_card_eq h]
    exact isPreconnected_slitPlane_inter_setOf_one_sub_mem_slitPlane
  · rw [hgDomain_of_card_ne h, inter_univ]
    exact (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- Two functions holomorphic on the domain of `𝐅(𝐚; 𝐛; ·)` that agree on the unit disk agree on
the domain: the domain is connected. -/
theorem eqOn_hgDomain_of_eqOn_ball {a b : Multiset ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (hgDomain a b)) (hg : AnalyticOnNhd ℂ g (hgDomain a b))
    (h : EqOn f g (Metric.ball 0 1)) : EqOn f g (hgDomain a b) := by
  by_cases hc : a.card = b.card + 1
  · rw [hgDomain_of_card_eq hc] at hf hg ⊢
    exact eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball hf hg h
  · rw [hgDomain_of_card_ne hc] at hf hg ⊢
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ 0)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) h)

end Complex
