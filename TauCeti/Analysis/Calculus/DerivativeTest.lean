/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen,
Giada Franz, Riccardo Brasca
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Necessary and strict derivative tests

This file records necessary versions of Mathlib's sufficient second-derivative tests. At a local
maximum of a continuous real-valued function, the value `deriv (deriv g) t₀` is nonpositive; at a
local minimum it is nonnegative. On a real normed space the same holds for every diagonal entry
`fderiv ℝ (fderiv ℝ f) x w w` of the Hessian of a function differentiable near a local extremum.
At either kind of extremum,
a direction with zero diagonal Hessian value lies in the kernel of the Hessian.

It also strengthens the conclusion of Mathlib's sufficient second-derivative test: at a critical
point `x₀` with `deriv (deriv f) x₀ > 0` the function has a *strict* local minimum,
`f x₀ < f x` for `x ≠ x₀` near `x₀`, and dually for `deriv (deriv f) x₀ < 0`. Strictness is what
the stability of an equilibrium at a minimum of the energy needs. This goes through a strict
version of Mathlib's first-derivative test `isLocalMin_of_sign_deriv`. When `deriv f` is continuous
on an order-connected set `I`, vanishes at `α ∈ I` with `0 < deriv (deriv f) α`, and vanishes
nowhere else on `I`, connectedness propagates the local sign of `deriv f` to all of `I`; when `f`
is also continuous on `I`, this yields global strict antitonicity to the left of `α` and strict
monotonicity to the right of `α`.

It also records the one-sided first-derivative tests at an endpoint: a function with a local
maximum on `Iic a` at `a` (a maximum *from the left*) has nonnegative left derivative there, and
dually for minima and for maxima and minima from the right on `Ici a`. The maximum from the left
is the time-direction step of the parabolic maximum principle, where the maximum may sit on the
top of the space-time cylinder. The same test along the inward ray `t ↦ x - t • e` turns a lower
bound on difference quotients into a lower bound on a directional derivative, which is the last
step of Hopf's boundary-point lemma.

The finite-dimensional strict second-derivative test is adapted from Giada Franz's
ForTauCeti formalization, with topology compatibility repairs by Riccardo Brasca.

## Main declarations

* `IsLocalMaxOn.hasDerivWithinAt_Iic_nonneg`: the left derivative at a maximum from the left is
  nonnegative.
* `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos`, `IsLocalMaxOn.hasDerivWithinAt_Ici_nonpos`,
  `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg`: the dual endpoint tests.
* `TauCeti.eventually_lt_of_sign_deriv`: the strict first-derivative test.
* `TauCeti.eventually_nhdsGT_lt_of_deriv_pos`: its right-hand half, for a function with positive
  derivative just to the right of `x₀`.
* `TauCeti.eventually_lt_of_deriv_deriv_pos`, `TauCeti.eventually_gt_of_deriv_deriv_neg`: the
  strict second-derivative tests.
* `TauCeti.eventually_nhdsGT_gt_of_hasDerivWithinAt_Ici_neg`: a one-sided strict
  second-derivative test at the left endpoint of `[a, ∞)`, with derivatives taken within `[a, ∞)`.
* `ContDiffAt.min_deriv_deriv_le_of_eventually`: a local comparison by a minimum implies the
  corresponding comparison of second derivatives.
* `ContDiffAt.deriv_deriv_nonpos_of_forall_min_le`: a symmetric local comparison against
  the tangent line forces a nonpositive second derivative.
* `TauCeti.sign_deriv_eq_sign_sub`, `TauCeti.strictAntiOn_Iic_of_deriv_ne_zero`,
  `TauCeti.strictMonoOn_Ici_of_deriv_ne_zero`: global sign of `deriv f` and strict monotonicity on
  each side of a unique nondegenerate critical point on an order-connected set.
* `ContDiffAt.eventually_lt_of_fderiv_eq_zero_of_fderiv_fderiv_pos`: the strict test for a
  positive-definite Hessian on a finite-dimensional real normed space.
* `TauCeti.deriv_deriv_nonpos_of_isLocalMax`: the local-maximum version.
* `TauCeti.deriv_deriv_nonneg_of_isLocalMin`: the local-minimum version.
* `TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax` /
  `TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin`: the Hessian is negative (resp. positive)
  semidefinite on the diagonal at a local maximum (resp. minimum).
* `IsLocalMin.isPosSemidef_fderiv_fderiv`: the Hessian is positive semidefinite.
* `IsLocalExtr.fderiv_fderiv_apply_self_eq_zero_iff`: zero diagonal directions are precisely
  the kernel directions at either kind of local extremum.
* `TauCeti.hasDerivAt_zero_of_isLocalExtr_of_fderiv_eq`: a vanishing derivative from
  coupled partial-derivative identities at a local extremum.
* `TauCeti.le_of_hasDerivWithinAt_of_le_sub`: a lower bound `g t ≤ φ 0 - φ t` for small `t > 0`
  between functions of one variable passes to the right derivatives at `0`.
* `TauCeti.le_fderiv_of_le_sub`: a lower bound `g t ≤ f x - f (x - t • e)` for small `t > 0`
  bounds the directional derivative `fderiv ℝ f x e` below by the right derivative of `g` at `0`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

namespace TauCeti

open Topology

/-- **Necessary second-derivative test.** At a local maximum of a continuous function
`g : ℝ → ℝ`, the value `deriv (deriv g) t₀` is nonpositive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hmax : IsLocalMax g t₀) :
    deriv (deriv g) t₀ ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hd : deriv g t₀ = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g t₀ := isLocalMin_of_deriv_deriv_pos h hd hg
  -- Being both a local minimum and a local maximum, `g` is eventually constant near `t₀`.
  have hconst : g =ᶠ[𝓝 t₀] fun _ => g t₀ := by
    filter_upwards [hmax, hmin] with y hy hy' using le_antisymm hy hy'
  have hderiv : deriv g =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.deriv] with y hy
    simpa using hy
  have hzero : deriv (deriv g) t₀ = 0 := by
    rw [hderiv.deriv_eq]; simp
  linarith

/-- **Necessary second-derivative test, minimum version.** At a local minimum of a continuous
function `g : ℝ → ℝ`, the value `deriv (deriv g) t₀` is nonnegative. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hmin : IsLocalMin g t₀) :
    0 ≤ deriv (deriv g) t₀ := by
  have := deriv_deriv_nonpos_of_isLocalMax (g := -g) hg.neg hmin.neg
  simpa using this

open Filter in
/-- At a local minimum of `a² * u` with `a s ≠ 0`, the reduced first derivative
`a s * deriv u s + 2 * deriv a s * u s` vanishes and the reduced second derivative
`a s ^ 2 * u₂ + (2 * a s * a₂ - 6 * (deriv a s) ^ 2) * u s` is nonnegative. -/
theorem first_and_second_order_conditions_of_isLocalMin_sq_mul {a u : ℝ → ℝ} {s a₂ u₂ : ℝ}
    (ha : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ a t)
    (hu : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ u t)
    (ha₂ : HasDerivAt (deriv a) a₂ s) (hu₂ : HasDerivAt (deriv u) u₂ s)
    (ha0 : a s ≠ 0) (hmin : IsLocalMin (fun t ↦ (a t) ^ 2 * u t) s) :
    (a s) * deriv u s + 2 * deriv a s * u s = 0 ∧
      0 ≤ (a s) ^ 2 * u₂ + (2 * a s * a₂ - 6 * (deriv a s) ^ 2) * u s := by
  let F : ℝ → ℝ := fun t ↦ a t ^ 2 * u t
  let D (t : ℝ) := (2 * a t * deriv a t) * u t + (a t) ^ 2 * deriv u t
  have hD {t : ℝ} (hat : DifferentiableAt ℝ a t) (hut : DifferentiableAt ℝ u t) :
      HasDerivAt F (D t) t := by
    have hF : a ^ 2 * u = F := by
      funext t
      simp only [Pi.mul_apply, Pi.pow_apply, F]
    rw [← hF]
    simpa only [D, F, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hat.hasDerivAt.pow 2).mul hut.hasDerivAt
  have hder := hD ha.self_of_nhds hu.self_of_nhds
  have hFirst : D s = 0 := hder.deriv.symm.trans hmin.deriv_eq_zero
  have hFirstFact : a s * (a s * deriv u s + 2 * deriv a s * u s) = 0 := by
    dsimp only [D] at hFirst
    linarith only [hFirst]
  have hzero := (mul_eq_zero.mp hFirstFact).resolve_left ha0
  refine ⟨hzero, ?_⟩
  have hDeq : deriv F =ᶠ[𝓝 s] D :=
    (ha.and hu).mono fun _ ht ↦ (hD ht.1 ht.2).deriv
  have ha₁ := ha.self_of_nhds.hasDerivAt
  have hu₁ := hu.self_of_nhds.hasDerivAt
  have hD₂raw := (((ha₁.const_mul 2).mul ha₂).mul hu₁).add ((ha₁.pow 2).mul hu₂)
  have hD₂ := hD₂raw.congr_of_eventuallyEq hDeq
  have hSecond := deriv_deriv_nonneg_of_isLocalMin hder.continuousAt hmin
  rw [hD₂.deriv] at hSecond
  simp only [Pi.mul_apply, Pi.pow_apply] at hSecond
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hSecond
  have hcross := congrArg (fun x : ℝ ↦ 4 * deriv a s * x) hzero
  nlinarith only [hSecond, hcross]

open Filter in
/-- The reduced first and second derivative conditions for a local minimum of
`χ(q(s))² * u(s)`, using local differentiability of the outer function and its
second derivative at `q s₀`. -/
theorem first_and_second_order_conditions_of_isLocalMin_sq_comp_mul
    {χ q u : ℝ → ℝ} {s₀ χ₂ q₁ q₂ u₁ u₂ : ℝ}
    (hχ : ∀ᶠ y in 𝓝 (q s₀), DifferentiableAt ℝ χ y)
    (hχ₂ : HasDerivAt (deriv χ) χ₂ (q s₀))
    (hq : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ q s)
    (hu : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ u s)
    (hq₁ : HasDerivAt q q₁ s₀) (hq₂ : HasDerivAt (deriv q) q₂ s₀)
    (hu₁ : HasDerivAt u u₁ s₀) (hu₂ : HasDerivAt (deriv u) u₂ s₀)
    (hc : χ (q s₀) ≠ 0)
    (hmin : IsLocalMin (fun s ↦ χ (q s) ^ 2 * u s) s₀) :
    χ (q s₀) ^ 2 * u₁ + 2 * χ (q s₀) * deriv χ (q s₀) * u s₀ * q₁ = 0 ∧
      0 ≤ χ (q s₀) ^ 2 * u₂ +
        (2 * χ (q s₀) * χ₂ - 6 * deriv χ (q s₀) ^ 2) * u s₀ * q₁ ^ 2 +
        2 * χ (q s₀) * deriv χ (q s₀) * u s₀ * q₂ := by
  let a := χ ∘ q
  have hχq : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ χ (q s) :=
    hq₁.continuousAt.tendsto.eventually hχ
  have ha : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ a s :=
    (hχq.and hq).mono fun s hs ↦ hs.1.comp s hs.2
  have ha₁ := hχ.self_of_nhds.hasDerivAt.comp s₀ hq₁
  have hE : deriv a =ᶠ[𝓝 s₀] fun s ↦ deriv χ (q s) * deriv q s :=
    (hχq.and hq).mono fun s hs ↦ (hs.1.hasDerivAt.comp s hs.2.hasDerivAt).deriv
  have hproduct := (hχ₂.comp s₀ hq₁).mul hq₂
  have ha₂ := hproduct.congr_of_eventuallyEq hE
  obtain ⟨hfirst, hsecond⟩ :=
    first_and_second_order_conditions_of_isLocalMin_sq_mul ha hu ha₂ hu₂ hc hmin
  rw [ha₁.deriv, hu₁.deriv] at hfirst
  rw [ha₁.deriv, hq₁.deriv] at hsecond
  dsimp only [a, Function.comp_apply] at hfirst hsecond ⊢
  constructor
  · linear_combination χ (q s₀) * hfirst
  · nlinarith only [hsecond]

/-- **One-sided first-derivative test.** If `f : ℝ → ℝ` has a local maximum on `Iic a` at `a`,
that is a maximum from the left, then its left derivative at `a` is nonnegative. -/
theorem _root_.IsLocalMaxOn.hasDerivWithinAt_Iic_nonneg {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMaxOn f (Set.Iic a) a) (hf : HasDerivWithinAt f f' (Set.Iic a) a) : 0 ≤ f' := by
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic a) a :=
    mem_posTangentConeAt_of_segment_subset <| by
      rw [segment_symm, segment_eq_Icc (by linarith)]
      exact Set.Icc_subset_Iic_self
  simpa using h.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hy

/-- **One-sided first-derivative test, minimum version.** If `f : ℝ → ℝ` has a local minimum on
`Iic a` at `a`, then its left derivative at `a` is nonpositive. -/
theorem _root_.IsLocalMinOn.hasDerivWithinAt_Iic_nonpos {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMinOn f (Set.Iic a) a) (hf : HasDerivWithinAt f f' (Set.Iic a) a) : f' ≤ 0 := by
  simpa using h.neg.hasDerivWithinAt_Iic_nonneg hf.neg

/-- **One-sided first-derivative test on the right.** If `f : ℝ → ℝ` has a local maximum on
`Ici a` at `a`, that is a maximum from the right, then its right derivative at `a` is
nonpositive. -/
theorem _root_.IsLocalMaxOn.hasDerivWithinAt_Ici_nonpos {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMaxOn f (Set.Ici a) a) (hf : HasDerivWithinAt f f' (Set.Ici a) a) : f' ≤ 0 := by
  have hy : (1 : ℝ) ∈ posTangentConeAt (Set.Ici a) a :=
    mem_posTangentConeAt_of_segment_subset <| by
      rw [segment_eq_Icc (by linarith)]
      exact Set.Icc_subset_Ici_self
  simpa using h.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hy

/-- **One-sided first-derivative test on the right, minimum version.** If `f : ℝ → ℝ` has a
local minimum on `Ici a` at `a`, then its right derivative at `a` is nonnegative. -/
theorem _root_.IsLocalMinOn.hasDerivWithinAt_Ici_nonneg {f : ℝ → ℝ} {f' a : ℝ}
    (h : IsLocalMinOn f (Set.Ici a) a) (hf : HasDerivWithinAt f f' (Set.Ici a) a) : 0 ≤ f' := by
  simpa using h.neg.hasDerivWithinAt_Ici_nonpos hf.neg

/-- **Strict first-derivative test, right-hand half.** If `f : ℝ → ℝ` is continuous at `x₀`
and has positive derivative just to the right of `x₀`, then `f x₀ < f x` just to the right of
`x₀`. -/
theorem eventually_nhdsGT_lt_of_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousAt f x₀)
    (hf : ∀ᶠ x in 𝓝[>] x₀, 0 < deriv f x) : ∀ᶠ x in 𝓝[>] x₀, f x₀ < f x := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hf
  -- `f` is strictly increasing on `[x₀, b)`: continuous there, with positive derivative inside.
  have hmono : StrictMonoOn f (Set.Ico x₀ b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rcases hx.1.eq_or_lt with rfl | hlt
      · exact hc.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero (hsub ⟨hlt, hx.2⟩).ne').continuousAt
          |>.continuousWithinAt
    · rw [interior_Ico] at hx
      exact hsub hx
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx
  exact hmono ⟨le_rfl, hb⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- **Strict first-derivative test.** If `f : ℝ → ℝ` is continuous at `x₀` and, near `x₀`, the
derivative of `f` has the sign of `x - x₀`, then `x₀` is a strict local minimum of `f`:
`f x₀ < f x` for every `x ≠ x₀` close to `x₀`. This strengthens Mathlib's
`isLocalMin_of_sign_deriv`. -/
theorem eventually_lt_of_sign_deriv {f : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousAt f x₀)
    (hf : ∀ᶠ x in 𝓝[≠] x₀, SignType.sign (deriv f x) = SignType.sign (x - x₀)) :
    ∀ᶠ x in 𝓝[≠] x₀, f x₀ < f x := by
  rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
  refine ⟨?_, eventually_nhdsGT_lt_of_deriv_pos hc (deriv_pos_right_of_sign_deriv hf)⟩
  -- To the left of `x₀`, apply the right-hand half to the reflection `x ↦ f (-x)` at `-x₀`.
  have hderiv : ∀ᶠ x in 𝓝[>] (-x₀), 0 < deriv (fun x ↦ f (-x)) x := by
    filter_upwards [tendsto_neg_nhdsGT_neg.eventually (deriv_neg_left_of_sign_deriv hf)]
      with x hx
    rw [deriv_comp_neg]
    exact neg_pos.2 hx
  have hc' : ContinuousAt (fun x ↦ f (-x)) (-x₀) :=
    (by rwa [neg_neg] : ContinuousAt f (-(-x₀))).comp continuousAt_neg
  filter_upwards [tendsto_neg_nhdsLT.eventually (eventually_nhdsGT_lt_of_deriv_pos hc' hderiv)]
    with x hx
  simpa using hx

/-- **Strict second-derivative test.** If `deriv f x₀ = 0` and `deriv (deriv f) x₀ > 0` for a
function `f : ℝ → ℝ` continuous at `x₀`, then `x₀` is a strict local minimum of `f`:
`f x₀ < f x` for every `x ≠ x₀` close to `x₀`. -/
theorem eventually_lt_of_deriv_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ} (hf : 0 < deriv (deriv f) x₀)
    (hd : deriv f x₀ = 0) (hc : ContinuousAt f x₀) : ∀ᶠ x in 𝓝[≠] x₀, f x₀ < f x :=
  eventually_lt_of_sign_deriv hc <| nhdsWithin_le_nhds <|
    eventually_nhdsWithin_sign_eq_of_deriv_pos hf hd

/-- **Strict second-derivative test, maximum version.** If `deriv f x₀ = 0` and
`deriv (deriv f) x₀ < 0` for a function `f : ℝ → ℝ` continuous at `x₀`, then `x₀` is a strict
local maximum of `f`. -/
theorem eventually_gt_of_deriv_deriv_neg {f : ℝ → ℝ} {x₀ : ℝ} (hf : deriv (deriv f) x₀ < 0)
    (hd : deriv f x₀ = 0) (hc : ContinuousAt f x₀) : ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀ := by
  simpa using eventually_lt_of_deriv_deriv_pos (f := (-f ·)) (by simpa) (by simpa) hc.neg

/-- **One-sided strict second-derivative test.** Let `f : ℝ → ℝ` have derivative `f' x` within
`[a, ∞)` at every `x ≥ a` near `a`, with `f' a ≤ 0`, and let `f'` have a negative derivative within
`[a, ∞)` at `a`. Then `f x < f a` for every `x > a` close to `a`. -/
theorem eventually_nhdsGT_gt_of_hasDerivWithinAt_Ici_neg {f f' : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ x in 𝓝[≥] a, HasDerivWithinAt f (f' x) (Set.Ici a) x) (ha : f' a ≤ 0)
    (hf' : HasDerivWithinAt f' c (Set.Ici a) a) (hc : c < 0) : ∀ᶠ x in 𝓝[>] a, f x < f a := by
  obtain ⟨u, hau, hu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hf
  obtain ⟨u', hau', hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hf'.mono Set.Ioi_subset_Ici_self).eventually_lt_of_neg hc)
  have hd : ∀ y ∈ Set.Ico a u, HasDerivWithinAt f (f' y) (Set.Ici a) y := hu
  have hneg : ∀ y ∈ Set.Ioo a u', f' y < f' a := hu'
  filter_upwards [Ioo_mem_nhdsGT (lt_min hau hau')] with x hx
  have hxu : x < u := hx.2.trans_le (min_le_left _ _)
  have hxu' : x < u' := hx.2.trans_le (min_le_right _ _)
  -- On `[a, x]` the function `f` is differentiable, with negative derivative on `(a, x)`.
  have hanti : StrictAntiOn f (Set.Icc a x) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc a x)
      (fun y hy ↦ (hd y ⟨hy.1, hy.2.trans_lt hxu⟩).continuousWithinAt.mono
        Set.Icc_subset_Ici_self) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [interior_Icc] at hy
      exact (hd y ⟨hy.1.le, hy.2.trans hxu⟩).mono
        (interior_subset.trans Set.Icc_subset_Ici_self)
    · rw [interior_Icc] at hy
      exact (hneg y ⟨hy.1, hy.2.trans hxu'⟩).trans_le ha
  exact hanti (Set.left_mem_Icc.2 hx.1.le) (Set.right_mem_Icc.2 hx.1.le) hx.1

/-- If `min (a σ - a x₀) (b σ - b x₀) ≤ v σ - v x₀` near `x₀`, for functions that are
`C²` at `x₀` with the same derivative there, then `min (a'' x₀) (b'' x₀) ≤ v'' x₀`. -/
theorem _root_.ContDiffAt.min_deriv_deriv_le_of_eventually {a b v : ℝ → ℝ} {x₀ : ℝ}
    (ha : ContDiffAt ℝ 2 a x₀)
    (hb : ContDiffAt ℝ 2 b x₀) (hv : ContDiffAt ℝ 2 v x₀)
    (h : ∀ᶠ σ in 𝓝 x₀, min (a σ - a x₀) (b σ - b x₀) ≤ v σ - v x₀)
    (ha₁ : deriv a x₀ = deriv v x₀) (hb₁ : deriv b x₀ = deriv v x₀) :
    min (deriv (deriv a) x₀) (deriv (deriv b) x₀) ≤ deriv (deriv v) x₀ := by
  by_contra! hlt
  have key {u : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u x₀) (hu₁ : deriv u x₀ = deriv v x₀)
      (hu₂ : deriv (deriv v) x₀ < deriv (deriv u) x₀) :
      ∀ᶠ σ in 𝓝[≠] x₀, v σ - v x₀ < u σ - u x₀ := by
    have h1 : deriv (fun σ ↦ u σ - v σ) x₀ = 0 := by
      rw [deriv_fun_sub (hu.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero), hu₁,
        sub_self]
    have h2 : 0 < deriv (deriv fun σ ↦ u σ - v σ) x₀ := by
      rw [deriv_deriv_fun_sub hu hv]
      linarith
    filter_upwards [eventually_lt_of_deriv_deriv_pos h2 h1
      (hu.continuousAt.sub hv.continuousAt)] with σ hσ
    linarith
  obtain ⟨σ, h1, h2, h3⟩ := ((key ha ha₁ (lt_min_iff.1 hlt).1).and ((key hb hb₁
    (lt_min_iff.1 hlt).2).and (h.filter_mono nhdsWithin_le_nhds))).exists
  exact (lt_min h1 h2).not_ge h3

/-- If `min (g (x₀ - τ) + τ * g' x₀) (g (x₀ + τ) - τ * g' x₀) ≤ g x₀` for all small `τ ≥ 0`,
where `g` is `C²` at `x₀`, then `g'' x₀ ≤ 0`. -/
theorem _root_.ContDiffAt.deriv_deriv_nonpos_of_forall_min_le {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g x₀) {δ : ℝ} (hδ : 0 < δ) (h : ∀ τ, 0 ≤ τ → τ < δ →
      min (g (x₀ - τ) + τ * deriv g x₀) (g (x₀ + τ) - τ * deriv g x₀) ≤ g x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  set G : ℝ → ℝ := fun s ↦ g (x₀ + s) - s * deriv g x₀
  have hg0 : ContDiffAt ℝ 2 g (x₀ + 0) := by rwa [add_zero]
  have hshift : ContDiffAt ℝ 2 (fun s : ℝ ↦ g (x₀ + s)) 0 :=
    hg0.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hGc : ContDiffAt ℝ 2 G 0 := hshift.sub (by fun_prop)
  have hG1 : deriv G 0 = 0 := by
    rw [deriv_fun_sub (hshift.differentiableAt two_ne_zero) (by fun_prop),
      deriv_comp_const_add, add_zero]
    simp
  have hG2 : deriv (deriv G) 0 = deriv (deriv g) x₀ := by
    rw [deriv_deriv_fun_sub hshift (by fun_prop)]
    have h1 : deriv (fun s : ℝ ↦ g (x₀ + s)) = fun s ↦ deriv g (x₀ + s) :=
      funext fun s ↦ deriv_comp_const_add g x₀ s
    rw [h1, deriv_comp_const_add, add_zero]
    simp
  have hneg : (fun σ ↦ G (-σ)) = fun σ ↦ G (-1 * σ) := by simp
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), min (G σ - G 0) (G (-σ) - G (-0)) ≤ G 0 - G 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with σ hσ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hσ
    rcases le_total 0 σ with h0 | h0
    · have := h σ h0 (lt_of_abs_lt hσ)
      simp only [G, add_zero, zero_mul, sub_zero, neg_zero] at this ⊢
      rcases min_le_iff.1 this with h' | h'
      · exact min_le_of_right_le (by rw [← sub_eq_add_neg]; linarith)
      · exact min_le_of_left_le (by linarith)
    · have := h (-σ) (neg_nonneg.2 h0) (by rw [abs_lt] at hσ; linarith)
      simp only [G, add_zero, zero_mul, sub_zero, neg_zero] at this ⊢
      rcases min_le_iff.1 this with h' | h'
      · exact min_le_of_left_le (by rw [← sub_neg_eq_add]; linarith)
      · exact min_le_of_right_le (by linarith)
  have hGc' : ContDiffAt ℝ 2 G (-0) := by rwa [neg_zero]
  have key := hGc.min_deriv_deriv_le_of_eventually (b := fun σ ↦ G (-σ)) (v := fun _ ↦ G 0)
    (hGc'.comp (f := fun σ : ℝ ↦ -σ) 0 contDiff_neg.contDiffAt) contDiffAt_const
    hev (by simp [hG1]) (by simp [deriv_comp_neg, hG1])
  rw [hneg, deriv_deriv_comp_mul_left, mul_zero, hG2] at key
  simpa using key

/-- **Global sign of `deriv f` around a unique critical point.** On an order-connected set `I`, if
`deriv f` is continuous on `I`, vanishes at `α ∈ I` with `0 < deriv (deriv f) α`, and vanishes
nowhere else on `I`, then `deriv f t` has the sign of `t - α` at every `t ∈ I`. -/
theorem sign_deriv_eq_sign_sub {f : ℝ → ℝ} {I : Set ℝ} {α t : ℝ} (hord : Set.OrdConnected I)
    (hα : α ∈ I) (hf' : ContinuousOn (deriv f) I) (hfα : deriv f α = 0)
    (hf'' : 0 < deriv (deriv f) α) (hne : ∀ u ∈ I, u ≠ α → deriv f u ≠ 0) (ht : t ∈ I) :
    SignType.sign (deriv f t) = SignType.sign (t - α) := by
  have hloc := eventually_nhdsWithin_sign_eq_of_deriv_pos hf'' hfα
  rcases lt_trichotomy t α with hlt | rfl | hgt
  · obtain ⟨u, hu_sign, htu, huα⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds hloc).and (Ioo_mem_nhdsLT hlt)).exists
    have huI : u ∈ I ∩ Set.Iio α := ⟨hord.out ht hα ⟨htu.le, huα.le⟩, huα⟩
    have hconn : IsPreconnected (I ∩ Set.Iio α) := (hord.inter Set.ordConnected_Iio).isPreconnected
    rw [hconn.sign_eq_of_continuousOn (hf'.mono Set.inter_subset_left)
      (fun z hz => hne z hz.1 hz.2.ne) ⟨ht, hlt⟩ huI, hu_sign,
      sign_neg (sub_neg.mpr huα), sign_neg (sub_neg.mpr hlt)]
  · simp [hfα]
  · obtain ⟨u, hu_sign, hαu, hut⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds hloc).and (Ioo_mem_nhdsGT hgt)).exists
    have huI : u ∈ I ∩ Set.Ioi α := ⟨hord.out hα ht ⟨hαu.le, hut.le⟩, hαu⟩
    have hconn : IsPreconnected (I ∩ Set.Ioi α) := (hord.inter Set.ordConnected_Ioi).isPreconnected
    rw [hconn.sign_eq_of_continuousOn (hf'.mono Set.inter_subset_left)
      (fun z hz => hne z hz.1 hz.2.ne') ⟨ht, hgt⟩ huI, hu_sign,
      sign_pos (sub_pos.mpr hαu), sign_pos (sub_pos.mpr hgt)]

/-- On an order-connected set `I`, a continuous function `f` with continuous derivative vanishing
only at `α ∈ I` and satisfying `0 < deriv (deriv f) α` is strictly decreasing on `I ∩ (-∞, α]`. -/
theorem strictAntiOn_Iic_of_deriv_ne_zero {f : ℝ → ℝ} {I : Set ℝ} {α : ℝ}
    (hord : Set.OrdConnected I) (hα : α ∈ I) (hf : ContinuousOn f I)
    (hf' : ContinuousOn (deriv f) I) (hfα : deriv f α = 0) (hf'' : 0 < deriv (deriv f) α)
    (hne : ∀ u ∈ I, u ≠ α → deriv f u ≠ 0) :
    StrictAntiOn f (I ∩ Set.Iic α) := by
  refine strictAntiOn_of_deriv_neg (hord.convex.inter (convex_Iic α))
    (hf.mono Set.inter_subset_left) fun t ht => ?_
  rw [interior_inter, interior_Iic] at ht
  have hsign := sign_deriv_eq_sign_sub hord hα hf' hfα hf'' hne (interior_subset ht.1)
  rwa [sign_neg (sub_neg.mpr ht.2), sign_eq_neg_one_iff] at hsign

/-- On an order-connected set `I`, a continuous function `f` with continuous derivative vanishing
only at `α ∈ I` and satisfying `0 < deriv (deriv f) α` is strictly increasing on `I ∩ [α, ∞)`. -/
theorem strictMonoOn_Ici_of_deriv_ne_zero {f : ℝ → ℝ} {I : Set ℝ} {α : ℝ}
    (hord : Set.OrdConnected I) (hα : α ∈ I) (hf : ContinuousOn f I)
    (hf' : ContinuousOn (deriv f) I) (hfα : deriv f α = 0) (hf'' : 0 < deriv (deriv f) α)
    (hne : ∀ u ∈ I, u ≠ α → deriv f u ≠ 0) :
    StrictMonoOn f (I ∩ Set.Ici α) := by
  refine strictMonoOn_of_deriv_pos (hord.convex.inter (convex_Ici α))
    (hf.mono Set.inter_subset_left) fun t ht => ?_
  rw [interior_inter, interior_Ici] at ht
  have hsign := sign_deriv_eq_sign_sub hord hα hf' hfα hf'' hne (interior_subset ht.1)
  rwa [sign_pos (sub_pos.mpr ht.2), sign_eq_one_iff] at hsign

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- At a local minimum of a function differentiable near `x`, every diagonal Hessian entry
is nonnegative. If the first derivative is not differentiable at `x`, the Hessian is zero by
Mathlib's convention for the totalized derivative. -/
theorem fderiv_fderiv_self_nonneg_of_isLocalMin
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hmin : IsLocalMin f x)
    (w : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x w w := by
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  · let a : ℝ → E := fun t ↦ x + t • w
    have ha (t : ℝ) : HasDerivAt a w t := by
      simpa only [a, id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    have ha0 : a 0 = x := by simp only [a, zero_smul, add_zero]
    have hsecond : deriv (deriv (f ∘ a)) 0 = fderiv ℝ (fderiv ℝ f) x w w := by
      simpa only [a, Function.comp_def, zero_smul, add_zero] using
        (DifferentiableAt.hasDerivAt_deriv_comp_add_smul
          (x := x) (t := (0 : ℝ)) (y := w) (by simpa using hD)
          (by simpa using hf)).deriv
    have hminA : IsLocalMin f (a 0) := ha0.symm ▸ hmin
    have hc : ContinuousAt f (a 0) := ha0.symm ▸ hf.self_of_nhds.continuousAt
    have h := deriv_deriv_nonneg_of_isLocalMin (hc.comp (ha 0).continuousAt)
      (hminA.comp_continuous (ha 0).continuousAt)
    rwa [hsecond] at h
  · simp [fderiv_zero_of_not_differentiableAt hD]

/-- At a local maximum of a function differentiable near `x`, every diagonal Hessian entry
is nonpositive. -/
theorem fderiv_fderiv_self_nonpos_of_isLocalMax
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hmax : IsLocalMax f x)
    (w : E) : fderiv ℝ (fderiv ℝ f) x w w ≤ 0 := by
  have h := fderiv_fderiv_self_nonneg_of_isLocalMin (hf.mono fun _ hy ↦ hy.neg) hmax.neg w
  rw [fderiv_fderiv_neg] at h
  simpa only [neg_apply, neg_nonneg] using h

/-- The Hessian at a local minimum is a positive semidefinite bilinear form, assuming
only differentiability of the function near the minimum. -/
theorem _root_.IsLocalMin.isPosSemidef_fderiv_fderiv (hmin : IsLocalMin f x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    (fderiv ℝ (fderiv ℝ f) x).toBilinForm.IsPosSemidef := by
  refine ⟨⟨fun v w ↦ ?_⟩, ⟨fderiv_fderiv_self_nonneg_of_isLocalMin hf hmin⟩⟩
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  · exact second_derivative_symmetric_of_eventually_of_real
      (hf.mono fun _ hy ↦ hy.hasFDerivAt) hD.hasFDerivAt v w
  · simp [fderiv_zero_of_not_differentiableAt hD]

/-- At a local extremum of a function differentiable nearby, a Hessian direction has zero
diagonal value exactly when it lies in the kernel of the Hessian. This eliminates mixed
second-variation terms without assuming continuity of the second derivative. -/
theorem _root_.IsLocalExtr.fderiv_fderiv_apply_self_eq_zero_iff (hextr : IsLocalExtr f x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) {v : E} :
    fderiv ℝ (fderiv ℝ f) x v v = 0 ↔ fderiv ℝ (fderiv ℝ f) x v = 0 := by
  have hmin {g : E → ℝ} (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
      (h : IsLocalMin g x) :
      fderiv ℝ (fderiv ℝ g) x v v = 0 ↔ fderiv ℝ (fderiv ℝ g) x v = 0 := by
    have hB := h.isPosSemidef_fderiv_fderiv hg
    have heq := (fderiv ℝ (fderiv ℝ g) x).toBilinForm.apply_apply_same_eq_zero_iff
      hB.isNonneg.nonneg (LinearMap.BilinForm.isSymm_iff.mp hB.isSymm) (x := v)
    constructor
    · intro hv
      have hker := heq.mp hv
      ext w
      exact congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L w) hker
    · intro hv
      simp [hv]
  rcases hextr with h | h
  · exact hmin hf h
  · have heq := hmin (hf.mono fun _ hy ↦ hy.neg) h.neg
    rw [fderiv_fderiv_neg] at heq
    simpa only [neg_apply, neg_eq_zero] using heq

/-- **Difference quotients bound a one-sided derivative.** Let `φ` have right derivative `-d` at
`0`, and let `g` vanish at `0` and have right derivative `κ` there. If `g t ≤ φ 0 - φ t` for
`0 < t ≤ δ`, then `κ ≤ d`. -/
theorem le_of_hasDerivWithinAt_of_le_sub {φ g : ℝ → ℝ} {κ d δ : ℝ} (hδ : 0 < δ)
    (hφ : HasDerivWithinAt φ (-d) (Set.Ici 0) 0) (hg : HasDerivWithinAt g κ (Set.Ici 0) 0)
    (hg0 : g 0 = 0) (hle : ∀ t ∈ Set.Ioc 0 δ, g t ≤ φ 0 - φ t) :
    κ ≤ d := by
  -- The difference `φ 0 - φ t - g t` has a minimum from the right at `t = 0`.
  have hmin : IsLocalMinOn (fun t ↦ φ 0 - φ t - g t) (Set.Ici 0) 0 := by
    filter_upwards [Icc_mem_nhdsGE hδ] with t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact le_rfl
    · simp only [sub_self, hg0]
      linarith [hle t ⟨ht0, ht.2⟩]
  have h := hmin.hasDerivWithinAt_Ici_nonneg ((hφ.const_sub (φ 0)).sub hg)
  linarith

/-- **Difference quotients bound the directional derivative.** Let `f` be differentiable at `x`,
and let `g` vanish at `0` and have right derivative `κ` there. If `g t ≤ f x - f (x - t • e)` for
`0 < t ≤ δ`, then `κ ≤ fderiv ℝ f x e`. -/
theorem le_fderiv_of_le_sub {g : ℝ → ℝ} {e : E} {κ δ : ℝ} (hδ : 0 < δ)
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivWithinAt g κ (Set.Ici 0) 0) (hg0 : g 0 = 0)
    (hle : ∀ t ∈ Set.Ioc 0 δ, g t ≤ f x - f (x - t • e)) :
    κ ≤ fderiv ℝ f x e := by
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • e) (-e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub x
  have hray : HasDerivAt (fun t : ℝ ↦ f (x - t • e)) (-fderiv ℝ f x e) 0 := by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline (by simp)
    rwa [map_neg] at h
  exact le_of_hasDerivWithinAt_of_le_sub hδ hray.hasDerivWithinAt hg hg0 (by simpa using hle)

open Filter Metric Set

/-- A positive linear lower bound on the decrease along the inward ray forces a
positive outward derivative at a differentiable endpoint. -/
theorem fderiv_pos_of_exists_pos_mul_le_sub {u : E → ℝ} {x e : E}
    (hderiv : DifferentiableAt ℝ u x)
    (h : ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u x - u (x - t • e)) :
    0 < fderiv ℝ u x e := by
  obtain ⟨κ, hκ, δ, hδ, hray⟩ := h
  -- The linear rate `κ` bounds the outward derivative.
  have hg : HasDerivWithinAt (fun t : ℝ ↦ κ * t) κ (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).hasDerivWithinAt
  exact hκ.trans_le (le_fderiv_of_le_sub (half_pos hδ) hderiv hg (mul_zero κ)
    fun t ht ↦ hray t ⟨ht.1, ht.2.trans_lt (half_lt_self hδ)⟩)

/-- If the outward derivatives along an inward ray converge to `d`, the restriction
to the ray has right derivative `-d` at its endpoint. Continuity and differentiability
are needed only along the ray for small positive parameters. -/
theorem hasDerivWithinAt_sub_smul_of_tendsto_fderiv {u : E → ℝ} {x₀ e : E} {d : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝[>] (0 : ℝ))
    (hcont : ContinuousWithinAt (fun t : ℝ ↦ u (x₀ - t • e)) s 0)
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u (x₀ - t • e))
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (x₀ - t • e) e) (𝓝[>] 0) (𝓝 d)) :
    HasDerivWithinAt (fun t : ℝ ↦ u (x₀ - t • e)) (-d) (Ici 0) 0 := by
  let f := fun t : ℝ ↦ u (x₀ - t • e)
  have hf (t : ℝ) (ht : t ∈ s) : HasDerivAt f (-fderiv ℝ u (x₀ - t • e) e) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ - s • e) (-e) t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_sub x₀
    have h' := (hu t ht).hasFDerivAt.comp_hasDerivAt t hline
    rwa [map_neg] at h'
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) hcont hs
    (hd.neg.congr' (by filter_upwards [hs] with t ht using (hf t ht).deriv.symm))

/-- At a boundary point of a ball, a positive linear decrease along the inward radius
forces any limit of the outward derivatives on that radius to be positive. -/
theorem pos_of_tendsto_fderiv_of_exists_pos_mul_le_sub {u : E → ℝ} {y e : E} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousWithinAt u (ball y R) (y + R • e))
    (hu : ∀ x ∈ ball y R, DifferentiableAt ℝ u x)
    (hd : Tendsto (fun t : ℝ ↦ fderiv ℝ u (y + R • e - t • e) e) (𝓝[>] 0) (𝓝 d))
    (h : ∃ κ > 0, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, κ * t ≤ u (y + R • e) - u (y + R • e - t • e)) :
    0 < d := by
  obtain ⟨κ, hκ, δ, hδ, hray⟩ := h
  set x₀ := y + R • e with hx₀
  let f := fun t : ℝ ↦ u (x₀ - t • e)
  have hball : MapsTo (fun t : ℝ ↦ x₀ - t • e) (Ioo 0 R) (ball y R) := by
    intro t ht
    rw [mem_ball, dist_eq_norm, show x₀ - t • e - y = (R - t) • e by
      rw [sub_smul, hx₀]; abel]
    simp [norm_smul, he, abs_of_pos (sub_pos.mpr ht.2), ht.1]
  have hf0 : HasDerivWithinAt f (-d) (Ici 0) 0 :=
    hasDerivWithinAt_sub_smul_of_tendsto_fderiv (Ioo_mem_nhdsGT hR)
      (hcont.comp_of_eq (by fun_prop) hball (by simp)) (fun _ ht ↦ hu _ (hball ht)) hd
  have hg : HasDerivWithinAt (fun t : ℝ ↦ κ * t) κ (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul κ).hasDerivWithinAt
  exact hκ.trans_le (le_of_hasDerivWithinAt_of_le_sub (half_pos hδ) hf0 hg (mul_zero κ)
    fun t ht ↦ by simpa [f] using hray t ⟨ht.1, ht.2.trans_lt (half_lt_self hδ)⟩)

end NormedSpace

section Variation

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a local extremum `(r, x)` of `C`, suppose its horizontal partial is `R t (u t)`
and its vertical partial is `R t` near `r`. If `u t → 0`, differentiability of the first
derivative of `C` implies that `R` has derivative zero at `r`. -/
theorem hasDerivAt_zero_of_isLocalExtr_of_fderiv_eq
    {C : ℝ × E → ℝ} {u : ℝ → E} {R : ℝ → E →L[ℝ] ℝ} {r : ℝ} {x : E}
    (hC : ∀ᶠ p in 𝓝 (r, x), DifferentiableAt ℝ C p)
    (hDC : DifferentiableAt ℝ (fderiv ℝ C) (r, x)) (hextr : IsLocalExtr C (r, x))
    (hu : Tendsto u (𝓝[≠] r) (𝓝 0))
    (hfirst : ∀ᶠ t in 𝓝 r, fderiv ℝ C (t, x) (1, 0) = R t (u t))
    (hsecond : ∀ᶠ t in 𝓝 r, ∀ v, fderiv ℝ C (t, x) (0, v) = R t v) :
    HasDerivAt R 0 r := by
  have hR0 : R r = 0 := by
    ext v
    have h := hsecond.self_of_nhds v
    rw [hextr.fderiv_eq_zero] at h
    exact h.symm
  let B := (fderiv ℝ (fderiv ℝ C) (r, x) (1, 0)).comp
    (ContinuousLinearMap.inr ℝ ℝ E)
  have hR : HasDerivAt R B r := by
    have h := (hasDerivAt_slice_left hDC).clm_comp
      (hasDerivAt_const r (ContinuousLinearMap.inr ℝ ℝ E))
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hsecond] with t ht
    ext v
    exact (ht v).symm
  have hproduct : HasDerivAt (fun t ↦ R t (u t)) 0 r := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous
    have hlim := (hcont.tendsto (B, 0)).comp
        (hR.tendsto_slope.prodMk_nhds hu)
    -- Evaluation of the bounded bilinear map is pointwise application.
    change Tendsto (fun t ↦ slope R r t (u t)) (𝓝[≠] r) (𝓝 (B 0)) at hlim
    rw [map_zero] at hlim
    -- Expand the slope as a function so the public scalar-action law applies pointwise.
    change Tendsto (fun t ↦ (t - r)⁻¹ • (R t (u t) - R r (u r))) (𝓝[≠] r) (𝓝 0)
    apply hlim.congr'
    exact Eventually.of_forall fun t ↦ by
      simp only [slope_def_module, hR0, sub_zero, zero_apply, smul_apply]
  have hdiag : fderiv ℝ (fderiv ℝ C) (r, x) (1, 0) (1, 0) = 0 :=
    (hasDerivAt_fderiv_apply_fst hDC (1, 0)).unique
      (hproduct.congr_of_eventuallyEq hfirst)
  have hkernel := (hextr.fderiv_fderiv_apply_self_eq_zero_iff hC).mp hdiag
  have hB : B = 0 := by simp only [B, hkernel, ContinuousLinearMap.zero_comp]
  exact hB ▸ hR

end Variation

/-- A negative-second-derivative upper support is incompatible with a local minimum. -/
theorem not_isLocalMin_of_strict_upper_support {f B : ℝ → ℝ} {c : ℝ}
    (hcontact : B c = f c) (hupper : ∀ᶠ t in 𝓝 c, f t ≤ B t)
    (hcont : ContinuousAt B c) (hsecond : deriv (deriv B) c < 0) :
    ¬ IsLocalMin f c := by
  intro hmin
  have hBmin : IsLocalMin B c := by
    filter_upwards [hmin, hupper] with t ht htB
    exact hcontact.trans_le (ht.trans htB)
  exact (deriv_deriv_nonneg_of_isLocalMin hcont hBmin).not_gt hsecond


end TauCeti

namespace ContDiffAt

open Filter Metric Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The second derivative test.** Let `f` be `C²` at `a`, with `f'(a) = 0` and `f''(a)`
positive definite. Then `f(a) < f(y)` for all `y ≠ a` close to `a`. -/
theorem eventually_lt_of_fderiv_eq_zero_of_fderiv_fderiv_pos {f : E → ℝ} {a : E}
    (hf : ContDiffAt ℝ 2 f a) (hd : fderiv ℝ f a = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) a v v) :
    ∀ᶠ y in 𝓝[≠] a, f a < f y := by
  have hev : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  have hpos' := (hf.continuousAt_fderiv_fderiv le_rfl).eventually
    (TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hpos')
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds a hδ)] with y hy
  obtain ⟨hya, hyb⟩ := hy
  set h := y - a
  have hh : h ≠ 0 := sub_ne_zero.2 hya
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + t • h ∈ ball a δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      _ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
      _ < δ := by rw [one_mul, ← dist_eq_norm]; exact hyb
  have hγ (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add a
  have hD1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ f (a + s • h)) (fderiv ℝ f (a + t • h) h) t := by
    have hz := (hball _ (hseg t ht)).1
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hγ t)
  have hD2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ fderiv ℝ f (a + s • h) h)
        (fderiv ℝ (fderiv ℝ f) (a + t • h) h h) t := by
    exact TauCeti.hasDerivAt_fderiv_apply_line
      ((hball _ (hseg t ht)).1.hasFDerivAt_fderiv le_rfl).differentiableAt h
  have hmono1 : StrictMonoOn (fun s : ℝ ↦ fderiv ℝ f (a + s • h) h) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hD2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hD2 t (Ioo_subset_Icc_self ht)).deriv]
        exact (hball _ (hseg t (Ioo_subset_Icc_self ht))).2 h hh)
  have hmono : StrictMonoOn (fun s : ℝ ↦ f (a + s • h)) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hD1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hD1 t (Ioo_subset_Icc_self ht)).deriv]
        have h0 : fderiv ℝ f (a + (0 : ℝ) • h) h = 0 := by simp [hd]
        rw [← h0]
        exact hmono1 (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1)
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa [h] using h01

end ContDiffAt
