/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Pseudodifferential.Composition.Leibniz
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The asymptotic expansion of the composition symbol

Let `a` be a symbol of order `m'` with values in `W →L[ℂ] U` and `b` a symbol of order `m` with
values in `V →L[ℂ] W` that vanishes for positions outside a compact set. Their composition symbol
`a # b` (`TauCeti.Symbol.sharp`), whose quantization is `Op(a) ∘ Op(b)`, has the asymptotic
expansion

`a # b ∼ ∑_α (1 / α!) ∂_ξ^α a · D_x^α b`, with `D_x = -i ∂_x`,

meaning that after removing the terms with `|α| < N` the remainder is a symbol of order
`m' + m - N`. This file proves this, with an actual remainder symbol.

Summing over words `w = [j₁, …, j_k]` of coordinate indices instead of multi-indices absorbs the
multinomial coefficients, so the term of order `m' + m - k` is

`TauCeti.Symbol.sharpTerm a b k = ((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b`

(`TauCeti.Symbol.coefficient_sharpTerm`). It is defined for arbitrary symbols `a`, `b` by the
recursion `sharpTerm a b (k + 1) = (-i / (k + 1)) ∑ⱼ sharpTerm (∂_{ξⱼ} a) (∂_{xⱼ} b) k`, starting
from the pointwise composition `sharpTerm a b 0 = a ∘ b`, and it satisfies the Leibniz rules in
the position and the frequency.

## Main results

* `TauCeti.Symbol.sharpTerm`: the terms of the expansion, with their closed form
  `TauCeti.Symbol.coefficient_sharpTerm`, the first correction term
  `TauCeti.Symbol.coefficient_sharpTerm_one` (`-i ∑ⱼ ∂_{ξⱼ} a ∘ ∂_{xⱼ} b`) and the Leibniz rules
  `TauCeti.Symbol.spatialDeriv_sharpTerm` and `TauCeti.Symbol.coefficient_frequencyDeriv_sharpTerm`.
  The coefficients of the terms only depend on the coefficients of the two symbols
  (`TauCeti.Symbol.coefficient_sharpTerm_congr`) and depend linearly on each of them, also for
  linear combinations of symbols of different orders
  (`TauCeti.Symbol.coefficient_sharpTerm_eq_sum_left` and its companions), and near a point
  only on their values near that point
  (`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`,
  `TauCeti.Symbol.coefficient_sharpTerm_congr_of_eventually`), and on the left factor only on
  its values at that point (`TauCeti.Symbol.coefficient_sharpTerm_congr_left`). The terms of
  positive index vanish at `(x, ξ)` when `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant
  near `x`
  (`TauCeti.Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq`). For a constant symbol
  only the pointwise composition survives (`TauCeti.Symbol.const_sharpTerm_succ`,
  `TauCeti.Symbol.sharpTerm_const_succ`), and on the right this holds for every symbol that does
  not depend on the position (`TauCeti.Symbol.sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero`).
  For a multiplication symbol `Ψ` on the right the terms are
  `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w Ψ` (`TauCeti.Symbol.coefficient_sharpTerm_ofSpatial`).
* `TauCeti.Symbol.sharpRemainder a b hb N`: the remainder `a # b - ∑_{k < N} sharpTerm a b k`, a
  symbol of order `m' + m - N`.
* `TauCeti.Symbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`: **the composition expansion**
  `a # b = ∑_{k < N} sharpTerm a b k + sharpRemainder a b hb N`, for every `N`.
* `TauCeti.Symbol.sharp_eq_comp_add_sharpRemainder_one`: in particular `a # b` agrees with the
  pointwise composition `a ∘ b` up to a symbol of order `m' + m - 1`.
* `TauCeti.Symbol.exists_seminorm_sharpRemainder_le`: **seminorm estimates for the remainder**.
  Every seminorm of order `m' + m - N` of `sharpRemainder a b hb N` on a compact set `L` is at most
  a constant times a finite sum of seminorms of `a` on `L` times a finite sum of seminorms of `b` on
  `K`, for all `b` vanishing outside a compact set `K`. So the remainder depends continuously on
  the two symbols in the class of order `m' + m - N`
  (`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`). It satisfies the Leibniz rules
  (`TauCeti.Symbol.spatialDeriv_sharpRemainder`,
  `TauCeti.Symbol.coefficient_frequencyDeriv_sharpRemainder`) and is bilinear
  (`TauCeti.Symbol.add_sharpRemainder`, `TauCeti.Symbol.sharpRemainder_add` and their
  companions). For a family of symbols `a i` with uniformly bounded seminorms the remainders are
  bounded uniformly in `i` (`TauCeti.Symbol.bddAbove_seminorm_sharpRemainder`).
* `TauCeti.Symbol.sharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero`: **exact composition**. If
  `a(x, ξ)` is a polynomial of degree less than `N` in `ξ`, in the sense that its frequency
  derivatives of order `N` vanish, as for the symbol of a differential operator, then
  `a # b = ∑_{k < N} sharpTerm a b k` with no remainder
  (`TauCeti.Symbol.sharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero`; on coefficients,
  `TauCeti.Symbol.coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero`); the terms of index `k ≥ N`
  vanish (`TauCeti.Symbol.sharpTerm_eq_zero_of_mixedDeriv_nil_eq_zero`).
* `TauCeti.Symbol.IsUniform.sharpTerm`, `TauCeti.Symbol.IsUniform.sharpRemainder`: **the uniform
  expansion**. If the estimates of `a` and `b` hold uniformly in the position, then so do those of
  every term of the expansion. If those of `a` do and `b` has compact spatial support (hence is
  uniform, `TauCeti.Symbol.HasCompactSpatialSupport.isUniform`), then so do those of every
  remainder, so the expansion holds in the uniform symbol classes.
  `TauCeti.Symbol.IsUniform.exists_norm_mixedDeriv_sharpRemainder_le` makes the remainder estimates
  uniform over a family of right factors whose composition integrals are uniformly bounded; this
  is what the composition of uniform symbols without compact spatial support uses
  (`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq`).
* `TauCeti.Symbol.isSmoothing_sharp_sub_comp_of_eventuallyEq`: if at every large frequency `ξ`
  and every position `x`, `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant near `x`, then
  `a # b` and `a ∘ b` differ by a smoothing symbol. In particular
  (`TauCeti.Symbol.isSmoothing_sharp_sub_comp`) this holds if `a` vanishes outside `K` and `b`
  does not depend on the position near `K`.
* `TauCeti.Symbol.isAsymptoticSum_sharp`: `a # b ∼ ∑ₖ sharpTerm a b k` as an asymptotic sum
  (`TauCeti.Symbol.IsAsymptoticSum`), so the terms determine `a # b` modulo smoothing symbols.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp`: if `a` and `b` both have compact
  spatial support and their values commute pointwise, for instance for scalar symbols, the
  commutator symbol `a # b - b # a` has order `m' + m - 1`.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp_sub_commutator`: **the commutator
  expansion**. In general `a # b - b # a` is
  `[a, b] - i ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{ξⱼ} b ∘ ∂_{xⱼ} a)` up to a symbol of order
  `m' + m - 2`, where `[a, b]` is the pointwise commutator.
* `TauCeti.Symbol.poissonBracket`: the Poisson bracket
  `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` of symbols of orders `m'` and `m` has
  order `m' + m - 1`.
* `TauCeti.Symbol.exists_coefficient_eq_sharp_sub_sharp_add_poissonBracket`: if every value of `a`
  commutes with every value of `b`, for instance if one of them is scalar, then
  `a # b - b # a = -i {a, b}` up to a symbol of order `m' + m - 2`, where
  `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` is the Poisson bracket.
* `TauCeti.ClassicalSymbol.exists_sharp_sub_cutoffSymbol_principal_comp`: **the principal symbol
  of a composition**. For classical `a` and `b`, the symbol `a # b` differs from the cut-off
  composition `χ(ξ) (σ(a) ∘ σ(b))` of the principal symbols by a symbol of order `m' + m - 1`.

The spaces `W` and `U` are complete: `U` for the Bochner integral defining `a # b`, which is zero
by convention otherwise, and `W` for the Fourier inversion of `b̂` that identifies the `t = 0`
member of the interpolating family below with `a ∘ b`.

## Proof outline

Interpolate between the pointwise composition and the composition symbol by the family

`(a #_t b)(x, ξ) = ∫ exp(2πi ⟪η, x⟫) a(x, ξ + 2π t η) ∘ b̂(η, ξ) dη`, `t ∈ [0, 1]`,

so that `a #_1 b = a # b`, and `a #_0 b = a ∘ b` by Fourier inversion. Differentiating under the
integral sign, and using `2π ηⱼ b̂ = -i (∂_{xⱼ} b)^`,
`d/dt (a #_t b) = -i ∑ⱼ (∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. The recursion defining `sharpTerm` is the
matching identity for the polynomial `∑_{k < N} t^k sharpTerm a b k`. So the derivative of the
remainder `a #_t b - ∑_{k < N + 1} t^k sharpTerm a b k` is `-i` times the sum over `j` of the
remainders with `N` terms of `(∂_{ξⱼ} a, ∂_{xⱼ} b)`, and this remainder vanishes at `t = 0`.
When the frequency derivatives of `a` of order `N` vanish, the same recursion shows that the
remainder with `N` terms vanishes identically, so the expansion is then exact.
By induction on `N` and the mean value inequality on `[0, 1]`, the remainder is bounded by
`C ⟨ξ⟩ ^ (m' + m - N)`, locally uniformly in the position, and uniformly if the estimates of `a`
are: each step lowers the order of `a` by one. The base case is the bound
`‖a #_t b‖ ≤ C ⟨ξ⟩ ^ (m' + m)`, uniform for `|t| ≤ 2` by Peetre's inequality and the rapid decay
of `b̂` (`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_integral_sharpIntegrand_le`, for the
integrand `TauCeti.Symbol.sharpIntegrand a b (2πt)` of `a #_t b`). The induction only uses this
base bound, so a base bound uniform over a family of right factors `b` gives remainder estimates
uniform over the family.

The derivative estimates follow from the Leibniz rules, which hold for `a # b` and for each
`sharpTerm`: a position or frequency derivative of the remainder is the sum of the remainders
with the derivative on `a` or on `b`, and a frequency derivative lowers the order of one factor.
An induction on the number of derivatives then gives every symbol estimate of order
`m' + m - N` (`TauCeti.Symbol.exists_norm_mixedDeriv_le_of_leibniz`).
Tracking the constants through the same induction, starting from the bound of the integrals of
the shifted integrand by seminorms of `a` and `b`
(`TauCeti.Symbol.exists_norm_integral_sharpIntegrand_le_seminorm`), makes the constant of the
remainder estimate a product of finite sums of seminorms of `a` and of `b`, and
`TauCeti.Symbol.exists_seminorm_le_of_leibniz` carries this through the derivatives.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset
open TopologicalSpace (Compacts)
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The terms of the expansion -/

section Term

/-- The term of order `m' + m - k` in the asymptotic expansion of the composition symbol `a # b`:
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b`, the sum running over the words `w` of coordinate
indices of length `k` (`coefficient_sharpTerm`). It is defined by the recursion
`sharpTerm a b (k + 1) = (-i / (k + 1)) ∑ⱼ sharpTerm (∂_{ξⱼ} a) (∂_{xⱼ} b) k`, starting from the
pointwise composition `sharpTerm a b 0 = a ∘ b`. -/
def sharpTerm : {m m' : ℝ} → Symbol n W U m' → Symbol n V W m → (k : ℕ) →
    Symbol n V U (m' + m - k)
  | _, _, a, b, 0 => inclusion (by simp) (a.comp b)
  | _, _, a, b, k + 1 => inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, sharpTerm (frequencyDeriv j a) (spatialDeriv j b) k)

theorem sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m) :
    a.sharpTerm b 0 = inclusion (by simp) (a.comp b) := by
  rw [sharpTerm]

theorem sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    a.sharpTerm b (k + 1) = inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, (frequencyDeriv j a).sharpTerm (spatialDeriv j b) k) := by
  rw [sharpTerm]

@[simp]
theorem coefficient_sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b 0).coefficient p = (a.coefficient p).comp (b.coefficient p) := by
  rw [sharpTerm_zero, coefficient_inclusion, coefficient_comp]

theorem coefficient_sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b (k + 1)).coefficient p = (-Complex.I / (k + 1)) •
      ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient p := by
  simp [sharpTerm_succ]

/-- The first correction term of the composition expansion is `-i ∑ⱼ ∂_{ξⱼ} a ∘ ∂_{xⱼ} b`. -/
theorem coefficient_sharpTerm_one (a : Symbol n W U m') (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b 1).coefficient p = (-Complex.I) •
      ∑ j, ((frequencyDeriv j a).coefficient p).comp ((spatialDeriv j b).coefficient p) := by
  simp [coefficient_sharpTerm_succ]

/-- **The terms of the composition expansion** are
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b`, the sum running over the words `w` of coordinate
indices of length `k`. Grouping the words by the multi-index they determine gives the familiar
form `∑_{|α| = k} (1 / α!) ∂_ξ^α a · D_x^α b` with `D_x = -i ∂_x`. -/
theorem coefficient_sharpTerm (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (x ξ : CoordinateSpace n) :
    (a.sharpTerm b k).coefficient (x, ξ) = ((-Complex.I) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n, (mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
        (mixedDeriv (List.ofFn w) [] b.coefficient x ξ) := by
  induction k generalizing m m' with
  | zero => simp
  | succ k ih =>
    rw [coefficient_sharpTerm_succ, ← (Fin.snocEquiv fun _ ↦ Fin n).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, mixedDeriv_frequencyDeriv, mixedDeriv_spatialDeriv, Finset.smul_sum, smul_smul,
      Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The terms of the composition expansion `a # b` vanish at every point near which `a` vanishes:
they only involve frequency derivatives of `a` at the point. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_left {a : Symbol n W U m'}
    {x ξ : CoordinateSpace n} (ha : a.coefficient =ᶠ[𝓝 (x, ξ)] 0) (b : Symbol n V W m) (k : ℕ) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [ha.mixedDeriv_eq, mixedDeriv_zero, ContinuousLinearMap.zero_comp]

/-- The terms of the composition expansion `a # b` vanish at every point near which `b` vanishes:
they only involve position derivatives of `b` at the point. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right {b : Symbol n V W m}
    {x ξ : CoordinateSpace n} (hb : b.coefficient =ᶠ[𝓝 (x, ξ)] 0) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [hb.mixedDeriv_eq, mixedDeriv_zero, ContinuousLinearMap.comp_zero]

/-- The terms of the composition expansion only depend on the coefficients of the two symbols, not
on the orders at which the symbols are considered. -/
theorem coefficient_sharpTerm_congr {μ μ' : ℝ} {a : Symbol n W U m'} {a' : Symbol n W U μ'}
    {b : Symbol n V W m} {b' : Symbol n V W μ} (ha : a.coefficient = a'.coefficient)
    (hb : b.coefficient = b'.coefficient) (k : ℕ) :
    (a.sharpTerm b k).coefficient = (a'.sharpTerm b' k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [coefficient_sharpTerm, ha, hb]

/-- At a position `x`, the terms of the composition expansion only depend on the right factor near
`x`: if `b'` agrees with `b` at all positions near `x`, the terms of `a # b'` and `a # b` agree at
`x`. -/
theorem coefficient_sharpTerm_congr_of_eventually {μ : ℝ} {b : Symbol n V W m}
    {b' : Symbol n V W μ} {x : CoordinateSpace n}
    (hb : ∀ᶠ y in 𝓝 x, ∀ η, b'.coefficient (y, η) = b.coefficient (y, η))
    (a : Symbol n W U m') (k : ℕ) (ξ : CoordinateSpace n) :
    (a.sharpTerm b' k).coefficient (x, ξ) = (a.sharpTerm b k).coefficient (x, ξ) := by
  simp only [coefficient_sharpTerm, mixedDeriv_congr_of_eventually hb]

/-- At a position `x`, the terms of the composition expansion only depend on the left factor at
`x`: if `a'(x, ·) = a(x, ·)`, the terms of `a' # b` and `a # b` agree at `x`, since they only
involve frequency derivatives of the left factor. -/
theorem coefficient_sharpTerm_congr_left {μ : ℝ} {a : Symbol n W U m'} {a' : Symbol n W U μ}
    {x : CoordinateSpace n} (ha : ∀ η, a'.coefficient (x, η) = a.coefficient (x, η))
    (b : Symbol n V W m) (k : ℕ) (ξ : CoordinateSpace n) :
    (a'.sharpTerm b k).coefficient (x, ξ) = (a.sharpTerm b k).coefficient (x, ξ) := by
  have h : (fun η ↦ a'.coefficient (x, η)) = fun η ↦ a.coefficient (x, η) := funext ha
  simp only [coefficient_sharpTerm, mixedDeriv_def, coordinateDeriv_nil, h]

/-- **Locality of the composition expansion.** Let `ψ` be a function of the position, `a'` a
symbol with `a'(x, ξ) = ψ(x) a(x, ξ)`, and `b'` a symbol which agrees with `b` at all positions
near the support of `ψ`. Then every term of the expansion of `a' # b'` is `ψ(x)` times the
corresponding term of `a # b`. -/
theorem coefficient_sharpTerm_of_eq_smul_of_eventuallyEq {μ μ' : ℝ} {ψ : CoordinateSpace n → ℂ}
    {a : Symbol n W U m'} {a' : Symbol n W U μ'} {b : Symbol n V W m} {b' : Symbol n V W μ}
    (ha : ∀ x ξ, a'.coefficient (x, ξ) = ψ x • a.coefficient (x, ξ))
    (hb : ∀ᶠ x in nhdsSet (tsupport ψ), ∀ ξ, b'.coefficient (x, ξ) = b.coefficient (x, ξ))
    (k : ℕ) (x ξ : CoordinateSpace n) :
    (a'.sharpTerm b' k).coefficient (x, ξ) = ψ x • (a.sharpTerm b k).coefficient (x, ξ) := by
  -- The frequency derivatives of `a'` at `x` are `ψ x` times those of `a`.
  have hfreq (w : List (Fin n)) :
      mixedDeriv [] w a'.coefficient x ξ = ψ x • mixedDeriv [] w a.coefficient x ξ := by
    have h : (fun η ↦ a'.coefficient (x, η)) = ψ x • fun η ↦ a.coefficient (x, η) :=
      funext fun η ↦ ha x η
    simp only [mixedDeriv_def, coordinateDeriv_nil, h, coordinateDeriv_const_smul, Pi.smul_apply]
  simp only [coefficient_sharpTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hfreq, ContinuousLinearMap.smul_comp, smul_comm (ψ x)]
  by_cases hx : x ∈ tsupport ψ
  · rw [mixedDeriv_congr_of_eventually (nhds_le_nhdsSet hx hb)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The terms of the composition expansion are linear in the first symbol: a linear relation
`a₀ = ∑ᵢ cᵢ aᵢ` between the coefficients of symbols `aᵢ` of possibly different orders gives the
same relation `sharpTerm a₀ b k = ∑ᵢ cᵢ sharpTerm aᵢ b k` between the coefficients of the terms. -/
theorem coefficient_sharpTerm_eq_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ) {μ : ι → ℝ}
    (a : (i : ι) → Symbol n W U (μ i)) {a₀ : Symbol n W U m'}
    (h : a₀.coefficient = ∑ i ∈ s, c i • (a i).coefficient) (b : Symbol n V W m) (k : ℕ) :
    (a₀.sharpTerm b k).coefficient = ∑ i ∈ s, c i • ((a i).sharpTerm b k).coefficient := by
  funext ⟨x, ξ⟩
  have hd (w : Fin k → Fin n) : mixedDeriv [] (List.ofFn w) a₀.coefficient x ξ =
      ∑ i ∈ s, c i • mixedDeriv [] (List.ofFn w) (a i).coefficient x ξ := by
    rw [h, mixedDeriv_sum (f := fun i ↦ c i • (a i).coefficient)
      fun i _ ↦ (a i).contDiff_coefficient.const_smul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ mixedDeriv_const_smul _ _ _ _ _
  simp only [Finset.sum_apply, Pi.smul_apply, coefficient_sharpTerm, hd,
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.smul_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _

/-- The terms of the composition expansion are linear in the second symbol: a linear relation
`b₀ = ∑ᵢ cᵢ bᵢ` between the coefficients of symbols `bᵢ` of possibly different orders gives the
same relation `sharpTerm a b₀ k = ∑ᵢ cᵢ sharpTerm a bᵢ k` between the coefficients of the terms. -/
theorem coefficient_sharpTerm_eq_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℂ) {μ : ι → ℝ}
    (b : (i : ι) → Symbol n V W (μ i)) {b₀ : Symbol n V W m}
    (h : b₀.coefficient = ∑ i ∈ s, c i • (b i).coefficient) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b₀ k).coefficient = ∑ i ∈ s, c i • (a.sharpTerm (b i) k).coefficient := by
  funext ⟨x, ξ⟩
  have hd (w : Fin k → Fin n) : mixedDeriv (List.ofFn w) [] b₀.coefficient x ξ =
      ∑ i ∈ s, c i • mixedDeriv (List.ofFn w) [] (b i).coefficient x ξ := by
    rw [h, mixedDeriv_sum (f := fun i ↦ c i • (b i).coefficient)
      fun i _ ↦ (b i).contDiff_coefficient.const_smul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ mixedDeriv_const_smul _ _ _ _ _
  simp only [Finset.sum_apply, Pi.smul_apply, coefficient_sharpTerm, hd,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _

/-- The terms of the composition expansion are additive in the first symbol, for symbols of
possibly different orders: if `a₀ = a₁ + a₂` coefficientwise, then
`sharpTerm a₀ b k = sharpTerm a₁ b k + sharpTerm a₂ b k` coefficientwise. -/
theorem coefficient_sharpTerm_eq_add_left {μ₁ μ₂ : ℝ} {a₀ : Symbol n W U m'}
    {a₁ : Symbol n W U μ₁} {a₂ : Symbol n W U μ₂}
    (h : a₀.coefficient = a₁.coefficient + a₂.coefficient) (b : Symbol n V W m) (k : ℕ) :
    (a₀.sharpTerm b k).coefficient =
      (a₁.sharpTerm b k).coefficient + (a₂.sharpTerm b k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [Pi.add_apply, coefficient_sharpTerm, h,
    mixedDeriv_add a₁.contDiff_coefficient a₂.contDiff_coefficient,
    ContinuousLinearMap.add_comp, Finset.sum_add_distrib, smul_add]

/-- The terms of the composition expansion are additive in the second symbol, for symbols of
possibly different orders: if `b₀ = b₁ + b₂` coefficientwise, then
`sharpTerm a b₀ k = sharpTerm a b₁ k + sharpTerm a b₂ k` coefficientwise. -/
theorem coefficient_sharpTerm_eq_add_right {μ₁ μ₂ : ℝ} {b₀ : Symbol n V W m}
    {b₁ : Symbol n V W μ₁} {b₂ : Symbol n V W μ₂}
    (h : b₀.coefficient = b₁.coefficient + b₂.coefficient) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b₀ k).coefficient =
      (a.sharpTerm b₁ k).coefficient + (a.sharpTerm b₂ k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [Pi.add_apply, coefficient_sharpTerm, h,
    mixedDeriv_add b₁.contDiff_coefficient b₂.contDiff_coefficient,
    ContinuousLinearMap.comp_add, Finset.sum_add_distrib, smul_add]

/-- Only the pointwise composition survives in the composition expansion of a constant symbol on
the left: its later terms vanish. -/
@[simp]
theorem const_sharpTerm_succ (T : W →L[ℂ] U) (b : Symbol n V W m) (k : ℕ) :
    (const T).sharpTerm b (k + 1) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  have hT : (const T : Symbol n W U 0).coefficient = fun p ↦ (fun _ ↦ T) p.1 :=
    funext (coefficient_const T)
  have h (w : Fin (k + 1) → Fin n) :
      mixedDeriv [] (List.ofFn w) (const T : Symbol n W U 0).coefficient x ξ = 0 := by
    rw [hT]
    exact mixedDeriv_comp_fst (fun _ ↦ T) [] (β := List.ofFn w) (by simp) x ξ
  rw [coefficient_sharpTerm]
  simp only [h, ContinuousLinearMap.zero_comp, Finset.sum_const_zero, smul_zero, coefficient_zero,
    Pi.zero_apply]

/-- **The terms of the composition expansion of `a # Ψ`** for a multiplication operator `Ψ` on the
right are `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w Ψ`, the sum running over the words `w` of
coordinate indices of length `k`. -/
theorem coefficient_sharpTerm_ofSpatial (a : Symbol n W U m')
    {Ψ : CoordinateSpace n → V →L[ℂ] W} (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ) (x ξ : CoordinateSpace n) :
    (a.sharpTerm (ofSpatial Ψ hΨ) k).coefficient (x, ξ) = ((-Complex.I) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n,
        (mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
          (coordinateDeriv (List.ofFn w) Ψ x) := by
  simp only [coefficient_sharpTerm, coefficient_ofSpatial_eq, mixedDeriv_nil_comp_fst]

/-- The composition expansion of two constant symbols is their composition: its leading term is
`T ∘L S` and every later term vanishes. -/
theorem sum_coefficient_const_sharpTerm_const (T : W →L[ℂ] U) (S : V →L[ℂ] W) (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ∑ i ∈ Finset.range (N + 1),
      ((const T).sharpTerm (const S : Symbol n V W 0) i).coefficient p = T ∘L S := by
  rw [Finset.sum_range_succ']
  simp only [const_sharpTerm_succ, coefficient_zero, Pi.zero_apply, Finset.sum_const_zero,
    zero_add, coefficient_sharpTerm_zero, coefficient_const]

/-- Only the pointwise composition survives in the composition expansion of a symbol on the right
that does not depend on the position: its later terms vanish. -/
theorem sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero {b : Symbol n V W m}
    (hb : ∀ j, spatialDeriv j b = 0) (a : Symbol n W U m') (k : ℕ) :
    a.sharpTerm b (k + 1) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  simp [coefficient_sharpTerm_succ, coefficient_sharpTerm, hb]

/-- Only the pointwise composition survives in the composition expansion of a constant symbol on
the right: its later terms vanish. -/
@[simp]
theorem sharpTerm_const_succ (a : Symbol n W U m') (T : V →L[ℂ] W) (k : ℕ) :
    a.sharpTerm (const T) (k + 1) = 0 :=
  sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero (fun j ↦ by
    ext1
    funext ⟨x, ξ⟩
    simp [coefficient_const, coordinateDeriv_const _ (List.cons_ne_nil j [])]) a k

/-- **The expansion terminates for a symbol polynomial in the frequency.** If the frequency
derivatives of `a` of order `N` vanish, so that `a(x, ξ)` is a polynomial of degree less than `N`
in `ξ`, then the terms of index `k ≥ N` of the composition expansion vanish. -/
theorem sharpTerm_eq_zero_of_mixedDeriv_nil_eq_zero {a : Symbol n W U m'} {N : ℕ}
    (ha : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0)
    (b : Symbol n V W m) {k : ℕ} (hk : N ≤ k) : a.sharpTerm b k = 0 := by
  ext1
  funext ⟨x, ξ⟩
  rw [coefficient_sharpTerm, coefficient_zero, Pi.zero_apply,
    Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
  -- The frequency derivative along `w` is a derivative of one along the last `N` letters of `w`.
  set γ := (List.ofFn w).drop (k - N)
  have hγ : ∀ η, coordinateDeriv γ (fun η ↦ a.coefficient (x, η)) η = 0 := fun η ↦ by
    simpa [mixedDeriv_def] using ha γ (by simp [γ]; omega) x η
  have hw : coordinateDeriv (List.ofFn w) (fun η ↦ a.coefficient (x, η)) ξ = 0 := by
    rw [← List.take_append_drop (k - N) (List.ofFn w), coordinateDeriv_append, funext hγ,
      ← Pi.zero_def, coordinateDeriv_zero, Pi.zero_apply]
  rw [mixedDeriv_def, coordinateDeriv_nil, hw, ContinuousLinearMap.zero_comp]

/-- **Leibniz rule in the position** for the terms of the composition expansion. -/
theorem spatialDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    spatialDeriv l (a.sharpTerm b k) =
      (spatialDeriv l a).sharpTerm b k + a.sharpTerm (spatialDeriv l b) k := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, spatialDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, spatialDeriv_inclusion, map_smul, map_sum, ← map_add, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, spatialDeriv_frequencyDeriv_comm, spatialDeriv_comm]

/-- **Leibniz rule in the frequency** for the terms of the composition expansion. The orders of
the three terms differ, so the rule is stated for their coefficients. -/
theorem coefficient_frequencyDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m')
    (b : Symbol n V W m) (k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (frequencyDeriv l (a.sharpTerm b k)).coefficient p =
      ((frequencyDeriv l a).sharpTerm b k).coefficient p +
        (a.sharpTerm (frequencyDeriv l b) k).coefficient p := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, frequencyDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, frequencyDeriv_inclusion, map_smul, map_sum, coefficient_inclusion,
      coefficient_smul, coefficient_sum, Pi.smul_apply, Finset.sum_apply, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, frequencyDeriv_comm, spatialDeriv_frequencyDeriv_comm]

/-- If the estimates of `a` and `b` hold uniformly in the position, then so do those of every term
of the composition expansion. -/
theorem IsUniform.sharpTerm {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (k : ℕ) : (a.sharpTerm b k).IsUniform := by
  induction k generalizing m m' with
  | zero => exact (ha.comp hb).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    refine ((IsUniform.sum fun j _ ↦ ?_).smul _).inclusion _
    exact ih (ha.frequencyDeriv j) (hb.spatialDeriv j)

/-- **Locality of the terms of the expansion.** The terms of positive index `k` of the expansion of
`a # b` vanish at `(x, ξ)` when `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant near `x`:
every such term contains a frequency derivative of `a` and a position derivative of `b` at
`(x, ξ)`. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq {a : Symbol n W U m'} {b : Symbol n V W m}
    {x ξ : CoordinateSpace n}
    (h : (fun η ↦ a.coefficient (x, η)) =ᶠ[𝓝 ξ] (fun _ ↦ a.coefficient (x, ξ)) ∨
      (fun y ↦ b.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ b.coefficient (x, ξ))
    {k : ℕ} (hk : k ≠ 0) : (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
  have hw : List.ofFn w ≠ [] := by simpa using hk
  rcases h with ha | hb
  · rw [mixedDeriv_def, coordinateDeriv_nil, (ha.coordinateDeriv _).eq_of_nhds,
      coordinateDeriv_const _ hw, Pi.zero_apply, ContinuousLinearMap.zero_comp]
  · simp only [mixedDeriv_def (List.ofFn w) [], coordinateDeriv_nil]
    rw [(hb.coordinateDeriv _).eq_of_nhds, coordinateDeriv_const _ hw, Pi.zero_apply,
      ContinuousLinearMap.comp_zero]

end Term

/-! ### The interpolating family `a #_t b` -/

section Scaled

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a b) in
/-- The family `(a #_t b)(x, ξ) = ∫ exp(2πi ⟪η, x⟫) a(x, ξ + 2π t η) ∘ b̂(η, ξ) dη` interpolating
between the pointwise composition (`t = 0`) and the composition symbol (`t = 1`). -/
private def scaledSharp (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  ∫ η, sharpIntegrand a b (t * (2 * π)) (x, ξ) η

/-- The frequency shifts `2π t η` of the family with `|t| ≤ 2` are at most `4π ‖η‖`. -/
private theorem abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

/-- At `t = 1` the family is the composition symbol. -/
private theorem scaledSharp_one (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 1 x ξ = (a.sharp b hb).coefficient (x, ξ) := by
  simp only [scaledSharp, sharpIntegrand_apply, one_mul, coefficient_sharp]

/-- At `t = 0` the family is the pointwise composition, by Fourier inversion. -/
private theorem scaledSharp_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 0 x ξ = (a.coefficient (x, ξ)).comp (b.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ b.coefficient (y, ξ)
  set φ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := hb.sliceSchwartz ξ
  have hfS : ⇑φ = f := hb.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hb.integrable_fourier_slice ξ
  have hinv : 𝓕⁻ (𝓕 f) = f := hb.fourierInv_fourier_slice ξ
  have hint' : Integrable fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η :=
    hint.norm.mono' ((by fun_prop : Continuous fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ)).smul
      (hFS ▸ (𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).continuous)).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
  calc scaledSharp a b 0 x ξ
      = ∫ η, ContinuousLinearMap.compL ℂ V W U (a.coefficient (x, ξ))
          ((𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η) := by
        simp only [scaledSharp, sharpIntegrand_apply, zero_mul, zero_smul, add_zero, map_smul,
          ContinuousLinearMap.compL_apply, f]
    _ = (a.coefficient (x, ξ)).comp (𝓕⁻ (𝓕 f) x) := by
        rw [ContinuousLinearMap.integral_comp_comm _ hint', Real.fourierInv_eq,
          ContinuousLinearMap.compL_apply]
        simp only [Circle.smul_def]
    _ = _ := by rw [hinv]

/-- **Differentiation in the parameter** of the integrand: since `2π ηⱼ b̂ = -i (∂_{xⱼ} b)^`,
`d/dt` of the integrand of `a #_t b` is `-i ∑ⱼ` the integrand of `(∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. -/
private theorem hasDerivAt_sharpIntegrand (hb : b.HasCompactSpatialSupport) (t : ℝ)
    (x ξ η : CoordinateSpace n) :
    HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η)
      (∑ j, (-Complex.I) •
        sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η) t := by
  set c : CoordinateSpace n := (2 * π) • η
  set B := 𝓕 (fun y ↦ b.coefficient (y, ξ)) η
  set Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  set g : CoordinateSpace n → W →L[ℂ] U := fun ζ ↦ a.coefficient (x, ζ)
  have hg : HasFDerivAt g (fderiv ℝ g (ξ + (t * (2 * π)) • η)) (ξ + (t * (2 * π)) • η) :=
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
      _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ ξ + (t * (2 * π)) • η) c t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const η).const_add ξ
  have h := ((Φ.flip B).hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t hl)).const_smul
    (𝐞 ⟪η, x⟫ : ℂ)
  have hgj (j : Fin n) (ζ : CoordinateSpace n) : fderiv ℝ g ζ (EuclideanSpace.single j 1) =
      (frequencyDeriv j a).coefficient (x, ζ) := by
    rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [sharpIntegrand_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.compL_apply, Φ, g, B]
  rw [ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ g (ξ + (t * (2 * π)) • η)) c, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sharpIntegrand_apply, hb.fourier_spatialDeriv_slice, hgj, map_smul, Φ, c, B,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_smul, PiLp.smul_apply, smul_smul, EuclideanSpace.inner_single_right,
    ← Complex.coe_smul]
  rw [smul_apply, ContinuousLinearMap.compL_apply, smul_smul]
  congr 1
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  push_cast
  linear_combination (↑(𝐞 ⟪η, x⟫) * 2 * ↑π * ↑(η.ofLp j) : ℂ) * Complex.I_sq

/-- **Differentiation in the parameter** under the integral sign:
`d/dt (a #_t b) = -i ∑ⱼ (∂_{ξⱼ} a) #_t (∂_{xⱼ} b)`. -/
private theorem hasDerivAt_scaledSharp (hb : b.HasCompactSpatialSupport) {t₀ : ℝ} (ht₀ : |t₀| ≤ 1)
    (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledSharp a b t x ξ)
      (∑ j, (-Complex.I) • scaledSharp (frequencyDeriv j a) (spatialDeriv j b) t₀ x ξ) t₀ := by
  choose C _ hC using fun j ↦ (hb.spatialDeriv j).exists_norm_sharpIntegrand_le
    ((frequencyDeriv j a).exists_bound_coefficient {x} isCompact_singleton) ((n : ℝ) + 1)
    (R := 4 * π) (by linarith [Real.two_le_pi])
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] U := fun t η ↦
    ∑ j, (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t * (2 * π)) (x, ξ) η
  set bound : CoordinateSpace n → ℝ := fun η ↦
    (∑ j, C j * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2)) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hint (j : Fin n) : Integrable fun η ↦ (-Complex.I) •
      sharpIntegrand (frequencyDeriv j a) (spatialDeriv j b) (t₀ * (2 * π)) (x, ξ) η :=
    ((hb.spatialDeriv j).integrable_sharpIntegrand _ _).fun_smul _
  have hcont {m₁ m₂ : ℝ} (a' : Symbol n W U m₁) {b' : Symbol n V W m₂}
      (hb' : b'.HasCompactSpatialSupport) (s : ℝ) :
      Continuous (sharpIntegrand a' b' s (x, ξ)) :=
    Continuous.comp (g := fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      sharpIntegrand a' b' s q.1 q.2) (f := fun η ↦ ((x, ξ), η))
      (hb'.continuous_sharpIntegrand s) (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (sharpIntegrand a b (t * (2 * π)) (x, ξ))
      (volume : Measure (CoordinateSpace n)) :=
    .of_forall fun t ↦ (hcont a hb _).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) (volume : Measure (CoordinateSpace n)) :=
    (continuous_finsetSum _ fun j _ ↦
      (hcont _ (hb.spatialDeriv j) _).const_smul (-Complex.I)).aestronglyMeasurable
  have hbound : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t η‖ ≤ bound η := .of_forall fun η t ht ↦ by
    simp only [F', bound, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x rfl ξ η
  have hdiff : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun t ↦ sharpIntegrand a b (t * (2 * π)) (x, ξ) η) (F' t η) t :=
    .of_forall fun η t _ ↦ hasDerivAt_sharpIntegrand hb t x ξ η
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ one_pos) hmeas (hb.integrable_sharpIntegrand _ _) hF'meas
    hbound (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul _) hdiff
  refine h.congr_deriv ?_
  simp only [F']
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp only [integral_smul, scaledSharp]

end Scaled

/-! ### The remainder of the expansion along the family -/

section Remainder

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a b) in
/-- The remainder `a #_t b - ∑_{k < N} t^k sharpTerm a b k` of the expansion along the
interpolating family. -/
private def remainderAt (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  scaledSharp a b t x ξ - ∑ k ∈ range N, t ^ k • (a.sharpTerm b k).coefficient (x, ξ)

/-- With no terms subtracted, the remainder is the shifted composition integral. -/
private theorem remainderAt_zero_eq_integral (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a b 0 t x ξ = ∫ η, sharpIntegrand a b (t * (2 * π)) (x, ξ) η := by
  simp [remainderAt, scaledSharp]

/-- The derivative of the polynomial part `∑_{k < N + 1} t^k sharpTerm a b k` is given by the
recursion defining `sharpTerm`. -/
private theorem hasDerivAt_sum_pow_smul_sharpTerm (N : ℕ) (a : Symbol n W U m')
    (b : Symbol n V W m) (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.sharpTerm b k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.sharpTerm b k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_sharpTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The derivative in `t` of the remainder with `N + 1` terms is `-i ∑ⱼ` the remainders with `N`
terms of `(∂_{ξⱼ} a, ∂_{xⱼ} b)`. -/
private theorem hasDerivAt_remainderAt (hb : b.HasCompactSpatialSupport) (N : ℕ) {t : ℝ}
    (ht : |t| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a b (N + 1) t x ξ)
      ((-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a) (spatialDeriv j b) N t x ξ) t := by
  refine ((hasDerivAt_scaledSharp (a := a) hb ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_sharpTerm N a b x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

/-- The remainder vanishes at `t = 0`. -/
private theorem remainderAt_zero [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (N : ℕ) (x ξ : CoordinateSpace n) :
    remainderAt a b (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledSharp_zero hb, Finset.sum_range_succ']
  simp

/-- The inductive step of the remainder estimates: a bound `D j` for the remainders with `N` terms
of `(∂_{ξⱼ} a, ∂_{xⱼ} b)` along `t ∈ [0, 1]` gives the bound `∑ⱼ D j` for the remainder with
`N + 1` terms, by the mean value inequality, since it vanishes at `t = 0`. -/
private theorem norm_remainderAt_succ_le [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) {N : ℕ} {x ξ : CoordinateSpace n} {D : Fin n → ℝ}
    (hD : ∀ j, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ‖remainderAt (frequencyDeriv j a) (spatialDeriv j b) N σ x ξ‖ ≤ D j)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖remainderAt a b (N + 1) τ x ξ‖ ≤ ∑ j, D j := by
  have hbound : ∀ σ ∈ Set.Ico (0 : ℝ) 1,
      ‖(-Complex.I) • ∑ j, remainderAt (frequencyDeriv j a) (spatialDeriv j b) N σ x ξ‖ ≤
        ∑ j, D j := by
    intro σ hσ
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hD j σ (Set.Ico_subset_Icc_self hσ))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun σ hσ ↦ (hasDerivAt_remainderAt hb N
      (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩) x ξ).hasDerivWithinAt) hbound τ hτ
  rw [remainderAt_zero hb, sub_zero, sub_zero] at hmv
  have hD0 : 0 ≤ ∑ j, D j :=
    Finset.sum_nonneg fun j _ ↦ (norm_nonneg _).trans (hD j 0 ⟨le_rfl, zero_le_one⟩)
  exact hmv.trans (mul_le_of_le_one_right hD0 hτ.2)

/-- **The remainder estimate.** `‖a #_t b - ∑_{k < N} t^k sharpTerm a b k‖ ≤ C ⟨ξ⟩ ^ (m' + m - N)`,
uniformly for `t ∈ [0, 1]`, positions in a set `K` and the members `b i` of a family of symbols
with compact spatial support, provided `‖∫ sharpIntegrand a (b i) s (x, ξ) η dη‖ ≤ C ⟨ξ⟩ ^ (m' + m)`
for `|s| ≤ 4π`, uniformly in the same way, for every symbol `a` satisfying a predicate `P` and
every family `b` satisfying a predicate `Q`. Here `P` is stable under frequency derivatives and
`Q` under position derivatives: each step of the induction moves one derivative onto each factor.
-/
private theorem exists_norm_remainderAt_le [CompleteSpace W] [CompleteSpace U] {ι : Type*}
    (P : ∀ {m' : ℝ}, Symbol n W U m' → Prop)
    (hPfrequency : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (frequencyDeriv j a))
    (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
    (hQ : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ i, (b i).HasCompactSpatialSupport)
    (hQspatial : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ j, Q fun i ↦ spatialDeriv j (b i))
    {K : Set (CoordinateSpace n)}
    (hPQ : ∀ {m m' : ℝ} {a : Symbol n W U m'} {b : ι → Symbol n V W m}, P a → Q b →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
        ‖∫ η, sharpIntegrand a (b i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))
    (N : ℕ) :
    ∀ {m m' : ℝ} {a : Symbol n W U m'}, P a → ∀ {b : ι → Symbol n V W m}, Q b →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ,
        ‖remainderAt a (b i) N t x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  induction N with
  | zero =>
    intro m m' a ha b hb
    obtain ⟨C, hC0, hC⟩ := hPQ ha hb
    refine ⟨C, hC0, fun i t ht x hx ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [remainderAt_zero_eq_integral, Nat.cast_zero, sub_zero]
    exact hC i _ (abs_mul_two_pi_le ht2) x hx ξ
  | succ N ih =>
    intro m m' a ha b hb
    choose C hC0 hC using fun j ↦ ih (hPfrequency ha j) (hQspatial hb j)
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun i t ht x hx ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1
      push_cast
      ring
    rw [Finset.sum_mul]
    exact norm_remainderAt_succ_le (hQ hb i)
      (fun j σ hσ ↦ (hC j i σ hσ x hx ξ).trans_eq (congrArg _ hw)) ht

/-- If every frequency derivative of `a` along a word of length `N` vanishes, the remainder after
`N` terms vanishes along the whole family `a #_t b`, `t ∈ [0, 1]`: its derivative in `t` is a
sum of remainders after `N - 1` terms of frequency derivatives of `a`, and it vanishes at `0`. -/
private theorem remainderAt_eq_zero [CompleteSpace W] [CompleteSpace U] (N : ℕ) :
    ∀ {m m' : ℝ} {a : Symbol n W U m'}, (∀ β : List (Fin n), β.length = N →
      ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0) → ∀ {b : Symbol n V W m},
      b.HasCompactSpatialSupport → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ,
        remainderAt a b N t x ξ = 0 := by
  induction N with
  | zero =>
    intro m m' a ha b _ t _ x ξ
    have h0 (η : CoordinateSpace n) : a.coefficient (x, η) = 0 := by simpa using ha [] rfl x η
    simp [remainderAt_zero_eq_integral, sharpIntegrand_apply, h0]
  | succ N ih =>
    intro m m' a ha b hb t ht x ξ
    have hderiv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun t ↦ remainderAt a b (N + 1) t x ξ) 0 (Set.Icc 0 1) s := by
      refine ((hasDerivAt_remainderAt hb N (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) x
        ξ).congr_deriv ?_).hasDerivWithinAt
      rw [Finset.sum_eq_zero fun j _ ↦ ih (fun β hβ y η ↦ by
        rw [mixedDeriv_frequencyDeriv]
        exact ha _ (by simp [hβ]) y η) (hb.spatialDeriv j) s hs x ξ, smul_zero]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
      (fun _ _ ↦ (norm_zero (E := V →L[ℂ] U)).le) t ht
    rwa [remainderAt_zero hb, sub_zero, zero_mul, norm_le_zero_iff] at hmv

end Remainder

/-! ### The remainder symbol -/

section Symbol

variable {a : Symbol n W U m'} {b : Symbol n V W m}

variable (a) in
/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k`, as a symbol of order `m' + m`. -/
private def remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ) : Symbol n V U (m' + m) :=
  a.sharp b hb - ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k)

private theorem coefficient_remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (x ξ : CoordinateSpace n) :
    (remainderSymbol a hb N).coefficient (x, ξ) = remainderAt a b N 1 x ξ := by
  simp [remainderSymbol, remainderAt, scaledSharp_one hb]

private theorem spatialDeriv_remainderSymbol (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (j : Fin n) :
    spatialDeriv j (remainderSymbol a hb N) =
      remainderSymbol (spatialDeriv j a) hb N + remainderSymbol a (hb.spatialDeriv j) N := by
  simp only [remainderSymbol, map_sub, map_sum, spatialDeriv_sharp, spatialDeriv_inclusion,
    spatialDeriv_sharpTerm, map_add, Finset.sum_add_distrib]
  abel

private theorem coefficient_frequencyDeriv_remainderSymbol (hb : b.HasCompactSpatialSupport)
    (N : ℕ) (j : Fin n) :
    (frequencyDeriv j (remainderSymbol a hb N)).coefficient =
      (remainderSymbol (frequencyDeriv j a) hb N).coefficient +
        (remainderSymbol a (hb.frequencyDeriv j) N).coefficient := by
  funext ⟨x, ξ⟩
  simp only [remainderSymbol, map_sub, map_sum, coefficient_sub, coefficient_sum,
    frequencyDeriv_inclusion, coefficient_inclusion, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, coefficient_frequencyDeriv_sharp, coefficient_frequencyDeriv_sharpTerm,
    Finset.sum_add_distrib]
  abel

section Bounds

variable {ι : Type*} (P : ∀ {m' : ℝ}, Symbol n W U m' → Prop)
  (hPspatial : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (spatialDeriv j a))
  (hPfrequency : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (frequencyDeriv j a))
  (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
  (hQ : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c → ∀ i, (c i).HasCompactSpatialSupport)
  (hQspatial : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c → ∀ j, Q fun i ↦ spatialDeriv j (c i))
  (hQfrequency : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c →
    ∀ j, Q fun i ↦ frequencyDeriv j (c i))
  {K : Set (CoordinateSpace n)}
  (hPQ : ∀ {m m' : ℝ} {a : Symbol n W U m'} {c : ι → Symbol n V W m}, P a → Q c →
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
      ‖∫ η, sharpIntegrand a (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))

include hPfrequency hQspatial hPQ in
/-- The remainders for the members of a family `c` are bounded by `C ⟨ξ⟩ ^ (m' + m - N)` for
positions in `K`, uniformly in the family, under the hypotheses of `exists_norm_remainderAt_le`. -/
private theorem exists_norm_coefficient_remainderSymbol_le [CompleteSpace W] [CompleteSpace U]
    (ha : P a) {c : ι → Symbol n V W m} (hc : Q c) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ, ‖(remainderSymbol a (hQ hc i) N).coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_remainderAt_le P hPfrequency Q hQ hQspatial hPQ N ha hc
  refine ⟨C, hC0, fun i x hx ξ ↦ ?_⟩
  simpa [coefficient_remainderSymbol] using hC i 1 ⟨zero_le_one, le_rfl⟩ x hx ξ

include hPspatial hPfrequency hQspatial hQfrequency hPQ in
/-- The symbol estimates of order `m' + m - N` for the remainders, uniformly in the family, from
the Leibniz rules: each derivative falls on one of the two symbols, and a frequency derivative
lowers the order of that symbol by one. -/
private theorem exists_bound_remainderSymbol [CompleteSpace W] [CompleteSpace U]
    (ha : P a) {c : ι → Symbol n V W m} (hc : Q c) (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (remainderSymbol a (hQ hc i) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  exists_norm_mixedDeriv_le_of_leibniz N P hPspatial hPfrequency Q hQspatial hQfrequency
    (fun a _ hc i ↦ (remainderSymbol a (hQ hc i) N).coefficient)
    (fun a _ hc i ↦ (remainderSymbol a (hQ hc i) N).contDiff_coefficient)
    (fun a _ hc j i x ξ ↦ by
      rw [← coefficient_spatialDeriv, spatialDeriv_remainderSymbol, coefficient_add, Pi.add_apply])
    (fun a _ hc j i x ξ ↦ by
      rw [← coefficient_frequencyDeriv, coefficient_frequencyDeriv_remainderSymbol, Pi.add_apply])
    (fun _ ha _ hc ↦
      exists_norm_coefficient_remainderSymbol_le P hPfrequency Q hQ hQspatial hPQ ha hc N)
    a ha hc α β

end Bounds

/-- For a single symbol `b` with compact spatial support, the integrals of the shifted
composition integrand satisfy the bound required by `exists_bound_remainderSymbol`, for the unit
family `fun _ ↦ b`. -/
private theorem exists_norm_integral_sharpIntegrand_le_unit {K : Set (CoordinateSpace n)}
    (ha : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m' / 2))
    {c : Unit → Symbol n V W m} (hc : (c ()).HasCompactSpatialSupport) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ∈ K, ∀ ξ,
      ‖∫ η, sharpIntegrand a (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) :=
  (hc.exists_norm_integral_sharpIntegrand_le ha (by linarith [Real.two_le_pi])).imp
    fun _ hC ↦ ⟨hC.1, fun _ ↦ hC.2⟩

variable [CompleteSpace W] [CompleteSpace U]

variable (a b) in
/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k` of the composition expansion after `N`
terms, a symbol of order `m' + m - N` (`sharp_eq_sum_sharpTerm_add_sharpRemainder`). -/
def sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) : Symbol n V U (m' + m - N) where
  coefficient := (remainderSymbol a hb N).coefficient
  contDiff_coefficient := (remainderSymbol a hb N).contDiff_coefficient
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_remainderSymbol (ι := Unit) (a := a) (fun _ ↦ True)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun c ↦ (c ()).HasCompactSpatialSupport)
      (fun hc _ ↦ hc) (fun hc j ↦ hc.spatialDeriv j) (fun hc j ↦ hc.frequencyDeriv j)
      (fun {_ _ a} _ _ hc ↦ exists_norm_integral_sharpIntegrand_le_unit
        (a.exists_bound_coefficient K hK) hc) trivial (c := fun _ ↦ b) hb N α β
    exact ⟨C, hC0, hC ()⟩

@[simp]
theorem coefficient_sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    (a.sharpRemainder b hb N).coefficient =
      (a.sharp b hb).coefficient - ∑ k ∈ range N, (a.sharpTerm b k).coefficient := by
  simp [sharpRemainder, remainderSymbol]

/-- The coefficient of the remainder symbol is that of the private auxiliary symbol
`remainderSymbol`, of order `m' + m`, through which it is constructed. -/
private theorem coefficient_sharpRemainder_eq_remainderSymbol (hb : b.HasCompactSpatialSupport)
    (N : ℕ) : (a.sharpRemainder b hb N).coefficient = (remainderSymbol a hb N).coefficient :=
  (rfl)

/-- **The Leibniz rule for the remainder in the position.**
`∂_{xⱼ} R_N(a, b) = R_N(∂_{xⱼ} a, b) + R_N(a, ∂_{xⱼ} b)` for the remainder
`R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k`. -/
theorem spatialDeriv_sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) (j : Fin n) :
    spatialDeriv j (a.sharpRemainder b hb N) = (spatialDeriv j a).sharpRemainder b hb N +
      a.sharpRemainder (spatialDeriv j b) (hb.spatialDeriv j) N := by
  ext1
  funext ⟨x, ξ⟩
  have h := congrArg (fun c : Symbol n V U (m' + m) ↦ c.coefficient (x, ξ))
    (spatialDeriv_remainderSymbol (a := a) hb N j)
  simp only [coefficient_spatialDeriv, coefficient_add, Pi.add_apply] at h ⊢
  simpa only [coefficient_sharpRemainder_eq_remainderSymbol] using h

/-- **The Leibniz rule for the remainder in the frequency.**
`∂_{ξⱼ} R_N(a, b) = R_N(∂_{ξⱼ} a, b) + R_N(a, ∂_{ξⱼ} b)` on coefficients, for the remainder
`R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k`; the three symbols have the same order
`m' + m - N - 1`, written differently. -/
theorem coefficient_frequencyDeriv_sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (j : Fin n) :
    (frequencyDeriv j (a.sharpRemainder b hb N)).coefficient =
      ((frequencyDeriv j a).sharpRemainder b hb N).coefficient +
        (a.sharpRemainder (frequencyDeriv j b) (hb.frequencyDeriv j) N).coefficient := by
  funext ⟨x, ξ⟩
  have h := congrFun (coefficient_frequencyDeriv_remainderSymbol (a := a) hb N j) (x, ξ)
  simp only [coefficient_frequencyDeriv, Pi.add_apply] at h ⊢
  simpa only [coefficient_sharpRemainder_eq_remainderSymbol] using h

/-! #### Bilinearity of the remainder -/

/-- The remainder of the composition expansion is additive in the left symbol. -/
theorem add_sharpRemainder (a₁ a₂ : Symbol n W U m') (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    (a₁ + a₂).sharpRemainder b hb N = a₁.sharpRemainder b hb N + a₂.sharpRemainder b hb N := by
  ext1
  simp only [coefficient_add, coefficient_sharpRemainder, add_sharp,
    coefficient_sharpTerm_eq_add_left (coefficient_add a₁ a₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is additive in the right symbol. -/
theorem sharpRemainder_add (a : Symbol n W U m') {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport) (N : ℕ) :
    a.sharpRemainder (b₁ + b₂) (hb₁.add hb₂) N =
      a.sharpRemainder b₁ hb₁ N + a.sharpRemainder b₂ hb₂ N := by
  ext1
  rw [coefficient_sharpRemainder, sharp_add a hb₁ hb₂]
  simp only [coefficient_add, coefficient_sharpRemainder,
    coefficient_sharpTerm_eq_add_right (coefficient_add b₁ b₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is homogeneous in the left symbol. -/
@[simp]
theorem smul_sharpRemainder (c : ℂ) (a : Symbol n W U m') (hb : b.HasCompactSpatialSupport)
    (N : ℕ) : (c • a).sharpRemainder b hb N = c • a.sharpRemainder b hb N := by
  have h (k : ℕ) : ((c • a).sharpTerm b k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_left {()} (fun _ ↦ c) (fun _ ↦ a) (by simp) b k
  ext1
  simp only [coefficient_smul, coefficient_sharpRemainder, smul_sharp, h, ← Finset.smul_sum,
    smul_sub]

/-- The remainder of the composition expansion is homogeneous in the right symbol. -/
@[simp]
theorem sharpRemainder_smul (a : Symbol n W U m') (hb : b.HasCompactSpatialSupport) (c : ℂ)
    (N : ℕ) : a.sharpRemainder (c • b) (hb.smul c) N = c • a.sharpRemainder b hb N := by
  have h (k : ℕ) : (a.sharpTerm (c • b) k).coefficient = c • (a.sharpTerm b k).coefficient := by
    simpa using coefficient_sharpTerm_eq_sum_right {()} (fun _ ↦ c) (fun _ ↦ b) (by simp) a k
  ext1
  rw [coefficient_sharpRemainder, sharp_smul a hb c]
  simp only [coefficient_smul, coefficient_sharpRemainder, h, ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is subtractive in the left symbol. -/
theorem sub_sharpRemainder (a₁ a₂ : Symbol n W U m') (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    (a₁ - a₂).sharpRemainder b hb N = a₁.sharpRemainder b hb N - a₂.sharpRemainder b hb N := by
  rw [sub_eq_add_neg a₁, ← neg_one_smul ℂ a₂, add_sharpRemainder, smul_sharpRemainder,
    neg_one_smul, ← sub_eq_add_neg]

/-- The remainder of the composition expansion is subtractive in the right symbol. -/
theorem sharpRemainder_sub (a : Symbol n W U m') {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport) (N : ℕ) :
    a.sharpRemainder (b₁ - b₂) (hb₁.sub hb₂) N =
      a.sharpRemainder b₁ hb₁ N - a.sharpRemainder b₂ hb₂ N := by
  calc a.sharpRemainder (b₁ - b₂) (hb₁.sub hb₂) N =
      a.sharpRemainder (b₁ + (-1 : ℂ) • b₂) (hb₁.add (hb₂.smul (-1))) N := by
        simp only [sub_eq_add_neg, neg_one_smul]
    _ = a.sharpRemainder b₁ hb₁ N - a.sharpRemainder b₂ hb₂ N := by
        rw [sharpRemainder_add a hb₁ (hb₂.smul (-1)), sharpRemainder_smul, neg_one_smul,
          ← sub_eq_add_neg]

/-- The composition `(1 - r p) # b` is `b - r (p # b)`: the constant symbol `1` composes exactly
(`coefficient_const_id_sharp`). -/
theorem coefficient_sharp_of_coefficient_eq_one_sub_smul {r : ℂ} {μ d : ℝ} {p : Symbol n W W d}
    {a : Symbol n W W μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q)
    (hb : b.HasCompactSpatialSupport) (q : CoordinateSpace n × CoordinateSpace n) :
    (a.sharp b hb).coefficient q = b.coefficient q + (-r) • (p.sharp b hb).coefficient q := by
  set a' : Symbol n W W (max 0 d) :=
    inclusion (le_max_left 0 d) (const (ContinuousLinearMap.id ℂ W)) +
      (-r) • inclusion (le_max_right 0 d) p
  have hcoef : a.coefficient = a'.coefficient := by
    funext q
    simp [a', ha, coefficient_const, sub_eq_add_neg, ContinuousLinearMap.one_def]
  have hsharp : (a.sharp b hb).coefficient = (a'.sharp b hb).coefficient := by
    funext ⟨x, ξ⟩
    simp only [coefficient_sharp, hcoef]
  rw [hsharp, add_sharp, smul_sharp]
  simp [inclusion_sharp]

/-! #### Seminorm estimates for the remainder -/

omit [CompleteSpace W] [CompleteSpace U] in
/-- The base case of `exists_norm_remainderAt_le_seminorm`: the bound of the shifted integrals
`a #_t b = ∫ sharpIntegrand a b (2πt) (x, ξ) η dη` by seminorms. -/
private theorem exists_norm_remainderAt_zero_le_seminorm (K L : Compacts (CoordinateSpace n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ ξ,
          ‖remainderAt a b 0 τ x ξ‖ ≤ C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) *
            (∑ i ∈ t, Symbol.seminorm K i.1 i.2 b) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - (0 : ℕ)) / 2) := by
  obtain ⟨t, C, hC0, hC⟩ := exists_norm_integral_sharpIntegrand_le_seminorm (U := U) (V := V)
    (W := W) (m := m) (m' := m') K L (R := 4 * π) (by linarith [Real.two_le_pi])
  refine ⟨{([], [])}, t.image fun γ ↦ (γ, []), C, hC0, fun a b hbK τ hτ x hx ξ ↦ ?_⟩
  rw [Finset.sum_singleton, Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h,
    remainderAt_zero_eq_integral, Nat.cast_zero, sub_zero]
  exact hC a b hbK _ (abs_mul_two_pi_le (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    x hx ξ

/-- The inductive step of `exists_norm_remainderAt_le_seminorm`: the derivative in `t` of the
remainder with `N + 1` terms is `-i ∑ⱼ` the remainders with `N` terms of `(∂_{ξⱼ} a, ∂_{xⱼ} b)`, so
a bound for those, with the seminorms of the derivatives rewritten as seminorms of `a` and `b`,
gives one for it by the mean value inequality (`norm_remainderAt_succ_le`). -/
private theorem exists_norm_remainderAt_succ_le_seminorm {K L : Compacts (CoordinateSpace n)}
    {N : ℕ} (ih : ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U (m' - 1)) (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ ξ,
          ‖remainderAt a b N τ x ξ‖ ≤ C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) *
            (∑ i ∈ t, Symbol.seminorm K i.1 i.2 b) *
              (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ ξ,
          ‖remainderAt a b (N + 1) τ x ξ‖ ≤ C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) *
            (∑ i ∈ t, Symbol.seminorm K i.1 i.2 b) *
              (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) := by
  classical
  obtain ⟨s, t, C, hC0, hC⟩ := ih
  -- the seminorms of the derivatives `∂_{ξⱼ} a` and `∂_{xⱼ} b`, for all `j`
  set S := Finset.univ.biUnion fun j : Fin n ↦ s.image (Prod.map id (· ++ [j]))
  set T := Finset.univ.biUnion fun j : Fin n ↦ t.image (Prod.map (· ++ [j]) id)
  refine ⟨S, T, n * C, by positivity, fun a b hb hbK τ hτ x hx ξ ↦ ?_⟩
  set P := ∑ i ∈ S, Symbol.seminorm L i.1 i.2 a
  set Q := ∑ i ∈ T, Symbol.seminorm K i.1 i.2 b
  set w := (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2)
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2) = w := by
    congr 1
    push_cast
    ring
  have hj (j : Fin n) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
      ‖remainderAt (frequencyDeriv j a) (spatialDeriv j b) N σ x ξ‖ ≤ C * P * Q * w := by
    refine (hC _ _ (hb.spatialDeriv j)
      (fun y hy ↦ coefficient_spatialDeriv_eq_zero K.isCompact.isClosed hbK j hy) σ hσ x hx
        ξ).trans ?_
    rw [hw]
    have hPj : ∑ i ∈ s, Symbol.seminorm L i.1 i.2 (frequencyDeriv j a) ≤ P :=
      Finset.sum_le_sum_of_injOn _
        (Function.injective_id.prodMap (List.append_left_injective [j])).injOn
        (Finset.subset_biUnion_of_mem (fun j : Fin n ↦ s.image (Prod.map id (· ++ [j])))
          (Finset.mem_univ j))
        (fun i _ ↦ (seminorm_frequencyDeriv j L i.1 i.2 a).le) fun _ _ _ ↦ apply_nonneg _ _
    have hQj : ∑ i ∈ t, Symbol.seminorm K i.1 i.2 (spatialDeriv j b) ≤ Q :=
      Finset.sum_le_sum_of_injOn _
        ((List.append_left_injective [j]).prodMap Function.injective_id).injOn
        (Finset.subset_biUnion_of_mem (fun j : Fin n ↦ t.image (Prod.map (· ++ [j]) id))
          (Finset.mem_univ j))
        (fun i _ ↦ (seminorm_spatialDeriv j K i.1 i.2 b).le) fun _ _ _ ↦ apply_nonneg _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hPj hC0) hQj
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
      (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))) (by positivity)
  refine (norm_remainderAt_succ_le hb hj hτ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The remainder estimate, bounded by seminorms.** For compact sets `K` and `L` of positions
and every `N` there are finitely many seminorms and a constant `C` such that
`‖a #_t b - ∑_{k < N} t^k sharpTerm a b k‖ ≤ C P(a) Q(b) ⟨ξ⟩ ^ (m' + m - N)` for `t ∈ [0, 1]` and
positions in `L`, where `P(a)` is a sum of seminorms of `a` on `L` and `Q(b)` a sum of seminorms
of `b` on `K`, for every `a` and every `b` vanishing at positions outside `K`. This is
`exists_norm_remainderAt_le` with the constant made bilinear in seminorms of the two factors:
each step of the induction moves a frequency derivative onto `a` and a position derivative onto
`b`. -/
private theorem exists_norm_remainderAt_le_seminorm (K L : Compacts (CoordinateSpace n)) (N : ℕ) :
    ∀ {m m' : ℝ}, ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ ξ,
          ‖remainderAt a b N τ x ξ‖ ≤ C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) *
            (∑ i ∈ t, Symbol.seminorm K i.1 i.2 b) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  induction N with
  | zero =>
    intro m m'
    obtain ⟨s, t, C, hC0, hC⟩ := exists_norm_remainderAt_zero_le_seminorm (U := U) (V := V)
      (W := W) (m := m) (m' := m') K L
    exact ⟨s, t, C, hC0, fun a b _ hbK ↦ hC a b hbK⟩
  | succ N ih => exact exists_norm_remainderAt_succ_le_seminorm ih

/-- **Seminorm estimates for the remainder of the composition expansion.** For compact sets `K`
and `L` of positions, words `α`, `β` of coordinate indices and every `N`, there are finitely many
pairs of words and a constant `C` such that

`p_{L,α,β}(R_N(a, b)) ≤ C (∑ᵢ p_{L,αᵢ,βᵢ}(a)) (∑ⱼ p_{K,γⱼ,δⱼ}(b))`

for every symbol `a` of order `m'` and every symbol `b` of order `m` vanishing at positions outside
`K`, where `R_N(a, b) = a # b - ∑_{k < N} sharpTerm a b k` is the remainder of the composition
expansion and `p_{L,α,β}` its seminorm as a symbol of order `m' + m - N`. So the remainder is not
only of order `m' + m - N` but depends continuously on `a` and `b` in that symbol class
(`Continuous.symbol_sharpRemainder`). -/
theorem exists_seminorm_sharpRemainder_le (K L : Compacts (CoordinateSpace n)) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) →
          Symbol.seminorm L α β (a.sharpRemainder b hb N) ≤
            C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b :=
  exists_seminorm_le_of_leibniz (fun m' m ↦ m' + m - N) (fun _ _ ↦ by linarith)
    (fun _ _ ↦ by linarith) (fun a b hb ↦ a.sharpRemainder b hb N)
    (fun _ _ hb j ↦ spatialDeriv_sharpRemainder hb N j)
    (fun _ _ hb j ↦ coefficient_frequencyDeriv_sharpRemainder hb N j) K L
    (fun {m m'} ↦ by
      obtain ⟨s, t, C, hC0, hC⟩ := exists_norm_remainderAt_le_seminorm (U := U) (V := V) (W := W)
        K L N (m := m) (m' := m')
      refine ⟨s, t, C, hC0, fun a b hb hbK ↦ seminorm_le_bound L [] [] _
        (mul_nonneg (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
          (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)) fun x hx ξ ↦ ?_⟩
      rw [mixedDeriv_nil_nil, coefficient_sharpRemainder_eq_remainderSymbol,
        coefficient_remainderSymbol]
      simpa using hC a b hb hbK 1 ⟨zero_le_one, le_rfl⟩ x hx ξ)
    α β

/-- **Uniform bounds for the remainder over a family.** If a family of symbols `a i` of order `m'`
has every seminorm bounded uniformly in `i`, then for a fixed symbol `b` with compact spatial
support the remainders `R_N(a i, b) = a i # b - ∑_{k < N} sharpTerm (a i) b k`, symbols of order
`m' + m - N`, also have every seminorm bounded uniformly in `i`. -/
theorem bddAbove_seminorm_sharpRemainder {ι : Type*} {a : ι → Symbol n W U m'}
    (ha : ∀ K α β, BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (a i)))
    (hb : b.HasCompactSpatialSupport) (N : ℕ) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    BddAbove (Set.range fun i ↦ Symbol.seminorm K α β ((a i).sharpRemainder b hb N)) := by
  obtain ⟨K₀, hK₀, hbK₀⟩ := hasCompactSpatialSupport_iff.1 hb
  obtain ⟨s, t, C, hC, hR⟩ := exists_seminorm_sharpRemainder_le (U := U) (V := V) (W := W)
    (m' := m') (m := m) ⟨K₀, hK₀⟩ K N α β
  choose M hM using fun i : List (Fin n) × List (Fin n) ↦ ha K i.1 i.2
  refine ⟨C * (∑ i ∈ s, M i) * ∑ i ∈ t, Symbol.seminorm ⟨K₀, hK₀⟩ i.1 i.2 b, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (hR _ _ _ hbK₀).trans ?_
  gcongr with j
  exact hM j ⟨i, rfl⟩

/-- **The asymptotic expansion of the composition symbol.** For every `N`,
`a # b = ∑_{k < N} sharpTerm a b k + sharpRemainder a b hb N`, where `sharpTerm a b k` is the
term `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of order `m' + m - k` and the remainder is a
symbol of order `m' + m - N`. -/
theorem sharp_eq_sum_sharpTerm_add_sharpRemainder (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    a.sharp b hb = ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) +
      inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.sharpRemainder b hb N) := by
  ext1
  simp

/-- **The composition expansion is exact for symbols polynomial in the frequency.** If every
frequency derivative of `a` along a word of length `N` vanishes, for instance if `a` is the symbol
of a differential operator of order less than `N`, then `a # b = ∑_{k < N} sharpTerm a b k`, with no
remainder. -/
theorem coefficient_sharp_eq_sum_of_mixedDeriv_eq_zero (hb : b.HasCompactSpatialSupport) {N : ℕ}
    (ha : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0) :
    (a.sharp b hb).coefficient = ∑ k ∈ range N, (a.sharpTerm b k).coefficient := by
  funext ⟨x, ξ⟩
  have h := remainderAt_eq_zero N ha hb 1 ⟨zero_le_one, le_rfl⟩ x ξ
  rw [remainderAt, scaledSharp_one hb, sub_eq_zero] at h
  simpa using h

/-- **Uniform remainders over a family.** Let `a` be a symbol whose estimates hold uniformly in
the position, and `c` a family of symbols with compact spatial support satisfying a predicate `Q`
stable under position and frequency derivatives. If the integrals of the shifted composition
integrands `∫ sharpIntegrand a' (c' i) s (x, ξ) η dη`, `|s| ≤ 4π`, are bounded by
`C ⟨ξ⟩ ^ (m' + m)` uniformly in `i` and the position, for every uniform `a'` and every family `c'`
satisfying `Q`, then the remainders `a # c i - ∑_{k < N} sharpTerm a (c i) k` satisfy the symbol
estimates of order `m' + m - N` uniformly in the position and in `i`. -/
theorem IsUniform.exists_norm_mixedDeriv_sharpRemainder_le {ι : Type*}
    (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
    (hQ : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c → ∀ i, (c i).HasCompactSpatialSupport)
    (hQspatial : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c →
      ∀ j, Q fun i ↦ Symbol.spatialDeriv j (c i))
    (hQfrequency : ∀ {m : ℝ} {c : ι → Symbol n V W m}, Q c →
      ∀ j, Q fun i ↦ Symbol.frequencyDeriv j (c i))
    (hQbound : ∀ {m m' : ℝ} {a : Symbol n W U m'} {c : ι → Symbol n V W m}, a.IsUniform → Q c →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ξ,
        ‖∫ η, sharpIntegrand a (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))
    (ha : a.IsUniform) {c : ι → Symbol n V W m} (hc : Q c) (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ, ‖mixedDeriv α β (a.sharpRemainder (c i) (hQ hc i) N).coefficient x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_remainderSymbol IsUniform (fun ha j ↦ ha.spatialDeriv j)
    (fun ha j ↦ ha.frequencyDeriv j) Q hQ hQspatial hQfrequency (K := Set.univ)
    (fun ha hc ↦ (hQbound ha hc).imp fun _ hC ↦ ⟨hC.1, fun i s hs x _ ξ ↦ hC.2 i s hs x ξ⟩) ha
    hc N α β
  exact ⟨C, hC0, fun i x ξ ↦ hC i x (Set.mem_univ x) ξ⟩

/-- If the frequency derivatives of `a` of order `N` vanish, so that `a(x, ξ)` is a polynomial of
degree less than `N` in `ξ`, then the remainder of the composition expansion after `N` terms
vanishes. -/
theorem sharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero {N : ℕ}
    (ha : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0)
    (hb : b.HasCompactSpatialSupport) : a.sharpRemainder b hb N = 0 := by
  ext1
  funext ⟨x, ξ⟩
  simpa [remainderAt, scaledSharp_one hb] using
    remainderAt_eq_zero N ha hb 1 ⟨zero_le_one, le_rfl⟩ x ξ

/-- **Exact composition with a symbol polynomial in the frequency.** If the frequency derivatives
of `a` of order `N` vanish, so that `a(x, ξ)` is a polynomial of degree less than `N` in `ξ`, as for
the symbol of a differential operator of order less than `N`, then the composition expansion is
exact after `N` terms: `a # b = ∑_{k < N} sharpTerm a b k`, with no remainder. -/
theorem sharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero {N : ℕ}
    (ha : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0)
    (hb : b.HasCompactSpatialSupport) :
    a.sharp b hb = ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) :=
  by rw [sharp_eq_sum_sharpTerm_add_sharpRemainder hb N,
    sharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero ha hb, map_zero, add_zero]

/-- **Uniform remainders.** If the estimates of `a` hold uniformly in the position, then so do
those of every remainder `a # b - ∑_{k < N} sharpTerm a b k` of the composition expansion. -/
theorem IsUniform.sharpRemainder (ha : a.IsUniform) (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    (a.sharpRemainder b hb N).IsUniform := isUniform_iff.2 fun α β ↦ by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_mixedDeriv_sharpRemainder_le (ι := Unit)
    (fun c ↦ (c ()).HasCompactSpatialSupport) (fun hc _ ↦ hc) (fun hc j ↦ hc.spatialDeriv j)
    (fun hc j ↦ hc.frequencyDeriv j)
    (fun ha hc ↦ (exists_norm_integral_sharpIntegrand_le_unit (K := Set.univ)
      (ha.exists_bound_coefficient.imp fun _ hC ↦ ⟨hC.1, fun x _ ξ ↦ hC.2 x ξ⟩) hc).imp
        fun _ hC ↦ ⟨hC.1, fun i s hs x ξ ↦ hC.2 i s hs x (Set.mem_univ x) ξ⟩)
    (c := fun _ ↦ b) hb N α β
  exact ⟨C, hC0, hC ()⟩

/-- The composition symbol `a # b` is the pointwise composition `a ∘ b` up to a symbol of order
`m' + m - 1`. -/
theorem sharp_eq_comp_add_sharpRemainder_one (hb : b.HasCompactSpatialSupport) :
    a.sharp b hb = a.comp b + inclusion (by simp) (a.sharpRemainder b hb 1) := by
  ext1
  funext p
  simp

/-- **Microlocality of the composition symbol.** Let `b` have compact spatial support. If at every
`(x, ξ)` with `‖ξ‖ ≥ R` either `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant near `x`,
then `a # b` agrees with the pointwise composition `a ∘ b` up to a smoothing symbol: all the
correction terms of the composition expansion vanish at large frequencies. -/
theorem isSmoothing_sharp_sub_comp_of_eventuallyEq (hb : b.HasCompactSpatialSupport) (R : ℝ)
    (h : ∀ x ξ, R ≤ ‖ξ‖ →
      (fun η ↦ a.coefficient (x, η)) =ᶠ[𝓝 ξ] (fun _ ↦ a.coefficient (x, ξ)) ∨
        (fun y ↦ b.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ b.coefficient (x, ξ)) :
    (a.sharp b hb - a.comp b).IsSmoothing := by
  rw [isSmoothing_iff]
  intro m''
  obtain ⟨N, hN⟩ := exists_nat_ge (m' + m - m'')
  -- `a # b - a ∘ b` is the remainder after `N + 1` terms plus the correction terms of index
  -- `1, …, N`, and the latter vanish at frequencies of norm at least `R`.
  set S := ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg (k + 1)))
    (a.sharpTerm b (k + 1))
  have hS : S.IsSmoothing := isSmoothing_of_coefficient_eq_zero R fun x ξ hξ ↦ by
    simp [S, coefficient_sum, coefficient_sharpTerm_eq_zero_of_eventuallyEq (h x ξ hξ)]
  obtain ⟨s, hs⟩ := isSmoothing_iff.1 hS m''
  refine ⟨inclusion (by push_cast; linarith) (a.sharpRemainder b hb (N + 1)) + s, ?_⟩
  rw [coefficient_add, coefficient_inclusion, coefficient_sharpRemainder, hs,
    Finset.sum_range_succ', coefficient_sub]
  funext p
  simp only [S, coefficient_sum, coefficient_inclusion, coefficient_sharpTerm_zero, Pi.sub_apply,
    Pi.add_apply, Finset.sum_apply, coefficient_comp]
  abel

/-- **Locality of the composition symbol.** Let `b` have compact spatial support. If `a` vanishes
at positions outside `K` and `b` does not depend on the position near each point of `K`, for
instance if `b` is the symbol of multiplication by a compactly supported smooth function equal to
`1` on a neighbourhood of `K`, then `a # b` agrees with the pointwise composition `a ∘ b` up to a
smoothing symbol. -/
theorem isSmoothing_sharp_sub_comp (hb : b.HasCompactSpatialSupport)
    {K : Set (CoordinateSpace n)} (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0)
    (hbK : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ ξ, b.coefficient (y, ξ) = b.coefficient (x, ξ)) :
    (a.sharp b hb - a.comp b).IsSmoothing :=
  isSmoothing_sharp_sub_comp_of_eventuallyEq hb 0 fun x ξ _ ↦ by
    by_cases hx : x ∈ K
    · exact Or.inr ((hbK x hx).mono fun y hy ↦ hy ξ)
    · exact Or.inl (Filter.Eventually.of_forall fun η ↦ by simp [haK x hx])

/-- The composition symbol is an asymptotic sum `a # b ∼ ∑ₖ sharpTerm a b k` of the terms of the
expansion, of orders `m' + m - k`. In particular it is determined by the terms modulo smoothing
symbols (`TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`). -/
theorem isAsymptoticSum_sharp (hb : b.HasCompactSpatialSupport) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (inclusion (by simp) (a.sharp b hb))
      (a.sharpTerm b) :=
  isAsymptoticSum_iff.2 fun N ↦ ⟨a.sharpRemainder b hb N, by simp⟩

end Symbol

/-! ### The Poisson bracket -/

section PoissonBracket

variable (a : Symbol n W U m') (b : Symbol n V W m)

/-- The **Poisson bracket** `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` of a symbol
`a` of order `m'` and a symbol `b` of order `m`, a symbol of order `m' + m - 1`. For symbols whose
values commute with each other, `-i {a, b}` is the leading term of the composition symbol of the
commutator `[Op(a), Op(b)]` (`exists_coefficient_eq_sharp_sub_sharp_add_poissonBracket`). -/
def poissonBracket : Symbol n V U (m' + m - 1) :=
  ∑ j, (inclusion (by linarith) ((frequencyDeriv j a).comp (spatialDeriv j b)) -
    inclusion (by linarith) ((spatialDeriv j a).comp (frequencyDeriv j b)))

@[simp]
theorem coefficient_poissonBracket (p : CoordinateSpace n × CoordinateSpace n) :
    (a.poissonBracket b).coefficient p =
      ∑ j, (((frequencyDeriv j a).coefficient p).comp ((spatialDeriv j b).coefficient p) -
        ((spatialDeriv j a).coefficient p).comp ((frequencyDeriv j b).coefficient p)) := by
  simp [poissonBracket, coefficient_sum]

end PoissonBracket

/-! ### Commutators -/

section Commutator

variable [CompleteSpace V]

/-- **Commutators lower the order.** If two symbols `a` of order `m'` and `b` of order `m` with
compact spatial support take commuting values `a(x, ξ)` and `b(x, ξ)` at every point, for instance
scalar symbols, the composition symbol `a # b - b # a` of the commutator `[Op(a), Op(b)]` is a
symbol of order `m' + m - 1`. -/
theorem exists_coefficient_eq_sharp_sub_sharp {a : Symbol n V V m'} {b : Symbol n V V m}
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport)
    (hab : ∀ p, Commute (a.coefficient p) (b.coefficient p)) :
    ∃ r : Symbol n V V (m' + m - 1),
      r.coefficient = (a.sharp b hb).coefficient - (b.sharp a ha).coefficient := by
  refine ⟨(inclusion (by simp) (a.sharpRemainder b hb 1) : Symbol n V V (m' + m - 1)) -
    inclusion (by push_cast; linarith) (b.sharpRemainder a ha 1), ?_⟩
  funext p
  have h := (hab p).eq
  simp only [ContinuousLinearMap.mul_def] at h
  simp only [coefficient_sub, coefficient_inclusion, Pi.sub_apply, coefficient_sharpRemainder,
    Finset.sum_range_one, coefficient_sharpTerm_zero, h]
  abel

/-- **The commutator expansion to second order.** For symbols `a` of order `m'` and `b` of order
`m` with compact spatial support, the composition symbol `a # b - b # a` of the commutator
`[Op(a), Op(b)]` is

`[a, b] - i ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{ξⱼ} b ∘ ∂_{xⱼ} a)`

up to a symbol `r` of order `m' + m - 2`, where `[a, b] = a ∘ b - b ∘ a` is the pointwise
commutator. -/
theorem exists_coefficient_eq_sharp_sub_sharp_sub_commutator {a : Symbol n V V m'}
    {b : Symbol n V V m} (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) :
    ∃ r : Symbol n V V (m' + m - 2), ∀ p, r.coefficient p =
      (a.sharp b hb).coefficient p - (b.sharp a ha).coefficient p -
        ((a.coefficient p).comp (b.coefficient p) - (b.coefficient p).comp (a.coefficient p)) +
        Complex.I • ∑ j, (((frequencyDeriv j a).coefficient p).comp
            ((spatialDeriv j b).coefficient p) -
          ((frequencyDeriv j b).coefficient p).comp ((spatialDeriv j a).coefficient p)) := by
  refine ⟨(inclusion (by simp) (a.sharpRemainder b hb 2) : Symbol n V V (m' + m - 2)) -
    inclusion (by push_cast; linarith) (b.sharpRemainder a ha 2), fun p ↦ ?_⟩
  simp only [coefficient_sub, coefficient_inclusion, Pi.sub_apply, coefficient_sharpRemainder,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Pi.add_apply,
    coefficient_sharpTerm_zero, coefficient_sharpTerm_one, Finset.sum_sub_distrib, smul_sub,
    neg_smul]
  abel

/-- **The Poisson bracket formula for commutators.** If every value of `a` commutes with every
value of `b`, for instance if one of them is a scalar symbol times the identity, the composition
symbol `a # b - b # a` of `[Op(a), Op(b)]` is `-i {a, b}` up to a symbol `r` of order
`m' + m - 2`, where `{a, b} = ∑ⱼ (∂_{ξⱼ} a ∘ ∂_{xⱼ} b - ∂_{xⱼ} a ∘ ∂_{ξⱼ} b)` is the Poisson
bracket. -/
theorem exists_coefficient_eq_sharp_sub_sharp_add_poissonBracket {a : Symbol n V V m'}
    {b : Symbol n V V m} (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport)
    (hab : ∀ p q, Commute (a.coefficient p) (b.coefficient q)) :
    ∃ r : Symbol n V V (m' + m - 2), r.coefficient =
      (a.sharp b hb).coefficient - (b.sharp a ha).coefficient +
        Complex.I • (a.poissonBracket b).coefficient := by
  obtain ⟨r, hr⟩ := exists_coefficient_eq_sharp_sub_sharp_sub_commutator ha hb
  refine ⟨r, funext fun p ↦ ?_⟩
  have h0 : (a.coefficient p).comp (b.coefficient p) =
      (b.coefficient p).comp (a.coefficient p) := by
    simpa only [ContinuousLinearMap.mul_def] using (hab p p).eq
  -- The derivatives of `a` and `b` inherit the commutation of their values.
  have hder : ∀ j, ((frequencyDeriv j b).coefficient p).comp ((spatialDeriv j a).coefficient p) =
      ((spatialDeriv j a).coefficient p).comp ((frequencyDeriv j b).coefficient p) := fun j ↦ by
    simpa only [ContinuousLinearMap.mul_def] using (commute_coefficient_frequencyDeriv (fun q ↦
      (commute_coefficient_spatialDeriv (fun p' ↦ hab p' q) j p).symm) j p).eq
  simp only [hr p, h0, hder, sub_self, sub_zero, coefficient_poissonBracket,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]

end Commutator

end Symbol

/-! ### The principal symbol of a composition -/

namespace ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] [CompleteSpace U]

/-- **The principal symbol of a composition.** For classical symbols `a` of order `m'` and `b` of
order `m`, with `b` of compact spatial support, the composition symbol `a # b` differs by a symbol
of order `m' + m - 1` from the cut-off term `χ(ξ) (σ(a) ∘ σ(b))(x, ξ)` of the composition of their
principal symbols. -/
theorem exists_sharp_sub_cutoffSymbol_principal_comp (a : ClassicalSymbol n W U m')
    (b : ClassicalSymbol n V W m) (hb : b.toSymbol.HasCompactSpatialSupport)
    (χ : FrequencyCutoff (CoordinateSpace n)) :
    ∃ r : Symbol n V U (m' + m - 1), r.coefficient =
      (a.toSymbol.sharp b.toSymbol hb -
        cutoffSymbol χ (a.principal.comp b.principal)).coefficient := by
  obtain ⟨ra, hra⟩ := a.exists_sub_cutoffSymbol_principal χ
  obtain ⟨rb, hrb⟩ := b.exists_sub_cutoffSymbol_principal χ
  -- `χ(ξ)² (σ(a) ∘ σ(b))` and `χ(ξ) (σ(a) ∘ σ(b))` agree at frequencies of norm at least `2`.
  set d := (cutoffSymbol χ a.principal).comp (cutoffSymbol χ b.principal) -
    cutoffSymbol χ (a.principal.comp b.principal)
  have hd : ∀ x ξ, 2 ≤ ‖ξ‖ → d.coefficient (x, ξ) = 0 := fun x ξ hξ ↦ by
    simp [d, χ.apply_eq_one_of_two_le_norm hξ]
  refine ⟨Symbol.inclusion (by simp) (a.toSymbol.sharpRemainder b.toSymbol hb 1) +
    Symbol.inclusion (by linarith) ((cutoffSymbol χ a.principal).comp rb) +
    Symbol.inclusion (by linarith) (ra.comp b.toSymbol) +
    Symbol.ofBoundedFrequencySupport d.coefficient d.contDiff_coefficient 2 hd, ?_⟩
  funext ⟨x, ξ⟩
  have hra' := congrFun hra (x, ξ)
  have hrb' := congrFun hrb (x, ξ)
  simp only [Symbol.coefficient_sub, Pi.sub_apply] at hra' hrb'
  simp only [d, Symbol.coefficient_add, Symbol.coefficient_sub, Symbol.coefficient_inclusion,
    Symbol.coefficient_ofBoundedFrequencySupport, Symbol.coefficient_sharpRemainder,
    Finset.sum_range_one, Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_comp,
    Pi.add_apply, Pi.sub_apply, hra', hrb',
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  abel

end ClassicalSymbol

end TauCeti
