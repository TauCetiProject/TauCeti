/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Uniform
public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic

/-!
# The adjoint of a uniform symbol and its seminorm estimates

Let `a` be a symbol of order `m` on `ℝⁿ` whose estimates hold uniformly in the position
(`TauCeti.Symbol.IsUniform`), with values in operators between complex Hilbert spaces. The formal
adjoint of its quantization is the quantization of a unique uniform symbol of order `m`
(`TauCeti.Symbol.IsUniform.exists_integral_inner_quantizeUniformCLM_eq`). This file names that
symbol, `a* = TauCeti.Symbol.uniformAdjoint a ha`, proves that `a ↦ a*` is a conjugate-linear
involution which reverses compositions and commutes with position and frequency derivatives, and
bounds `a*` and all remainders

`R_N(a) = a* - ∑_{k < N} adjointTerm a k`

of its asymptotic expansion by finitely many constants of the symbol estimates of `a`. Both the
constants of `a` and those of the remainders are taken over all positions, and no support condition
is imposed. For symbols vanishing outside a fixed compact set the corresponding statements are in
`TauCeti.Analysis.Pseudodifferential.Adjoint.Continuity`.

## Main definitions

* `TauCeti.Symbol.uniformAdjoint`: the adjoint `a*` of a uniform symbol.
* `TauCeti.Symbol.uniformAdjointRemainder`: the remainder `R_N(a)`, a uniform symbol of order
  `m - N`.

## Main results

* `TauCeti.Symbol.integral_inner_quantizeUniformCLM_uniformAdjoint`: `∫ ⟪Op(a) u, v⟫ =
  ∫ ⟪u, Op(a*) v⟫`, and `TauCeti.Symbol.coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq`:
  this determines `a*`.
* `TauCeti.Symbol.uniformAdjoint_uniformAdjoint`: `(a*)* = a`.
* `TauCeti.Symbol.coefficient_uniformAdjoint_uniformSharp`: `(a # b)* = b* # a*`.
* `TauCeti.Symbol.exists_norm_mixedDeriv_uniformAdjointRemainder_le`: every constant of the
  estimates of order `m - N` of `R_N(a)` is bounded by finitely many constants of `a`, linearly.
  The case `N = 0` is `TauCeti.Symbol.exists_norm_mixedDeriv_uniformAdjoint_le`, for `a*`.
* `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformAdjointRemainder_sub_le` and
  `TauCeti.Symbol.eventually_norm_mixedDeriv_uniformAdjoint_sub_le`: if `a t → a₀` in all these
  constants, then `R_N(a t) → R_N(a₀)` and `(a t)* → a₀*`.

The remainder estimates hold with common constants for every family of symbols whose estimates have
common constants (`TauCeti.Symbol.exists_forall_norm_mixedDeriv_sub_sum_adjointTerm_le`). If no
finite set of constants of `a` controlled a given constant of `R_N(a)`, then a sequence of symbols,
rescaled to have more and more constants at most `1`, would be such a family and violate this.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.7.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform LineDeriv
open scoped SchwartzMap

namespace TauCeti

namespace Symbol

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-! ### The adjoint symbol -/

/-- **The adjoint of a uniform symbol.** For a symbol `a` of order `m` whose estimates hold
uniformly in the position, the symbol of order `m` whose quantization is the formal adjoint of the
quantization of `a` (`integral_inner_quantizeUniformCLM_uniformAdjoint`). It is unique
(`coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq`), and it is the adjoint symbol
`TauCeti.Symbol.adjoint` when `a` has compact spatial support (`uniformAdjoint_eq_adjoint`). -/
def uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) : Symbol n W V m :=
  ha.exists_integral_inner_quantizeUniformCLM_eq.choose

/-- The adjoint of a uniform symbol is uniform. -/
@[simp]
theorem isUniform_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) :
    (a.uniformAdjoint ha).IsUniform :=
  ha.exists_integral_inner_quantizeUniformCLM_eq.choose_spec.choose

/-- **The adjoint identity.** `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(a*) v⟫` for all Schwartz functions `u`
and `v`. -/
theorem integral_inner_quantizeUniformCLM_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) = ∫ x, inner ℂ (u x)
      (quantizeUniformCLM (a.uniformAdjoint ha) (isUniform_uniformAdjoint a ha) v x) :=
  ha.exists_integral_inner_quantizeUniformCLM_eq.choose_spec.choose_spec u v

/-- The quantization of the adjoint symbol is the right quantization of the pointwise adjoint
`a(x, ξ)†`. -/
theorem quantizeUniformCLM_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) :
    quantizeUniformCLM (a.uniformAdjoint ha) (isUniform_uniformAdjoint a ha) =
      quantizeRightUniformCLM (a.map adjointRealCLM) (ha.map _) :=
  eq_quantizeRightUniformCLM_of_forall_integral_inner_eq ha fun u v _ _ ↦
    integral_inner_quantizeUniformCLM_uniformAdjoint a ha u v

/-- **Uniqueness of the adjoint symbol.** A symbol `b`, of any order, whose quantization is the
formal adjoint of the quantization of the uniform symbol `a` on compactly supported Schwartz
functions has the coefficient of `a*`. -/
theorem coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq {a : Symbol n V W m}
    (ha : a.IsUniform) {b : Symbol n W V m'}
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeSchwartzValue a.coefficient u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeSchwartzValue b.coefficient v x)) :
    b.coefficient = (a.uniformAdjoint ha).coefficient := by
  refine coefficient_eq_of_forall_quantizeSchwartzValue_eq fun v hv ↦
    eq_of_forall_integral_inner_eq_of_continuous (𝕜 := ℂ) (μ := volume)
      (b.contDiff_quantizeSchwartzValue v).continuous
      ((a.uniformAdjoint ha).contDiff_quantizeSchwartzValue v).continuous fun u ↦ ?_
  have hu := u.hasCompactSupport
  have h' := integral_inner_quantizeUniformCLM_uniformAdjoint a ha (hu.toSchwartzMap u.contDiff) v
  simp only [quantizeUniformCLM_apply] at h'
  simpa only [HasCompactSupport.toSchwartzMap_toFun] using
    (h (hu.toSchwartzMap u.contDiff) v hu hv).symm.trans h'

/-- A uniform symbol `b` whose quantization is the right quantization of `a(x, ξ)†` has the
coefficient of `a*`. -/
private theorem coefficient_uniformAdjoint_eq {a : Symbol n V W m} (ha : a.IsUniform)
    {b : Symbol n W V m'} (hb : b.IsUniform)
    (h : quantizeUniformCLM b hb = quantizeRightUniformCLM (a.map adjointRealCLM) (ha.map _)) :
    (a.uniformAdjoint ha).coefficient = b.coefficient :=
  coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ by
    simpa only [quantizeUniformCLM_apply] using
      congrArg (fun T ↦ T u x) ((quantizeUniformCLM_uniformAdjoint a ha).trans h.symm)

/-- For a symbol with compact spatial support, the adjoint as a uniform symbol is the adjoint symbol
`TauCeti.Symbol.adjoint`. -/
theorem uniformAdjoint_eq_adjoint (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    a.uniformAdjoint ha.isUniform = adjoint a ha :=
  Symbol.ext (coefficient_uniformAdjoint_eq _ _ (quantizeUniformCLM_adjoint a ha))

/-- The adjoint does not depend on the order at which a symbol is considered. -/
theorem coefficient_uniformAdjoint_congr {a : Symbol n V W m} {b : Symbol n V W m'}
    (ha : a.IsUniform) (hb : b.IsUniform) (h : a.coefficient = b.coefficient) :
    (a.uniformAdjoint ha).coefficient = (b.uniformAdjoint hb).coefficient := by
  refine coefficient_uniformAdjoint_eq ha (isUniform_uniformAdjoint b hb) ?_
  rw [quantizeUniformCLM_uniformAdjoint]
  ext1 u
  exact quantizeRightUniformCLM_eq_of_coefficient_apply_eq _ _ fun y ξ ↦ by simp [h]

/-- The adjoint of `a`, considered as a symbol of a larger order. -/
@[simp]
theorem uniformAdjoint_inclusion (h : m ≤ m') (a : Symbol n V W m) (ha : a.IsUniform) :
    (inclusion h a).uniformAdjoint (ha.inclusion h) = inclusion h (a.uniformAdjoint ha) := by
  ext1
  rw [coefficient_inclusion]
  exact coefficient_uniformAdjoint_congr _ _ (coefficient_inclusion h a)

/-- The adjoint is additive: `(a + b)* = a* + b*`. -/
@[simp]
theorem uniformAdjoint_add {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a + b).uniformAdjoint (ha.add hb) = a.uniformAdjoint ha + b.uniformAdjoint hb := by
  refine Symbol.ext (coefficient_uniformAdjoint_eq _
    ((isUniform_uniformAdjoint a ha).add (isUniform_uniformAdjoint b hb)) ?_)
  rw [quantizeUniformCLM_add (isUniform_uniformAdjoint a ha) (isUniform_uniformAdjoint b hb),
    quantizeUniformCLM_uniformAdjoint, quantizeUniformCLM_uniformAdjoint,
    ← quantizeRightUniformCLM_add]
  ext1 u
  exact quantizeRightUniformCLM_eq_of_coefficient_apply_eq _ _ fun y ξ ↦ by simp

/-- The adjoint is conjugate-linear: `(c a)* = conj c • a*`. -/
@[simp]
theorem uniformAdjoint_smul (c : ℂ) {a : Symbol n V W m} (ha : a.IsUniform) :
    (c • a).uniformAdjoint (ha.smul c) = (starRingEnd ℂ) c • a.uniformAdjoint ha := by
  refine Symbol.ext (coefficient_uniformAdjoint_eq _
    ((isUniform_uniformAdjoint a ha).smul _) ?_)
  rw [quantizeUniformCLM_smul (isUniform_uniformAdjoint a ha), quantizeUniformCLM_uniformAdjoint,
    ← quantizeRightUniformCLM_smul]
  ext1 u
  exact quantizeRightUniformCLM_eq_of_coefficient_apply_eq _ _ fun y ξ ↦ by
    simp [adjointRealCLM_apply, LinearIsometryEquiv.map_smulₛₗ]

/-- The adjoint of the zero symbol is zero. -/
@[simp]
theorem uniformAdjoint_zero (h : (0 : Symbol n V W m).IsUniform) :
    (0 : Symbol n V W m).uniformAdjoint h = 0 := by
  simpa using uniformAdjoint_smul 0 h

/-- The adjoint takes negatives to negatives. -/
@[simp]
theorem uniformAdjoint_neg {a : Symbol n V W m} (ha : a.IsUniform) :
    (-a).uniformAdjoint ha.neg = -a.uniformAdjoint ha := by
  simpa using uniformAdjoint_smul (-1) ha

/-- The adjoint takes differences to differences. -/
@[simp]
theorem uniformAdjoint_sub {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a - b).uniformAdjoint (ha.sub hb) = a.uniformAdjoint ha - b.uniformAdjoint hb := by
  rw [eq_sub_iff_add_eq, ← uniformAdjoint_add]
  congr 1
  exact sub_add_cancel a b

/-- **The adjoint is an involution**: `(a*)* = a`. -/
@[simp]
theorem uniformAdjoint_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) :
    (a.uniformAdjoint ha).uniformAdjoint (isUniform_uniformAdjoint a ha) = a := by
  refine Symbol.ext (coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq _
    fun v u _ _ ↦ ?_).symm
  have h := congrArg (starRingEnd ℂ) (integral_inner_quantizeUniformCLM_uniformAdjoint a ha u v)
  simp only [← integral_conj, inner_conj_symm, quantizeUniformCLM_apply] at h
  exact h.symm

/-- **The adjoint reverses compositions**: `(a # b)* = b* # a*`. The orders `m' + m` and `m + m'` of
the two sides differ syntactically, so the rule is stated for their coefficients. -/
theorem coefficient_uniformAdjoint_uniformSharp {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) :
    ((a.uniformSharp b hb).uniformAdjoint (ha.uniformSharp hb)).coefficient =
      ((b.uniformAdjoint hb).uniformSharp (a.uniformAdjoint ha)
        (isUniform_uniformAdjoint a ha)).coefficient := by
  refine (coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq _ fun u v _ _ ↦ ?_).symm
  have h := (integral_inner_quantizeUniformCLM_uniformAdjoint a ha (quantizeUniformCLM b hb u)
    v).trans (integral_inner_quantizeUniformCLM_uniformAdjoint b hb u _)
  simpa only [← ContinuousLinearMap.comp_apply, ← quantizeUniformCLM_uniformSharp,
    quantizeUniformCLM_apply] using h

/-- Frequency derivatives commute with the adjoint: `∂_{ξⱼ} a* = (∂_{ξⱼ} a)*`. -/
@[simp]
theorem frequencyDeriv_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) (j : Fin n) :
    frequencyDeriv j (a.uniformAdjoint ha) =
      (frequencyDeriv j a).uniformAdjoint (ha.frequencyDeriv j) := by
  refine Symbol.ext (coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq _ fun u v _ _ ↦ ?_)
  have hg : (fun y : CoordinateSpace n ↦ y j).HasTemperateGrowth :=
    (EuclideanSpace.proj j).hasTemperateGrowth
  set b := a.uniformAdjoint ha
  have hb : b.IsUniform := isUniform_uniformAdjoint a ha
  set Xu := SchwartzMap.smulLeftCLM V (fun y : CoordinateSpace n ↦ y j) u
  set Xv := SchwartzMap.smulLeftCLM W (fun y : CoordinateSpace n ↦ y j) v
  -- `Op(∂_{ξⱼ} a) = -i [xⱼ, Op(a)]`, and multiplication by `xⱼ` is symmetric.
  have hl (x : CoordinateSpace n) :
      inner ℂ (quantizeSchwartzValue (frequencyDeriv j a).coefficient u x) (v x) =
        Complex.I * (inner ℂ (quantizeUniformCLM a ha u x) (Xv x) -
          inner ℂ (quantizeUniformCLM a ha Xu x) (v x)) := by
    rw [(eq_inv_smul_iff₀ Complex.I_ne_zero).2
      (eq_sub_of_add_eq' (a.ofLp_smul_quantizeSchwartzValue j u x).symm)]
    simp [Xu, Xv, SchwartzMap.smulLeftCLM_apply_apply hg, inner_smul_left, inner_sub_left,
      inner_smul_right_eq_smul, inner_smul_left_eq_smul]
  have hr (x : CoordinateSpace n) :
      inner ℂ (u x) (quantizeSchwartzValue (frequencyDeriv j b).coefficient v x) =
        Complex.I * (inner ℂ (u x) (quantizeUniformCLM b hb Xv x) -
          inner ℂ (Xu x) (quantizeUniformCLM b hb v x)) := by
    rw [(eq_inv_smul_iff₀ Complex.I_ne_zero).2
      (eq_sub_of_add_eq' (b.ofLp_smul_quantizeSchwartzValue j v x).symm)]
    simp [Xu, Xv, SchwartzMap.smulLeftCLM_apply_apply hg, inner_smul_right, inner_sub_right,
      inner_smul_right_eq_smul, inner_smul_left_eq_smul]
    ring
  simp only [hl, hr, integral_const_mul]
  rw [integral_sub (SchwartzMap.integrable_inner _ _) (SchwartzMap.integrable_inner _ _),
    integral_sub (SchwartzMap.integrable_inner _ _) (SchwartzMap.integrable_inner _ _),
    integral_inner_quantizeUniformCLM_uniformAdjoint,
    integral_inner_quantizeUniformCLM_uniformAdjoint]

/-- Position derivatives commute with the adjoint: `∂_{xⱼ} a* = (∂_{xⱼ} a)*`. -/
@[simp]
theorem spatialDeriv_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) (j : Fin n) :
    spatialDeriv j (a.uniformAdjoint ha) =
      (spatialDeriv j a).uniformAdjoint (ha.spatialDeriv j) := by
  refine Symbol.ext (coefficient_eq_uniformAdjoint_of_forall_integral_inner_eq _ fun u v _ _ ↦ ?_)
  set b := a.uniformAdjoint ha
  have hb : b.IsUniform := isUniform_uniformAdjoint a ha
  -- `Op(∂_{xⱼ} a) = [∂ⱼ, Op(a)]`, and `∂ⱼ` is skew-symmetric.
  have hl := eq_sub_of_add_eq' (lineDerivOp_quantizeUniformCLM a ha j u).symm
  have hr := eq_sub_of_add_eq' (lineDerivOp_quantizeUniformCLM b hb j v).symm
  simp only [← quantizeUniformCLM_apply _ (ha.spatialDeriv j),
    ← quantizeUniformCLM_apply _ (hb.spatialDeriv j), hl, hr, sub_apply,
    inner_sub_left, inner_sub_right]
  rw [integral_sub (SchwartzMap.integrable_inner _ _) (SchwartzMap.integrable_inner _ _),
    integral_sub (SchwartzMap.integrable_inner _ _) (SchwartzMap.integrable_inner _ _),
    SchwartzMap.integral_inner_lineDerivOp_right_eq_neg_left,
    integral_inner_quantizeUniformCLM_uniformAdjoint,
    ← integral_inner_quantizeUniformCLM_uniformAdjoint a ha u,
    SchwartzMap.integral_inner_lineDerivOp_right_eq_neg_left]
  ring

/-! ### The remainders of the adjoint expansion -/

/-- **The asymptotic expansion of the adjoint.** The adjoint of a uniform symbol `a` is the
asymptotic sum `a* ∼ ∑ₖ adjointTerm a k`, with remainders whose estimates are uniform in the
position. -/
theorem isUniformAsymptoticSum_uniformAdjoint (a : Symbol n V W m) (ha : a.IsUniform) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m - k) (inclusion (by simp) (a.uniformAdjoint ha))
      a.adjointTerm :=
  ha.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq
    (isUniform_uniformAdjoint a ha) fun u v _ _ ↦
      integral_inner_quantizeUniformCLM_uniformAdjoint a ha u v

/-- The remainder `a* - ∑_{k < N} adjointTerm a k` of the expansion of the adjoint of a uniform
symbol `a` after `N` terms, a symbol of order `m - N`
(`uniformAdjoint_eq_sum_adjointTerm_add_uniformAdjointRemainder`). -/
def uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) :
    Symbol n W V (m - N) :=
  (isUniformAsymptoticSum_iff.1 (isUniformAsymptoticSum_uniformAdjoint a ha) N).choose

/-- The remainders of the adjoint expansion are uniform. -/
@[simp]
theorem isUniform_uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) :
    (a.uniformAdjointRemainder ha N).IsUniform :=
  (isUniformAsymptoticSum_iff.1 (isUniformAsymptoticSum_uniformAdjoint a ha) N).choose_spec.1

@[simp]
theorem coefficient_uniformAdjointRemainder (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ) :
    (a.uniformAdjointRemainder ha N).coefficient =
      (a.uniformAdjoint ha).coefficient -
        ∑ k ∈ Finset.range N, (a.adjointTerm k).coefficient := by
  refine (isUniformAsymptoticSum_iff.1
    (isUniformAsymptoticSum_uniformAdjoint a ha) N).choose_spec.2.symm.trans ?_
  rw [coefficient_inclusion]

/-- **The expansion of the adjoint with remainder.** For every `N`,
`a* = ∑_{k < N} adjointTerm a k + R_N(a)`, where `adjointTerm a k` is the term
`((-i)^k / k!) ∑_{|w| = k} (∂_x^w ∂_ξ^w a)†` of order `m - k` and `R_N(a)` has order `m - N`. -/
theorem uniformAdjoint_eq_sum_adjointTerm_add_uniformAdjointRemainder (a : Symbol n V W m)
    (ha : a.IsUniform) (N : ℕ) :
    a.uniformAdjoint ha =
      ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.adjointTerm k) +
        inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformAdjointRemainder ha N) := by
  ext1
  simp

/-- For a symbol with compact spatial support, these are the remainders
`TauCeti.Symbol.adjointRemainder`. -/
theorem uniformAdjointRemainder_eq_adjointRemainder (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    a.uniformAdjointRemainder ha.isUniform N = a.adjointRemainder ha N := by
  ext1
  simp [uniformAdjoint_eq_adjoint a ha]

/-- The remainder of the adjoint expansion is additive in the symbol. -/
@[simp]
theorem uniformAdjointRemainder_add {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform)
    (N : ℕ) : (a + b).uniformAdjointRemainder (ha.add hb) N =
      a.uniformAdjointRemainder ha N + b.uniformAdjointRemainder hb N := by
  ext1
  simp only [coefficient_uniformAdjointRemainder, uniformAdjoint_add ha hb, adjointTerm_add,
    coefficient_add, Finset.sum_add_distrib]
  abel

/-- The remainder of the adjoint expansion is conjugate-linear in the symbol:
`R_N(c • a) = conj c • R_N(a)`. -/
@[simp]
theorem uniformAdjointRemainder_smul (c : ℂ) {a : Symbol n V W m} (ha : a.IsUniform) (N : ℕ) :
    (c • a).uniformAdjointRemainder (ha.smul c) N =
      (starRingEnd ℂ) c • a.uniformAdjointRemainder ha N := by
  ext1
  simp only [coefficient_uniformAdjointRemainder, uniformAdjoint_smul c ha, adjointTerm_smul,
    coefficient_smul, Finset.smul_sum, smul_sub]

/-- The remainder of the adjoint expansion of a difference is the difference of the remainders. -/
@[simp]
theorem uniformAdjointRemainder_sub {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform)
    (N : ℕ) : (a - b).uniformAdjointRemainder (ha.sub hb) N =
      a.uniformAdjointRemainder ha N - b.uniformAdjointRemainder hb N := by
  rw [eq_sub_iff_add_eq, ← uniformAdjointRemainder_add]
  congr 1
  exact sub_add_cancel a b

/-! ### Estimates by finitely many seminorms -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- **From bounded families to finitely many seminorms.** Let `F a x` be positively homogeneous in
the uniform symbol `a`, let `w ≥ 0`, and suppose that for every sequence `aₖ` of symbols whose
estimates have common constants, `F (aₖ) x ≤ C w x` with one constant `C`. Then `F` is estimated by
finitely many of the constants of `a`: otherwise there are symbols `aₖ` with the first `k` constants
at most `1` and `F (aₖ) x > k w x` somewhere, and they violate the hypothesis. -/
private theorem exists_finset_forall_le_of_forall_seq {X : Type*}
    (F : ∀ a : Symbol n V W m, a.IsUniform → X → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ a (ha : a.IsUniform) x, F ((c : ℂ) • a) (ha.smul c) x =
      c * F a ha x)
    (hseq : ∀ (a : ℕ → Symbol n V W m) (ha : ∀ k, (a k).IsUniform),
      (∀ α β : List (Fin n), ∃ C, ∀ k x ξ, ‖mixedDeriv α β (a k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) → ∃ C, ∀ k x, F (a k) (ha k) x ≤ C * w x) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ), 0 < A →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) → ∀ x, F a ha x ≤ C * A * w x := by
  classical
  by_contra! H
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin n) × List (Fin n))
  choose a ha A hA hb x hx using fun k : ℕ ↦
    H ((Finset.range (k + 1)).image f) k (Nat.cast_nonneg k)
  obtain ⟨C, hC⟩ := hseq (fun k ↦ (((A k)⁻¹ : ℝ) : ℂ) • a k) (fun k ↦ (ha k).smul _) fun α β ↦ by
    obtain ⟨i, hi⟩ := hf (α, β)
    choose D hD0 hD using fun k ↦ isUniform_iff.1 ((ha k).smul (((A k)⁻¹ : ℝ) : ℂ)) α β
    refine ⟨1 + ∑ k ∈ Finset.range i, D k, fun k x ξ ↦ ?_⟩
    have hsum : 0 ≤ ∑ k ∈ Finset.range i, D k := Finset.sum_nonneg fun k _ ↦ hD0 k
    rcases lt_or_ge k i with hk | hk
    · refine (hD k x ξ).trans ?_
      gcongr
      exact (Finset.single_le_sum (fun k _ ↦ hD0 k) (Finset.mem_range.2 hk)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have h := hb k (f i) (Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))) x ξ
      rw [hi] at h
      refine (norm_mixedDeriv_smul_le _ h).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hA k).le),
        inv_mul_cancel₀ (hA k).ne']
      gcongr
      exact le_add_of_nonneg_right hsum
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have h := (hC k (x k)).trans (mul_le_mul_of_nonneg_right hk (hw _))
  rw [hsmul _ (inv_pos.2 (hA k)) _ (ha k), inv_mul_le_iff₀ (hA k)] at h
  exact (hx k).not_ge (h.trans_eq (by ring))

/-- **Estimates of the remainders of the adjoint expansion.** For every `N` and words `α`, `β` there
are finitely many pairs of words `(αᵢ, βᵢ)` and a constant `C` such that, for every uniform symbol
`a` of order `m` and every `A`, if

`‖∂_x^αᵢ ∂_ξ^βᵢ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m - |βᵢ|)` for all `i`, `x` and `ξ`,

then the remainder `R_N(a) = a* - ∑_{k < N} adjointTerm a k` satisfies

`‖∂_x^α ∂_ξ^β R_N(a)(x, ξ)‖ ≤ C A ⟨ξ⟩ ^ (m - N - |β|)` for all `x` and `ξ`.

No support condition is imposed on `a`. -/
theorem exists_norm_mixedDeriv_uniformAdjointRemainder_le (N : ℕ) (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformAdjointRemainder ha N).coefficient x ξ‖ ≤
          C * A * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  classical
  obtain ⟨s, C, hC0, hC⟩ := exists_finset_forall_le_of_forall_seq
    (fun (a : Symbol n V W m) ha (q : CoordinateSpace n × CoordinateSpace n) ↦
      ‖mixedDeriv α β (a.uniformAdjointRemainder ha N).coefficient q.1 q.2‖)
    (fun q ↦ (1 + ‖q.2‖ ^ 2) ^ ((m - N - β.length) / 2)) (fun _ ↦ by positivity)
    (fun c hc a ha q ↦ by
      rw [uniformAdjointRemainder_smul _ ha, coefficient_smul, Complex.conj_ofReal,
        mixedDeriv_const_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc.le])
    (fun a ha hbd ↦ by
      obtain ⟨C, hC⟩ := exists_forall_norm_mixedDeriv_sub_sum_adjointTerm_le ha hbd
        (fun k ↦ isUniform_uniformAdjoint (a k) (ha k)) (fun k u v _ _ ↦
          integral_inner_quantizeUniformCLM_uniformAdjoint (a k) (ha k) u v) N α β
      exact ⟨C, fun k q ↦ by simpa only [coefficient_uniformAdjointRemainder] using hC k q.1 q.2⟩)
  -- The bounds with `A > 0` extend to `A = 0` by continuity.
  refine ⟨insert ([], []) s, C, hC0, fun a ha A hA x ξ ↦ ?_⟩
  have hA0 : 0 ≤ A := by
    simpa using (norm_nonneg _).trans (hA ([], []) (Finset.mem_insert_self _ _) 0 0)
  have ht : Filter.Tendsto (fun ε ↦ C * (A + ε) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * A * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2))) :=
    ((by fun_prop : Continuous fun ε ↦ C * (A + ε) *
      (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  refine ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  refine hC a ha (A + ε) (by positivity) (fun i hi x ξ ↦ ?_) (x, ξ)
  refine (hA i (Finset.mem_insert_of_mem hi) x ξ).trans ?_
  gcongr
  exact le_add_of_nonneg_right hε.le

/-- **Estimates of the adjoint symbol.** For all words `α`, `β` there are finitely many pairs of
words `(αᵢ, βᵢ)` and a constant `C` such that, for every uniform symbol `a` of order `m` and every
`A`, if `‖∂_x^αᵢ ∂_ξ^βᵢ a(x, ξ)‖ ≤ A ⟨ξ⟩ ^ (m - |βᵢ|)` for all `i`, `x` and `ξ`, then
`‖∂_x^α ∂_ξ^β a*(x, ξ)‖ ≤ C A ⟨ξ⟩ ^ (m - |β|)` for all `x` and `ξ`. -/
theorem exists_norm_mixedDeriv_uniformAdjoint_le (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        ∀ x ξ, ‖mixedDeriv α β (a.uniformAdjoint ha).coefficient x ξ‖ ≤
          C * A * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  simpa using exists_norm_mixedDeriv_uniformAdjointRemainder_le (V := V) (W := W) (m := m) 0 α β

/-- **Continuity of the remainders of the adjoint expansion.** If the uniform symbols `a t` of order
`m` converge to the uniform symbol `a₀` along a filter, in the sense that every constant of the
symbol estimates of `a t - a₀` tends to `0`, then for every `N` the remainders `R_N(a t)` converge
to `R_N(a₀)` in the same sense, as symbols of order `m - N`. -/
theorem eventually_norm_mixedDeriv_uniformAdjointRemainder_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n V W m} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n V W m} (ha₀ : a₀.IsUniform)
    (h : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (N : ℕ) (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformAdjointRemainder (ha t) N -
        a₀.uniformAdjointRemainder ha₀ N).coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨s, C, hC0, hC⟩ :=
    exists_norm_mixedDeriv_uniformAdjointRemainder_le (V := V) (W := W) (m := m) N α β
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦
    h i.1 i.2 (ε / (C + 1)) (by positivity)] with t ht x ξ
  rw [← uniformAdjointRemainder_sub]
  refine (hC _ ((ha t).sub ha₀) _ ht x ξ).trans ?_
  gcongr
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Continuity of the adjoint symbol.** If the uniform symbols `a t` of order `m` converge to the
uniform symbol `a₀` along a filter, in the sense that every constant of the symbol estimates of
`a t - a₀` tends to `0`, then the adjoint symbols `(a t)*` converge to `a₀*` in the same sense. -/
theorem eventually_norm_mixedDeriv_uniformAdjoint_sub_le {X : Type*} {l : Filter X}
    {a : X → Symbol n V W m} (ha : ∀ t, (a t).IsUniform) {a₀ : Symbol n V W m} (ha₀ : a₀.IsUniform)
    (h : ∀ (α β : List (Fin n)) (ε : ℝ), 0 < ε → ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β (a t - a₀).coefficient x ξ‖ ≤ ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (α β : List (Fin n)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ x ξ,
      ‖mixedDeriv α β ((a t).uniformAdjoint (ha t) - a₀.uniformAdjoint ha₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  simpa using eventually_norm_mixedDeriv_uniformAdjointRemainder_sub_le ha ha₀ h 0 α β hε

end Symbol

end TauCeti
