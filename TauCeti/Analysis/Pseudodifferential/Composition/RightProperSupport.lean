/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.ProperSupport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.SmoothKernel
import TauCeti.Analysis.Pseudodifferential.Composition.Associativity
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Kernel
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Composition with a properly supported operator on the right

Let `a` be a symbol of order `m'` and `b` a symbol of order `m` of propagation at most `R`
(`TauCeti.Symbol.HasNearDiagonalKernel`), so that `Op(b)` is properly supported and sends compactly
supported Schwartz functions to compactly supported Schwartz functions. Then `Op(a) (Op(b) u)` is
defined for every compactly supported `u`, with no support condition on `a`. This file computes it.

When the left factor is the properly supported one, `Op(a) ∘ Op(b)` is again the quantization of a
symbol, `TauCeti.Symbol.properSharp`. This cannot be expected here: the bounds on `b` are only
locally uniform in the position, so the kernel of `Op(a) ∘ Op(b)` may grow arbitrarily fast in the
input variable, while the kernel of a quantization decays rapidly away from the diagonal. Two
statements hold instead.

* On the inputs supported in a fixed compact set, `Op(a) ∘ Op(b)` is the quantization of the
  composition symbol `a # (ψ b)`, for any compactly supported cutoff `ψ` equal to `1` on the
  `R`-neighbourhood of that set.
* On all compactly supported inputs, `Op(a) (Op(b) u) (x) = Op(c) u (x) + ∫ K(x, y) u(y) dy`, where
  `Op(c)` is properly supported, `c ∼ ∑ₖ sharpTerm a b k` is given by the usual composition
  expansion, and the kernel `K` is smooth on `ℝⁿ × ℝⁿ`.

For the second statement, `a` is split as `a' + r` with `a'` of finite propagation and `r`
smoothing. The symbol `c` is `a'.properSharp ha' b`. On the inputs supported in a ball,
`Op(r) ∘ Op(b)` is the quantization of the smoothing symbol `r # (ψ b)`, so it has a smooth kernel,
and the kernels for different balls glue
(`TauCeti.exists_contDiff_forall_eq_integral_of_forall_ball`).

## Main results

* `TauCeti.Symbol.HasNearDiagonalKernel.quantizeSchwartzValue_quantizeSchwartzValue_eq_sharp`: the
  composition on the inputs supported in a compact set.
* `TauCeti.Symbol.IsSmoothing.exists_contDiff_kernel_comp_right` and
  `TauCeti.Symbol.IsSmoothing.exists_contDiff_kernel_comp_left`: `Op(a) ∘ Op(b)` has a smooth kernel
  as soon as one of `a` and `b` is smoothing.
* `Symbol.HasNearDiagonalKernel.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_integral`:
  **the composition with a properly supported right factor**, for general symbols, and
  `TauCeti.ClassicalSymbol.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_integral` for
  classical symbols, where `c` is classical with the homogeneous terms
  `sharpTerms a.term b.term`.
* `Symbol.HasNearDiagonalKernel.exists_quantizeSchwartzValue_eq_add_integral_of_isAsymptoticSum`:
  the same identity for every symbol `c` with `c ∼ ∑ₖ sharpTerm a b k`.
* `TauCeti.Symbol.HasNearDiagonalKernel.exists_quantizeSchwartzValue_eq_self_add_integral`: if
  `Op(a)` is properly supported and `b` is any left parametrix symbol of `a`, then
  `Op(b) (Op(a) u) = u + ∫ K(·, y) u(y) dy` with `K` smooth; `b` need not have finite propagation.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28) and (2.5)–(2.7).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' R ε : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [CompleteSpace W] [CompleteSpace U]

/-! ### Inputs supported in a compact set -/

/-- **Composition on inputs supported in a compact set.** Let `b` have propagation at most `R`, let
`u` be a compactly supported Schwartz function and let `ψ` be a compactly supported smooth function
equal to `1` on the closed `R`-neighbourhood of the support of `u`. Then
`Op(a) (Op(b) u) = Op(a # (ψ b)) u`, for every symbol `a`. -/
theorem HasNearDiagonalKernel.quantizeSchwartzValue_quantizeSchwartzValue_eq_sharp
    (a : Symbol n W U m') {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R)
    {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {u : 𝓢(CoordinateSpace n, V)} (hu : HasCompactSupport u)
    (hψu : EqOn ψ 1 (cthickening R (tsupport u))) (x : CoordinateSpace n) :
    quantizeSchwartzValue a.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x =
      quantizeSchwartzValue
        (a.sharp (smulLeft hψ b) (hasCompactSpatialSupport_smulLeft hψ hψc b)).coefficient u x := by
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
  congr 1
  ext y
  simp only [HasCompactSupport.toSchwartzMap_toFun]
  rw [hb.quantizeSchwartzValue_smulLeft_eq hψ hψu]

/-! ### Smooth kernels -/

variable [CompleteSpace V]

/-- If the localized composition symbols `a # (ψ b)` are smoothing, then `Op(a) ∘ Op(b)` has a
smooth kernel. -/
private theorem HasNearDiagonalKernel.exists_contDiff_kernel_comp {a : Symbol n W U m'}
    {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R)
    (h : ∀ (ψ : CoordinateSpace n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ),
      (a.sharp (smulLeft hψ b) (hasCompactSpatialSupport_smulLeft hψ hψc b)).IsSmoothing) :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
          ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (b.contDiff_quantizeSchwartzValue u)) x = ∫ y, K (x, y) (u y) := by
  classical
  obtain ⟨K, hK, hT⟩ := exists_contDiff_forall_eq_integral_of_forall_ball (μ := volume) (𝕜 := ℂ)
    (r := ∞) (T := fun (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) ↦
      if hu : HasCompactSupport u then quantizeSchwartzValue a.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x else 0) fun k ↦ by
    -- On the ball of radius `k`, the composition is the quantization of `a # (ψ b)` for a cutoff
    -- `ψ` equal to `1` on the `R`-neighbourhood of the closed ball.
    obtain ⟨ψ, hψ, -, hψ1, hψc, -⟩ :=
      (isCompact_closedBall (0 : CoordinateSpace n) k).cthickening (r := R)
        |>.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
    have hψ' : ContDiff ℝ ∞ fun y ↦ (ψ y : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
    have hψc' : HasCompactSupport fun y ↦ (ψ y : ℂ) := hψc.comp_left Complex.ofReal_zero
    have hs := h _ hψ' hψc'
    refine ⟨_, hs.contDiff_quantizationKernel, fun u hu x ↦ ?_⟩
    have huk := hu.trans ball_subset_closedBall
    have huc : HasCompactSupport u :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) huk
    have hψu : EqOn (fun y ↦ (ψ y : ℂ)) 1 (cthickening R (tsupport u)) := fun y hy ↦ by
      simp [(hψ1 y (cthickening_subset_of_subset _ huk hy)).self_of_nhds]
    rw [dite_eq_left huc,
      hb.quantizeSchwartzValue_quantizeSchwartzValue_eq_sharp a hψ' hψc' huc hψu,
      quantizeSchwartzValue_eq_integral_quantizationKernel (hs.integrable_coefficient x)]
    simp only [Function.uncurry_apply_pair]
  exact ⟨K, hK, fun u hu x ↦ by simpa only [dite_eq_left hu] using hT u hu x⟩

/-- **A smoothing operator after a properly supported operator has a smooth kernel.** If `a` is
smoothing and `b` has finite propagation, then `Op(a) (Op(b) u) (x) = ∫ K(x, y) u(y) dy` on the
compactly supported Schwartz functions, for a smooth kernel `K`. No bound on `K` for large `y` is
claimed. -/
theorem IsSmoothing.exists_contDiff_kernel_comp_right {a : Symbol n W U m'} (ha : a.IsSmoothing)
    {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R) :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
          ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (b.contDiff_quantizeSchwartzValue u)) x = ∫ y, K (x, y) (u y) :=
  hb.exists_contDiff_kernel_comp fun _ hψ hψc ↦
    ha.sharp_right _ (hasCompactSpatialSupport_smulLeft hψ hψc b)

/-- **Any operator after a properly supported smoothing operator has a smooth kernel.** If `b` is
smoothing and has finite propagation, then `Op(a) (Op(b) u) (x) = ∫ K(x, y) u(y) dy` on the
compactly supported Schwartz functions, for every symbol `a` and a smooth kernel `K`. No bound on
`K` for large `y` is claimed. -/
theorem IsSmoothing.exists_contDiff_kernel_comp_left {b : Symbol n V W m} (hbs : b.IsSmoothing)
    (hb : b.HasNearDiagonalKernel R) (a : Symbol n W U m') :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
          ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (b.contDiff_quantizeSchwartzValue u)) x = ∫ y, K (x, y) (u y) :=
  hb.exists_contDiff_kernel_comp fun _ hψ hψc ↦
    (hbs.smulLeft hψ).sharp_left a (hasCompactSpatialSupport_smulLeft hψ hψc b)

/-! ### The composition -/

/-- Replacing the left factor `a` by a symbol `a'` of finite propagation with `a' - a` smoothing
changes `Op(a) ∘ Op(b)` by an operator with smooth kernel. -/
private theorem exists_quantizeSchwartzValue_eq_properSharp_add_integral
    {a a' : Symbol n W U m'} (haa' : (a' - a).IsSmoothing) (ha' : a'.HasNearDiagonalKernel ε)
    {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R) :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
          ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (b.contDiff_quantizeSchwartzValue u)) x =
          quantizeSchwartzValue (a'.properSharp ha' b).coefficient u x +
            ∫ y, K (x, y) (u y) := by
  have hs : (a - a').IsSmoothing := by simpa using haa'.neg
  obtain ⟨K, hK, hKu⟩ := hs.exists_contDiff_kernel_comp_right hb
  refine ⟨K, hK, fun u hu x ↦ ?_⟩
  rw [← hKu u hu, quantizeSchwartzValue_properSharp_of_hasCompactSupport ha' b
      (hb.hasCompactSupport_quantizeSchwartzValue hu), coefficient_sub,
    quantizeSchwartzValue_coefficient_sub, add_sub_cancel]

/-- **Composition with a properly supported right factor.** Let `a` be any symbol of order `m'` and
`b` a symbol of order `m` of propagation at most `R`. For every `ε > 0` there are a symbol `c` of
order `m' + m` and propagation at most `ε + R`, with the composition expansion
`c ∼ ∑ₖ sharpTerm a b k`, and a smooth kernel `K` such that

`Op(a) (Op(b) u) (x) = Op(c) u (x) + ∫ K(x, y) u(y) dy`

for every compactly supported Schwartz function `u`. When the left factor has finite propagation the
composition is exactly a quantization
(`TauCeti.Symbol.quantizeSchwartzValue_properSharp_of_hasCompactSupport`). -/
theorem HasNearDiagonalKernel.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_integral
    (a : Symbol n W U m') {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R) (hε : 0 < ε) :
    ∃ c : Symbol n V U (m' + m), c.HasNearDiagonalKernel (ε + R) ∧
      IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (Symbol.inclusion (by simp) c) (a.sharpTerm b) ∧
      ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
        ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
          quantizeSchwartzValue a.coefficient
            ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
              (b.contDiff_quantizeSchwartzValue u)) x =
            quantizeSchwartzValue c.coefficient u x + ∫ y, K (x, y) (u y) := by
  obtain ⟨a', haa', ha'⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel a hε
  exact ⟨a'.properSharp ha' b, ha'.properSharp hb,
    isAsymptoticSum_sharpTerm_of_isSmoothing_sub_left (isAsymptoticSum_properSharp ha' b)
      (by simpa using haa'.neg),
    exists_quantizeSchwartzValue_eq_properSharp_add_integral haa' ha' hb⟩

/-- **Composition symbols with a properly supported right factor.** Let `b` be a symbol of order `m`
of propagation at most `R`, and let `c` be any symbol with the composition expansion
`c ∼ ∑ₖ sharpTerm a b k`. Then there is a smooth kernel `K` with

`Op(a) (Op(b) u) (x) = Op(c) u (x) + ∫ K(x, y) u(y) dy`

for every compactly supported Schwartz function `u`. -/
theorem HasNearDiagonalKernel.exists_quantizeSchwartzValue_eq_add_integral_of_isAsymptoticSum
    (a : Symbol n W U m') {b : Symbol n V W m} (hb : b.HasNearDiagonalKernel R) {μ : ℝ}
    {c : Symbol n V U μ} (hμ : μ ≤ m' + m - (0 : ℕ))
    (hc : IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (Symbol.inclusion hμ c) (a.sharpTerm b)) :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
          ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (b.contDiff_quantizeSchwartzValue u)) x =
          quantizeSchwartzValue c.coefficient u x + ∫ y, K (x, y) (u y) := by
  obtain ⟨c₀, -, hc₀, K, hK, hKu⟩ :=
    hb.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_integral a one_pos
  have hμ' : μ ≤ m' + m := by simpa using hμ
  -- The symbol `c₀` is `c + s` with `s` smoothing, and `Op(s)` has a smooth kernel.
  have hs : (c₀ - Symbol.inclusion hμ' c).IsSmoothing :=
    (hc₀.isAsymptoticSum_inclusion_iff_isSmoothing_sub
      (tendsto_atBot_add_const_left atTop (m' + m)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) _ _ _).1 hc
  set s := c₀ - Symbol.inclusion hμ' c with hsc
  have hKs := hs.contDiff_quantizationKernel
  refine ⟨_, hKs.add hK, fun u hu x ↦ ?_⟩
  have hint {L : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U} (hL : ContDiff ℝ ∞ L) :
      Integrable fun y ↦ L (x, y) (u y) :=
    u.continuous.integrable_clm_apply_of_continuousOn hu (subset_univ _)
      (hL.continuous.comp (by fun_prop : Continuous fun y ↦ (x, y))).continuousOn
  have hc' : quantizeSchwartzValue c₀.coefficient u x = quantizeSchwartzValue c.coefficient u x +
      ∫ y, Function.uncurry (quantizationKernel s.coefficient) (x, y) (u y) := by
    simp only [Function.uncurry_apply_pair]
    rw [← quantizeSchwartzValue_eq_integral_quantizationKernel (hs.integrable_coefficient x), hsc,
      coefficient_sub, quantizeSchwartzValue_coefficient_sub, coefficient_inclusion, add_sub_cancel]
  rw [hKu u hu, hc', add_assoc, ← integral_add (hint hKs) (hint hK)]
  simp only [add_apply]

/-! ### Parametrices -/

/-- **Left parametrices of properly supported operators.** Let `a` be a symbol of order `m` of
finite propagation and let `b` be a left parametrix symbol of `a`, `1 ∼ ∑ₖ sharpTerm b a k`, with no
condition on its propagation. Then there is a smooth kernel `K` with

`Op(b) (Op(a) u) (x) = u(x) + ∫ K(x, y) u(y) dy`

for every compactly supported Schwartz function `u`. Elliptic symbols have such a `b`
(`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`). -/
theorem HasNearDiagonalKernel.exists_quantizeSchwartzValue_eq_self_add_integral
    {a : Symbol n V W m} (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hba : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (Symbol.inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a)) :
    ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V, ContDiff ℝ ∞ K ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient
          ((ha.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
            (a.contDiff_quantizeSchwartzValue u)) x = u x + ∫ y, K (x, y) (u y) := by
  obtain ⟨K, hK, hKu⟩ := ha.exists_quantizeSchwartzValue_eq_add_integral_of_isAsymptoticSum b _ hba
  refine ⟨K, hK, fun u hu x ↦ ?_⟩
  rw [hKu u hu x, funext (coefficient_const (n := n) (.id ℂ V)), quantizeSchwartzValue_id]

end Symbol

/-! ### Classical symbols -/

namespace ClassicalSymbol

variable {n : ℕ} {m m' R ε : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]

/-- **Composition of classical operators with a properly supported right factor.** Let `a` be any
classical symbol of order `m'` and `b` a classical symbol of order `m` of propagation at most `R`.
For every `ε > 0` there are a classical symbol `c` of order `m' + m` and propagation at most
`ε + R`, whose homogeneous terms are the formal composition `sharpTerms a.term b.term`, and a smooth
kernel `K` such that `Op(a) (Op(b) u) (x) = Op(c) u (x) + ∫ K(x, y) u(y) dy` for every compactly
supported Schwartz function `u`. In particular the principal symbol of `c` is the composition of
those of `a` and `b`. -/
theorem exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_integral
    (a : ClassicalSymbol n W U m') {b : ClassicalSymbol n V W m}
    (hb : b.toSymbol.HasNearDiagonalKernel R) (hε : 0 < ε) :
    ∃ c : ClassicalSymbol n V U (m' + m), c.toSymbol.HasNearDiagonalKernel (ε + R) ∧
      c.term = sharpTerms a.term b.term ∧
      c.principal = a.principal.comp b.principal ∧
      ∃ K : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U, ContDiff ℝ ∞ K ∧
        ∀ (u : 𝓢(CoordinateSpace n, V)) (hu : HasCompactSupport u) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient
            ((hb.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
              (b.toSymbol.contDiff_quantizeSchwartzValue u)) x =
            quantizeSchwartzValue c.toSymbol.coefficient u x + ∫ y, K (x, y) (u y) := by
  obtain ⟨a', haa', ha'⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel a hε
  rw [toSymbol_sub] at haa'
  have hterm := isSmoothing_toSymbol_sub_iff.1 haa'
  refine ⟨a'.properSharp ha' b, by simpa using ha'.properSharp hb, ?_, ?_, ?_⟩
  · funext j
    rw [term_properSharp, hterm]
  · rw [principal_properSharp, principal_def, hterm, ← principal_def]
  · simpa using Symbol.exists_quantizeSchwartzValue_eq_properSharp_add_integral haa' ha' hb

end ClassicalSymbol

end TauCeti
