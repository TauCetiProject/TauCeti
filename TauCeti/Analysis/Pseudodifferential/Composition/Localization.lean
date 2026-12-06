/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion

/-!
# Localized compositions of quantizations

Let `θ` and `χ` be smooth functions of the position, with `χ` compactly supported and equal to `1`
near the support of `θ`. For symbols `a` and `b` the operator `θ Op(a) χ Op(b)` is the quantization
of the composition symbol `(θ a) # (χ b)` of the localized symbols, which is defined since `χ b`
vanishes for positions outside a compact set. This file shows that this composition symbol is an
asymptotic sum of the localized terms `θ · sharpTerm a b k` of the composition expansion of `a` and
`b` (`TauCeti.Symbol.isAsymptoticSum_smulLeft_sharp_smulLeft`): where `θ ≠ 0` the factor `χ` is
identically `1`, so it is invisible to the terms of the expansion, which only see the germs of the
symbols at each position.

So `θ Op(a) χ Op(b)` agrees, modulo smoothing operators, with `θ Op(c)` for any symbol `c` with
`c ∼ ∑ₖ sharpTerm a b k`, even though neither `a` nor `b` need vanish outside a compact set, so that
`Op(a) ∘ Op(b)` itself need not be defined on Schwartz functions. This is how the full symbols of
the factors of a composition determine the full symbol of the composition in a chart of a
manifold, where only localized compositions are available.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Finset
open scoped ContDiff Topology

namespace TauCeti.Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [CompleteSpace W] [CompleteSpace U]

/-- **The localized composition symbol.** Let `θ`, `χ` be smooth functions of the position with
`χ` compactly supported and equal to `1` near the support of `θ`. Then the composition symbol
`(θ a) # (χ b)`, the symbol of `θ Op(a) χ Op(b)`, is an asymptotic sum of the localized terms
`θ · sharpTerm a b k` of the composition expansion of `a` and `b`. -/
theorem isAsymptoticSum_smulLeft_sharp_smulLeft {θ χ : CoordinateSpace n → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχθ : ∀ᶠ x in 𝓝ˢ (tsupport θ), χ x = 1) (a : Symbol n W U m') (b : Symbol n V W m) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (inclusion (by simp) ((smulLeft hθ a).sharp (smulLeft hχ b)
        (hasCompactSpatialSupport_smulLeft hχ hχc b)))
      fun k ↦ smulLeft hθ (a.sharpTerm b k) := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1
    (isAsymptoticSum_sharp (a := smulLeft hθ a) (hasCompactSpatialSupport_smulLeft hχ hχc b)) N
  refine ⟨r, hr ▸ congrArg _ (sum_congr rfl fun k _ ↦ funext fun ⟨x, ξ⟩ ↦ ?_)⟩
  -- The `k`-th term of `(θ a) # (χ b)` is `θ · sharpTerm a b k`, since `χ b = b` near `supp θ`.
  rw [coefficient_smulLeft]
  exact (coefficient_sharpTerm_of_eq_smul_of_eventuallyEq
    (fun y η ↦ coefficient_smulLeft hθ a (y, η))
    (hχθ.mono fun y hy η ↦ by rw [coefficient_smulLeft, hy, one_smul]) k x ξ).symm

end TauCeti.Symbol
