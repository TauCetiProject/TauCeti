/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Changing the exponent of a Sobolev function

The space `W^{1,p}(Ω)` only records that a function and its weak gradient lie in `Lᵖ(Ω)`, so a
Sobolev function for one exponent is a Sobolev function for another exponent as soon as its value
and its weak gradient lie in the corresponding Lebesgue space. This file records that change of
exponent, and its most common source: multiplying by a smooth compactly supported cutoff lowers the
exponent, on any open set and for any Haar measure.

## Main declarations

* `TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL`: a function of `Lᵖ(Ω)` with
  an `E`-valued weak gradient in `Lᵖ(Ω)` is represented by an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_memLp`: an element of `W^{1,q}(Ω)` whose value and
  weak gradient lie in `Lᵖ(Ω)` is represented by an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_smul_of_hasCompactSupport`: for `u ∈ W^{1,p}(Ω)`, a
  smooth compactly supported `ψ` and `q ≤ p`, the product `ψ u` lies in `W^{1,q}(Ω)`, with weak
  gradient `ψ ∇u + u ∇ψ`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **An `Lᵖ` function with an `Lᵖ` weak gradient is a Sobolev function.** If `u` and an
`E`-valued weak gradient `g` of `u` on `Ω` both lie in `Lᵖ(Ω)`, then `u` is represented by an
element of `W^{1,p}(Ω)` whose weak gradient is `g`. This is
`TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn` for a weak derivative given as the
field of functionals `x ↦ ⟪g x, ·⟫`. -/
theorem W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL {u : E → ℝ} {g : E → E}
    (hu : MemLp u p (mu.restrict Omega)) (hg : MemLp g p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] g := by
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hg) h
  refine ⟨v, hv1, hv2.mono fun x hx => ?_⟩
  rw [hx, LinearIsometryEquiv.symm_apply_eq, InnerProductSpace.toDual_eq_innerSL,
    Function.comp_apply]

/-- **Changing the exponent of a Sobolev function.** An element `u` of `W^{1,q}(Ω)` whose value
and weak gradient lie in `Lᵖ(Ω)` is represented by an element of `W^{1,p}(Ω)` with the same value
and weak gradient. -/
theorem W1p.exists_value_gradient_ae_eq_of_memLp (u : W1p mu Omega q)
    (hv : MemLp (W1p.value u : E → ℝ) p (mu.restrict Omega))
    (hg : MemLp (W1p.gradient u : E → E) p (mu.restrict Omega)) :
    ∃ v : W1p mu Omega p, W1p.value v =ᵐ[mu.restrict Omega] W1p.value u ∧
      W1p.gradient v =ᵐ[mu.restrict Omega] W1p.gradient u :=
  W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL hv hg (W1p.hasWeakFDerivOn u)

/-- **A compactly supported cutoff lowers the exponent.** For `u ∈ W^{1,p}(Ω)`, a smooth compactly
supported `ψ` and `q ≤ p`, the product `ψ u` lies in `W^{1,q}(Ω)`, with weak gradient
`ψ ∇u + u ∇ψ`: both vanish off the compact support of `ψ`, which has finite measure. -/
theorem W1p.exists_value_gradient_ae_eq_smul_of_hasCompactSupport (hqp : q ≤ p)
    (u : W1p mu Omega p) {psi : E → ℝ} (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi) :
    ∃ w : W1p mu Omega q,
      W1p.value w =ᵐ[mu.restrict Omega] (fun x => psi x • W1p.value u x) ∧
      W1p.gradient w =ᵐ[mu.restrict Omega]
        fun x => psi x • W1p.gradient u x + W1p.value u x • ∇ psi x := by
  obtain ⟨N, -, hpsiN, hgpsiN⟩ := (hpsi.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  have hfin : mu.restrict Omega (tsupport psi) ≠ (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _).trans_lt hc.measure_lt_top).ne
  refine W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    ((W1p.memLp_smul_value hpsi.continuous.aestronglyMeasurable (ae_of_all _ hpsiN)
      u).mono_exponent_of_measure_support_ne_top
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hfin hqp)
    ((W1p.memLp_smul_gradient hpsi.continuous.aestronglyMeasurable (ae_of_all _ hpsiN)
      (ae_of_all _ hgpsiN) u).mono_exponent_of_measure_support_ne_top
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx])
      hfin hqp)
    ((W1p.hasWeakFDerivOn u).contDiff_smul_gradient hpsi)

end TauCeti
