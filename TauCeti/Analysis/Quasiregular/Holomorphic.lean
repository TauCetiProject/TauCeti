/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Quasiregular.Beltrami

/-!
# Holomorphic maps are `1`-quasiregular

A complex-differentiable map on an open subset of `ℂ` is analytic there, hence in particular
`C¹` as a real map, and its conjugate Wirtinger derivative vanishes. The `C¹` Beltrami criterion
`TauCeti.isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le` with `k = 0` then yields
`1`-quasiregularity.

This is the general theorem behind the explicit Möbius and inversion examples.

## Main result

* `TauCeti.isQuasiregularOn_one_of_differentiableOn`: every complex-differentiable map on an open
  subset of `ℂ` is `1`-quasiregular there.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- **Holomorphic maps are `1`-quasiregular.** A map `f : ℂ → ℂ` complex-differentiable on an open
set `Ω` is `1`-quasiregular on `Ω`. -/
theorem isQuasiregularOn_one_of_differentiableOn {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hf : DifferentiableOn ℂ f (Ω : Set ℂ)) : IsQuasiregularOn 1 Ω f := by
  have hfℂ : ContDiffOn ℂ 1 f (Ω : Set ℂ) := hf.contDiffOn (n := 1) Ω.isOpen
  have hfℝ : ContDiffOn ℝ 1 f (Ω : Set ℂ) := hfℂ.restrict_scalars ℝ
  have h := isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le (f := f) (Ω := Ω) (k := 0)
    (by norm_num) (by norm_num) hfℝ ?_
  · simpa using h
  · intro x hx
    have hd : DifferentiableAt ℂ f x := hf.differentiableAt (Ω.isOpen.mem_nhds hx)
    rw [hd.conjWirtingerDeriv_eq_zero]
    simp

/-- A `C¹` complex map on an open set is `1`-quasiregular there. -/
theorem isQuasiregularOn_one_of_contDiffOn {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hf : ContDiffOn ℂ 1 f (Ω : Set ℂ)) : IsQuasiregularOn 1 Ω f :=
  isQuasiregularOn_one_of_differentiableOn (hf.differentiableOn (by norm_num))

end TauCeti

end

end
