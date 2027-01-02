/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TauCeti.Analysis.Quasiregular.Beltrami

/-!
# Möbius transformations are `1`-quasiregular

A fractional linear transformation `z ↦ (a * z + b) / (c * z + d)` is holomorphic on the open
set where `c * z + d ≠ 0`, hence has vanishing conjugate Wirtinger derivative there. The Beltrami
criterion `TauCeti.isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le` with `k = 0` then gives
`1`-quasiregularity. The degenerate case `a * d - b * c = 0` gives a constant or affine map and is
included.

## Main results

* `TauCeti.isQuasiregularOn_one_mobius`: `z ↦ (a * z + b) / (c * z + d)` is `1`-quasiregular on
  any open set where `c * z + d ≠ 0`.
* `TauCeti.isQuasiregularOn_one_inv`: inversion `z ↦ z⁻¹` is `1`-quasiregular on `{0}ᶜ`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- **A fractional linear transformation is `1`-quasiregular** on any open set where its
denominator does not vanish. -/
theorem isQuasiregularOn_one_mobius {Ω : Opens ℂ} (a b c d : ℂ)
    (hΩ : ∀ z ∈ (Ω : Set ℂ), c * z + d ≠ 0) :
    IsQuasiregularOn 1 Ω (fun z : ℂ => (a * z + b) / (c * z + d)) := by
  have hfℂ : ContDiffOn ℂ 1 (fun z : ℂ => (a * z + b) / (c * z + d)) (Ω : Set ℂ) := by
    have hnum : ContDiffOn ℂ 1 (fun z : ℂ => a * z + b) (Ω : Set ℂ) := by fun_prop
    have hden : ContDiffOn ℂ 1 (fun z : ℂ => c * z + d) (Ω : Set ℂ) := by fun_prop
    exact hnum.div hden (fun z hz => hΩ z hz)
  have hf : ContDiffOn ℝ 1 (fun z : ℂ => (a * z + b) / (c * z + d)) (Ω : Set ℂ) :=
    hfℂ.restrict_scalars ℝ
  have h := isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le (f := fun z : ℂ =>
    (a * z + b) / (c * z + d)) (Ω := Ω) (k := 0) (by norm_num) (by norm_num) hf ?_
  · simpa using h
  · intro x hx
    have hd : DifferentiableAt ℂ (fun z : ℂ => (a * z + b) / (c * z + d)) x := by
      refine DifferentiableAt.div ?_ ?_ (hΩ x hx)
      · fun_prop
      · fun_prop
    rw [hd.conjWirtingerDeriv_eq_zero]
    simp

/-- Inversion `z ↦ z⁻¹` is `1`-quasiregular on the punctured plane. -/
theorem isQuasiregularOn_one_inv :
    IsQuasiregularOn 1 ⟨{0}ᶜ, isOpen_compl_singleton⟩ (fun z : ℂ => z⁻¹) := by
  have h := isQuasiregularOn_one_mobius (Ω := ⟨{0}ᶜ, isOpen_compl_singleton⟩) 0 1 1 0
    (by intro z hz; simpa using hz)
  simpa [one_div] using h

end TauCeti

end

end
