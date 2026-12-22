/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Completion
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Locality of weak derivatives tested in the completion

The completion test is local on open unions. For distinct local witnesses, uniqueness gives
agreement almost everywhere on overlaps. The open-cover gluing construction then gives a derivative
field in the original normed target.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {u : E → F}

/-- A fixed completion-tested derivative on an open union is equivalent to testing it on each
member of the union. -/
theorem hasWeakFDerivInCompletionOn_iSup_iff [OpensMeasurableSpace E] {ι : Sort*}
    (V : ι → Opens E) {D : E → E →L[ℝ] F} :
    HasWeakFDerivInCompletionOn μ (⨆ i, V i) u D ↔
      ∀ i, HasWeakFDerivInCompletionOn μ (V i) u D := by
  simp only [hasWeakFDerivInCompletionOn_iff, hasWeakFDerivOn_iSup_iff V]

/-- Completion-tested local weak derivatives glue to a derivative field in the original space
on the open union. The field agrees almost everywhere with every local witness. -/
theorem exists_hasWeakFDerivInCompletionOn_iSup [FiniteDimensional ℝ E] [BorelSpace E]
    {ι : Type*} (V : ι → Opens E) (D : ι → E → E →L[ℝ] F)
    (h : ∀ i, HasWeakFDerivInCompletionOn μ (V i) u (D i)) :
    ∃ D' : E → E →L[ℝ] F, HasWeakFDerivInCompletionOn μ (⨆ i, V i) u D' ∧
      ∀ i, D' =ᵐ[μ.restrict (V i)] D i :=
  exists_ae_eq_restrict_iSup_of_local (fun Ω W ↦ HasWeakFDerivInCompletionOn μ Ω u W)
    (fun h hΩ ↦ h.mono hΩ) (fun h h' ↦ h.ae_eq h') (fun h hW ↦ h.congr_ae_deriv hW)
    (fun V _ h ↦ (hasWeakFDerivInCompletionOn_iSup_iff V).2 h) V D h

end TauCeti
