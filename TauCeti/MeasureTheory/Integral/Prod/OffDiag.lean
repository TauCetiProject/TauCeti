/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability of off-diagonal kernels on products

For `K` continuous off the diagonal and continuous compactly supported `f, g` with disjoint
supports, `(x, y) ↦ K x y * f y * g x` is `μ.prod μ`-integrable
(`TauCeti.integrable_kernel_mul_mul_of_continuousOn_of_disjoint`).
-/

public section

open MeasureTheory

namespace TauCeti

variable {X R : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [NormedRing R]

/-- Integrability of `(x, y) ↦ K x y * f y * g x` for `K` continuous off the diagonal and
continuous compactly supported `f, g` with disjoint supports. -/
theorem integrable_kernel_mul_mul_of_continuousOn_of_disjoint
    {K : X → X → R} (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hK : ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2})
    {f g : X → R} (hfc : Continuous f) (hgc : Continuous g)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Integrable (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  have hcont : ContinuousOn (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1)
      (tsupport g ×ˢ tsupport f) := by
    have hsub : tsupport g ×ˢ tsupport f ⊆ {p : X × X | p.1 ≠ p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hdisj.le_bot ⟨hxy ▸ hy, hx⟩
    exact ((hK.mono hsub).mul (hfc.comp continuous_snd).continuousOn).mul
      (hgc.comp continuous_fst).continuousOn
  have hsupp : Function.support (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1) ⊆
      tsupport g ×ˢ tsupport f := by
    rintro ⟨x, y⟩ hne
    exact ⟨subset_tsupport g fun h ↦ hne (by simp [h]),
      subset_tsupport f fun h ↦ hne (by simp [h])⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1 (hcont.integrableOn_compact'
    (hg.prod hf) ((isClosed_tsupport g).prod (isClosed_tsupport f)).measurableSet)

end TauCeti
