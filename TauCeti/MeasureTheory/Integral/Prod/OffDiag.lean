/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Algebra.Support

/-!
# Integrability of off-diagonal kernels on products

Let `K` be continuous off the diagonal, let `f, g` be continuous and compactly supported with
disjoint supports, and let `ρ` be a measure on `X × X` that is finite on compact sets. Then
`(x, y) ↦ K x y * f y * g x` is `ρ`-integrable
(`MeasureTheory.Measure.integrable_kernel_mul_mul_of_continuousOn_of_disjoint`). For `ρ = μ.prod μ`
this allows Fubini's theorem in off-diagonal kernel representations.
-/

public section

namespace MeasureTheory.Measure

variable {X R : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace (X × X)]
  [NonUnitalNormedRing R]

/-- Integrability of `(x, y) ↦ K x y * f y * g x` with respect to a measure `ρ` on `X × X` that is
finite on compact sets, for `K` continuous off the diagonal and continuous compactly supported
`f, g` with disjoint supports. -/
theorem integrable_kernel_mul_mul_of_continuousOn_of_disjoint
    {K : X → X → R} (ρ : Measure (X × X)) [IsFiniteMeasureOnCompacts ρ]
    (hK : ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2})
    {f g : X → R} (hfc : Continuous f) (hgc : Continuous g)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Integrable (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1) ρ := by
  have hcont : ContinuousOn (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1)
      (tsupport g ×ˢ tsupport f) :=
    ((hK.mono (Set.prod_subset_compl_diagonal_iff_disjoint.2 hdisj.symm)).mul
      (hfc.comp continuous_snd).continuousOn).mul (hgc.comp continuous_fst).continuousOn
  have hsupp : Function.support (fun p : X × X ↦ K p.1 p.2 * f p.2 * g p.1) ⊆
      tsupport g ×ˢ tsupport f := by
    simp_rw [mul_assoc]
    exact (Function.support_mul_subset_right _ _).trans
      ((subset_tsupport _).trans (TauCeti.tsupport_snd_smul_fst_subset f g))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1 (hcont.integrableOn_compact'
    (hg.prod hf) ((isClosed_tsupport g).prod (isClosed_tsupport f)).measurableSet)

end MeasureTheory.Measure
