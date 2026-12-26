/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Functions equal to a constant plus a primitive

A function `F` of time that agrees almost everywhere on `(a, b)` with `t ↦ c + ∫ₐᵗ G`, for `G`
integrable on `(a, b)`, has the weak derivative `G` on `(a, b)` and the essential right limit `c`
at `a` (`TauCeti.hasWeakLineDerivOn_and_tendsto_of_ae_eq`). Weak formulations of evolution
equations produce such functions when they are obtained as almost everywhere limits of identities
`F = c + ∫ₐᵗ G` for approximate solutions.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

/-- **A function equal to a constant plus a primitive.** If `F = c + ∫ₐᵗ G` almost everywhere on
`(a, b)`, with `G` integrable on `(a, b)`, then `F` has the weak derivative `G` on `(a, b)` and
tends to `c` at `a` outside null sets. -/
theorem hasWeakLineDerivOn_and_tendsto_of_ae_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ} (hab : a < b) {F G : ℝ → X} {c : X}
    (hG : IntegrableOn G (Ioo a b))
    (hF : F =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c + ∫ r in a..t, G r) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F G 1 ∧
      Tendsto F (𝓝[>] a ⊓ ae volume) (𝓝 c) := by
  have hcont : ContinuousOn (fun t ↦ c + ∫ r in a..t, G r) (Icc a b) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG
        (left_mem_Icc.2 hab.le))
  refine ⟨(((hasWeakLineDerivOn_const c).add
    (hasWeakLineDerivOn_intervalIntegral_left hG)).congr_ae hF.symm).congr_ae_deriv
    (.of_forall fun t ↦ by simp), ?_⟩
  have h := ((hcont a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)).tendsto
  simp only [intervalIntegral.integral_same, add_zero] at h
  exact (h.mono_left inf_le_left).congr'
    (hF.symm.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab))

end TauCeti
