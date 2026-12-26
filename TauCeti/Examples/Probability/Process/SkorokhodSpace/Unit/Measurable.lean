/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Probability.Process.SkorokhodSpace.Unit.Evaluation
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Measurable

/-!
# Checks: evaluations and the Borel σ-algebra on the unit interval

The evaluations at the times other than `1` do not generate the Borel σ-algebra of `D([0,1]; ℝ)`,
although these times are dense: they do not distinguish the path `1_{{1}}` from the zero path. So
the hypothesis `1 ∈ S` of `TauCeti.CadlagUnit.measurableSpace_eq_iSup_comap_eval` is needed.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 12.5(iii), p. 134.
-/

open Set TauCeti.Examples.SkorokhodUnitEvaluation
open scoped unitInterval

public section

namespace TauCeti.Examples.SkorokhodUnitMeasurable

-- The times other than the final time are dense.
example : Dense ({1}ᶜ : Set I) := dense_compl_singleton 1

-- The final time cannot be left out of the times whose evaluations generate the Borel σ-algebra.
example : (inferInstance : MeasurableSpace (CadlagUnit ℝ)) ≠
    ⨆ t ∈ ({1}ᶜ : Set I), MeasurableSpace.comap (fun f : CadlagUnit ℝ ↦ f t) inferInstance := by
  intro h
  -- All these evaluations factor through the restriction to the times other than `1`.
  let F (f : CadlagUnit ℝ) (t : ({1}ᶜ : Set I)) : ℝ := f t
  have hle : (⨆ t ∈ ({1}ᶜ : Set I),
      MeasurableSpace.comap (fun f : CadlagUnit ℝ ↦ f t) inferInstance) ≤
        MeasurableSpace.comap F inferInstance :=
    iSup₂_le fun t ht ↦ Measurable.comap_le
      ((measurable_pi_apply (⟨t, ht⟩ : ({1}ᶜ : Set I))).comp (comap_measurable F))
  have hset : MeasurableSet {f : CadlagUnit ℝ | f 1 = 1} :=
    CadlagUnit.measurable_eval 1 (measurableSet_singleton 1)
  have hF : F (.const 0) = F finalStep := by
    ext t
    have ht : (t : I) ≠ 1 := t.property
    simp [F, finalStep_apply, ht]
  have hmem : CadlagUnit.const (0 : ℝ) ∈ {f : CadlagUnit ℝ | f 1 = 1} :=
    (hle _ (h.le _ hset)).preimage_singleton_subset_of_comap (x := finalStep)
      (by simp [finalStep_apply]) hF
  simp at hmem

end TauCeti.Examples.SkorokhodUnitMeasurable
