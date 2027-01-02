/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Tightness of laws of positive semidefinite arrays

The diagonal entries of a positive semidefinite matrix bound the other entries, by the
Cauchy–Schwarz inequality. So the laws of random positive semidefinite arrays with a countable index
set are tight if the laws of each diagonal entry are tight.

## Main results

* `TauCeti.Probability.isTightMeasureSet_of_ae_posSemidef`: a set of laws of almost surely
  positive semidefinite arrays, real or complex, with a countable index set is tight if the laws of
  each diagonal entry are tight.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Sections 1.3 and 2.4.

Adapted from LML (<https://github.com/anhhuyalex/LML> at commit
e53b891fbbcdc4b0a217e18a3deafb513f0358eb, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Exchangeable/GramArrayLaw.lean`, which treats real
arrays with diagonal entries in a compact set.
-/

public section

open MeasureTheory Set
open scoped ComplexOrder

namespace TauCeti.Probability

/-- **Tightness from the diagonal.** A set of laws of real or complex arrays with a countable index
set, each of them almost surely positive semidefinite, is tight if for every `i` the laws of the
diagonal entry at `(i, i)` are tight. -/
theorem isTightMeasureSet_of_ae_posSemidef {ι 𝕜 : Type*} [Countable ι] [RCLike 𝕜]
    {S : Set (Measure (ι × ι → 𝕜))}
    (hpsd : ∀ ρ ∈ S, ∀ᵐ r ∂ρ, (Matrix.of fun i j ↦ r (i, j)).PosSemidef)
    (hS : ∀ i, IsTightMeasureSet (Measure.map (fun r ↦ r (i, i)) '' S)) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_forall_exists_isCompact (ι := Option ι) fun ε hε ↦ ?_
  choose K hK hKS using fun i ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hS i)
    (ε (some i)) (hε _)
  refine ⟨fun o ↦ o.elim {r | ¬ (Matrix.of fun i j ↦ r (i, j)).PosSemidef}
      fun i ↦ (fun r ↦ r (i, i)) ⁻¹' (K i)ᶜ, fun ρ hρ o ↦ ?_,
    (fun (M : Matrix ι ι 𝕜) p ↦ M p.1 p.2) '' {M | M.PosSemidef ∧ ∀ i, M i i ∈ K i},
    (isCompact_setOf_posSemidef_diag_mem hK).image (by fun_prop), fun r hr ↦ ?_⟩
  · cases o with
    | none => simpa only [Option.elim_none] using (ae_iff.1 (hpsd ρ hρ)).trans_le zero_le
    | some i =>
      exact (Measure.le_map_apply (measurable_pi_apply (i, i)).aemeasurable _).trans
        (hKS i _ (mem_image_of_mem _ hρ))
  · simp only [compl_iUnion, Option.forall, mem_iInter, mem_compl_iff, Option.elim_none,
      mem_ofPred_eq, Option.elim_some, mem_preimage, not_not] at hr
    exact ⟨Matrix.of fun i j ↦ r (i, j), hr, rfl⟩

end TauCeti.Probability
