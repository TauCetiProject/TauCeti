/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.SurvivingLines
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# Examples: the surviving lines of descent of a Bienaymé–Galton–Watson tree

By `MeasureTheory.Measure.map_reducedTree_cond_bgwLaw`, the reduced tree of a
Bienaymé–Galton–Watson (BGW) tree, given that the tree is infinite, is a BGW tree. We check this at
the two extreme values of the extinction probability `q`.

* If no individual is childless, then `q = 0`, the tree is almost surely infinite, and the theorem
  gives back the BGW law of `ν`.
* If `q = 1`, the tree is almost surely finite, and the conditioned law of the theorem is the zero
  measure.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree

namespace TauCeti.Examples.GaltonWatsonSurvivingLines

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- If no individual is childless, the reduced tree has the law of the BGW tree itself, without
conditioning. -/
example (h0 : ν {0} = 0) : (bgwLaw ν).map reducedTree = bgwLaw ν := by
  have hinf : {T : LocallyFiniteTree | ¬T.IsFinite} =ᵐ[bgwLaw ν] Set.univ := by
    refine ae_eq_univ.2 ?_
    rw [Set.compl_ofPred]
    simpa [extinctionProb_eq_zero_iff.2 h0, measureReal_eq_zero_iff] using bgwLaw_isFinite ν
  have h := map_reducedTree_cond_bgwLaw ν
  rwa [cond_congr_ae hinf, cond_univ, (reducedLaw_eq_self_iff ν).2 h0] at h

/-- If the extinction probability is `1`, the reduced tree given that the tree is infinite has the
zero measure as its law. -/
example (hq : ν.extinctionProb = 1) :
    ((bgwLaw ν)[|{T | ¬T.IsFinite}]).map reducedTree = 0 := by
  rw [map_reducedTree_cond_bgwLaw, (reducedLaw_eq_zero_iff ν).2 hq,
    bgwLaw_of_not_isProbabilityMeasure fun h ↦ h.ne_zero _ rfl]

end TauCeti.Examples.GaltonWatsonSurvivingLines
