/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.SurvivingLines
import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# Examples: the surviving lines of descent of a Bienaymé–Galton–Watson tree

By `MeasureTheory.Measure.map_keptTree_infinite_cond_bgwLaw`, the vertices with infinitely many
descendants of a Bienaymé–Galton–Watson (BGW) tree, given that it is infinite, form a BGW tree. We
check this at the two extreme values of the extinction probability `q`.

* If no individual is childless, then `q = 0`, the tree is almost surely infinite, and the theorem
  gives back the BGW law of `ν`.
* If `q = 1`, the offspring law of the theorem is the zero measure.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree
open TauCeti.Probability unitInterval

namespace TauCeti.Examples.GaltonWatsonSurvivingLines

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- If no individual is childless, the tree of the vertices with infinitely many descendants has the
law of the BGW tree itself, without conditioning. -/
example (h0 : ν {0} = 0) :
    (bgwLaw ν).map (fun T ↦ T.keptTree {x | {y | T.IsVertex (x ++ y)}.Infinite}) = bgwLaw ν := by
  have hq : ν.extinctionProb = 0 :=
    (extinctionProb_le_of_pgf_le le_rfl (by simp [pgf_zero, measureReal_def, h0])).antisymm
      (extinctionProb_nonneg)
  have hinf : {T : LocallyFiniteTree | ¬T.IsFinite} =ᵐ[bgwLaw ν] Set.univ := by
    refine ae_eq_univ.2 ?_
    rw [Set.compl_ofPred]
    simpa [hq, measureReal_eq_zero_iff] using bgwLaw_isFinite ν
  have hpos : ({0}ᶜ : Set ℕ) =ᵐ[ν] Set.univ := ae_eq_univ.2 (by simpa using h0)
  have h := map_keptTree_infinite_cond_bgwLaw ν
  have hσ : σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩ = 1 :=
    Subtype.ext (by simp [hq])
  rwa [hσ, thinLaw_one, cond_congr_ae hinf, cond_congr_ae hpos, cond_univ, cond_univ] at h

/-- If the extinction probability is `1`, the tree is almost surely finite, and the offspring law of
the theorem is the zero measure. -/
example (hq : ν.extinctionProb = 1) :
    (thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν)[|{0}ᶜ] =
      0 := by
  have hσ : σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩ = 0 :=
    Subtype.ext (by simp [hq])
  rw [hσ, cond_compl_singleton_eq_zero_iff]
  simp

end TauCeti.Examples.GaltonWatsonSurvivingLines
