/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Perfect.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Perfect.Sections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Checks for sections of ample line bundles on perfect schemes

On the projective line over a field `k` the line bundle `𝒪(1)` has a two-dimensional space of
sections (`ProjectiveLineCohomologyExample.finrank_cohomology_zero_twistingSheaf_one`). If `k` has
characteristic `p`, the pullback of `𝒪(1)` to the perfection of the projective line has an
infinite-dimensional space of sections, and its sections restrict onto the fibre at every closed
point.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

variable {p : ℕ} [Fact p.Prime] (hp : (p : Γ(projectiveLine k, ⊤)) = 0)
  {L : InvertibleSheaf ((projectiveLine k).perfection p hp)}
  (hL : LineBundleClass.mk L = LineBundleClass.pullback ((projectiveLine k).fromPerfection p hp)
    (projectiveLine.twistingSheafClass k 1))

include hL

/-- On the perfection of `ℙ¹`, the pullback of `𝒪(1)` has infinitely many independent sections. -/
example [((projectiveLine k).perfection p hp).Over (Spec (.of k))] :
    ¬ FiniteDimensional k Γ(L.obj, ⊤) := by
  have hdim : 0 < topologicalKrullDim ((projectiveLine k).perfection p hp) := by
    rw [← (IsUniversalHomeomorphism.homeomorph
      ((projectiveLine k).fromPerfection p hp)).symm.isHomeomorph.topologicalKrullDim_eq]
    exact zero_lt_one.trans_eq (IsCurveOver.topologicalKrullDim_eq_one k).symm
  have hample : (LineBundleClass.mk L).IsAmple := by
    rw [hL, projectiveLine.twistingSheafClass_eq_mk]
    exact (SymmetricAlgebra.isAmple_twistingSheaf k (Fin 2 → k) one_pos).pullback _
  exact hample.not_finiteDimensional_sections_of_isPerfect k p hdim

/-- On the perfection of `ℙ¹`, sections of the pullback of `𝒪(1)` restrict onto the fibre at every
closed point. -/
example (x : (projectiveLine k).perfection p hp) (hx : IsClosed {x}) :
    Function.Surjective ((((projectiveLine k).perfection p hp).fromSpecResidueField
      x).pullbackSections L.obj ⊤) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hample : (LineBundleClass.mk L).IsAmple := by
    rw [hL, projectiveLine.twistingSheafClass_eq_mk]
    exact (SymmetricAlgebra.isAmple_twistingSheaf k (Fin 2 → k) one_pos).pullback _
  exact hample.surjective_pullbackSections_perfection (projectiveLine k ↘ Spec (.of k)) _

end TauCeti.AlgebraicGeometry
