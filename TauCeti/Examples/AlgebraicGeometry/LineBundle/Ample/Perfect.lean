/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.LineBundle.Ample.Perfect.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.Ample.Perfect.Sections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.Topology.KrullDimension.Basic

/-!
# Checks for sections of ample line bundles on perfect schemes

On the projective line over a field `k` the line bundle `𝒪(1)` has a two-dimensional space of
sections. If `k` has characteristic `p`, the pullback of `𝒪(1)` to the perfection of the projective
line has an infinite-dimensional space of sections, and its sections restrict onto the fibre at
every closed point.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

/-- `H⁰(ℙ¹, 𝒪(1))` has dimension two. -/
example : Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (1 : ℕ)) 0) = 2 := by
  rw [SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 1 (Pi.basisFun k (Fin 2))]
  simp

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
    obtain ⟨x, hx⟩ := exists_ne (genericPoint (projectiveLine k))
    exact zero_lt_one.trans_le
      ((genericPoint_specializes x).one_le_topologicalKrullDim_of_ne hx.symm)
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
