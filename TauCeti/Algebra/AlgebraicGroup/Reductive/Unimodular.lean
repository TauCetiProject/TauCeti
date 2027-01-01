/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant
import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.ModularCharacter

/-!
# Reductive groups over local fields are unimodular

Let `G` be a connected reductive group over a field `k`, and let `E` be a local field containing
`k`, for instance `k = E`. The locally compact group `G(E)` is unimodular: its modular character is
trivial. Indeed the modular character is the normalized absolute value of `det Ad`, and `det Ad` is
a rational character of `G` that is trivial on the center, hence trivial.

The nonarchimedean case holds in every characteristic. An archimedean local field is taken to be a
normed field over `ℝ`, so that the statement applies uniformly to the completions of a number field
at its infinite places.

By `MeasureTheory.Measure.modularCharacter_eq_one_iff_isMulRightInvariant` a left Haar measure on
`G(E)` is then right invariant.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.modularCharacter_eq_one`: the nonarchimedean case.
* `TauCeti.reductiveCommHopfAlgProperty.modularCharacter_eq_one_of_normedAlgebra_real`: the
  archimedean case.

## References

* J. Oesterlé, *Nombres de Tamagawa et groupes unipotents en caractéristique `p`*, Invent. Math. 78
  (1984), 13–88, Chapter I, Proposition 5.3 and Corollary 5.4, p. 23.
-/

public section

open MeasureTheory.Measure (modularCharacter)
open scoped NNReal TauCeti.PointTopology

universe u

namespace TauCeti.reductiveCommHopfAlgProperty

variable {k E : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Reductive groups over nonarchimedean local fields are unimodular.** If `G` is a connected
reductive group over a field `k` and `E` is a nonarchimedean local field containing `k`, of any
characteristic, then the modular character of `G(E)` is trivial. -/
theorem modularCharacter_eq_one [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (hG : reductiveCommHopfAlgProperty k G) :
    (modularCharacter : WithConv (G →ₐ[k] E) →* ℝ≥0) = 1 := by
  have := hG.smooth
  ext1 g
  rw [LocalIntegration.modularCharacter_eq_adjointModulus, LocalIntegration.adjointModulus_apply,
    hG.det_adjointRepresentation_eq_one]
  simp

/-- **Reductive groups over archimedean local fields are unimodular.** If `G` is a connected
reductive group over a field `k` and `E` is a normed field containing `k` which is a normed
`ℝ`-algebra, so that `E` is `ℝ` or `ℂ` up to isometry, then the modular character of `G(E)` is
trivial. -/
theorem modularCharacter_eq_one_of_normedAlgebra_real
    [NormedField E] [NormedAlgebra ℝ E] [LocallyCompactSpace E] [Algebra k E]
    (hG : reductiveCommHopfAlgProperty k G) :
    (modularCharacter : WithConv (G →ₐ[k] E) →* ℝ≥0) = 1 := by
  ext1 g
  apply NNReal.coe_injective
  rw [PointTopology.coe_modularCharacter_eq_norm_det_adjointRepresentation_pow,
    hG.det_adjointRepresentation_eq_one]
  simp

end TauCeti.reductiveCommHopfAlgProperty
