/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# Unimodularity under proper quotients

Let `f : G →* H` be a continuous, surjective and proper homomorphism of locally compact groups, for
instance the quotient of `G` by a compact normal subgroup. Then `Δ_H (f g) = Δ_G g`
(`MonoidHom.modularCharacter_apply_of_isProperMap`): the modular character of `G` is the pullback of
that of `H`. So `G` is unimodular if and only if `H` is.

## Main results

* `MonoidHom.modularCharacter_eq_one_iff_of_isProperMap`: `G` is unimodular if and only if `H` is.
* `QuotientGroup.modularCharacter_mk_of_isCompact`: `Δ_{G ⧸ N} [g] = Δ_G g` for a compact normal
  subgroup `N`.
* `QuotientGroup.modularCharacter_eq_one_iff_of_isCompact`: `G ⧸ N` is unimodular if and only if
  `G` is.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace MonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

/-- For a surjective proper homomorphism `f : G →* H` of locally compact groups, `G` is unimodular
if and only if `H` is. -/
theorem modularCharacter_eq_one_iff_of_isProperMap (f : G →* H) (hf : IsProperMap f)
    (hsurj : Function.Surjective f) :
    (modularCharacter : G →* ℝ≥0) = 1 ↔ (modularCharacter : H →* ℝ≥0) = 1 := by
  simp only [MonoidHom.ext_iff, hsurj.forall, f.modularCharacter_apply_of_isProperMap hf hsurj,
    one_apply]

end MonoidHom

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]

/-- The modular character of the quotient of a locally compact group by a compact normal subgroup
is that of the group: `Δ_{G ⧸ N} [g] = Δ_G g`. -/
theorem modularCharacter_mk_of_isCompact (hN : IsCompact (N : Set G)) (g : G) :
    modularCharacter (g : G ⧸ N) = modularCharacter g :=
  (mk' N).modularCharacter_apply_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N) g

/-- The quotient of a locally compact group by a compact normal subgroup is unimodular if and only
if the group is. -/
theorem modularCharacter_eq_one_iff_of_isCompact (hN : IsCompact (N : Set G)) :
    (modularCharacter : G ⧸ N →* ℝ≥0) = 1 ↔ (modularCharacter : G →* ℝ≥0) = 1 :=
  ((mk' N).modularCharacter_eq_one_iff_of_isProperMap (isProperMap_mk_of_isCompact hN)
    (mk'_surjective N)).symm

end QuotientGroup
