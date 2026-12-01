/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Root

/-!
# General Weyl conjugation as a standard endomorphism

Over any field, conjugation by any element `g : D.weylSubgroup K` of the Weyl subgroup is a
standard endomorphism (`ChevalleyDatum.isStandard_conj_weylSubgroup`). Simple Weyl conjugations
and their non-basedness live in `TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.NonBased`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isStandard_conj_weylSubgroup`: conjugation by any element of
  `D.weylSubgroup K` is standard over every field.
* `TauCeti.DynkinType.ChevalleyDatum.characterMap_conj_weylSubgroup`: over an infinite field, the
  character map of conjugation by `g` is `D.weylCharacterAut (D.weylProjection K g)⁻¹`.
* `TauCeti.DynkinType.ChevalleyDatum.rootPerm_conj_weylSubgroup`: over an infinite field, the
  root permutation of conjugation by `g` is `weylGroupToPerm (D.weylProjection K g)`.

## References

* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. **80** (1968),
  §§10–11.
* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 10.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.15–1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Conjugation by any element of the Weyl subgroup is a standard endomorphism over every field. -/
theorem isStandard_conj_weylSubgroup (K : Type v) [Field K] (g : D.weylSubgroup K) :
    D.IsStandard (MulAut.conj (g : D.points K)).toMonoidHom :=
  (D.isStandard_def _).mpr
    ⟨⟨(D.weylCharacterAut (D.weylProjection K g)⁻¹).toLinearMap,
        (D.weylCharacterAut (D.weylProjection K g)⁻¹).injective,
        D.isCharacterMap_conj_weylSubgroup K g⟩,
      fun α => ⟨(t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection K g) α,
        D.map_range_rootSubgroupPoints_conj K g α⟩⟩

section Field

variable (K : Type v) [Field K] [Infinite K]

/-- Over an infinite field, the character map of conjugation by `g : D.weylSubgroup K` is
`D.weylCharacterAut (D.weylProjection K g)⁻¹`. -/
@[simp] theorem characterMap_conj_weylSubgroup (g : D.weylSubgroup K) :
    (D.isStandard_conj_weylSubgroup K g).characterMap =
      (D.weylCharacterAut (D.weylProjection K g)⁻¹).toLinearMap :=
  (D.isStandard_conj_weylSubgroup K g).characterMap_eq_of_isCharacterMap
    (D.isCharacterMap_conj_weylSubgroup K g)

/-- Over an infinite field, the root permutation of conjugation by `g : D.weylSubgroup K` is
`weylGroupToPerm (D.weylProjection K g)`. -/
@[simp] theorem rootPerm_conj_weylSubgroup (g : D.weylSubgroup K) :
    (D.isStandard_conj_weylSubgroup K g).rootPerm =
      (t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection K g) :=
  Equiv.ext fun α => (D.isStandard_conj_weylSubgroup K g).rootPerm_eq_of_map_range
    (D.map_range_rootSubgroupPoints_conj K g α)

end Field

end TauCeti.DynkinType.ChevalleyDatum
