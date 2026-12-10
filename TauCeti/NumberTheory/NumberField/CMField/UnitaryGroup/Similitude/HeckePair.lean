/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.HeckeRing.Defs
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
import TauCeti.GroupTheory.Commensurable

/-!
# The Hecke pair of unitary similitudes and a principal level

Let `E` be a CM field, `n` a finite type, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes whose
multipliers are finite ideles of `ℚ`, that is, lie in the image of the finite ideles of `ℚ` in
those of `E` (`TauCeti.unitarySimilitudes`), `GU⁺ ⊆ GU` the monoid of those with integral inverse
(`TauCeti.unitarySimilitudesPlus`) and `K(𝔑) = GU ∩ K_{GL}(𝔑)` the principal level of an
ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`), where `K_{GL}(𝔑)` is the principal
congruence level of `GL_n(𝔸_f)`.

Every element of `GU` commensurates `K(𝔑)`: the whole of `GL_n(𝔸_f)` commensurates `K_{GL}(𝔑)`
(`IsDedekindDomain.FiniteAdeleRing.commensurator_principalLevel_eq_top`), and an element of `GU`
commensurates `GU` itself, hence the intersection. As `K(𝔑) ⊆ GU⁺`, both `(K(𝔑), GU)` and
`(K(𝔑), GU⁺)` are Hecke pairs, in `GL_n(𝔸_f)` and, through the trace `K(𝔑) ∩ GU` of `K(𝔑)` on
`GU`, in `GU`. So every double coset `K(𝔑) g K(𝔑)` with `g ∈ GU` is a finite union of cosets
`h K(𝔑)`: the general `Fintype` instance on `DoubleCoset.DecompQuotient` for an element of the
monoid of a Hecke triple, with `Subgroup.IsCosetSystem.finite_iff`, applies.

## Main results

* `TauCeti.unitarySimilitudes_le_commensurator_similitudePrincipalLevel`: `GU` commensurates
  `K(𝔑)`.
* `TauCeti.isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel`,
  `TauCeti.isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel`: the Hecke pairs
  `(K(𝔑), GU)` and `(K(𝔑), GU⁺)` in `GL_n(𝔸_f)`.
* `TauCeti.commensurator_subgroupOf_similitudePrincipalLevel_eq_top`: `GU` commensurates the trace
  of `K(𝔑)` on `GU`.
* `TauCeti.isHeckeTriple_top_subgroupOf_similitudePrincipalLevel`,
  `TauCeti.isHeckeTriple_comap_unitarySimilitudesPlus_subgroupOf_similitudePrincipalLevel`: the
  Hecke pairs `(K(𝔑), GU)` and `(K(𝔑), GU⁺)` in `GU`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  it descends from https://github.com/lsernau/grh-lean): the monoid `New.Variety.GUPlus`
  (`src/Lib/Shimura/Uniformisation/AdelicFrames.lean`), the level `New.Variety.levelGU`
  (`src/Lib/Shimura/HeckeTower/HeckeData.lean`), the common level for finitely many conjugates
  `New.Variety.exists_level_conj_mem` and the anonymous instance that
  `(levelGU n 𝔪).subgroupOf (levelGU n 𝔑)` has finite index, whose argument through the
  intersection with `GU` is generalised by `Subgroup.Commensurable.inf`
  (`src/Lib/Shimura/HeckeTower/Model.lean`). The source does not form the Hecke pair; here it
  follows from compactness and openness of the principal congruence levels of `GL_n(𝔸_f)`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Subgroup.Commensurable
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Unitary similitudes commensurate the principal level**: every `g ∈ GU` commensurates
`K(𝔑)`. -/
theorem unitarySimilitudes_le_commensurator_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    unitarySimilitudes E n ≤ commensurator (similitudePrincipalLevel E n 𝔑) := by
  rw [similitudePrincipalLevel_def]
  refine (le_inf (Subgroup.le_commensurator _) ?_).trans
    (Subgroup.commensurator_inf_commensurator_le_commensurator_inf _ _)
  rw [commensurator_principalLevel_eq_top]
  exact le_top

/-- **The Hecke pair `(K(𝔑), GU)`**: the principal level `K(𝔑)` and the group `GU`
of unitary similitudes form a Hecke pair in `GL_n(𝔸_f)`. -/
instance isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudes E n).toSubmonoid (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (Subgroup.toSubmonoid_le.mpr (similitudePrincipalLevel_le 𝔑))
    (Subgroup.toSubmonoid_le.mpr (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑))

/-- **The Hecke pair `(K(𝔑), GU⁺)`**: the principal level `K(𝔑)` and the monoid
`GU⁺` of unitary similitudes with integral inverse form a Hecke pair in `GL_n(𝔸_f)`. -/
instance isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑)
    (unitarySimilitudesPlus_le.trans (Subgroup.toSubmonoid_le.mpr
      (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑)))

/-- **`GU` commensurates the principal level inside `GU`**: every element of `GU` commensurates the
trace `K(𝔑) ∩ GU` of `K(𝔑)` on `GU`, as a subgroup of `GU`. -/
theorem commensurator_subgroupOf_similitudePrincipalLevel_eq_top (𝔑 : Ideal (𝓞 E)) :
    commensurator ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) = ⊤ := by
  rw [← comap_commensurator_map (unitarySimilitudes E n).subtype_injective,
    Subgroup.subgroupOf_map_subtype, inf_of_le_left (similitudePrincipalLevel_le 𝔑), eq_top_iff]
  exact fun g _ ↦ Subgroup.mem_comap.mpr
    (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑 g.property)

/-- **The Hecke pair `(K(𝔑), GU)` in `GU`**: the trace of `K(𝔑)` on `GU` and the whole group `GU`
form a Hecke pair in `GU`. -/
instance isHeckeTriple_top_subgroupOf_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (⊤ : Submonoid (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) :=
  .of_diagonal le_top (by
    rw [commensurator_subgroupOf_similitudePrincipalLevel_eq_top, Subgroup.top_toSubmonoid])

/-- **The Hecke pair `(K(𝔑), GU⁺)` in `GU`**: the trace of `K(𝔑)` on `GU` and the monoid `GU⁺`,
pulled back to `GU`, form a Hecke pair in `GU`. -/
instance isHeckeTriple_comap_unitarySimilitudesPlus_subgroupOf_similitudePrincipalLevel
    (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple ((unitarySimilitudesPlus E n).comap (unitarySimilitudes E n).subtype)
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n))
      ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) :=
  .of_diagonal
    (fun _ hg ↦ Submonoid.mem_comap.mpr (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑
      (Subgroup.mem_subgroupOf.mp ((Subgroup.mem_toSubmonoid _ _).mp hg))))
    (by rw [commensurator_subgroupOf_similitudePrincipalLevel_eq_top, Subgroup.top_toSubmonoid]
        exact le_top)

end TauCeti
