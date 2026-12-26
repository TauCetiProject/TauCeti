/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.F4.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.SpecialMap.RootPerm
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.CharacterMap
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Weyl.SpecialMap

/-!
# The exceptional isogeny on all root subgroups of F₄

Over a field of characteristic two, the exceptional endomorphism of the simply connected
elementary group carries the pinned root element `x_γ(u)` to `x_{γ'}(u ^ q)`, where
`γ' = f4SpecialRootPerm γ` and `q` is one for long roots and two for short roots.

As in `TauCeti.F4ShortRoot.PrimeField.specialIsogeny_weylRootSubgroupPoints`, the isogeny
reverses the nodes in a Weyl presentation of a root. Here the conjugation formula
`ChevalleyDatum.weylElement_conj_rootSubgroupPoints` identifies the transported parameters with
the canonical Chevalley parameters at both ends, since the Weyl signs disappear in
characteristic two. Thus the formula on the elementary group is independent of the presentation.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 28.
-/

public section

open Multiplicative

namespace TauCeti.DynkinType

variable (ht : F4.Valid) (K : Type) [Field K] [CharP K 2]

/-- The exceptional isogeny sends the simple Weyl representative at a node to the
representative at the reversed node, squaring the unit parameter on short simple roots. -/
@[simp]
theorem f4ChevalleySpecialIsogeny_weylElement_simpleIndex (i : Fin F4.rank) (s : Kˣ) :
    f4ChevalleySpecialIsogeny ht K
        ⟨(F4.scChevalleyDatum ht).weylElement (F4.simpleIndex ht i) K s,
          (F4.scChevalleyDatum ht).weylElement_mem_elementarySubgroup K _ _⟩ =
      ⟨(F4.scChevalleyDatum ht).weylElement (F4.simpleIndex ht i.rev) K
          (s ^ F4ShortRoot.isogenyExponent (.inl i)),
        (F4.scChevalleyDatum ht).weylElement_mem_elementarySubgroup K _ _⟩ := by
  let D := F4.scChevalleyDatum ht
  let f := (D.elementarySubgroup K).subtype.comp (f4ChevalleySpecialIsogeny ht K)
  apply Subtype.ext
  have h := ChevalleyDatum.map_mk_weylElement_eq_weylElement_mul_pow
    (D := D) (E := D) f (i := i) (j := i.rev) 1 (e := F4ShortRoot.isogenyExponent (.inl i))
    (by rw [CharTwo.neg_one_eq_one, one_pow])
    (fun u => by
      rw [Units.val_one, one_mul]
      exact congrArg Subtype.val
        (f4ChevalleySpecialIsogeny_rootSubgroupPoints_simpleIndex ht K i u))
    (fun u => by
      rw [inv_one, Units.val_one, one_mul]
      exact congrArg Subtype.val
        (f4ChevalleySpecialIsogeny_rootSubgroupPoints_reflectionPerm_simpleIndex ht K i u)) s
  simpa only [one_mul, f, MonoidHom.comp_apply, Subgroup.coe_subtype] using h

private theorem f4ChevalleySpecialIsogeny_geckWeylRootIndex (l : List (Fin F4.rank))
    (i : Fin F4.rank) (u : K) :
    f4ChevalleySpecialIsogeny ht K
        ⟨(F4.scChevalleyDatum ht).rootSubgroupPoints (F4.geckWeylRootIndex ht l i) K (ofAdd u),
          (F4.scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ =
      ⟨(F4.scChevalleyDatum ht).rootSubgroupPoints
          (F4.geckWeylRootIndex ht (l.map Fin.rev) i.rev) K
          (ofAdd (u ^ if F4.IsLongSimpleRoot i then 1 else 2)),
        (F4.scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  let D := F4.scChevalleyDatum ht
  have conj (j : Fin F4.rank) (γ : Fin F4.numRoots) (v : K) :
      (⟨D.rootSubgroupPoints
          ((F4.simplyConnectedRootDatum ht).reflectionPerm (F4.simpleIndex ht j) γ) K (ofAdd v),
        D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ : D.elementarySubgroup K) =
        ⟨D.weylElement (F4.simpleIndex ht j) K 1, D.weylElement_mem_elementarySubgroup K _ _⟩ *
        ⟨D.rootSubgroupPoints γ K (ofAdd v), D.rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ *
        (⟨D.weylElement (F4.simpleIndex ht j) K 1, D.weylElement_mem_elementarySubgroup K _ _⟩ :
          D.elementarySubgroup K)⁻¹ := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      D.weylElement_conj_rootSubgroupPoints, intCast_intUnits_eq_one, one_mul]
  induction l with
  | nil =>
    rw [List.map_nil, geckWeylRootIndex_nil, geckWeylRootIndex_nil,
      f4ChevalleySpecialIsogeny_rootSubgroupPoints_simpleIndex,
      F4ShortRoot.isogenyExponent_inl_eq_ite]
  | cons j l ih =>
    dsimp only [D] at conj
    simp only [List.map_cons, geckWeylRootIndex_cons, conj, map_mul, map_inv,
      f4ChevalleySpecialIsogeny_weylElement_simpleIndex, one_pow, ih]

-- Give the more explicit signed simple-root equations priority.
/-- **The exceptional isogeny on every root element of F₄.** It exchanges root lengths,
fixing the parameter on a long root and squaring it on a short root. -/
@[simp low]
theorem f4ChevalleySpecialIsogeny_rootSubgroupPoints (γ : Fin F4.numRoots) (u : K) :
    f4ChevalleySpecialIsogeny ht K
        ⟨(F4.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd u),
          (F4.scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ =
      ⟨(F4.scChevalleyDatum ht).rootSubgroupPoints (f4SpecialRootPerm γ) K
          (ofAdd (u ^ f4SpecialRootExponent γ)),
        (F4.scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ := by
  obtain ⟨l, i, rfl⟩ := F4.exists_geckWeylRootIndex_eq ht γ
  have hidx : f4SpecialIsogenyIndex (F4.geckWeylRootIndex ht l i) =
      F4.geckWeylRootIndex ht (l.map Fin.rev) i.rev := by
    have h := f4SpecialIsogenyIndex_geckWeylRootIndex l i
    rw [funext lengthPermF4_apply] at h
    exact h
  have hlen : f4Length (F4.geckWeylRootIndex ht l i) = 2 ↔ F4.IsLongSimpleRoot i := by
    rw [f4Length_geckWeylRootIndex l i, isLongSimpleRoot_iff_f4Length_eq_two i,
      f4Length_castAdd i]
  rw [f4SpecialRootExponent_eq_ite, f4SpecialRootPerm_apply, hidx, if_congr hlen rfl rfl]
  exact f4ChevalleySpecialIsogeny_geckWeylRootIndex ht K l i u

end TauCeti.DynkinType
