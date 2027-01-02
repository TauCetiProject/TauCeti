/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic

/-!
# The Leray–Hirsch map over a disjoint union

Let `k` be a commutative ring, `p : E ⟶ B` a continuous map and `e d : ι d → Hᵈ(E; k)` families of
global classes, with Leray–Hirsch map
`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(E; k)`, `(a_{d,i}) ↦ ∑ p^* a_{d,i} ⌣ e_{d,i}`
(`TopCat.lerayHirsch`).

Over the union of a family of pairwise disjoint subsets `U j` of `B`, each open in the union, the
cohomology of the base and that of the total space are the products of the cohomologies over the
`U j` (`TauCeti.bijective_singularCohomologyMap_iUnion`). The Leray–Hirsch map over the union is
then the product of those over the `U j`, provided that the direct sum in its source commutes with
the product, as it does when there are finitely many classes in each degree. So it is bijective as
soon as the Leray–Hirsch maps over the `U j` are. The family may be infinite: this is how the open
cells of one dimension of a CW complex enter the Leray–Hirsch theorem.

## Main results

* `TopCat.lerayHirschRestrict_iUnion_bijective`: the Leray–Hirsch map over such a union is
  bijective when it is so over every member.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch) and its proof.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat
open scoped DirectSum Function

universe w u

namespace TopCat

variable {k : Type w} [CommRing k] {E B : TopCat.{w}} (p : E ⟶ B) {ι : ℕ → Type u}
  [∀ d, DecidableEq (ι d)]
  (e : ∀ d, ι d → E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)

/-- **The Leray–Hirsch map over a disjoint union.** Let `U j` be a family, possibly infinite, of
pairwise disjoint subsets of `B`, each open in their union, and let there be finitely many classes
`e d i` in each degree `d ≤ n`. If the Leray–Hirsch map over every `U j` is bijective in degree `n`,
then so is the one over the union. -/
theorem lerayHirschRestrict_iUnion_bijective {J : Type w} {U : J → Set B}
    (hd : Pairwise (Disjoint on U)) (hU : ∀ j, IsOpen ((↑) ⁻¹' U j : Set ↥(⋃ j, U j))) (n : ℕ)
    (hfin : ∀ d ≤ n, Finite (ι d))
    (h : ∀ j, Function.Bijective (lerayHirschRestrict p e (U j) n)) :
    Function.Bijective (lerayHirschRestrict p e (⋃ j, U j) n) := by
  have : Finite (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1) :=
    have : Finite {pq : ℕ × ℕ // pq.1 + pq.2 = n} :=
      Finite.of_equiv _ (Equiv.subtypeEquivRight fun _ ↦ Finset.HasAntidiagonal.mem_antidiagonal
        (n := n))
    have (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) := hfin pq.val.1 (by have := pq.property; omega)
    inferInstance
  have := Fintype.ofFinite (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1)
  have hB := fun q ↦ TauCeti.bijective_singularCohomologyMap_iUnion (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) rfl hd hU q
  have hE := TauCeti.bijective_singularCohomologyMap_iUnion (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) (U := fun j ↦ p ⁻¹' U j) (S := p ⁻¹' ⋃ j, U j)
    Set.preimage_iUnion.symm (fun i j hij ↦ (hd hij).preimage p)
    (fun j ↦ (hU j).preimage (p.hom.restrictPreimage (⋃ j, U j)).continuous) n
  -- The Leray–Hirsch maps commute with the restriction to a member of the family.
  have hnat (j : J) := lerayHirsch_lmap (n := n)
    (p := ofHom (p.hom.restrictPreimage (⋃ j, U j))) (p' := ofHom (p.hom.restrictPreimage (U j)))
    (e := fun d i ↦ TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal _)) d (e d i))
    (e' := fun d i ↦ TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal _)) d (e d i))
    (ofHom (ContinuousMap.inclusion (Set.preimage_mono (Set.subset_iUnion U j))))
    (ofHom (ContinuousMap.inclusion (Set.subset_iUnion U j))) (by ext; rfl) fun d _ i ↦ by
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
      -- The composite of the two inclusions is the inclusion into `E`, pointwise by `rfl`.
      congr 2
  refine ⟨fun x y hxy ↦ DirectSum.ext_component k fun i ↦ (hB _).1 (funext fun j ↦ ?_), fun z ↦ ?_⟩
  · have := (h j).1 ((hnat j x).trans ((congrArg _ hxy).trans (hnat j y).symm))
    exact (DirectSum.lmap_apply ..).symm.trans
      ((DFunLike.congr_fun this i).trans (DirectSum.lmap_apply ..))
  · choose g hg using fun j ↦ (h j).2 (TopCat.singularCohomologyMap (ofHom
      (ContinuousMap.inclusion (Set.preimage_mono (Set.subset_iUnion U j)))) n z)
    choose a ha using fun i ↦ (hB _).2 fun j ↦ g j i
    refine ⟨(DirectSum.linearEquivFunOnFintype k _ _).symm a, hE.1 (funext fun j ↦ ?_)⟩
    refine (hnat j _).symm.trans ((congrArg _ ?_).trans (hg j))
    refine DFunLike.ext _ _ fun i ↦ (DirectSum.lmap_apply ..).trans ?_
    exact (congrArg _ (congrFun (LinearEquiv.apply_symm_apply
      (DirectSum.linearEquivFunOnFintype k _ _) a) i)).trans (congrFun (ha i) j)

end TopCat
