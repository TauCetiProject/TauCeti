/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.MayerVietoris

/-!
# The Leray–Hirsch map over a finite cover

Let `k` be a commutative ring, `p : E ⟶ B` a continuous map and `e d : ι d → Hᵈ(E; k)` families of
global classes, with Leray–Hirsch map
`⨁_{d + q = n} ⨁_{i : ι d} H^q(B; k) ⟶ Hⁿ(E; k)`, `(a_{d,i}) ↦ ∑ p^* a_{d,i} ⌣ e_{d,i}`
(`TopCat.lerayHirsch`).

If the Leray–Hirsch maps over all open subsets of each member of a finite open cover of `B` are
bijective in degrees `m ≤ n`, so is that of `p` (`TopCat.lerayHirsch_bijective_of_finite_cover`). It
is enough to know this over the finite intersections of the members of the cover
(`TopCat.lerayHirschRestrict_inter_biUnion_bijective`): for a subset `W`, the set
`W ∩ (U ∪ ⋃_{i ∈ t} U i)` is the union of `W ∩ U` and `W ∩ ⋃_{i ∈ t} U i`, whose intersection is
`(W ∩ U) ∩ ⋃_{i ∈ t} U i`; the Mayer–Vietoris gluing step
`TopCat.lerayHirschRestrict_union_bijective` and induction over `t`, for all `W` at once, conclude.
Nothing is assumed about `p`.

## Main results

* `TopCat.lerayHirschRestrict_inter_biUnion_bijective`: the Leray–Hirsch map over a finite union of
  relatively open subsets, from those over their finite intersections.
* `TopCat.lerayHirsch_bijective_of_finite_cover`: the induction over a finite open cover.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch) and its proof.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped DirectSum

universe w u

namespace TopCat

variable {k : Type w} [CommRing k]

variable {E B : TopCat.{w}} (p : E ⟶ B) {ι : ℕ → Type u} [∀ d, DecidableEq (ι d)]
  (e : ∀ d, ι d → E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)

/-- **The Leray–Hirsch map over a finite union.** Let `W` be a subset of `B` and `U i`, `i ∈ s`,
finitely many subsets of `B` whose traces on `W` are open in `W`. If the Leray–Hirsch maps over the
finite intersections `W ∩ ⋂_{i ∈ t} U i`, for `t ⊆ s` nonempty, are bijective in degrees `m ≤ n`,
then so are those over `W ∩ ⋃_{i ∈ s} U i`. -/
theorem lerayHirschRestrict_inter_biUnion_bijective {κ : Type*} (U : κ → Set B) (n : ℕ)
    (s : Finset κ) {W : Set B} (hU : ∀ i ∈ s, IsOpen ((↑) ⁻¹' U i : Set W))
    (hloc : ∀ t ⊆ s, t.Nonempty → ∀ m ≤ n,
      Function.Bijective (lerayHirschRestrict p e (W ∩ ⋂ i ∈ t, U i) m)) :
    ∀ m ≤ n, Function.Bijective (lerayHirschRestrict p e (W ∩ ⋃ i ∈ s, U i) m) := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    intro m _
    rw [show W ∩ ⋃ i ∈ (∅ : Finset κ), U i = ∅ by simp]
    exact lerayHirschRestrict_empty_bijective p e m
  | insert j s _ ih =>
    have hU' : ∀ i ∈ s, IsOpen ((↑) ⁻¹' U i : Set W) := fun i hi ↦
      hU i (Finset.mem_insert_of_mem hi)
    have hunion : W ∩ ⋃ i ∈ insert j s, U i = (W ∩ U j) ∪ (W ∩ ⋃ i ∈ s, U i) := by
      rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left]
    -- The trace on a subset of `W` of a set whose trace on `W` is open is open.
    have hopen {V : Set B} (hV : IsOpen ((↑) ⁻¹' V : Set W)) :
        IsOpen ((↑) ⁻¹' (W ∩ V) : Set ↥((W ∩ U j) ∪ (W ∩ ⋃ i ∈ s, U i))) := by
      have hsub : (W ∩ U j) ∪ (W ∩ ⋃ i ∈ s, U i) ⊆ W :=
        Set.union_subset Set.inter_subset_left Set.inter_subset_left
      convert hV.preimage (continuous_inclusion hsub) using 1
      ext x
      exact and_iff_right (hsub x.property)
    rw [hunion]
    refine lerayHirschRestrict_union_bijective p e (hopen (hU j (Finset.mem_insert_self j s)))
      (hopen (by rw [Set.preimage_iUnion₂]; exact isOpen_biUnion hU')) n ?_
      (ih hU' fun t ht ↦ hloc t (ht.trans (Finset.subset_insert j s))) ?_
    · rw [show W ∩ U j = W ∩ ⋂ i ∈ ({j} : Finset κ), U i by simp]
      exact hloc {j} (by simp) (Finset.singleton_nonempty j)
    · rw [← Set.inter_inter_distrib_left, ← Set.inter_assoc]
      refine ih (fun i hi ↦ (hU' i hi).preimage (continuous_inclusion Set.inter_subset_left))
        fun t ht _ ↦ ?_
      rw [show W ∩ U j ∩ ⋂ i ∈ t, U i = W ∩ ⋂ i ∈ insert j t, U i by
        rw [Finset.set_biInter_insert, Set.inter_assoc]]
      exact hloc (insert j t) (Finset.insert_subset_insert j ht) (Finset.insert_nonempty j t)

/-- **The Leray–Hirsch map over a finite open cover.** Let `U i`, `i ∈ s`, be finitely many open
sets covering `B`. If for each `i` the Leray–Hirsch maps of the restrictions of `p` over all open
subsets of `U i`, with the restricted classes, are bijective in degrees `m ≤ n`, then so is the
Leray–Hirsch map of `p`. -/
theorem lerayHirsch_bijective_of_finite_cover {κ : Type*} (U : κ → Set B) (n : ℕ)
    (s : Finset κ) (hU : ∀ i ∈ s, IsOpen (U i)) (hcover : ⋃ i ∈ s, U i = Set.univ)
    (hloc : ∀ i ∈ s, ∀ S : Set B, IsOpen S → S ⊆ U i →
      ∀ m ≤ n, Function.Bijective (lerayHirschRestrict p e S m)) :
    ∀ m ≤ n, Function.Bijective (lerayHirsch p m e) := by
  intro m hm
  have h := lerayHirschRestrict_inter_biUnion_bijective p e U n s (W := Set.univ)
    (fun i hi ↦ (hU i hi).preimage continuous_subtypeVal) (fun t ht ⟨j, hj⟩ ↦ hloc j (ht hj) _
      (isOpen_univ.inter (isOpen_biInter_finset fun i hi ↦ hU i (ht hi)))
      (Set.inter_subset_right.trans (Set.biInter_subset_of_mem hj))) m hm
  rw [hcover, Set.univ_inter] at h
  exact (lerayHirschRestrict_univ_bijective_iff p e m).1 h

end TopCat
