/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Basic
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction

/-!
# The pair of Borel constructions of invariant subsets

For a topological group `G` acting on a space `X`, write `H_G^*(X)` for the cohomology of the Borel
construction `EG ×_G X`. An inclusion `A ⊆ B` of invariant subsets of `X` gives a pair of Borel
constructions, whose relative cohomology is `H_G^*(B, A)`. If `H_G^*(X) → H_G^*(A)` is surjective,
then so is `H_G^*(B) → H_G^*(A)` for every invariant `B ⊇ A`, and the long exact sequence of the
pair breaks up into short exact sequences

`0 → H_G^m(B, A) → H_G^m(B) → H_G^m(A) → 0`.

## Main definitions

* `TauCeti.borelInclusion`: the map `EG ×_G A → EG ×_G X` for an invariant subset `A` of `X`,
  characterized by `TauCeti.borelInclusion_apply`.
* `TauCeti.borelPair`: the pair `(EG ×_G B, EG ×_G A)` for invariant subsets `A ⊆ B`, whose map is
  characterized by `TauCeti.borelPair_map_apply` and `TauCeti.borelPair_map_comp_borelInclusion`.

## Main results

* `TauCeti.surjective_singularCohomologyMap_borelPair_map`: surjectivity of restriction from `X`
  to `A` passes to restriction from `B` to `A`.
* `TauCeti.shortExact_singularCohomology_borelPair`: the short exact sequences of the pair.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti.AssociatedBundle

universe w v u

namespace TauCeti

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A B : SubMulAction G X}

variable (A) in
/-- The map of Borel constructions `EG ×_G A → EG ×_G X`, `[p, v] ↦ [p, v]`, of an invariant subset
`A` of a `G`-space `X` (`TauCeti.borelInclusion_apply`). The pullback along it is restriction
`H_G^*(X) → H_G^*(A)`. -/
def borelInclusion :
    TopCat.of (BorelConstruction G A) ⟶ TopCat.of (BorelConstruction G X) :=
  TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) A.subtype,
    continuous_totalSpaceMap A.subtype continuous_subtypeVal⟩

/-- The map of Borel constructions of an invariant subset is induced by its inclusion. -/
@[simp]
theorem borelInclusion_apply (z : BorelConstruction G A) :
    borelInclusion A z = totalSpaceMap (P := MilnorBundleFiber G) A.subtype z :=
  (rfl)

/-- The **pair of Borel constructions** `(EG ×_G B, EG ×_G A)` of invariant subsets `A ⊆ B` of a
`G`-space. Its spaces are the Borel constructions of `B` and `A`, and its map is induced by the
inclusion (`TauCeti.borelPair_map_apply`). Its relative cohomology is the relative equivariant
cohomology `H_G^*(B, A)`. -/
@[expose] def borelPair (hAB : A ≤ B) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (BorelConstruction G A)) (X := TopCat.of (BorelConstruction G B))
    (TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) (SubMulAction.inclusionOfLE hAB),
      continuous_totalSpaceMap _ (SubMulAction.continuous_inclusionOfLE hAB)⟩)
    (isEmbedding_totalSpaceMap _ (by
      rw [SubMulAction.coe_inclusionOfLE]; exact Topology.IsEmbedding.inclusion hAB))

/-- The map of the pair of Borel constructions is induced by the inclusion `A ⊆ B`. -/
@[simp]
theorem borelPair_map_apply (hAB : A ≤ B) (z : BorelConstruction G A) :
    (borelPair hAB).map z =
      totalSpaceMap (P := MilnorBundleFiber G) (SubMulAction.inclusionOfLE hAB) z :=
  rfl

/-- The map of the pair of Borel constructions of `A ⊆ B`, followed by the map of Borel
constructions of `B`, is the map of Borel constructions of `A`. -/
@[simp, reassoc]
theorem borelPair_map_comp_borelInclusion (hAB : A ≤ B) :
    (borelPair hAB).map ≫ borelInclusion B = borelInclusion A :=
  TopCat.ext fun z ↦ ((totalSpaceMap_comp _ _ z).symm.trans
    (congrArg (fun f ↦ totalSpaceMap f z) (SubMulAction.subtype_comp_inclusionOfLE hAB)))

variable {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {N : C}

/-- If restriction from a `G`-space `X` to an invariant subset `A` is surjective in equivariant
cohomology, then so is restriction to `A` from every invariant subset `B` containing `A`. -/
theorem surjective_singularCohomologyMap_borelPair_map (hAB : A ≤ B) {m : ℕ}
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelInclusion A) m)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelPair hAB).map m) := by
  have hcomp : TopCat.singularCohomologyMap (R := R) (k := k) (M := N) (borelInclusion A) m =
      TopCat.singularCohomologyMap (borelInclusion B) m ≫
        TopCat.singularCohomologyMap (borelPair hAB).map m :=
    (congrArg (TopCat.singularCohomologyMap · m) (borelPair_map_comp_borelInclusion hAB)).symm.trans
      (TopCat.singularCohomologyMap_comp _ _ m)
  rw [hcomp] at h
  exact Function.Surjective.of_comp h

/-- **Splitting the equivariant exact sequence of a pair.** Let `A ⊆ B` be invariant subsets of a
`G`-space `X`. If restriction from `X` to `A` is surjective in equivariant cohomology in degree
`m`, and in degree `m - 1` when `m` is positive, then
`0 → H_G^m(B, A) → H_G^m(B) → H_G^m(A) → 0` is exact. -/
theorem shortExact_singularCohomology_borelPair (hAB : A ≤ B) {m : ℕ}
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := N)
      (borelInclusion A) m))
    (h' : ∀ d, d + 1 = m → Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k)
      (M := N) (borelInclusion A) d)) :
    (ShortComplex.mk ((borelPair hAB).singularCohomologyπ R k N m)
      (TopCat.singularCohomologyMap (borelPair hAB).map m)
      ((borelPair hAB).singularCohomologyπ_comp_singularCohomologyMap R k N m)).ShortExact :=
  (borelPair hAB).shortExact_singularCohomology_of_surjective R k N
    (surjective_singularCohomologyMap_borelPair_map hAB h) fun d hd ↦
      surjective_singularCohomologyMap_borelPair_map hAB (h' d hd)

end TauCeti
