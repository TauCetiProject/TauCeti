/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Equivalence
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood

import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The skeletal pair and the skeleton with the cell cores removed

For a relative CW complex, the skeletal pair `(Xⁿ, Xⁿ⁻¹)` — in Tau Ceti's indexing
`TauCeti.skeletonPair C n`, with ambient space `skeletonLT C (n + 1)` — includes into the pair
`TauCeti.skeletonOpenNeighborhoodPair C n`, whose subspace `TauCeti.skeletonOpenNeighborhood C n`
is `Xⁿ` with the closed inner half of every open `n`-cell removed.  The endpoint
`TauCeti.skeletonNeighborhoodEndpoint` of the radial deformation
`TauCeti.skeletonNeighborhoodHomotopy` is a homotopy inverse of this inclusion of pairs, the
deformation itself supplying both homotopies, so the inclusion induces isomorphisms on
relative singular homology in every degree, with constant or local coefficients, and on relative
cohomology with values in a local system.  In particular the cellular chain group
`Hₙ(Xⁿ, Xⁿ⁻¹)` is the relative homology of `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`.

The point of the replacement is excision: unlike `Xⁿ⁻¹`, the subspace
`TauCeti.skeletonOpenNeighborhood C n` is open in `Xⁿ`
(`TauCeti.isOpen_preimage_val_skeletonOpenNeighborhood`) and contains `Xⁿ⁻¹`, so `Xⁿ⁻¹` can be
excised from the new pair, leaving the open `n`-cells relative to their open outer halves.
Openness of the subspace is what excision for relative cohomology with values in a local system
needs.

## Main results

* `TauCeti.isIso_singularHomologyMap_skeletonPairToOpenNeighborhood`: the inclusion
  `(Xⁿ, Xⁿ⁻¹) ⟶ (Xⁿ, TauCeti.skeletonOpenNeighborhood C n)` induces isomorphisms on relative
  singular homology.
* `TauCeti.isIso_twistedHomologyMap_skeletonPairToOpenNeighborhood`: the same with local
  coefficients.
* `TauCeti.isIso_directCohomologyMap_skeletonPairToOpenNeighborhood`: the inclusion induces
  isomorphisms on relative cohomology with values in a local system.
* `TauCeti.skeletonOpenNeighborhoodToPair`, `TauCeti.skeletonPairToOpenNeighborhoodHomotopy`, and
  `TauCeti.skeletonOpenNeighborhoodToPairHomotopy`: the inverse map and the two pair homotopies.
* `TauCeti.skeletonOpenNeighborhoodHomotopyEquiv`: the resulting homotopy equivalence between the
  `(n - 1)`-skeleton and its open neighbourhood in the `n`-skeleton.
* `TauCeti.cellularChainGroupIsoOpenNeighborhood`: the resulting isomorphism from the cellular
  chain group.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, proof of Lemma 2.34.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The pair `(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`: the `n`-skeleton `skeletonLT C (n + 1)`
relative to its open subset obtained by removing the closed inner half of every open `n`-cell. -/
abbrev skeletonOpenNeighborhoodPair (n : ℕ) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of X) (skeletonOpenNeighborhood_subset_skeletonLT_succ C n)

/-- The inclusion of the skeletal pair `(Xⁿ, Xⁿ⁻¹)` into
`(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`. -/
def skeletonPairToOpenNeighborhood (n : ℕ) : skeletonPair C n ⟶ skeletonOpenNeighborhoodPair C n :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.id _) fun _ hx ↦
    skeletonLT_subset_skeletonOpenNeighborhood n hx

@[simp]
lemma skeletonPairToOpenNeighborhood_fst_apply (n : ℕ) (x : (skeletonPair C n).fst) :
    ConcreteCategory.hom (X := TopCat.of (skeletonLT C (n + 1)))
      (TopPair.Hom.fst (skeletonPairToOpenNeighborhood C n)) x = x :=
  TopPair.ofInclusionMap_fst_apply _ _ x

@[simp]
lemma skeletonPairToOpenNeighborhood_snd_apply (n : ℕ) (x : (skeletonPair C n).snd) :
    (ConcreteCategory.hom (X := TopCat.of (skeletonLT C n))
      (TopPair.Hom.snd (skeletonPairToOpenNeighborhood C n)) x).val = x.val :=
  TopPair.ofInclusionMap_snd_apply _ _ x

/-- The radial deformation retraction, as a map of pairs
`(Xⁿ, TauCeti.skeletonOpenNeighborhood C n) ⟶ (Xⁿ, Xⁿ⁻¹)`; it is a homotopy inverse of
`TauCeti.skeletonPairToOpenNeighborhood`. -/
def skeletonOpenNeighborhoodToPair (n : ℕ) : skeletonOpenNeighborhoodPair C n ⟶ skeletonPair C n :=
  TopPair.ofInclusionMap _ _ (skeletonNeighborhoodEndpoint C n) fun x hx ↦
    skeletonNeighborhoodEndpoint_mem x (skeletonOpenNeighborhood_subset_skeletonNeighborhood C n hx)

/-- The inclusion followed by the inverse is homotopic to the identity on the skeletal pair. -/
def skeletonPairToOpenNeighborhoodHomotopy (n : ℕ) :
    TopPair.Homotopy (skeletonPairToOpenNeighborhood C n ≫ skeletonOpenNeighborhoodToPair C n)
      (𝟙 (skeletonPair C n)) := by
  rw [skeletonPairToOpenNeighborhood, skeletonOpenNeighborhoodToPair,
    ← TopPair.ofInclusionMap_comp, ← TopPair.ofInclusionMap_id]
  have hF (t : unitInterval) (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
      (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
      ((skeletonNeighborhoodHomotopy C n).symm (t, x) : X) ∈ (skeletonLT C n : Set X) := by
    rw [ContinuousMap.Homotopy.symm_apply, skeletonNeighborhoodHomotopy_apply_of_mem _ x hx]
    exact hx
  exact TopPair.ofInclusionHomotopy (skeletonNeighborhoodHomotopy C n).symm hF

/-- The inverse followed by the inclusion is homotopic to the identity on the neighbourhood
pair. -/
def skeletonOpenNeighborhoodToPairHomotopy (n : ℕ) :
    TopPair.Homotopy (skeletonOpenNeighborhoodToPair C n ≫ skeletonPairToOpenNeighborhood C n)
      (𝟙 (skeletonOpenNeighborhoodPair C n)) := by
  rw [skeletonPairToOpenNeighborhood, skeletonOpenNeighborhoodToPair,
    ← TopPair.ofInclusionMap_comp, ← TopPair.ofInclusionMap_id]
  exact TopPair.ofInclusionHomotopy (skeletonNeighborhoodHomotopy C n).symm
    fun t x hx ↦ skeletonNeighborhoodHomotopy_mem_skeletonOpenNeighborhood _ x hx

/-- The `(n - 1)`-skeleton `Xⁿ⁻¹ = TauCeti.skeletonObj C n` is homotopy equivalent to its open
neighbourhood `TauCeti.skeletonOpenNeighborhood C n` inside `Xⁿ = TauCeti.skeletonObj C (n + 1)`. -/
def skeletonOpenNeighborhoodHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (skeletonObj C n)
      (Subtype.val ⁻¹' skeletonOpenNeighborhood C n : Set (skeletonObj C (n + 1))) :=
  (TopPair.homotopyEquivSnd (skeletonPairToOpenNeighborhood C n)
    (skeletonOpenNeighborhoodToPair C n)
    ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩
    ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩).trans
    (Homeomorph.Set.preimageVal
      (skeletonOpenNeighborhood_subset_skeletonLT_succ C n)).symm.toHomotopyEquiv

/-- The forward map of `TauCeti.skeletonOpenNeighborhoodHomotopyEquiv` is the inclusion. Not
`@[simp]`: its left side is not in simp normal form, since `simp` rewrites the coercion of
`skeletonObj` to a type inside it (`SetLike.coe_sort_coe`), as in
`TauCeti.coe_skeletonObjIsoOfRangeEq_hom_apply`. -/
lemma skeletonOpenNeighborhoodHomotopyEquiv_apply_coe (n : ℕ) (x : skeletonObj C n) :
    ((skeletonOpenNeighborhoodHomotopyEquiv C n x).val : X) = x.val := by
  simp only [skeletonOpenNeighborhoodHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv]
  rw [Homeomorph.Set.preimageVal_symm_apply]
  have h := congrFun (congrArg DFunLike.coe
    (TopPair.homotopyEquivSnd_toFun (skeletonPairToOpenNeighborhood C n)
      (skeletonOpenNeighborhoodToPair C n)
      ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩
      ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩)) x
  exact (congrArg Subtype.val h).trans (skeletonPairToOpenNeighborhood_snd_apply C n x)

/-- The inverse map of `TauCeti.skeletonOpenNeighborhoodHomotopyEquiv` is the radial deformation
endpoint `TauCeti.skeletonNeighborhoodEndpoint`. Not `@[simp]`, for the same reason as
`TauCeti.skeletonOpenNeighborhoodHomotopyEquiv_apply_coe`. -/
lemma skeletonOpenNeighborhoodHomotopyEquiv_symm_apply_coe (n : ℕ)
    (y : (Subtype.val ⁻¹' skeletonOpenNeighborhood C n : Set (skeletonObj C (n + 1)))) :
    ((skeletonOpenNeighborhoodHomotopyEquiv C n).symm y : X) =
      skeletonNeighborhoodEndpoint C n y.val := by
  simp only [skeletonOpenNeighborhoodHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_symm_apply,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.symm_symm, Homeomorph.coe_toHomotopyEquiv]
  have h := congrFun (congrArg DFunLike.coe
    (TopPair.homotopyEquivSnd_symm_toFun (skeletonPairToOpenNeighborhood C n)
      (skeletonOpenNeighborhoodToPair C n)
      ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩
      ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩))
    (Homeomorph.Set.preimageVal (skeletonOpenNeighborhood_subset_skeletonLT_succ C n) y)
  have h1 := congrArg (fun z : skeletonObj C n ↦ (z : X)) h
  exact h1.trans (by
    rw [skeletonOpenNeighborhoodToPair, TopPair.ofInclusionMap_snd_apply,
      Homeomorph.Set.preimageVal_apply])

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Preadditive A]
  [CategoryWithHomology A] (R : A)

/-- **The inclusion `(Xⁿ, Xⁿ⁻¹) ⟶ (Xⁿ, TauCeti.skeletonOpenNeighborhood C n)` induces
isomorphisms on relative singular homology** in every degree. -/
theorem isIso_singularHomologyMap_skeletonPairToOpenNeighborhood (n k : ℕ) :
    IsIso ((skeletonPair C n).singularHomologyMap (skeletonPairToOpenNeighborhood C n) R k) := by
  refine TopPair.isIso_singularHomologyMap _ (skeletonOpenNeighborhoodToPair C n) ?_ ?_ R k
  · exact skeletonPairToOpenNeighborhoodHomotopy C n
  · exact skeletonOpenNeighborhoodToPairHomotopy C n

end

/-- **The inclusion `(Xⁿ, Xⁿ⁻¹) ⟶ (Xⁿ, TauCeti.skeletonOpenNeighborhood C n)` induces
isomorphisms on relative homology with local coefficients**, for every local coefficient system
`L` on `Xⁿ` and in every degree. -/
theorem isIso_twistedHomologyMap_skeletonPairToOpenNeighborhood {R : Type u} [Ring R] (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonOpenNeighborhoodPair C n).fst) :
    IsIso (TopPair.twistedHomologyMap (skeletonPairToOpenNeighborhood C n) L k) :=
  LocalCoefficientSystem.isIso_relativeTwistedHomologyMap_of_homotopyInverse L _
    (skeletonOpenNeighborhoodToPair C n) ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩
    ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩ k

/-- **The inclusion `(Xⁿ, Xⁿ⁻¹) ⟶ (Xⁿ, TauCeti.skeletonOpenNeighborhood C n)` induces
isomorphisms on relative cohomology with values in a local system**, for every local coefficient
system `L` on `Xⁿ` and in every degree. -/
theorem isIso_directCohomologyMap_skeletonPairToOpenNeighborhood {R : Type u} [Ring R] (n k : ℕ)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonOpenNeighborhoodPair C n).fst) :
    IsIso (TopPair.directCohomologyMap (skeletonPairToOpenNeighborhood C n) L k) :=
  TopPair.isIso_directCohomologyMap_of_homotopyInverse _ L (skeletonOpenNeighborhoodToPair C n)
    ⟨skeletonPairToOpenNeighborhoodHomotopy C n⟩ ⟨skeletonOpenNeighborhoodToPairHomotopy C n⟩ k

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The cellular chain group `Hₙ(Xⁿ, Xⁿ⁻¹)` is the relative singular homology of the pair
`(Xⁿ, TauCeti.skeletonOpenNeighborhood C n)`, through `TauCeti.skeletonPairToOpenNeighborhood`. -/
def cellularChainGroupIsoOpenNeighborhood (n : ℕ) :
    cellularChainGroup C R n ≅ (skeletonOpenNeighborhoodPair C n).singularHomology R n :=
  have := isIso_singularHomologyMap_skeletonPairToOpenNeighborhood C R n n
  asIso ((skeletonPair C n).singularHomologyMap (skeletonPairToOpenNeighborhood C n) R n)

@[simp]
lemma cellularChainGroupIsoOpenNeighborhood_hom (n : ℕ) :
    (cellularChainGroupIsoOpenNeighborhood C R n).hom =
      (skeletonPair C n).singularHomologyMap (skeletonPairToOpenNeighborhood C n) R n :=
  (rfl)

end

end TauCeti
