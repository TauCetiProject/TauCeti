/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.LocalDegree

/-!
# Cellular homology classes in the local homology of a CW complex

Let `C` be a relative CW complex with base `X⁻¹` and `x` a point of its open `n`-cell `i`. The
local class of `i` at `x` (`TauCeti.cellLocalClass`) lives in the local homology
`Hₙ(Xⁿ, Xⁿ ∖ {x})` of the `n`-skeleton. Pushing it into the local homology `Hₙ(C, C ∖ {x})` of the
whole complex gives `TauCeti.complexCellLocalClass`: the image of the fundamental class of
`(Dⁿ, Sⁿ⁻¹)` under the characteristic map of `i`, read in `Hₙ(C, C ∖ {x})`.

The main results read cellular coordinates in the local homology of the whole complex: the
cellular–singular comparison `TauCeti.cellularSingularHomologyIso` sends the class of a cellular
`n`-cycle `z` to a class of `Hₙ(C, X⁻¹)` whose image in `Hₙ(C, C ∖ {x})` is the `i`-th cellular
coordinate of `z` times `TauCeti.complexCellLocalClass`
(`TauCeti.singularHomologyMap_complexBasePairToComplSingleton_cellularSingularHomologyIso_hom`).
For a CW complex, the same holds for the absolute comparison
`TauCeti.cellularSingularHomologyIsoOfCWComplex` and the map `Hₙ(C) ⟶ Hₙ(C, C ∖ {x})`
(`TauCeti.singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ`).

By the Kronecker pairing, a cohomology class of `C` that comes from `Hⁿ(C, C ∖ {x})` can then be
evaluated on the homology class of a cellular cycle by evaluating its relative lift on the local
class. This applies, for instance, to a relative cup product of classes vanishing on two open sets
that together cover `C ∖ {x}`.

## Main definitions and results

* `TauCeti.skeletonComplSingletonToComplex`: the inclusion `(Xⁿ, Xⁿ ∖ {x}) ⟶ (C, C ∖ {x})`.
* `TauCeti.complexBasePairToComplSingleton`: the inclusion `(C, X⁻¹) ⟶ (C, C ∖ {x})`.
* `TauCeti.complexCellLocalClass`: the local class of the cell `i` at `x`, in `Hₙ(C, C ∖ {x})`.
* `TauCeti.singularHomologyMap_complexBasePairToComplSingleton_cellularSingularHomologyIso_hom`:
  the image of the class of a cellular cycle in `Hₙ(C, C ∖ {x})` is its `i`-th coordinate times
  the local class.
* `TauCeti.singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ`: the same for
  a CW complex and its absolute homology.

## Implementation notes

The class of a cellular cycle is represented in `Hₙ(Xⁿ, X⁻¹)`, and both its image in
`Hₙ(C, C ∖ {x})` and its chain in `Hₙ(Xⁿ, Xⁿ⁻¹)` are images of that representative. The inclusion
`(Xⁿ, X⁻¹) ⟶ (C, C ∖ {x})` factors through `(Xⁿ, Xⁿ⁻¹)` and `(Xⁿ, Xⁿ ∖ {x})`, and on the cellular
chain group the map to the local homology of the skeleton reads off the `i`-th coordinate
(`TauCeti.singularHomologyMap_skeletonPairToComplSingleton_eq_repr_smul`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2 (cellular homology) and Section 3.3 (local homology).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The inclusion of pairs `(Xⁿ, Xⁿ ∖ {x}) ⟶ (C, C ∖ {x})` of the local pair of the `n`-skeleton
at a point `x` into the local pair of the whole complex. -/
def skeletonComplSingletonToComplex {n : ℕ} (x : C) (hx : (x : X) ∈ skeletonLT C (n + 1)) :
    TopPair.ofSubset ({⟨x, hx⟩}ᶜ : Set (skeletonObj C (n + 1))) ⟶
      TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C)) :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C _).subset_complex))
    fun _ hy h ↦ hy (Subtype.ext (congrArg Subtype.val (Set.eq_of_mem_singleton h) :))

/-- The ambient component of `TauCeti.skeletonComplSingletonToComplex` is the inclusion of the
skeleton. -/
@[simp]
lemma skeletonComplSingletonToComplex_fst {n : ℕ} (x : C) (hx : (x : X) ∈ skeletonLT C (n + 1)) :
    TopPair.Hom.fst (skeletonComplSingletonToComplex C x hx) =
      TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C _).subset_complex) :=
  TopPair.ofSubsetMap_fst _ _

/-- The inclusion of pairs `(C, X⁻¹) ⟶ (C, C ∖ {x})` for a point `x` outside the base `X⁻¹`. -/
def complexBasePairToComplSingleton (x : C) (hx : (x : X) ∉ (skeletonLT C 0 : Set X)) :
    complexBasePair C ⟶ TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C)) :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun y ↦ ⟨⟨y.val, (skeletonLT C 0).subset_complex y.property⟩,
      fun h ↦ hx (congrArg Subtype.val h ▸ y.property)⟩, by fun_prop⟩) rfl

/-- The ambient component of `TauCeti.complexBasePairToComplSingleton` is the identity. -/
@[simp]
lemma complexBasePairToComplSingleton_fst (x : C) (hx : (x : X) ∉ (skeletonLT C 0 : Set X)) :
    TopPair.Hom.fst (complexBasePairToComplSingleton C x hx) = 𝟙 _ :=
  (rfl)

/-- The two ways from `(Xⁿ, X⁻¹)` to `(C, C ∖ {x})`, through `(C, X⁻¹)` and through the local pair
of the skeleton, agree: both are the inclusion of the skeleton. -/
private lemma skeletonBasePairToComplex_comp_complexBasePairToComplSingleton {n : ℕ}
    {i : cell C n} (x : C) (hx : (x : X) ∈ openCell n i) :
    skeletonBasePairToComplex C n ≫ complexBasePairToComplSingleton C x
        (fun h ↦ notMem_skeletonLT_of_mem_openCell n hx
          (skeletonLT_zero_subset_skeletonLT C n h)) =
      skeletonBasePairToSkeletonPair C n ≫
        skeletonPairToComplSingleton C ⟨x, openCell_subset_skeletonLT n i hx⟩
          (notMem_skeletonLT_of_mem_openCell n hx) ≫
        skeletonComplSingletonToComplex C x (openCell_subset_skeletonLT n i hx) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    skeletonBasePairToComplex_fst, complexBasePairToComplSingleton_fst,
    skeletonBasePairToSkeletonPair_fst, skeletonPairToComplSingleton_fst,
    skeletonComplSingletonToComplex_fst, Category.comp_id, Category.id_comp]
  -- the remaining composite `𝟙 ≫ ι` is formed in `TopCat` over the objects
  -- `(skeletonBasePair C n).fst` and `(skeletonPair C n).fst`, which are `skeletonObj C (n + 1)`
  -- only after unfolding, so `rw [Category.id_comp]` does not match it syntactically
  exact (Category.id_comp _).symm

section Coefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The local class of a cell in the local homology of the complex.** For a point `x` of the
open `n`-cell `i` of a relative CW complex `C`, the image of the fundamental class of `(Dⁿ, Sⁿ⁻¹)`
under the characteristic map of `i`, read in the local homology `Hₙ(C, C ∖ {x})`: the local class
`TauCeti.cellLocalClass` of `i` at `x`, pushed from the `n`-skeleton into `C`. -/
def complexCellLocalClass {n : ℕ} {i : cell C n} (x : C) (hx : (x : X) ∈ openCell n i) :
    R ⟶ (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomology R n :=
  cellLocalClass C R (⟨x, openCell_subset_skeletonLT n i hx⟩ : skeletonObj C (n + 1)) hx ≫
    TopPair.singularHomologyMap
      (skeletonComplSingletonToComplex C x (openCell_subset_skeletonLT n i hx)) R n

/-- `TauCeti.complexCellLocalClass` is the local class of the cell in the skeleton followed by
the inclusion of the skeleton. -/
lemma complexCellLocalClass_def {n : ℕ} {i : cell C n} (x : C) (hx : (x : X) ∈ openCell n i) :
    complexCellLocalClass C R x hx =
      cellLocalClass C R (⟨x, openCell_subset_skeletonLT n i hx⟩ : skeletonObj C (n + 1))
          hx ≫
        TopPair.singularHomologyMap
          (skeletonComplSingletonToComplex C x (openCell_subset_skeletonLT n i hx)) R n :=
  (rfl)

/-- The map `Hₙ(C) ⟶ Hₙ(C, C ∖ {x})` factors through `Hₙ(C, X⁻¹)`. -/
private lemma singularHomologyπ_comp_singularHomologyMap_complexBasePairToComplSingleton
    (x : C) (hx : (x : X) ∉ (skeletonLT C 0 : Set X)) (n : ℕ) :
    (complexBasePair C).singularHomologyπ R n ≫
        TopPair.singularHomologyMap (complexBasePairToComplSingleton C x hx) R n =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomologyπ R n := by
  have hid : SSet.homologyMap (TopCat.toSSet.map
      (TopPair.Hom.fst (complexBasePairToComplSingleton C x hx))) R n = 𝟙 _ := by
    rw [complexBasePairToComplSingleton_fst]
    exact (congrArg (SSet.homologyMap · R n) (TopCat.toSSet.map_id _)).trans
      (SSet.homologyMap_id _ R n)
  rw [← TopPair.singularHomologyπ_naturality, hid]
  exact Category.id_comp _

end Coefficients

section Ring

variable (R : Type w) [Ring R] {n : ℕ}

/-- **Cellular coordinates in the local homology of a relative CW complex.** Let `x` be a point of
the open `n`-cell `i` of a relative CW complex `C`, and `z` a cellular `n`-cycle with chain `c`.
The cellular–singular comparison `TauCeti.cellularSingularHomologyIso` sends the class of `z` to a
class of `Hₙ(C, X⁻¹)` whose image in the local homology `Hₙ(C, C ∖ {x})` is the `i`-th cellular
coordinate of `c` times the local class `TauCeti.complexCellLocalClass` of `i` at `x`. -/
theorem singularHomologyMap_complexBasePairToComplSingleton_cellularSingularHomologyIso_hom
    {i : cell C n} (x : C) (hx : (x : X) ∈ openCell n i)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) (ModuleCat.of R R) n)]
    (z : (cellularChainComplex C (ModuleCat.of R R)).cycles n)
    {c : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)}
    (hz : (cellularChainComplex C (ModuleCat.of R R)).iCycles n z =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm c) :
    TopPair.singularHomologyMap (complexBasePairToComplSingleton C x
        (fun h ↦ notMem_skeletonLT_of_mem_openCell n hx
          (skeletonLT_zero_subset_skeletonLT C n h))) (ModuleCat.of R R) n
        ((cellularSingularHomologyIso C (ModuleCat.of R R) n).hom
          ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n z)) =
      (cellularChainBasis C R n).repr c i • complexCellLocalClass C (ModuleCat.of R R) x hx 1 := by
  -- the chain of `z` is the image of its class in `Hₙ(Xⁿ, X⁻¹)`
  have hc : TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C n) (ModuleCat.of R R) n
      ((cellularCyclesIso C (ModuleCat.of R R) n).hom z) = c := by
    have := ConcreteCategory.congr_hom
      (cellularCyclesIso_inv_comp_iCycles C (ModuleCat.of R R) n)
      ((cellularCyclesIso C (ModuleCat.of R R) n).hom z)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply, hz] at this
    exact (ConcreteCategory.injective_of_mono_of_preservesPullback (eqToHom _) this).symm
  -- the class of `z` in `Hₙ(C, C ∖ {x})` is the image of its class in `Hₙ(Xⁿ, X⁻¹)` under the
  -- inclusion, which factors through `Hₙ(Xⁿ, Xⁿ⁻¹)` and `Hₙ(Xⁿ, Xⁿ ∖ {x})`
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    homologyπ_comp_cellularSingularHomologyIso_hom_assoc, ← TopPair.singularHomologyMap_comp,
    skeletonBasePairToComplex_comp_complexBasePairToComplSingleton C x hx,
    TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  simp only [ConcreteCategory.comp_apply]
  rw [hc, singularHomologyMap_skeletonPairToComplSingleton_eq_repr_smul, map_smul,
    complexCellLocalClass_def, ConcreteCategory.comp_apply]

end Ring

section Absolute

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  (R : Type w) [Ring R] {n : ℕ}

/-- **Cellular coordinates in the local homology of the complex.** Let `x` be a point of the open
`n`-cell `i` of a CW complex `C`, and `z` a cellular `n`-cycle with chain `c`. The cellular–singular
comparison `TauCeti.cellularSingularHomologyIsoOfCWComplex` sends the class of `z` to a class of
`Hₙ(C)` whose image in the local homology `Hₙ(C, C ∖ {x})` is the `i`-th cellular coordinate of `c`
times the local class `TauCeti.complexCellLocalClass` of `i` at `x`. -/
theorem singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ {i : cell C n}
    (x : C) (hx : (x : X) ∈ openCell n i)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) (ModuleCat.of R R) n)]
    (z : (cellularChainComplex C (ModuleCat.of R R)).cycles n)
    {c : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R)}
    (hz : (cellularChainComplex C (ModuleCat.of R R)).iCycles n z =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm c) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C))).singularHomologyπ (ModuleCat.of R R) n
        ((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n).hom
          ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n z)) =
      (cellularChainBasis C R n).repr c i • complexCellLocalClass C (ModuleCat.of R R) x hx 1 := by
  -- the map `Hₙ(C) ⟶ Hₙ(C, C ∖ {x})` factors through `Hₙ(C, X⁻¹)`, where the absolute comparison
  -- becomes the relative one
  refine (ConcreteCategory.congr_hom
    (((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n).hom ≫=
      (singularHomologyπ_comp_singularHomologyMap_complexBasePairToComplSingleton C
        (ModuleCat.of R R) x (fun h ↦ notMem_skeletonLT_of_mem_openCell n hx
          (skeletonLT_zero_subset_skeletonLT C n h)) n).symm).trans
      (cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ_assoc C
        (ModuleCat.of R R) n _)) _).trans ?_
  exact singularHomologyMap_complexBasePairToComplSingleton_cellularSingularHomologyIso_hom
    C R x hx z hz

end Absolute

end TauCeti
