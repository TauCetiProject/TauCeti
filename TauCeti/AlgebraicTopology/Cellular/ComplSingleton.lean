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

Let `C` be a CW complex and `x` a point of its open `n`-cell `i`. The local class of `i` at `x`
(`TauCeti.cellLocalClass`) lives in the local homology `Hₙ(Xⁿ, Xⁿ ∖ {x})` of the `n`-skeleton.
Pushing it into the local homology `Hₙ(C, C ∖ {x})` of the whole complex gives
`TauCeti.complexCellLocalClass`: the image of the fundamental class of `(Dⁿ, Sⁿ⁻¹)` under the
characteristic map of `i`, read in `Hₙ(C, C ∖ {x})`.

The main result reads cellular coordinates in the local homology of the whole complex: the
cellular–singular comparison `TauCeti.cellularSingularHomologyIsoOfCWComplex` sends the class of
a cellular `n`-cycle `z` to a class of `Hₙ(C)` whose image in `Hₙ(C, C ∖ {x})` is the `i`-th
cellular coordinate of `z` times `TauCeti.complexCellLocalClass`
(`TauCeti.singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ`).

By the Kronecker pairing, a cohomology class of `C` that comes from `Hⁿ(C, C ∖ {x})` can then be
evaluated on the homology class of a cellular cycle by evaluating its relative lift on the local
class. This applies, for instance, to a relative cup product of classes vanishing on two open sets
that together cover `C ∖ {x}`.

## Main definitions and results

* `TauCeti.skeletonComplSingletonToComplex`: the inclusion `(Xⁿ, Xⁿ ∖ {x}) ⟶ (C, C ∖ {x})`.
* `TauCeti.complexCellLocalClass`: the local class of the cell `i` at `x`, in `Hₙ(C, C ∖ {x})`.
* `TauCeti.singularHomologyπ_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ`: the image of
  the class of a cellular cycle in `Hₙ(C, C ∖ {x})` is its `i`-th coordinate times the local
  class.

## Implementation notes

The class of a cellular cycle is represented in `Hₙ(Xⁿ, ∅)`, and both its image in `Hₙ(C, C ∖ {x})`
and its chain in `Hₙ(Xⁿ, Xⁿ⁻¹)` are images of that representative. The inclusion
`(Xⁿ, ∅) ⟶ (C, C ∖ {x})` factors through `(Xⁿ, Xⁿ⁻¹)` and `(Xⁿ, Xⁿ ∖ {x})`, and on the cellular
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

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- The inclusion of pairs `(Xⁿ, Xⁿ ∖ {x}) ⟶ (C, C ∖ {x})` of the local pair of the `n`-skeleton
at a point `x` into the local pair of the whole complex. -/
def skeletonComplSingletonToComplex {n : ℕ} (x : C) (hx : (x : X) ∈ skeletonLT C (n + 1)) :
    TopPair.ofSubset ({⟨x, hx⟩}ᶜ : Set (skeletonObj C (n + 1))) ⟶
      TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C)) :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C _).subset_complex))
    (TopCat.ofHom ⟨fun y ↦ ⟨⟨y.val.val, (skeletonLT C _).subset_complex y.val.property⟩,
      fun h ↦ y.property (Set.mem_singleton_iff.2 (Subtype.ext
        (show (y.val : X) = x from congrArg Subtype.val (Set.mem_singleton_iff.1 h))))⟩,
      by fun_prop⟩) rfl

section Coefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The local class of a cell in the local homology of the complex.** For a point `x` of the
open `n`-cell `i` of a CW complex `C`, the image of the fundamental class of `(Dⁿ, Sⁿ⁻¹)` under the
characteristic map of `i`, read in the local homology `Hₙ(C, C ∖ {x})`: the local class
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

end Coefficients

/-- The inclusion of pairs `(C, X⁻¹) ⟶ (C, C ∖ {x})` for a point `x` outside the base `X⁻¹`. -/
private def complexBasePairToComplSingleton (x : C) (hx : (x : X) ∉ (skeletonLT C 0 : Set X)) :
    complexBasePair C ⟶ TopPair.ofSubset ({x}ᶜ : Set (TopCat.of C)) :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun y ↦ ⟨⟨y.val, (skeletonLT C 0).subset_complex y.property⟩,
      fun h ↦ hx (congrArg Subtype.val h ▸ y.property)⟩, by fun_prop⟩) rfl

section Ring

variable (R : Type w) [Ring R] {n : ℕ}

/-- The two ways from `(Xⁿ, X⁻¹)` to `(C, C ∖ {x})`, through `(C, X⁻¹)` and through the local pair
of the skeleton, agree: both are the inclusion of the skeleton. -/
private lemma skeletonBasePairToComplex_comp_complexBasePairToComplSingleton {i : cell C n}
    (x : C) (hx : (x : X) ∈ openCell n i) :
    skeletonBasePairToComplex C n ≫ complexBasePairToComplSingleton C x
        (fun h ↦ notMem_skeletonLT_of_mem_openCell n hx
          (skeletonLT_zero_subset_skeletonLT C n h)) =
      skeletonBasePairToSkeletonPair C n ≫
        skeletonPairToComplSingleton C ⟨x, openCell_subset_skeletonLT n i hx⟩
          (notMem_skeletonLT_of_mem_openCell n hx) ≫
        skeletonComplSingletonToComplex C x (openCell_subset_skeletonLT n i hx) := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · ext y
    exfalso
    simpa [skeletonLT_zero_eq_base] using y.property
  · ext y
    simp [skeletonComplSingletonToComplex, complexBasePairToComplSingleton]
    rfl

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
  have h0 : (x : X) ∉ (skeletonLT C 0 : Set X) := fun h ↦
    notMem_skeletonLT_of_mem_openCell n hx (skeletonLT_zero_subset_skeletonLT C n h)
  -- the map `Hₙ(C) ⟶ Hₙ(C, C ∖ {x})` factors through `Hₙ(C, X⁻¹)`
  have hπ := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R)
    (complexBasePairToComplSingleton C x h0) n
  erw [TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp] at hπ
  -- the chain of `z` is the image of its class in `Hₙ(Xⁿ, X⁻¹)`
  have hc : TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C n) (ModuleCat.of R R) n
      ((cellularCyclesIso C (ModuleCat.of R R) n).hom z) = c := by
    have := ConcreteCategory.congr_hom
      (cellularCyclesIso_inv_comp_iCycles C (ModuleCat.of R R) n)
      ((cellularCyclesIso C (ModuleCat.of R R) n).hom z)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply, hz] at this
    exact (ConcreteCategory.injective_of_mono_of_preservesPullback (eqToHom _) this).symm
  have h₁ := ConcreteCategory.congr_hom
    (cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ C (ModuleCat.of R R) n)
    ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n z)
  have h₂ := ConcreteCategory.congr_hom
    (homologyπ_comp_cellularSingularHomologyIso_hom C (ModuleCat.of R R) n) z
  erw [ConcreteCategory.comp_apply] at h₁ h₂
  refine (ConcreteCategory.congr_hom hπ _).trans ?_
  erw [ConcreteCategory.comp_apply, h₁, h₂]
  rw [← ConcreteCategory.comp_apply, Category.assoc, ← TopPair.singularHomologyMap_comp,
    skeletonBasePairToComplex_comp_complexBasePairToComplSingleton C x hx,
    TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  simp only [ConcreteCategory.comp_apply]
  rw [hc, singularHomologyMap_skeletonPairToComplSingleton_eq_repr_smul, map_smul,
    complexCellLocalClass_def, ConcreteCategory.comp_apply]

end Ring

end TauCeti
