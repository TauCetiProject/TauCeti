/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map

/-!
# Naturality of the cellular–singular homology comparison

The cellular–singular comparison intertwines the homology map of a cellular chain map with the
relative singular homology map of the original continuous map. Thus it compares the functorial
homology theories, including their maps, rather than only their objects in each degree.

The underlying identification of cellular cycles with the homology of a skeleton relative
to the base is natural without a dimension bound. Both squares use the restrictions of the
original map to pairs, and require neither finite cell sets nor chosen singular representatives.
Coefficients are any object of an abelian category with coproducts exact for the cell sets
of both complexes.

The source is A. Hatcher, *Algebraic Topology*, Section 2.2, Theorem 2.35 and the discussion
of cellular maps following it. The comparison maps and their formulas on cycles are those
of `TauCeti.cellularCyclesIso` and `TauCeti.cellularSingularHomologyIso`. For absolute CW
complexes, the comparison `TauCeti.cellularSingularHomologyIsoOfCWComplex` with ordinary singular
homology is natural for the same reason
(`TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality`).

With coefficients in a ring, a cellular map that carries the characteristic map of a cell to a
self-map of degree `c` of the disk pair followed by the characteristic map of another cell sends
the basis vector of the first cell to `c` times that of the second
(`TauCeti.cellularChainGroupMap_cellularChainBasis_of_comp_eq`), and its effect on singular
homology classes is computed on cellular cycles
(`TauCeti.singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ`).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex HomologicalComplex

universe w v u

namespace TauCeti

variable {X Y : Type w} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] {D : Set X} {E : Set Y}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
  [∀ m, HasExactColimitsOfShape (Discrete (cell C' m)) A]

/-- The identification of cellular cycles with the homology of the skeleton relative to
the base is natural under cellular maps, without a dimension bound. -/
@[reassoc]
lemma cellularCyclesIso_hom_naturality (n : ℕ) :
    cyclesMap (cellularChainComplexMap C C' hf R) n ≫ (cellularCyclesIso C' R n).hom =
      (cellularCyclesIso C R n).hom ≫
        (skeletonBasePair C n).singularHomologyMap (skeletonBasePairMap C C' hf n) R n := by
  apply (cancel_epi (cellularCyclesIso C R n).inv).1
  apply (cancel_mono ((cellularCyclesIso C' R n).inv ≫
    (cellularChainComplex C' R).iCycles n)).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [cyclesMap_i, cellularCyclesIso_inv_comp_iCycles_assoc,
    cellularCyclesIso_inv_comp_iCycles, cellularChainComplexMap_f]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cellularChainGroupMap_def, ← TopPair.singularHomologyMap_comp_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, skeletonBasePairMap_comp_toSkeletonPair]

/-- The inverse identification from relative skeletal homology to cellular cycles is natural
under cellular maps, without a dimension bound. -/
@[reassoc]
lemma cellularCyclesIso_inv_naturality (n : ℕ) :
    (skeletonBasePair C n).singularHomologyMap (skeletonBasePairMap C C' hf n) R n ≫
        (cellularCyclesIso C' R n).inv =
      (cellularCyclesIso C R n).inv ≫ cyclesMap (cellularChainComplexMap C C' hf R) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (cellularCyclesIso_hom_naturality C C' hf R n).symm

variable (n : ℕ)
  [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C (n + 1)) R n)]
  [IsIso ((skeletonBasePair C' (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C' (n + 1)) R n)]

/-- The cellular–singular comparison is natural under cellular maps of relative CW complexes.
The singular map is induced by the original map of the whole pairs. -/
@[reassoc]
lemma cellularSingularHomologyIso_hom_naturality :
    homologyMap (cellularChainComplexMap C C' hf R) n ≫
        (cellularSingularHomologyIso C' R n).hom =
      (cellularSingularHomologyIso C R n).hom ≫
        (complexBasePair C).singularHomologyMap (complexBasePairMap C C' hf) R n := by
  apply (cancel_epi ((cellularChainComplex C R).homologyπ n)).1
  simp only [homologyπ_naturality_assoc,
    homologyπ_comp_cellularSingularHomologyIso_hom,
    homologyπ_comp_cellularSingularHomologyIso_hom_assoc,
    cellularCyclesIso_hom_naturality_assoc]
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    skeletonBasePairMap_comp_toComplex]

/-- The inverse cellular–singular comparison is natural under cellular maps of relative CW
complexes. -/
@[reassoc]
lemma cellularSingularHomologyIso_inv_naturality :
    (complexBasePair C).singularHomologyMap (complexBasePairMap C C' hf) R n ≫
        (cellularSingularHomologyIso C' R n).inv =
      (cellularSingularHomologyIso C R n).inv ≫
        homologyMap (cellularChainComplexMap C C' hf R) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (cellularSingularHomologyIso_hom_naturality C C' hf R n).symm

section Absolute

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C']
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]
  [∀ m, HasExactColimitsOfShape (Discrete (cell C' m)) A] (n : ℕ)
  [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C (n + 1)) R n)]
  [IsIso ((skeletonBasePair C' (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C' (n + 1)) R n)]

/-- The comparison of cellular homology of a CW complex with its ordinary singular homology is
natural under cellular maps. -/
@[reassoc]
lemma cellularSingularHomologyIsoOfCWComplex_hom_naturality :
    homologyMap (cellularChainComplexMap C C' hf R) n ≫
        (cellularSingularHomologyIsoOfCWComplex C' R n).hom =
      (cellularSingularHomologyIsoOfCWComplex C R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map f := by
  apply (cancel_mono ((complexBasePair C').singularHomologyπ R n)).1
  have h := TopPair.singularHomologyπ_naturality (complexBasePairMap C C' hf) (R := R) n
  rw [complexBasePairMap_fst] at h
  -- The source of `singularHomologyπ` is the homology of the singular simplicial set, which is
  -- `((singularHomologyFunctor A n).obj R).obj` of the space only up to unfolding, so the
  -- composites below are reassociated by terms rather than by `rw` or `simp`.
  calc _ = homologyMap (cellularChainComplexMap C C' hf R) n ≫
          (cellularSingularHomologyIso C' R n).hom :=
        (Category.assoc _ _ _).trans (homologyMap _ n ≫=
          cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ C' R n)
    _ = (cellularSingularHomologyIso C R n).hom ≫
          (complexBasePair C).singularHomologyMap (complexBasePairMap C C' hf) R n :=
        cellularSingularHomologyIso_hom_naturality C C' hf R n
    _ = _ := by
      rw [← cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ C R n]
      exact (Category.assoc _ _ _).trans
        (((cellularSingularHomologyIsoOfCWComplex C R n).hom ≫= h.symm).trans
          (Category.assoc _ _ _).symm)

end Absolute

section Basis

/-! ### Cellular basis vectors and cycles with coefficients in a ring -/

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {E : Set Y} (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]
  {φ : TopCat.of C ⟶ TopCat.of C'} (hφ : IsCellular C C' φ) (R : Type w) [Ring R]

/-- The cellular basis vector of a cell is the image of the generator of `Hₙ(Dⁿ, Sⁿ⁻¹; R)` under
the characteristic map of the cell. -/
theorem cellularChainBasis_eq_singularHomologyMap_characteristicCellPairMap {n : ℕ}
    (j : cell C n) :
    cellularChainBasis C R n j = TopPair.singularHomologyMap (characteristicCellPairMap C j)
      (ModuleCat.of R R) n ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) n).inv 1) := by
  rw [cellularChainBasis_apply, ← ModuleCat.comp_apply,
    ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap,
    ModuleCat.comp_apply]

/-- If a cellular map carries the characteristic map of an `n`-cell `j` to a self-map `ψ` of the
disk pair followed by the characteristic map of an `n`-cell `j'`, and `ψ` acts on `Hₙ(Dⁿ, Sⁿ⁻¹; R)`
by an integer `c`, then the induced map on cellular chains sends the basis vector of `j` to `c`
times that of `j'`. -/
theorem cellularChainGroupMap_cellularChainBasis_of_comp_eq {n : ℕ} {j : cell C n}
    {j' : cell C' n} (ψ : diskBoundaryPair.{w} n ⟶ diskBoundaryPair.{w} n) {c : ℤ}
    (hψ : TopPair.singularHomologyMap ψ (ModuleCat.of R R) n = c • 𝟙 _)
    (hj : characteristicCellPairMap C j ≫ skeletonPairMap C C' hφ n =
      ψ ≫ characteristicCellPairMap C' j') :
    cellularChainGroupMap C C' hφ (ModuleCat.of R R) n (cellularChainBasis C R n j) =
      c • cellularChainBasis C' R n j' := by
  rw [cellularChainBasis_eq_singularHomologyMap_characteristicCellPairMap,
    cellularChainBasis_eq_singularHomologyMap_characteristicCellPairMap, cellularChainGroupMap_def,
    ← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp, hj,
    TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, hψ, ← map_zsmul]
  -- The morphism `c • 𝟙 _` of modules acts on elements as `c • ·` by definition.
  rfl

end Basis

section CycleClass

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C']
  {φ : TopCat.of C ⟶ TopCat.of C'} (hφ : IsCellular C C' φ) (R : Type w) [Ring R] (n : ℕ)
  [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C (n + 1)) (ModuleCat.of R R) n)]
  [IsIso ((skeletonBasePair C' (n + 1)).singularHomologyMap
    (skeletonBasePairToComplex C' (n + 1)) (ModuleCat.of R R) n)]

/-- A cellular map `φ` sends the singular homology class of a cellular cycle with chain `x` to the
class of any cellular cycle whose chain is the image of `x` under `φ`. -/
theorem singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ
    {x : (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat.{w} R)}
    (z : (cellularChainComplex C (ModuleCat.of R R)).cycles n)
    (hz : (cellularChainComplex C (ModuleCat.of R R)).iCycles n z =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm x)
    (z' : (cellularChainComplex C' (ModuleCat.of R R)).cycles n)
    (hz' : (cellularChainComplex C' (ModuleCat.of R R)).iCycles n z' =
      eqToHom (cellularChainComplex_X C' (ModuleCat.of R R) n).symm
        (cellularChainGroupMap C C' hφ (ModuleCat.of R R) n x)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map φ
        ((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n).hom
          ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n z)) =
      (cellularSingularHomologyIsoOfCWComplex C' (ModuleCat.of R R) n).hom
        ((cellularChainComplex C' (ModuleCat.of R R)).homologyπ n z') := by
  rw [← ConcreteCategory.comp_apply,
    ← cellularSingularHomologyIsoOfCWComplex_hom_naturality _ _ hφ, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (HomologicalComplex.homologyπ _ n),
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 2
  refine (ModuleCat.mono_iff_injective ((cellularChainComplex C' _).iCycles n)).1 inferInstance ?_
  rw [hz', ← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
    ConcreteCategory.comp_apply, hz, cellularChainComplexMap_f, ← ConcreteCategory.comp_apply,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ConcreteCategory.comp_apply]

end CycleClass

end TauCeti
