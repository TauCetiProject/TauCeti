/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Boundary
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Basic

/-!
# Relative CW complexes with all cells attached along the base

Suppose each cell of a relative CW complex `(C, D)` is attached directly along the base,
`∂eᵢ ⊆ D`. Such a complex is `D` with a family of discs glued on independently, as happens across
a critical level of a Morse function, where one disc is attached along the lower sublevel at each
critical point. All of its cellular differentials vanish
(`TauCeti.cellularChainComplex_d_eq_zero_of_cellFrontier_subset`), so its relative
homology is the cellular chain group: `Hₙ(C, D; R)` is the coproduct of one copy of `R` for each
`n`-cell (`TauCeti.nonempty_singularHomology_complexBasePair_iso_sigma`), and for free coefficients
over a ring with the strong rank condition its `finrank` is the number of `n`-cells times the
`finrank` of the coefficients
(`TauCeti.finrank_singularHomology_complexBasePair_of_cellFrontier_subset`). This sharpens the
weak Morse inequality `TauCeti.finrank_singularHomology_complexBasePair_le` of a general CW pair
to an equality.

The free generators are induced by maps. The characteristic map of a cell attached along the base
is a map of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (C, D)` (`TauCeti.characteristicCellBasePairMap`), and these maps
induce an isomorphism `∐ⱼ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(C, D; R)`
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_characteristicCellBasePairMap`). The same holds for
a space `T` which strong deformation retracts onto `C`: maps `(Dⁿ, Sⁿ⁻¹) ⟶ (T, D)` given on the
disk by the characteristic maps induce `∐ⱼ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(T, D; R)`
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_of_homotopyRel`). Across a critical level of a Morse
function this identifies each summand of the relative homology with the cell of one critical point.

## Main definitions

* `TauCeti.characteristicCellBasePairMap`: the characteristic map of a cell attached along the
  base, as a map of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (C, D)`.

## Main results

* `TauCeti.nonempty_singularHomology_complexBasePair_iso_sigma` and
  `TauCeti.finrank_singularHomology_complexBasePair_of_cellFrontier_subset`: the relative homology
  of such a complex is free on its cells.
* `TauCeti.isIso_sigmaDesc_singularHomologyMap_characteristicCellBasePairMap`: the characteristic
  maps of the `n`-cells induce an isomorphism onto `Hₙ(C, D)`.
* `TauCeti.isIso_sigmaDesc_singularHomologyMap_of_homotopyRel`: the same for a space strong
  deformation retracting onto the complex.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the cellular boundary formula and Theorem 2.35.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5, for the homology of a space with cells attached along a subspace.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A]

/-- If every cell is attached along the base, the cellular homology in degree `n` is the cellular
chain group. -/
private def cellularHomologyIsoXOfCellFrontierSubset
    (h : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (n : ℕ) :
    (cellularChainComplex C R).homology n ≅ (cellularChainComplex C R).X n :=
  ((cellularChainComplex C R).isoHomologyπ _ n rfl
      (cellularChainComplex_d_eq_zero_of_cellFrontier_subset C R h _ n)).symm ≪≫
    (cellularChainComplex C R).iCyclesIso n _ rfl
      (cellularChainComplex_d_eq_zero_of_cellFrontier_subset C R h n _)

/-- **The relative homology of a complex attached along its base.** If the boundary sphere of
every cell of the relative CW complex `(C, D)` lies in `D`, then `Hₙ(C, D; R)` is the coproduct of
one copy of `R` for each `n`-cell. As for `TauCeti.cellularSingularHomologyIso`, the inclusion of
the `(n + 1)`-skeleton must induce an isomorphism on `Hₙ`, which holds for every
finite-dimensional complex and, when sequential colimits are exact in `A`, for every complex. -/
theorem nonempty_singularHomology_complexBasePair_iso_sigma
    (h : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (n : ℕ)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)] :
    Nonempty ((complexBasePair C).singularHomology R n ≅ ∐ fun _ : cell C n ↦ R) :=
  ⟨(cellularSingularHomologyIso C R n).symm ≪≫ cellularHomologyIsoXOfCellFrontierSubset C R h n ≪≫
    eqToIso (cellularChainComplex_X C R n) ≪≫ cellularChainGroupIso C R n⟩

/-- **The relative homology of a complex attached along its base is free on its cells.** If the
boundary sphere of every cell of the relative CW complex `(C, D)` lies in `D`, then
`finrank Hₙ(C, D; M) = #(n-cells) · finrank M` for a free module `M` over a ring with the strong
rank condition. This is meaningful when `M` is finite-dimensional and there are finitely many
`n`-cells; otherwise both sides are `0`. -/
theorem finrank_singularHomology_complexBasePair_of_cellFrontier_subset {k : Type w}
    [Ring k] [StrongRankCondition k] (M : ModuleCat.{w} k) [Module.Free k M]
    (h : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (n : ℕ) :
    finrank k ((complexBasePair C).singularHomology M n : ModuleCat k) =
      Nat.card (cell C n) * finrank k M := by
  rw [← (cellularSingularHomologyIso C M n).toLinearEquiv.finrank_eq,
    (cellularHomologyIsoXOfCellFrontierSubset C M h n).toLinearEquiv.finrank_eq,
    finrank_cellularChainComplex_X]

/-! ### The characteristic maps of cells attached along the base -/

section CharacteristicMap

variable {C}

/-- The attaching map of a cell attached along the base takes values in the base. -/
private lemma coe_cellAttachingMap_mem_skeletonLT_zero {n : ℕ} (j : cell C n)
    (hj : cellFrontier n j ⊆ D) (z : TopCat.diskBoundary.{w} n) :
    (cellAttachingMap j z : X) ∈ (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) := by
  rw [Nat.cast_zero, skeletonLT_zero_eq_base]
  exact hj (range_cellAttachingMap j ▸ Set.mem_range_self z)

/-- The characteristic map of an `n`-cell attached along the base, as a map of pairs
`(Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, X⁻¹)` to the `n`-skeleton relative to the base. -/
private def characteristicCellSkeletonBasePairMap {n : ℕ} (j : cell C n)
    (hj : cellFrontier n j ⊆ D) : diskBoundaryPair.{w} n ⟶ skeletonBasePair C n :=
  TopPair.ofHom (cellDiskHom j)
    (TopCat.ofHom
      { toFun z := ⟨cellAttachingMap j z, coe_cellAttachingMap_mem_skeletonLT_zero j hj z⟩
        continuous_toFun :=
          (continuous_subtypeVal.comp (cellAttachingMap j).hom.continuous).subtype_mk
            (coe_cellAttachingMap_mem_skeletonLT_zero j hj) })
    (by
      ext z
      exact Subtype.ext ((coe_cellAttachingMap_apply j z).trans (coe_cellDiskHom_apply j _).symm))

/-- Read in the pair of consecutive skeleta, the characteristic map of a cell attached along the
base is its characteristic map `TauCeti.characteristicCellPairMap`. -/
private lemma characteristicCellSkeletonBasePairMap_comp_skeletonBasePairToSkeletonPair {n : ℕ}
    (j : cell C n) (hj : cellFrontier n j ⊆ D) :
    characteristicCellSkeletonBasePairMap j hj ≫ skeletonBasePairToSkeletonPair C n =
      characteristicCellPairMap C j :=
  TopPair.hom_ext_of_fst _ <| by
    rw [characteristicCellPairMap_fst, TopPair.Hom.fst_comp]
    exact (congrArg (TopPair.Hom.fst (characteristicCellSkeletonBasePairMap j hj) ≫ ·)
      (skeletonBasePairToSkeletonPair_fst C n)).trans (Category.comp_id (cellDiskHom j))

variable (C) in
/-- **The characteristic map of a cell attached along the base**, as a map of pairs
`(Dⁿ, Sⁿ⁻¹) ⟶ (C, D)` from the Euclidean disk pair to the complex relative to its base: the
characteristic map of the cell, read on the Euclidean disk through `TauCeti.cellDiskHom`, which
sends the boundary sphere into the base `D` because the cell is attached along `D`. -/
def characteristicCellBasePairMap {n : ℕ} (j : cell C n) (hj : cellFrontier n j ⊆ D) :
    diskBoundaryPair.{w} n ⟶ complexBasePair C :=
  characteristicCellSkeletonBasePairMap j hj ≫ skeletonBasePairToComplex C n

/-- On the ambient spaces, `TauCeti.characteristicCellBasePairMap` is the characteristic map of the
cell, read on the Euclidean disk through `TauCeti.diskHomeomorphClosedBall`. -/
@[simp]
lemma coe_characteristicCellBasePairMap_fst_apply {n : ℕ} (j : cell C n)
    (hj : cellFrontier n j ⊆ D) (z : TopCat.disk.{w} n) :
    (ConcreteCategory.hom (X := TopCat.disk.{w} n) (Y := TopCat.of C)
      (TopPair.Hom.fst (characteristicCellBasePairMap C j hj)) z).val =
      map n j (diskHomeomorphClosedBall n z) := by
  rw [characteristicCellBasePairMap, TopPair.Hom.fst_comp, skeletonBasePairToComplex_fst]
  exact coe_cellDiskHom_apply j z

/-- On the ambient spaces, `TauCeti.characteristicCellBasePairMap` is the characteristic map
`TauCeti.cellDiskHom` of the cell followed by the inclusion of the `n`-skeleton. -/
lemma characteristicCellBasePairMap_fst {n : ℕ} (j : cell C n) (hj : cellFrontier n j ⊆ D) :
    TopPair.Hom.fst (characteristicCellBasePairMap C j hj) =
      cellDiskHom j ≫ TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C _).subset_complex) := by
  rw [characteristicCellBasePairMap, TopPair.Hom.fst_comp, skeletonBasePairToComplex_fst]
  rfl

/-- On the boundary sphere, `TauCeti.characteristicCellBasePairMap` is the attaching map
`TauCeti.cellAttachingMap` of the cell, with values in the base. -/
@[simp]
lemma coe_characteristicCellBasePairMap_snd_apply {n : ℕ} (j : cell C n)
    (hj : cellFrontier n j ⊆ D) (z : TopCat.diskBoundary.{w} n) :
    (ConcreteCategory.hom (X := TopCat.diskBoundary.{w} n) (Y := TopCat.of (skeletonLT C 0))
      (TopPair.Hom.snd (characteristicCellBasePairMap C j hj)) z).val =
      cellAttachingMap j z :=
  (congrArg Subtype.val (ConcreteCategory.congr_hom
    (TopPair.Hom.w (characteristicCellBasePairMap C j hj)) z)).trans <|
    (coe_characteristicCellBasePairMap_fst_apply j hj _).trans (coe_cellAttachingMap_apply j z).symm

variable (C)

/-- **The characteristic maps of a complex attached along its base give its relative homology.**
If the boundary sphere of every `n`-cell of the relative CW complex `(C, D)` lies in `D`, and that
of every `(n + 1)`-cell lies in the `(n - 1)`-skeleton (for instance in `D`), then the
characteristic maps `(Dⁿ, Sⁿ⁻¹) ⟶ (C, D)` of the `n`-cells
(`TauCeti.characteristicCellBasePairMap`) induce an isomorphism
`∐ⱼ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(C, D; R)`. As for
`TauCeti.nonempty_singularHomology_complexBasePair_iso_sigma`, the inclusion of the
`(n + 1)`-skeleton must induce an isomorphism on `Hₙ`, which holds for every finite-dimensional
complex and, when sequential colimits are exact in `A`, for every complex. -/
theorem isIso_sigmaDesc_singularHomologyMap_characteristicCellBasePairMap {n : ℕ}
    (h : ∀ j : cell C n, cellFrontier n j ⊆ D)
    (h' : ∀ j : cell C (n + 1), cellFrontier (n + 1) j ⊆ skeletonLT C n)
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)] :
    IsIso (Sigma.desc fun j : cell C n ↦ (diskBoundaryPair.{w} n).singularHomologyMap
      (characteristicCellBasePairMap C j (h j)) R n) := by
  -- The characteristic maps factor through the pair `(Xⁿ, X⁻¹)`.
  let φ := Sigma.desc fun j : cell C n ↦ (diskBoundaryPair.{w} n).singularHomologyMap
    (characteristicCellSkeletonBasePairMap j (h j)) R n
  let g := (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n
  have hfac : (Sigma.desc fun j : cell C n ↦ (diskBoundaryPair.{w} n).singularHomologyMap
      (characteristicCellBasePairMap C j (h j)) R n) =
        φ ≫ (skeletonBasePair C n).singularHomologyMap (skeletonBasePairToComplex C n) R n := by
    ext j
    simp [φ, characteristicCellBasePairMap, TopPair.singularHomologyMap_comp]
  -- Followed by `Hₙ(Xⁿ, X⁻¹) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹)`, they are the coproduct identification of the
  -- cellular chain group, so `Hₙ(Dⁿ, Sⁿ⁻¹)`-summands map isomorphically onto `Hₙ(Xⁿ, X⁻¹)`.
  have hφg : φ ≫ g =
      (Sigma.mapIso fun _ : cell C n ↦ singularHomologyDiskBoundaryPairIso R n).hom ≫
        (cellularChainGroupIso C R n).inv := by
    ext j
    simp only [φ, g, colimit.ι_desc_assoc, Cofan.mk_ι_app, Sigma.ι_mapIso_hom_assoc,
      ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap,
      Iso.hom_inv_id_assoc, ← TopPair.singularHomologyMap_comp,
      characteristicCellSkeletonBasePairMap_comp_skeletonBasePairToSkeletonPair]
  have : IsIso (φ ≫ g) := hφg ▸ inferInstance
  have : Epi g := epi_of_epi φ g
  have : IsIso g := isIso_of_mono_of_epi g
  have : IsIso φ := IsIso.of_isIso_comp_right φ g
  -- The cellular differential out of degree `n + 1` vanishes, so the connecting morphism of the
  -- triple `(Xⁿ⁺¹, Xⁿ, X⁻¹)` does, and `Hₙ(Xⁿ, X⁻¹) ⟶ Hₙ(Xⁿ⁺¹, X⁻¹)` is an isomorphism.
  have hδ : skeletonBaseTripleδ C R n = 0 := by
    rw [← cancel_mono g, zero_comp,
      ← cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap]
    exact cellularDifferential_eq_zero_of_cellFrontier_subset C R n h'
  have : Mono ((skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n) :=
    (skeletonBaseTriple_singularHomology_exact_inner C R n).mono_g hδ
  have : IsIso ((skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSucc C n) R n) :=
    isIso_of_mono_of_epi _
  rw [hfac, ← skeletonBasePairInclusion_comp_toComplex C n.le_succ,
    skeletonBasePairInclusion_succ, TopPair.singularHomologyMap_comp]
  infer_instance

omit [∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A] in
/-- If `T` strong deformation retracts onto a relative CW complex `C` over `D ⊆ T`, the inclusion of
`(C, D)`, with `D` read as the base `skeletonLT C 0` of the complex, into `(T, D)` induces
isomorphisms on relative homology. -/
private theorem isIso_singularHomologyMap_complexBasePair_ofInclusionMap {T : Set X}
    (hDT : D ⊆ T) (hCT : C ⊆ T) (r : C(T, C))
    (G : ((ContinuousMap.inclusion hCT).comp r).HomotopyRel (ContinuousMap.id T)
      {x | (x : X) ∈ C}) (n : ℕ) :
    IsIso ((complexBasePair C).singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
      (Y := TopCat.of X) _ hDT (ContinuousMap.inclusion hCT)
        fun _ hx ↦ skeletonLT_zero_eq_base.subset hx) R n) := by
  have hg' (x : C) (hx : (x : X) ∈ (skeletonLT C 0 : Set X)) :
      ((ContinuousMap.id C x : C) : X) ∈ D :=
    skeletonLT_zero_eq_base.subset hx
  -- The identity of `C` is an isomorphism of pairs from `(C, skeletonLT C 0)` to `(C, D)`.
  have : IsIso (TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
      (skeletonLT C 0).subset_complex (base_subset_complex (C := C)) (ContinuousMap.id C) hg') := by
    have : IsIso (TopPair.Hom.fst (TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (skeletonLT C 0).subset_complex (base_subset_complex (C := C)) (ContinuousMap.id C)
          hg')) := by
      rw [TopPair.ofInclusionMap_fst]
      exact (inferInstance : IsIso (𝟙 (TopCat.of C)))
    refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun y ↦
      ⟨⟨y.val, skeletonLT_zero_eq_base.symm.subset y.property⟩, Subtype.ext ?_⟩
    exact TopPair.ofInclusionMap_snd_apply _ _ _
  have hfac := TopPair.ofInclusionMap_comp (X := TopCat.of X) (Y := TopCat.of X)
    (Z := TopCat.of X) (hst := (skeletonLT C 0).subset_complex)
    (hst' := base_subset_complex (C := C)) (hst'' := hDT) (ContinuousMap.id C)
    (ContinuousMap.inclusion hCT) hg' fun _ hx ↦ hx
  -- The inclusion of `(C, D)` into `(T, D)` is an isomorphism on homology.
  have := TopPair.isIso_singularHomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of X) base_subset_complex hCT r G R n
  have hcomp : IsIso ((complexBasePair C).singularHomologyMap
      (TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (skeletonLT C 0).subset_complex (base_subset_complex (C := C)) (ContinuousMap.id C) hg' ≫
        TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X) base_subset_complex hDT
          (ContinuousMap.inclusion hCT) fun _ hx ↦ hx) R n) := by
    rw [TopPair.singularHomologyMap_comp]
    infer_instance
  rw [← hfac] at hcomp
  exact hcomp

/-- **A space deformation retracting onto a complex attached along its base.** Let `(C, D)` be a
relative CW complex, and let `T ⊇ C` strong deformation retract onto `C`. Let `χ j` be maps of
pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (T, D)` which on the disk are the characteristic maps of the `n`-cells `j`,
read on the Euclidean disk through `TauCeti.diskHomeomorphClosedBall`; so the `n`-cells are
attached along `D`. If the boundary sphere of every `(n + 1)`-cell lies in the `(n - 1)`-skeleton
(for instance in `D`), then the `χ j` induce an isomorphism `∐ⱼ Hₙ(Dⁿ, Sⁿ⁻¹; R) ≅ Hₙ(T, D; R)`.
As in `TauCeti.isIso_sigmaDesc_singularHomologyMap_characteristicCellBasePairMap`, the inclusion
of the `(n + 1)`-skeleton must induce an isomorphism on `Hₙ`. -/
theorem isIso_sigmaDesc_singularHomologyMap_of_homotopyRel {n : ℕ}
    (h' : ∀ j : cell C (n + 1), cellFrontier (n + 1) j ⊆ skeletonLT C n) {T : Set X}
    (hDT : D ⊆ T) (hCT : C ⊆ T) (r : C(T, C))
    (G : ((ContinuousMap.inclusion hCT).comp r).HomotopyRel (ContinuousMap.id T)
      {x | (x : X) ∈ C})
    [IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) R n)]
    (χ : cell C n → (diskBoundaryPair.{w} n ⟶ TopPair.ofInclusion (X := TopCat.of X) hDT))
    (hχ : ∀ j z, (TopPair.Hom.fst (χ j) z).val = map n j (diskHomeomorphClosedBall n z)) :
    IsIso (Sigma.desc fun j ↦ (diskBoundaryPair.{w} n).singularHomologyMap (χ j) R n) := by
  -- The boundary sphere of each `n`-cell lies in `D`, where `χ j` sends it.
  have h (j : cell C n) : cellFrontier n j ⊆ D := by
    rw [← range_cellAttachingMap]
    rintro _ ⟨z, rfl⟩
    beta_reduce
    rw [(coe_cellAttachingMap_apply j z).trans ((hχ j _).symm.trans
      (congrArg Subtype.val (TopPair.Hom.w_apply (χ j) z)).symm)]
    exact (TopPair.Hom.snd (χ j) z).property
  have hg (x : C) (hx : (x : X) ∈ (skeletonLT C 0 : Set X)) :
      ((ContinuousMap.inclusion hCT x : T) : X) ∈ D :=
    skeletonLT_zero_eq_base.subset hx
  have := isIso_singularHomologyMap_complexBasePair_ofInclusionMap C R hDT hCT r G n
  have := isIso_sigmaDesc_singularHomologyMap_characteristicCellBasePairMap C R h h'
  -- Each `χ j` is the characteristic map of `j` followed by the inclusion of `(C, D)` into
  -- `(T, D)`.
  have hfac : (Sigma.desc fun j ↦ (diskBoundaryPair.{w} n).singularHomologyMap (χ j) R n) =
      (Sigma.desc fun j : cell C n ↦ (diskBoundaryPair.{w} n).singularHomologyMap
        (characteristicCellBasePairMap C j (h j)) R n) ≫
        (complexBasePair C).singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) _ hDT (ContinuousMap.inclusion hCT) hg) R n := by
    ext j
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Sigma.ι_comp_desc,
      ← TopPair.singularHomologyMap_comp]
    congr 1
    refine TopPair.hom_ext_of_fst _ ?_
    ext z
    refine Subtype.ext ((hχ j z).trans ?_)
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    exact (coe_characteristicCellBasePairMap_fst_apply j _ z).symm.trans (congrArg Subtype.val
      (TopPair.ofInclusionMap_fst_apply (X := TopCat.of X) (Y := TopCat.of X)
        (ContinuousMap.inclusion hCT) hg
        (TopPair.Hom.fst (characteristicCellBasePairMap C j (h j)) z))).symm
  rw [hfac]
  infer_instance

end CharacteristicMap

end TauCeti
