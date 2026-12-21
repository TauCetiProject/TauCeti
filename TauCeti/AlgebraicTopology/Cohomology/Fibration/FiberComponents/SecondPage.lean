/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.Cells

/-!
# The row `t = 0` of the second page of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with skeleta `Xⁿ`, and `M` a
module over a commutative ring `R`. The zeroth cohomology of the fibres is a local coefficient
system `H⁰(F) : b ↦ H⁰(p⁻¹(b); R, M)` on `C` (`TauCeti.TopCat.serreFiberCohomologyLocalSystemOn`),
whose fibre over `b` is the module of `M`-valued functions on the path components of `p⁻¹(b)` and
whose monodromy permutes them. This file identifies the row `t = 0` of the second page of the
cohomological Serre spectral sequence with the cohomology of the cellular cochain complex of `C`
with values in this system,

`E₂^{n,0} ≅ Hⁿ(C^•(C, D; H⁰(F)))`

(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology`). The
fibres need not be path connected: for the double cover `S¹ ⟶ S¹` the values are `M²`, whose two
factors the generator of `π₁(S¹)` swaps, and not the constant system `M`. When the fibres are path
connected and `C = B`, the row `t = 0` is `Hⁿ(B; M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`).

* **The first page.** The fibre-evaluation map
  `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` (`TauCeti.TopCat.serreFiberEvaluationMap`),
  which evaluates the class `c (p ∘ σ)` at the initial vertex of a singular simplex `σ`, is an
  isomorphism (`TauCeti.TopCat.isIso_serreFiberEvaluationMap`). Read on the first page, it
  identifies `E₁^{n,0}` with the cellular cochain group of `(C, D)` in degree `n` with values in
  `H⁰(F)` (`TauCeti.TopCat.serreFiberEvaluationFirstPageXIso`).
* **The first differential.** Under these identifications the first differential, the connecting
  morphism of the triple `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, is the cellular coboundary with values
  in `H⁰(F)` (`TauCeti.TopCat.serreFiberEvaluationFirstPageXIso_inv_comp_d`), because the
  fibre-evaluation maps commute with the two
  (`TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`).
* **The second page.** Taking cohomology, `E₂^{n,0}` is the cohomology in degree `n` of the
  cellular cochain complex of `(C, D)` with values in `H⁰(F)`. In degree `0` the differential
  arriving at `E₁^{0,0}` leaves the column `s = -1` of the first page, which vanishes, so the
  comparison of the short complexes of differentials induces an isomorphism on cohomology
  (`HomologicalComplex.homologyIsoOfScMap`).

This is the cohomological counterpart of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology`. The cellular cohomology
with values in a local system is computed by `TauCeti.directCellularCohomologyIso`. The spectral
sequences are indexed as in `TauCeti.filteredSpaceCohomologySpectralSequence`: the first page is the
page numbered `1`, and the classical position `(s, t)` is the position `(s, t)`.

## Main definitions

* `TauCeti.TopCat.serreFiberEvaluationFirstPageXIso`: `E₁^{n,0} ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F))`, through
  the fibre-evaluation map.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology`:
  `E₂^{n,0}` is the cellular cohomology of `(C, D)` with values in `H⁰(F)`.

## Main results

* `TauCeti.TopCat.serreFiberEvaluationFirstPageXIso_inv_comp_d`: the first differential on the row
  `t = 0` is the cellular coboundary with values in `H⁰(F)`.
* `TauCeti.TopCat.homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv`:
  the class of a cellular cocycle goes to the class on the second page of its image under the
  fibre-evaluation map.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D] (hp : serreFibrations p) {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-! ### The first page -/

/-- **The row `t = 0` of the first page.** For a Serre fibration `p` over a relative CW complex
`C`, the object `E₁^{n,0}` of the first page of the cohomological Serre spectral sequence, at
`st = (s, t)` with `s = n` and `t = 0`, is the cellular cochain group `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F))` of `C`
with values in the local system of `H⁰` of the fibres. It is the identification of the first page
with `Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`, followed by the inverse of the fibre-evaluation map
(`TauCeti.TopCat.isIso_serreFiberEvaluationMap`). Unlike
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup`, which is
not known to commute with the first differential, it carries the first differential to the cellular
coboundary (`TauCeti.TopCat.serreFiberEvaluationFirstPageXIso_inv_comp_d`). -/
def serreFiberEvaluationFirstPageXIso (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequence C p R R M).page 1).X st ≅
      directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M 0) n :=
  have := isIso_serreFiberEvaluationMap hp M (C := C) n
  filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) R M
      (monotone_preimageSkeleton p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl (sub_add_cancel _ 1) n
      (by rw [hs, ht, add_zero]) ≪≫
    eqToIso (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) R M n)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (st.1 - 1) (by lia))) ≪≫
    (asIso (serreFiberEvaluationMap p hp M C n)).symm

/-- The inverse of `TauCeti.TopCat.serreFiberEvaluationFirstPageXIso` is the fibre-evaluation map,
followed by the identification of `Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` with the first page. -/
lemma serreFiberEvaluationFirstPageXIso_inv (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n)
    (ht : st.2 = 0) :
    (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv =
      serreFiberEvaluationMap p hp M C n ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) R M n)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (st.1 - 1) (by lia))).symm ≫
        (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) R M
          (monotone_preimageSkeleton p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl
          (sub_add_cancel _ 1) n (by rw [hs, ht, add_zero])).inv :=
  (rfl)

/-- **The first differential on the row `t = 0` is the cellular coboundary.** Under the
identifications `TauCeti.TopCat.serreFiberEvaluationFirstPageXIso` of the row `t = 0` of the first
page with the cellular cochains of `C` with values in `H⁰(F)`, the first differential from
`E₁^{n,0}` to `E₁^{n+1,0}` is the cellular coboundary. -/
@[reassoc]
theorem serreFiberEvaluationFirstPageXIso_inv_comp_d (n : ℕ) (st st' : ℤ × ℤ) (hs : st.1 = n)
    (ht : st.2 = 0) (hs' : st'.1 = (n + 1 : ℕ)) (ht' : st'.2 = 0) :
    (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st st' =
      directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M 0) n ≫
        (serreFiberEvaluationFirstPageXIso C hp M (n + 1) st' hs' ht').inv := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  dsimp only at hs ht hs' ht'
  subst hs ht ht'
  obtain rfl : s' = (n : ℤ) + 1 := by rw [hs']; push_cast; rfl
  -- The first differential is the connecting morphism of the triple of stages of the filtration,
  -- between the identifications of the first page; these are rewritten to the presentations used
  -- by `serreFiberEvaluationFirstPageXIso`, the triple is read as the triple of consecutive
  -- preimages of skeleta, and the fibre-evaluation maps commute with its connecting morphism.
  rw [filteredSpaceCohomologySpectralSequence_first_page_d_eq (ModuleCat.of R R) R M
      (monotone_preimageSkeleton p) n 0 n (by simp),
    filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv_congr (ModuleCat.of R R) R M
      (monotone_preimageSkeleton p) ((n : ℤ) + 1) 0 n ((n : ℤ) + 1) ((n : ℤ) + 1 - 1)
      ((n : ℤ) + 1 - 1 + 1) (by lia) rfl rfl (sub_add_cancel _ 1) (n + 1),
    serreFiberEvaluationFirstPageXIso_inv, serreFiberEvaluationFirstPageXIso_inv,
    filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv_congr (ModuleCat.of R R) R M
      (monotone_preimageSkeleton p) (n : ℤ) 0 ((n : ℤ) - 1) ((n : ℤ) - 1 + 1) ((n : ℤ) - 1)
      (n : ℤ) rfl (sub_add_cancel _ 1) rfl rfl n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]
  rw [TopTriple.singularCohomologyδ_ofInclusions_congr_assoc (ModuleCat.of R R) R M _ _
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C (n + 1)))
    (preimageSkeleton_eq_preimage_skeletonLT p n _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1 + 1) _ (by lia)) n _ rfl, eqToHom_refl,
    Category.id_comp, reassoc_of% serreFiberEvaluationMap_comp_singularCohomologyδ hp M C n]
  simp only [eqToHom_trans_assoc]

/-! ### The second page -/

/-- **The fibre-evaluation image of a cellular cocycle is a cycle of the first page.** A cellular
cocycle of `C` with values in `H⁰(F)`, sent to `E₁^{n,0}` through the fibre-evaluation map, is
killed by the first differential. -/
@[reassoc]
lemma iCycles_comp_serreFiberEvaluationFirstPageXIso_inv_comp_d (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).iCycles n ≫
        eqToHom (directCellularCochainComplex_X C _ n) ≫
        (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st (st.1 + 1, st.2) = 0 := by
  have h := (directCellularCochainComplex C
    (serreFiberCohomologyLocalSystemOn C R hp M 0)).iCycles_d n (n + 1)
  rw [directCellularCochainComplex_d, ← Category.assoc, ← Category.assoc] at h
  rw [serreFiberEvaluationFirstPageXIso_inv_comp_d C hp M n st (st.1 + 1, st.2) hs ht
    (by dsimp only; lia) ht, ← Category.assoc, ← Category.assoc,
    (cancel_mono (eqToHom _)).1 (h.trans zero_comp.symm), zero_comp]

/-- The identification of the term of degree `n` of the cellular cochain complex of `C` with values
in `H⁰(F)` with `E₁^{n,0}`. -/
private def rowXIso (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).X n ≅
      ((serreCohomologySpectralSequence C p R R M).page 1).X st :=
  eqToIso (directCellularCochainComplex_X C _ n) ≪≫
    (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).symm

/-- Under `rowXIso`, the differential of the cellular cochain complex is the first differential. -/
@[reassoc]
private lemma rowXIso_hom_comp_d (n : ℕ) (st st' : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0)
    (hs' : st'.1 = (n + 1 : ℕ)) (ht' : st'.2 = 0) :
    (rowXIso C hp M n st hs ht).hom ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st st' =
      (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).d n (n + 1) ≫
        (rowXIso C hp M (n + 1) st' hs' ht').hom := by
  simp [rowXIso, directCellularCochainComplex_d,
    serreFiberEvaluationFirstPageXIso_inv_comp_d C hp M n st st' hs ht hs' ht']

/-- The comparison of the cellular cochains in degree `n - 1` with the source `(s - 1, 0)` of the
differential arriving at `E₁^{n,0}`: zero for `n = 0`, where that source lies in the column
`s = -1` and vanishes, and otherwise the identification of `E₁^{n-1,0}`. -/
private def firstMap : (n : ℕ) → (st : ℤ × ℤ) → st.1 = n → st.2 = 0 →
    ((directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).X (n - 1) ⟶
      ((serreCohomologySpectralSequence C p R R M).page 1).X (st.1 - 1, st.2))
  | 0, _, _, _ => 0
  | m + 1, st, hs, ht =>
    ((directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).XIsoOfEq
      (by lia : m + 1 - 1 = m)).hom ≫
      (rowXIso C hp M m (st.1 - 1, st.2) (by dsimp only; lia) (by dsimp only; lia)).hom

/-- The comparison `firstMap` is an epimorphism: its target is zero for `n = 0`, and it is an
isomorphism otherwise. -/
private lemma epi_firstMap (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    Epi (firstMap C hp M n st hs ht) := by
  cases n with
  | zero => exact ⟨fun _ _ _ ↦ (isZero_serreCohomologySpectralSequence_page_one_X_of_neg R R M C
      (st.1 - 1) st.2 (by lia)).eq_of_src _ _⟩
  | succ m => exact inferInstanceAs (Epi (Iso.hom _ ≫ Iso.hom _))

/-- The differential arriving at degree `n` of the cellular cochain complex, transported along
`firstMap` and `rowXIso`, is the first differential arriving at `E₁^{n,0}`. -/
private lemma firstMap_comp_d (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    firstMap C hp M n st hs ht ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d (st.1 - 1, st.2) st =
      (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).d (n - 1) n ≫
        (rowXIso C hp M n st hs ht).hom := by
  cases n with
  | zero =>
    simp only [firstMap, zero_comp]
    rw [HomologicalComplex.shape _ (0 - 1) 0 (by simp), zero_comp]
  | succ m =>
    simp only [firstMap, Category.assoc]
    rw [rowXIso_hom_comp_d C hp M m (st.1 - 1, st.2) st (by dsimp only; lia) (by dsimp only; lia)
      hs ht, HomologicalComplex.XIsoOfEq_hom_comp_d_assoc]

/-- The morphism from the short complex of the cellular cochains of `C` with values in `H⁰(F)`
around degree `n` to the short complex of the first page around `E₁^{n,0}`. Its first component is
an epimorphism (`epi_firstMap`) and its last two are isomorphisms. -/
private def shortComplexHom (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).sc'
        (n - 1) n (n + 1) ⟶
      ((serreCohomologySpectralSequence C p R R M).page 1).sc' (st.1 - 1, st.2) st
        (st.1 + 1, st.2) where
  τ₁ := firstMap C hp M n st hs ht
  τ₂ := (rowXIso C hp M n st hs ht).hom
  τ₃ := (rowXIso C hp M (n + 1) (st.1 + 1, st.2) (by dsimp only; lia) ht).hom
  comm₁₂ := firstMap_comp_d C hp M n st hs ht
  comm₂₃ := rowXIso_hom_comp_d C hp M n st (st.1 + 1, st.2) hs ht (by dsimp only; lia) ht

/-- The first component of `shortComplexHom` is an epimorphism. -/
private instance (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    Epi (shortComplexHom C hp M n st hs ht).τ₁ :=
  epi_firstMap C hp M n st hs ht

/-- The middle component of `shortComplexHom` is an isomorphism. -/
private instance (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    IsIso (shortComplexHom C hp M n st hs ht).τ₂ :=
  inferInstanceAs (IsIso (Iso.hom _))

/-- The last component of `shortComplexHom` is a monomorphism. -/
private instance (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    Mono (shortComplexHom C hp M n st hs ht).τ₃ :=
  inferInstanceAs (Mono (Iso.hom _))

/-- **The row `t = 0` of the second page is cellular cohomology with values in `H⁰(F)`.** For a
Serre fibration `p` over a relative CW complex `C`, the object `E₂^{n,0}` of the second page of the
cohomological Serre spectral sequence, at `st = (s, t)` with `s = n` and `t = 0`, is the cohomology
in degree `n` of the cellular cochain complex of `C` with values in the local system
`H⁰(F) : b ↦ H⁰(p⁻¹(b); R, M)`. The fibres need not be path connected. -/
def serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).homology n :=
  ((serreCohomologySpectralSequence C p R R M).iso 1 2 st rfl le_rfl).symm ≪≫
    (HomologicalComplex.homologyIsoOfScMap _ _ (by cases n <;> simp) (by simp)
      ((ComplexShape.up' _).prev_eq' (Prod.ext (by simp) (by simp)))
      ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp)))
      (shortComplexHom C hp M n st hs ht)).symm

/-- **The second-page identification on classes of cocycles.** The class of a cellular cocycle of
`C` with values in `H⁰(F)` is sent by the inverse of
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology` to the class
on the second page of its image under the fibre-evaluation map, a cycle of the first page. -/
@[reassoc]
lemma homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv
    (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).homologyπ n ≫
        (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
          ht).inv =
      ((serreCohomologySpectralSequence C p R R M).page 1).liftCycles
          ((directCellularCochainComplex C
            (serreFiberCohomologyLocalSystemOn C R hp M 0)).iCycles n ≫
            eqToHom (directCellularCochainComplex_X C _ n) ≫
            (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv)
          (st.1 + 1, st.2) ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp)))
          (by simp only [Category.assoc,
            iCycles_comp_serreFiberEvaluationFirstPageXIso_inv_comp_d]) ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).homologyπ st ≫
        ((serreCohomologySpectralSequence C p R R M).iso 1 2 st rfl le_rfl).hom := by
  rw [serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology, Iso.trans_inv,
    Iso.symm_inv, Iso.symm_inv]
  exact HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom_assoc _ _ _ _ _ _ _ _

end TauCeti.TopCat
