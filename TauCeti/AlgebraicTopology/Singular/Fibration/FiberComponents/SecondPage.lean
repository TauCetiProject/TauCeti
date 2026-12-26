/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology
public import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.Cells

/-!
# The row `q = 0` of the second page of the Serre spectral sequence

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta `Xⁿ` and base
`X⁻¹ = D`. The zeroth homology of the fibres is a local coefficient system
`H₀(F) : b ↦ H₀(p⁻¹(b); R)` on `C` (`TauCeti.TopCat.serreFiberLocalSystemOn`), whose fibre over
`b` is free on the path components of `p⁻¹(b)` and whose monodromy permutes them. This file
identifies the row `q = 0` of the second page of the Serre spectral sequence with the homology of
`C` relative to `D` with these coefficients,

`E²_{n,0} ≅ Hₙ(C, D; H₀(F))`

(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`). The fibres need not
be path connected: for the double cover `S¹ ⟶ S¹` the coefficients are `R²`, on which the generator
of `π₁(S¹)` swaps the two factors, and not the constant system `R`. When `C = B` and the fibres are
path connected this row is `Hₙ(B; R)`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSingularHomology`).

* **The first page.** The fibre-class map
  `Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` (`TauCeti.TopCat.serreFiberClassMap`), which
  sends a singular simplex `σ` to `p ∘ σ` with coefficient the class of the initial vertex of `σ`
  in its fibre, is an isomorphism (`TauCeti.TopCat.isIso_serreFiberClassMap`). Read on the first
  page, it identifies `E¹_{n,0}` with the cellular chain group of `(C, D)` in degree `n` with
  coefficients in `H₀(F)` (`TauCeti.TopCat.serreFiberClassFirstPageXIso`). This is not the
  identification `TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup` at
  `q = 0`, which is built cell by cell from the computation of the relative homology of a
  fibration over a disk and is not known to carry the first differential to the cellular one.
* **The first differential.** Under these identifications the first differential, the connecting
  morphism of the triple `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, is the cellular differential with
  coefficients in `H₀(F)` (`TauCeti.TopCat.d_comp_serreFiberClassFirstPageXIso_hom`), because
  the fibre-class maps commute with the two
  (`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`).
* **The second page.** Taking homology, `E²_{n,0}` is the cellular homology of `(C, D)` with
  coefficients in `H₀(F)`
  (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology`), which is the
  twisted singular homology `Hₙ(C, D; H₀(F))`
  (`TauCeti.twistedCellularSingularHomologyIso`). In degree `0` the differential leaving `E¹_{0,0}`
  lands in the row `b = -2` of the first page, which vanishes, so the comparison of the short
  complexes of differentials induces an isomorphism on homology
  (`HomologicalComplex.homologyIsoOfScMap`).

The spectral sequences are indexed as in `TauCeti.filteredSpaceSpectralSequence`: the second page
is the page numbered `3`, and the classical position `(n, 0)` is `(a, b) = (1 - 2n, n - 1)`.

## Main definitions

* `TauCeti.TopCat.serreFiberClassFirstPageXIso`: `E¹_{n,0} ≅ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))`, through the
  fibre-class map.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology`: `E²_{n,0}` is the
  cellular homology of `(C, D)` with coefficients in `H₀(F)`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`:
  `E²_{n,0} ≅ Hₙ(C, D; H₀(F))`.

## Main results

* `TauCeti.TopCat.d_comp_serreFiberClassFirstPageXIso_hom`: the first differential on the row
  `q = 0` is the cellular differential with coefficients in `H₀(F)`.
* `TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom`:
  on the class of a cycle of the first page, the identification is the class of its image under
  the fibre-class map.
* `TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom`: the
  same for `E²_{n,0} ≅ Hₙ(C, D; H₀(F))`, followed by the cellular–singular comparison.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Theorem 1.3 and the local-coefficient form of the homology spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D] (hp : serreFibrations p) (R : Type u) [Ring R]

/-! ### The first page -/

/-- **The row `q = 0` of the first page.** For a Serre fibration `p` over a relative CW complex `C`,
the object `E¹_{n,0}` of the first page (numbered `2`) of the Serre spectral sequence, at
`pq = (a, b)` with `b = n - 1` and `a + b = -n`, is the cellular chain group
`Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` of `C` with coefficients in the local system of `H₀` of the fibres. It is the
identification of the first page with `Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R)`, followed by the fibre-class
map (`TauCeti.TopCat.isIso_serreFiberClassMap`). Unlike
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup`, which is not known to
commute with the first differential, it carries the first differential to the cellular differential
(`TauCeti.TopCat.d_comp_serreFiberClassFirstPageXIso_hom`). -/
def serreFiberClassFirstPageXIso (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).X pq ≅
      twistedCellularChainGroup C (serreFiberLocalSystemOn C R hp 0) n :=
  have := isIso_serreFiberClassMap hp R (C := C) n
  filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R) (monotone_preimageSkeleton p)
      pq pq.2 (pq.2 + 1) rfl rfl _ rfl n ha ≪≫
    eqToIso (congrArg (TopPair.singularHomology · (ModuleCat.of R R) n)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n pq.2 hb)) ≪≫
    asIso (serreFiberClassMap p hp R C n)

/-- The identification `TauCeti.TopCat.serreFiberClassFirstPageXIso` is the identification of the
first page with relative singular homology, read in the pair `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, followed by
the fibre-class map. -/
lemma serreFiberClassFirstPageXIso_hom (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -n) :
    (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom =
      (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n ha).hom ≫
        eqToHom (congrArg (TopPair.singularHomology · (ModuleCat.of R R) n)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n pq.2 hb)) ≫
        serreFiberClassMap p hp R C n :=
  (rfl)

/-- **The first differential on the row `q = 0` is the cellular differential.** Under the
identifications `TauCeti.TopCat.serreFiberClassFirstPageXIso` of the row `q = 0` of the first page
with the cellular chains of `C` with coefficients in `H₀(F)`, the first differential from
`E¹_{n+1,0}` to `E¹_{n,0}` is the cellular differential. -/
@[reassoc]
theorem d_comp_serreFiberClassFirstPageXIso_hom (n : ℕ) (pq pq' : ℤ × ℤ) (hb : pq.2 = n)
    (ha : pq.1 + pq.2 = -(n + 1 : ℕ)) (hb' : pq'.2 = n - 1) (ha' : pq'.1 + pq'.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).d pq pq' ≫
        (serreFiberClassFirstPageXIso C hp R n pq' hb' ha').hom =
      (serreFiberClassFirstPageXIso C hp R (n + 1) pq (by lia) ha).hom ≫
        twistedCellularDifferential C (serreFiberLocalSystemOn C R hp 0) n := by
  obtain ⟨a, b⟩ := pq
  obtain ⟨a', b'⟩ := pq'
  dsimp only at hb ha hb' ha'
  obtain rfl : a' = a + 2 := by lia
  obtain rfl : b' = b - 1 := by lia
  rw [filteredSpaceSpectralSequence_first_page_d_eq (ModuleCat.of R R)
      (monotone_preimageSkeleton p) b a n ha]
  simp only [serreFiberClassFirstPageXIso_hom, Category.assoc]
  rw [← singularHomologyδ_comp_serreFiberClassMap]
  refine congrArg (_ ≫ ·) ?_
  rw [filteredSpaceSpectralSequenceFirstPageXIso_inv_congr (ModuleCat.of R R)
    (monotone_preimageSkeleton p) (a + 2, b - 1) _ _ (b - 1) (b - 1 + 1) rfl
    (by dsimp only; lia) rfl rfl _ _ _ rfl n _ ha']
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)))).trans ?_
  refine (congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans ?_
  -- The triple of consecutive preimages of skeleta is an `ofInclusions` triple, so its transport
  -- is along `rfl`.
  refine (TopTriple.singularHomologyδ_ofInclusions_congr_assoc (ModuleCat.of R R) _ _
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C (n + 1)))
    (preimageSkeleton_eq_preimage_skeletonLT p n _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1 + 1) _ (by lia)) n _ rfl _).trans ?_
  rw [eqToHom_refl]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))

/-! ### The second page -/

/-- The identification of `E¹_{n,0}` with the term of degree `n` of the cellular chain complex of
`C` with coefficients in `H₀(F)`. -/
private def rowXIso (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).X pq ≅
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).X n :=
  serreFiberClassFirstPageXIso C hp R n pq hb ha ≪≫
    eqToIso (twistedCellularChainComplex_X C (serreFiberLocalSystemOn C R hp 0) n).symm

/-- Under `rowXIso`, the first differential is the differential of the cellular chain complex. -/
@[reassoc]
private lemma d_comp_rowXIso_hom (n : ℕ) (pq pq' : ℤ × ℤ) (hb : pq.2 = n)
    (ha : pq.1 + pq.2 = -(n + 1 : ℕ)) (hb' : pq'.2 = n - 1) (ha' : pq'.1 + pq'.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).d pq pq' ≫ (rowXIso C hp
        R n pq' hb' ha').hom =
      (rowXIso C hp R (n + 1) pq (by lia) ha).hom ≫
        (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).d (n + 1) n := by
  simp [rowXIso, twistedCellularChainComplex_d,
    d_comp_serreFiberClassFirstPageXIso_hom_assoc C hp R n pq pq' hb ha hb' ha']

/-- The comparison of the target `(a + 2, b - 1)` of the differential leaving `E¹_{n,0}` with the
cellular chains in degree `n - 1`: zero for `n = 0`, where the source lies on the row `b = -2` and
vanishes, and otherwise the identification of `E¹_{n-1,0}`. -/
private def thirdMap : (n : ℕ) → (pq : ℤ × ℤ) → pq.2 = n - 1 → pq.1 + pq.2 = -n →
    (((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).X (pq.1 + 2, pq.2 - 1) ⟶
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).X (n - 1))
  | 0, _, _, _ => 0
  | m + 1, pq, hb, ha =>
    (rowXIso C hp R m (pq.1 + 2, pq.2 - 1) (by dsimp only; lia) (by dsimp only; lia) ≪≫
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).XIsoOfEq
        (by lia : m = m + 1 - 1)).hom

/-- The comparison `thirdMap` is a monomorphism: its source is zero for `n = 0`, and it is an
isomorphism otherwise. -/
private lemma mono_thirdMap (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    Mono (thirdMap C hp R n pq hb ha) := by
  cases n with
  | zero => exact ⟨fun _ _ _ ↦ (isZero_serreSpectralSequence_page_two_X_of_snd_le_neg_two
      (p := p) (ModuleCat.of R R) C _ (by dsimp only; lia)).eq_of_tgt _ _⟩
  | succ m => exact inferInstanceAs (Mono (Iso.hom _))

/-- The differential leaving `E¹_{n,0}`, followed by `thirdMap`, is the cellular differential
leaving degree `n`, transported along `rowXIso`. -/
private lemma d_comp_thirdMap (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).d pq (pq.1 + 2, pq.2 - 1) ≫
        thirdMap C hp R n pq hb ha =
      (rowXIso C hp R n pq hb ha).hom ≫
        (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).d n (n - 1) := by
  cases n with
  | zero =>
    simp only [thirdMap, comp_zero]
    rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), comp_zero]
  | succ m =>
    simp only [thirdMap, Iso.trans_hom]
    rw [d_comp_rowXIso_hom_assoc C hp R m pq _ (by lia) (by lia) (by dsimp only; lia)
      (by dsimp only; lia), HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- The morphism from the short complex of the first page around `E¹_{n,0}` to the short complex of
the cellular chains of `C` with coefficients in `H₀(F)` around degree `n`. Its first two components
are isomorphisms and its third is a monomorphism (`mono_thirdMap`). -/
private def shortComplexHom (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).sc' (pq.1 - 2, pq.2 + 1)
        pq (pq.1 + 2, pq.2 - 1) ⟶
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).sc' (n + 1) n (n - 1)
    where
  τ₁ := (rowXIso C hp R (n + 1) (pq.1 - 2, pq.2 + 1) (by dsimp only; lia) (by dsimp only; lia)).hom
  τ₂ := (rowXIso C hp R n pq hb ha).hom
  τ₃ := thirdMap C hp R n pq hb ha
  comm₁₂ := (d_comp_rowXIso_hom C hp R n _ pq (by dsimp only; lia) (by dsimp only; lia) hb ha).symm
  comm₂₃ := (d_comp_thirdMap C hp R n pq hb ha).symm

/-- The first component of `shortComplexHom` is an isomorphism, hence an epimorphism. -/
private instance (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    Epi (shortComplexHom C hp R n pq hb ha).τ₁ :=
  inferInstanceAs (Epi (Iso.hom _))

/-- The middle component of `shortComplexHom` is an isomorphism. -/
private instance (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    IsIso (shortComplexHom C hp R n pq hb ha).τ₂ :=
  inferInstanceAs (IsIso (Iso.hom _))

/-- The last component of `shortComplexHom` is a monomorphism. -/
private instance (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    Mono (shortComplexHom C hp R n pq hb ha).τ₃ :=
  mono_thirdMap C hp R n pq hb ha

/-- A cycle of the first page at `E¹_{n,0}` is sent by the fibre-class map to a cellular cycle with
coefficients in `H₀(F)`. -/
@[reassoc]
lemma iCycles_comp_serreFiberClassFirstPageXIso_hom_comp_d (n : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).iCycles pq ≫
        (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom ≫
        eqToHom (twistedCellularChainComplex_X C (serreFiberLocalSystemOn C R hp 0) n).symm ≫
        (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).d n (n - 1) = 0 := by
  simpa [shortComplexHom, rowXIso] using
    HomologicalComplex.iCycles_comp_τ₂_comp_d _ _ (shortComplexHom C hp R n pq hb ha)

/-- **The row `q = 0` of the second page is cellular homology with coefficients in `H₀(F)`.** For a
Serre fibration `p` over a relative CW complex `C`, the object `E²_{n,0}` of the second page
(numbered `3`) of the Serre spectral sequence, at `pq = (a, b)` with `b = n - 1` and `a + b = -n`,
is the homology in degree `n` of the cellular chain complex of `C` with coefficients in the local
system `H₀(F) : b ↦ H₀(p⁻¹(b); R)`. The fibres need not be path connected. -/
def serreSpectralSequenceSecondPageXIsoTwistedCellularHomology (n : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 3).X pq ≅
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).homology n :=
  ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).symm ≪≫
    HomologicalComplex.homologyIsoOfScMap _ _
      ((ComplexShape.up' _).prev_eq' (Prod.ext (by simp only [Prod.fst_add]; lia)
        (by simp only [Prod.snd_add]; lia)))
      ((ComplexShape.up' _).next_eq' (Prod.ext (by simp only [Prod.fst_add])
        (by simp only [Prod.snd_add]; lia)))
      (by simp) (by cases n <;> simp) (shortComplexHom C hp R n pq hb ha)

/-- **The second-page identification on classes of cycles.** The class on the second page of a
cycle `z` of the first page at `E¹_{n,0}` is sent by
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology` to the class of the
cellular cycle given by the image of `z` under the fibre-class map. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).homologyπ pq ≫
        ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp R n pq hb ha).hom =
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).liftCycles
          (((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).iCycles pq ≫
            (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom ≫
            eqToHom (twistedCellularChainComplex_X C (serreFiberLocalSystemOn C R hp 0) n).symm)
          (n - 1) (by cases n <;> simp)
          (by simp only [Category.assoc, iCycles_comp_serreFiberClassFirstPageXIso_hom_comp_d]) ≫
        (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).homologyπ n := by
  rw [serreSpectralSequenceSecondPageXIsoTwistedCellularHomology, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc]
  exact HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom _ _ _ _ _ _ _

/-- **The row `q = 0` of the second page of the Serre spectral sequence.** Let `p : E ⟶ B` be a
Serre fibration and `C ⊆ B` a relative CW complex with base `D`. The object `E²_{n,0}` of the
second page (numbered `3`) of the Serre spectral sequence, at `pq = (a, b)` with `b = n - 1` and
`a + b = -n`, is the twisted homology `Hₙ(C, D; H₀(F))` with coefficients in the local system
`H₀(F) : b ↦ H₀(p⁻¹(b); R)` of the path components of the fibres. The fibres need not be path
connected. -/
def serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology (n : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 3).X pq ≅
      (complexBasePair C).twistedHomology (serreFiberLocalSystemOn C R hp 0) n :=
  serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp R n pq hb ha ≪≫
    twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp 0) n

/-- The identification `E²_{n,0} ≅ Hₙ(C, D; H₀(F))` is the identification with cellular homology,
followed by the cellular–singular comparison with local coefficients. -/
lemma serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom (n : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp R n pq hb ha).hom ≫
        (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp 0) n).hom :=
  (rfl)

/-- **The identification `E²_{n,0} ≅ Hₙ(C, D; H₀(F))` on classes of cycles.** The class on the
second page of a cycle `z` of the first page at `E¹_{n,0}` is sent by
`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology` to the image under the
cellular–singular comparison of the class of the cellular cycle given by the image of `z` under the
fibre-class map. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).homologyπ pq ≫
        ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha).hom =
      (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).liftCycles
          (((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).iCycles pq ≫
            (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom ≫
            eqToHom (twistedCellularChainComplex_X C (serreFiberLocalSystemOn C R hp 0) n).symm)
          (n - 1) (by cases n <;> simp)
          (by simp only [Category.assoc, iCycles_comp_serreFiberClassFirstPageXIso_hom_comp_d]) ≫
        (twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp 0)).homologyπ n ≫
        (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp 0) n).hom := by
  rw [serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_assoc]

end TauCeti.TopCat
