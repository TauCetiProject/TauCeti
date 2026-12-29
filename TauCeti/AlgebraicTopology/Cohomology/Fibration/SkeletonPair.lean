/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cohomology

/-!
# The cohomological Serre spectral sequence from the cohomology of the skeletal pairs

Let `p : E → B` be a map to a space with a relative CW complex `C`, with skeleta `Xⁿ`, and let `M`
be a module over a ring `R`. The first page of the cohomological Serre spectral sequence of `p` is
`E₁^{n,t} = Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`, and its differential is the connecting map of the
triple `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`.

Now let `R` be commutative and let `L` be a local coefficient system on `C`. This file computes a
row of the first two pages from isomorphisms `Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; L)` for
a fixed `t` and all `n`. If they carry the connecting maps of the triples to the cellular
coboundaries, then the row `t` of the first page is the cellular cochain complex of `C` with values
in `L`, and `E₂^{n,t}` is its cohomology in degree `n`. In degree `n = 0` the differential arriving
at `E₁^{0,t}` leaves the column `s = -1`, which vanishes.

The spectral sequence is indexed as in `TauCeti.filteredSpaceCohomologySpectralSequence`: the first
page is the page numbered `1`, and the classical position `(s, t)` is the position `(s, t)`.

## Main definitions

* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair`:
  `E₁^{n,t} ≅ Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso`:
  `E₁^{n,t} ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; L)`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso`: `E₂^{n,t}` is the
  cellular cohomology of `C` with values in `L`.

## Main results

* `TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_lt`: for a Serre fibration,
  `Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) = 0` below the cell dimension `n`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv_comp_d`: the
  first differential is the connecting map of the triple of the preimages of the skeleta.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d`: the
  first differential is the cellular coboundary.
* `homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso_inv`, in the
  namespace `TauCeti.TopCat`: the class of a cellular cocycle goes to the class on the second page
  of the corresponding cycle of the first page.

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
  [RelCWComplex C D]

/-! ### The first page and the cohomology of the skeletal pairs -/

section SkeletonPair

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

/-- **The first page is the cohomology of the skeletal pairs.** The object of the first page of the
cohomological Serre spectral sequence at `st = (s, t)`, with `s = n` and `s + t = m`, is
`Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`. -/
def serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair (n m : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (hm : st.1 + st.2 = m) :
    ((serreCohomologySpectralSequence C p R k M).page 1).X st ≅
      (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m :=
  filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl (sub_add_cancel _ 1)
      m hm ≪≫
    eqToIso (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (st.1 - 1) (by lia)))

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair` is the
identification of the first page of the spectral sequence of a filtered space, read for the pair of
the preimages of consecutive skeleta. -/
lemma serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_hom (n m : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (hm : st.1 + st.2 = m) :
    (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair (p := p) C R k M n m st hs
        hm).hom =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
        (monotone_preimageSkeleton p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl (sub_add_cancel _ 1)
        m hm).hom ≫
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
        (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (st.1 - 1) (by lia))) :=
  (rfl)

/-- The inverse of
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair`, in terms of the
spectral sequence of a filtered space. -/
lemma serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv (n m : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (hm : st.1 + st.2 = m) :
    (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair (p := p) C R k M n m st hs
        hm).inv =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
        (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (st.1 - 1) (by lia))).symm ≫
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
        (monotone_preimageSkeleton p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl (sub_add_cancel _ 1)
        m hm).inv :=
  (rfl)

/-- **The first differential is the connecting map of the triple of the preimages of the skeleta**
`(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, under the identifications
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair`. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv_comp_d (n m : ℕ)
    (st st' : ℤ × ℤ) (hs : st.1 = n) (hm : st.1 + st.2 = m) (hs' : st'.1 = (n + 1 : ℕ))
    (hm' : st'.1 + st'.2 = (m + 1 : ℕ)) :
    (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair C R k M n m st hs hm).inv ≫
        ((serreCohomologySpectralSequence C p R k M).page 1).d st st' =
      (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) k M m (m + 1) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair C R k M (n + 1) (m + 1)
          st' hs' hm').inv := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  dsimp only at hs hm hs' hm'
  subst hs
  obtain rfl : s' = (n : ℤ) + 1 := by rw [hs']; push_cast; rfl
  obtain rfl : t = t' := by lia
  -- The first differential is the connecting morphism of the triple of stages of the filtration,
  -- which is read as the triple of the preimages of consecutive skeleta.
  rw [filteredSpaceCohomologySpectralSequence_first_page_d_eq (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) n t m hm,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv,
    filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv_congr (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) ((n : ℤ) + 1) t n ((n : ℤ) + 1) ((n : ℤ) + 1 - 1)
      ((n : ℤ) + 1 - 1 + 1) (by lia) rfl rfl (sub_add_cancel _ 1) (m + 1),
    filteredSpaceCohomologySpectralSequenceFirstPageXIso_inv_congr (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) (n : ℤ) t ((n : ℤ) - 1) ((n : ℤ) - 1 + 1) ((n : ℤ) - 1)
      (n : ℤ) rfl (sub_add_cancel _ 1) rfl rfl m]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]
  rw [TopTriple.singularCohomologyδ_ofInclusions_congr_assoc (ModuleCat.of R R) k M _ _
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C (n + 1)))
    (preimageSkeleton_eq_preimage_skeletonLT p n _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1 + 1) _ (by lia)) m _ rfl,
    eqToHom_refl, Category.id_comp]
  simp only [eqToHom_trans_assoc]

/-- **The skeletal pairs of a Serre fibration have no cohomology below the cell dimension**:
`Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) = 0` for `m < n`. -/
theorem isZero_singularCohomology_preimageSkeletonPair_of_lt (hp : serreFibrations p) (n : ℕ)
    {m : ℕ} (hm : m < n) :
    IsZero ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) k M m) := by
  have h := isZero_singularCohomology_preimageSkeleton hp R k M C (n : ℤ) m (by lia)
  rwa [TopPair.ofInclusion_congr _
    (Set.preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))
    (preimageSkeleton_eq_preimage_skeletonLT p n _ rfl)
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) _ (by lia))] at h

end SkeletonPair

/-! ### A row from isomorphisms with the cellular cochains -/

variable {R : Type u} [CommRing R]
variable {M : ModuleCat.{u} R} {t : ℕ} {L : LocalCoefficientSystem.{u, u, u} R (_root_.TopCat.of C)}
  (θ : ∀ n m : ℕ, n + t = m →
    ((preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M m ≅
      directCellularCochainGroup C L n))
  (hθ : ∀ (n m : ℕ) (hm : n + t = m),
    (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) R M m (m + 1) ≫
        (θ (n + 1) (m + 1) ((Nat.add_right_comm n 1 t).trans (congrArg Nat.succ hm))).hom =
      (θ n m hm).hom ≫ directCellularCoboundary C L n)

/-- **The row `t` of the first page, from the cohomology of the skeletal pairs.** Isomorphisms
`Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; L)` identify `E₁^{n,t}` with the cellular cochains
of `C` with values in `L`. The total degree is a variable `m = n + t`. -/
def serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso (n m : ℕ) (hm : n + t = m)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    ((serreCohomologySpectralSequence C p R R M).page 1).X st ≅ directCellularCochainGroup C L n :=
  serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair C R R M n m st hs
      (by rw [hs, ht, ← hm, Nat.cast_add]) ≪≫
    θ n m hm

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso` is the
identification of the first page with the cohomology of the pair `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, followed by
the given isomorphism. -/
lemma serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_hom (n m : ℕ) (hm : n + t = m)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n m hm st hs ht).hom =
      (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair C R R M n m st hs
        (by rw [hs, ht, ← hm, Nat.cast_add])).hom ≫ (θ n m hm).hom :=
  (rfl)

/-- The inverse of `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso` is
the inverse of the given isomorphism, followed by the identification of the cohomology of the pair
`(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` with the first page. -/
lemma serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv (n m : ℕ) (hm : n + t = m)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n m hm st hs ht).inv =
      (θ n m hm).inv ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair C R R M n m st hs
          (by rw [hs, ht, ← hm, Nat.cast_add])).inv :=
  (rfl)

include hθ in
/-- If the given isomorphisms carry the connecting maps of the triples of skeleta to the cellular
coboundaries, then the first differential is the cellular coboundary. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d (n m m' : ℕ)
    (hm : n + t = m) (hm' : n + 1 + t = m') (st st' : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t)
    (hs' : st'.1 = (n + 1 : ℕ)) (ht' : st'.2 = t) :
    (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n m hm st hs ht).inv ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st st' =
      directCellularCoboundary C L n ≫
        (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ (n + 1) m' hm' st' hs'
          ht').inv := by
  obtain rfl : m' = m + 1 := by lia
  have hδ := hθ n m hm
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hδ
  simp only [serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv, Category.assoc]
  rw [serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv_comp_d C R R M n m st st'
    hs _ hs' (by rw [hs', ht', ← hm']; push_cast; rfl), reassoc_of% hδ]

include hθ in
/-- If the given isomorphisms carry the connecting maps of the triples of skeleta to the cellular
coboundaries, then a cellular cocycle of `C` with values in `L` corresponds to a cycle of the first
page. -/
@[reassoc]
lemma iCycles_comp_serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d
    (n m : ℕ) (hm : n + t = m) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (directCellularCochainComplex C L).iCycles n ≫
        eqToHom (directCellularCochainComplex_X C _ n) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n m hm st hs ht).inv ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st (st.1 + 1, st.2) = 0 := by
  rw [serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C θ hθ n m
      (n + 1 + t) hm rfl st (st.1 + 1, st.2) hs ht (by dsimp only; lia) ht]
  have h := (directCellularCochainComplex C L).iCycles_d n (n + 1)
  rw [directCellularCochainComplex_d] at h
  simpa using h =≫ (eqToHom (directCellularCochainComplex_X C _ (n + 1)) ≫
    (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ (n + 1) (n + 1 + t) rfl
      (st.1 + 1, st.2) (by dsimp only; lia) ht).inv)

/-- The identification of the term of degree `n` of the cellular cochain complex of `C` with values
in `L` with `E₁^{n,t}`. -/
private def rowXIso (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (directCellularCochainComplex C L).X n ≅
      ((serreCohomologySpectralSequence C p R R M).page 1).X st :=
  eqToIso (directCellularCochainComplex_X C _ n) ≪≫
    (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n (n + t) rfl st hs ht).symm

include hθ in
/-- Under `rowXIso`, the differential of the cellular cochain complex is the first differential. -/
private lemma rowXIso_hom_comp_d (n : ℕ) (st st' : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t)
    (hs' : st'.1 = (n + 1 : ℕ)) (ht' : st'.2 = t) :
    (rowXIso C θ n st hs ht).hom ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d st st' =
      (directCellularCochainComplex C L).d n (n + 1) ≫
        (rowXIso C θ (n + 1) st' hs' ht').hom := by
  simp [rowXIso, directCellularCochainComplex_d,
    serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C θ hθ n (n + t)
      (n + 1 + t) rfl rfl st st' hs ht hs' ht']

/-- The comparison of the cellular cochains in degree `n - 1` with the source `(s - 1, t)` of the
differential arriving at `E₁^{n,t}`: zero for `n = 0`, where that source lies in the column
`s = -1` and vanishes, and otherwise the identification of `E₁^{n-1,t}`. -/
private def rowPrevMap : (n : ℕ) → (st : ℤ × ℤ) → st.1 = n → st.2 = t →
    ((directCellularCochainComplex C L).X (n - 1) ⟶
      ((serreCohomologySpectralSequence C p R R M).page 1).X (st.1 - 1, st.2))
  | 0, _, _, _ => 0
  | m + 1, st, hs, ht =>
    -- The source is the term of degree `m + 1 - 1`, which reduces to `m` by definition.
    (rowXIso C θ m (st.1 - 1, st.2) (by dsimp only; lia) ht).hom

/-- The comparison `rowPrevMap` is an epimorphism. -/
private lemma epi_rowPrevMap (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    Epi (rowPrevMap C θ n st hs ht) := by
  cases n with
  | zero => exact ⟨fun _ _ _ ↦ (isZero_serreCohomologySpectralSequence_page_one_X_of_neg R R M C
      (st.1 - 1) st.2 (by lia)).eq_of_src _ _⟩
  | succ m => exact inferInstanceAs (Epi (Iso.hom _))

include hθ in
/-- The comparisons `rowPrevMap` and `rowXIso` commute with the differentials. -/
private lemma rowPrevMap_comp_d (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    rowPrevMap C θ n st hs ht ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).d (st.1 - 1, st.2) st =
      (directCellularCochainComplex C L).d (n - 1) n ≫
        (rowXIso C θ n st hs ht).hom := by
  cases n with
  | zero =>
    rw [rowPrevMap, zero_comp, HomologicalComplex.shape _ (0 - 1) 0 (by simp), zero_comp]
  | succ m => exact rowXIso_hom_comp_d C θ hθ m (st.1 - 1, st.2) st (by dsimp only; lia) ht hs ht

/-- The morphism from the short complex of the cellular cochains of `C` with values in `L`
around degree `n` to the short complex of the first page around `E₁^{n,t}`. -/
private def rowShortComplexHom (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (directCellularCochainComplex C L).sc' (n - 1) n (n + 1) ⟶
      ((serreCohomologySpectralSequence C p R R M).page 1).sc' (st.1 - 1, st.2) st
        (st.1 + 1, st.2) where
  τ₁ := rowPrevMap C θ n st hs ht
  τ₂ := (rowXIso C θ n st hs ht).hom
  τ₃ := (rowXIso C θ (n + 1) (st.1 + 1, st.2) (by dsimp only; lia) ht).hom
  comm₁₂ := rowPrevMap_comp_d C θ hθ n st hs ht
  comm₂₃ := rowXIso_hom_comp_d C θ hθ n st (st.1 + 1, st.2) hs ht (by dsimp only; lia) ht

/-- **The row `t` of the second page, from the cohomology of the skeletal pairs.** Isomorphisms
`Hⁿ⁺ᵗ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; L)` which carry the connecting maps of the triples of
skeleta to the cellular coboundaries identify `E₂^{n,t}` with the cohomology of the cellular cochain
complex of `C` with values in `L`. -/
def serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = t) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (directCellularCochainComplex C L).homology n :=
  have : Epi (rowShortComplexHom C θ hθ n st hs ht).τ₁ := epi_rowPrevMap C θ n st hs ht
  have : IsIso (rowShortComplexHom C θ hθ n st hs ht).τ₂ := inferInstanceAs (IsIso (Iso.hom _))
  have : Mono (rowShortComplexHom C θ hθ n st hs ht).τ₃ := inferInstanceAs (Mono (Iso.hom _))
  ((serreCohomologySpectralSequence C p R R M).iso 1 2 st rfl le_rfl).symm ≪≫
    (HomologicalComplex.homologyIsoOfScMap _ _ (by cases n <;> simp) (by simp)
      ((ComplexShape.up' _).prev_eq' (Prod.ext (by simp) (by simp)))
      ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp)))
      (rowShortComplexHom C θ hθ n st hs ht)).symm

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso` relates the
class of a cellular cocycle to the class on the second page of the corresponding cycle of the first
page. -/
@[reassoc]
lemma homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso_inv (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = t) :
    (directCellularCochainComplex C L).homologyπ n ≫
        (serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso C θ hθ n st hs ht).inv =
      ((serreCohomologySpectralSequence C p R R M).page 1).liftCycles
          ((directCellularCochainComplex C L).iCycles n ≫
            eqToHom (directCellularCochainComplex_X C _ n) ≫
            (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C θ n (n + t) rfl st hs
              ht).inv)
          (st.1 + 1, st.2) ((ComplexShape.up' _).next_eq' (Prod.ext (by simp) (by simp)))
          (by simp only [Category.assoc,
            iCycles_comp_serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C
              θ hθ]) ≫
        ((serreCohomologySpectralSequence C p R R M).page 1).homologyπ st ≫
        ((serreCohomologySpectralSequence C p R R M).iso 1 2 st rfl le_rfl).hom := by
  have : Epi (rowShortComplexHom C θ hθ n st hs ht).τ₁ := epi_rowPrevMap C θ n st hs ht
  have : IsIso (rowShortComplexHom C θ hθ n st hs ht).τ₂ := inferInstanceAs (IsIso (Iso.hom _))
  have : Mono (rowShortComplexHom C θ hθ n st hs ht).τ₃ := inferInstanceAs (Mono (Iso.hom _))
  rw [serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso, Iso.trans_inv, Iso.symm_inv,
    Iso.symm_inv]
  exact HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom_assoc _ _ _ _ _ _ _ _

end TauCeti.TopCat
