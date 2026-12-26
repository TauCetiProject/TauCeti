/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.Cells
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SkeletonPair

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
  comparison of the short complexes of differentials induces an isomorphism on cohomology. This step
  does not depend on `t = 0`
  (`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso`).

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
*
  `TauCeti.TopCat.homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv`:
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

/-- The inverse of the fibre-evaluation map, with a total degree `m = n + 0`. -/
private def evaluationIso (n m : ℕ) (hm : n + 0 = m) :
    (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M m ≅
      directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M 0) n :=
  -- The `match` on `rfl` makes `evaluationIso C hp M n n rfl` reduce to the inverse of the
  -- fibre-evaluation map. The term proofs below rely on this.
  match m, hm with
  | _, rfl =>
    have := isIso_serreFiberEvaluationMap hp M (C := C) n
    (asIso (serreFiberEvaluationMap p hp M C n)).symm

/-- The isomorphisms `evaluationIso` carry the connecting maps of the triples of skeleta to the
cellular coboundaries. -/
private lemma singularCohomologyδ_comp_evaluationIso_hom (n m : ℕ) (hm : n + 0 = m) :
    (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) R M m (m + 1) ≫
        (evaluationIso C hp M (n + 1) (m + 1) (by lia)).hom =
      (evaluationIso C hp M n m hm).hom ≫
        directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M 0) n := by
  subst hm
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact serreFiberEvaluationMap_comp_singularCohomologyδ hp M C n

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
  serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso C (evaluationIso C hp M) n n rfl st
    hs ht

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
  (serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv C (evaluationIso C hp M) n n
    rfl st hs ht).trans (congrArg (serreFiberEvaluationMap p hp M C n ≫ ·)
      (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_inv C R R M n n st hs _))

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
        (serreFiberEvaluationFirstPageXIso C hp M (n + 1) st' hs' ht').inv :=
  serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C _
    (singularCohomologyδ_comp_evaluationIso_hom C hp M) n n (n + 1) rfl rfl st st' hs ht hs' ht'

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
        ((serreCohomologySpectralSequence C p R R M).page 1).d st (st.1 + 1, st.2) = 0 :=
  iCycles_comp_serreCohomologySpectralSequenceFirstPageXIsoOfSkeletonPairIso_inv_comp_d C _
    (singularCohomologyδ_comp_evaluationIso_hom C hp M) n n rfl st hs ht

/-- **The row `t = 0` of the second page is cellular cohomology with values in `H⁰(F)`.** For a
Serre fibration `p` over a relative CW complex `C`, the object `E₂^{n,0}` of the second page of the
cohomological Serre spectral sequence, at `st = (s, t)` with `s = n` and `t = 0`, is the cohomology
in degree `n` of the cellular cochain complex of `C` with values in the local system
`H⁰(F) : b ↦ H⁰(p⁻¹(b); R, M)`. The fibres need not be path connected. -/
def serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).homology n :=
  serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso C (evaluationIso C hp M)
    (singularCohomologyδ_comp_evaluationIso_hom C hp M) n st hs ht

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
        ((serreCohomologySpectralSequence C p R R M).iso 1 2 st rfl le_rfl).hom :=
  homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoOfSkeletonPairIso_inv C _
    (singularCohomologyδ_comp_evaluationIso_hom C hp M) n st hs ht

end TauCeti.TopCat
