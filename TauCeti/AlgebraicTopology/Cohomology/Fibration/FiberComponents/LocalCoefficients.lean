/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.SingularCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.SecondPage

/-!
# The row `t = 0` of the cohomological Serre spectral sequence with local coefficients

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with base `D`, and `M` a module
over a commutative ring `R`. The zeroth cohomology of the fibres is a local coefficient system
`H⁰(F; M) : b ↦ H⁰(p⁻¹(b); M)` on `C` (`TauCeti.TopCat.serreFiberCohomologyLocalSystemOn`), whose
fibre over `b` is the module of `M`-valued functions on the path components of `p⁻¹(b)`. This file
identifies the row `t = 0` of the second page of the cohomological Serre spectral sequence of `p`
with singular cohomology with values in this system,

`E₂^{n,0} ≅ Hⁿ(C, D; H⁰(F; M))`

(`Set.serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology`), and, when
`B` itself is a CW complex, with the cohomology of `B`,

`E₂^{n,0} ≅ Hⁿ(B; H⁰(F; M))`

(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology`). The fibres need
not be path connected, and may be empty over some path components of `B`, where the system
vanishes. The cohomology is that of the cochains with values in the local system itself
(`TopPair.directCohomology`, `TauCeti.LocalCoefficientSystem.cohomology`), which assign to a
singular simplex an element of the fibre of the system over its initial vertex.

The identification is that of the row with the cohomology of the cellular cochain complex of `C`
with values in `H⁰(F; M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology`), followed
by the comparison of cellular with singular cohomology with local coefficients
(`TauCeti.directCellularSingularCohomologyIso`). It is the cohomological counterpart of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`. The spectral sequences
are indexed as in `TauCeti.filteredSpaceCohomologySpectralSequence`: the second page is the page
numbered `2`, and the classical position `(s, t)` is the position `(s, t)`.

## Main definitions

* `Set.serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology`:
  `E₂^{n,0} ≅ Hⁿ(C, D; H⁰(F; M))` over a relative CW complex `(C, D)`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology`:
  `E₂^{n,0} ≅ Hⁿ(B; H⁰(F; M))` over a CW complex `B`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace Set

open TauCeti TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B]

section Relative

variable (C : Set B) {D : Set B} [RelCWComplex C D] (hp : serreFibrations p) {R : Type u}
  [CommRing R] (M : ModuleCat.{u} R)

/-- **The row `t = 0` of the second page of the cohomological Serre spectral sequence.** Let
`p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with base `D`. The object
`E₂^{n,0}` of the second page, at `st = (s, t)` with `s = n` and `t = 0`, is the cohomology
`Hⁿ(C, D; H⁰(F; M))` with values in the local system `H⁰(F; M) : b ↦ H⁰(p⁻¹(b); M)` of zeroth
cohomology of the fibres. The fibres need not be path connected. -/
def serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequence C p R R M).page 2).X st ≅
      (complexBasePair C).directCohomology (serreFiberCohomologyLocalSystemOn C R hp M 0) n :=
  serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs ht ≪≫
    directCellularSingularCohomologyIso C (serreFiberCohomologyLocalSystemOn C R hp M 0) n

/-- The identification `E₂^{n,0} ≅ Hⁿ(C, D; H⁰(F; M))` is the identification with cellular
cohomology, followed by the cellular–singular comparison with local coefficients. -/
lemma serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology_hom (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology C hp M n st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
        ht).hom ≫
        (directCellularSingularCohomologyIso C
          (serreFiberCohomologyLocalSystemOn C R hp M 0) n).hom :=
  (rfl)

/-- **The identification `E₂^{n,0} ≅ Hⁿ(C, D; H⁰(F; M))` on classes of cocycles.** The class of
`Hⁿ(C, D; H⁰(F; M))` represented by a cellular cocycle of `C` with values in `H⁰(F; M)`, through
the cellular–singular comparison, is sent by the inverse of
`Set.serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology` to the class
on the second page of the image of the cocycle under the fibre-evaluation map, a cycle of the first
page. -/
@[reassoc]
lemma homologyπ_comp_serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology_inv
    (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0)).homologyπ n ≫
        (directCellularSingularCohomologyIso C
          (serreFiberCohomologyLocalSystemOn C R hp M 0) n).hom ≫
        (serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology C hp M n st hs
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
  rw [serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology, Iso.trans_inv,
    Iso.hom_inv_id_assoc,
    homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv]

end Relative

end Set

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B]

section Absolute

variable {D : Set B} [RelCWComplex (univ : Set B) D] [IsEmpty D] (hp : serreFibrations p)
  {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- **The row `t = 0` of the second page of the cohomological Serre spectral sequence over a CW
complex.** For a Serre fibration `p : E ⟶ B` over a CW complex `B`, the object `E₂^{n,0}` of the
second page, at `st = (s, t)` with `s = n` and `t = 0`, is the cohomology `Hⁿ(B; H⁰(F; M))` of `B`
with values in the local system of zeroth cohomology of the fibres. The fibres need not be path
connected. -/
def serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequence (univ : Set B) p R R M).page 2).X st ≅
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).cohomology n :=
  serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology univ hp M n st hs ht ≪≫
    complexBasePairUnivDirectCohomologyIso
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) n

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology` is the
identification of the row `t = 0` with the cohomology of the pair `(univ, ∅)`, followed by the
identification `TauCeti.complexBasePairUnivDirectCohomologyIso` with the cohomology of `B`. -/
theorem serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology_eq (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology hp M n st hs ht =
      serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology univ hp M n st hs ht ≪≫
        complexBasePairUnivDirectCohomologyIso
          (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) n :=
  (rfl)

/-- The identification `E₂^{n,0} ≅ Hⁿ(B; H⁰(F; M))`, followed by the restriction along `univ ⟶ B`,
is the identification with the cohomology of the pair `(univ, ∅)`, followed by the map from relative
to absolute cohomology. -/
@[reassoc]
lemma serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology_hom_comp_cohomologyPullback
    (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology hp M n st hs ht).hom ≫
        LocalCoefficientSystem.cohomologyPullback
          (_root_.TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((univ : Set B), B)))
          (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) n =
      (serreCohomologySpectralSequenceSecondPageXRowZeroIsoDirectCohomology univ hp M n st hs
          ht).hom ≫
        (complexBasePair (univ : Set B)).directCohomologyπ
          (serreFiberCohomologyLocalSystemOn univ R hp M 0) n := by
  rw [serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology_eq, Iso.trans_hom,
    Category.assoc, complexBasePairUnivDirectCohomologyIso_hom_comp_cohomologyPullback]

end Absolute

end TauCeti.TopCat
