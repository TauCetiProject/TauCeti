/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.BaseRow
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.LocalCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ZeroColumn.LocalCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.WeakHomotopyEquivalence

/-!
# The second page of the cohomological Serre spectral sequence over an arbitrary base

Let `p : E ⟶ B` be a Serre fibration over an arbitrary space `B` and `M` a module over a ring `R`.
Its cohomological Serre spectral sequence
(`TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequence`) is that of the base change
`p' : E' ⟶ ΓB` of `p` along the CW approximation `f : ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`).
Over the CW complex `ΓB`, the column `s = 0` of its second page is the zeroth cohomology of `ΓB`
with values in the local system of fibre cohomology of `p'`, and its row `t = 0` is the cohomology
of `ΓB` with values in the local system of zeroth cohomology of the fibres, which is the cohomology
of `ΓB` with values in `M` when the fibres are path connected. This file transfers these
identifications to `B` itself, with the local system `Hq(F; M) : b ↦ Hq(p⁻¹(b); M)` of `p`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), whose monodromy is path transport. No CW
structure, connectedness or finiteness is asked of `B`.

The transfer has two steps. The fibre cohomology of the base change of `p` along any map
`g : B' ⟶ B` is the pullback along `g` of that of `p`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`), and a weak homotopy equivalence
induces isomorphisms on cohomology with values in a local system
(`ContinuousMap.IsWeakHomotopyEquivalence.isIso_cohomologyPullback`). So for a weak homotopy
equivalence `g`, `Hⁿ(B'; Hq(F'; M)) ≅ Hⁿ(B; Hq(F; M))` in every degree `n`
(`TauCeti.TopCat.pullbackFstCohomologyIso`), naturally in maps over `B`
(`TauCeti.TopCat.pullbackFstCohomologyIso_hom_naturality`).

* **The column `s = 0`.** `E₂^{0,q} ≅ H⁰(B; Hq(F; M))`
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`).
  A class of `E₂^{0,q}` is a family of classes of the fibres of `p`, one over each point of
  `B`, carried to one another by transport along every path of `B`.
* **The row `t = 0`.** `E₂^{n,0} ≅ Hⁿ(B; H⁰(F; M))` for `M` a module over a commutative ring
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology`).
  Neither `B` nor the fibres need be path connected.
* **The row `t = 0` for path-connected fibres.** `E₂^{s,0} ≅ Hˢ(B; M)` when every fibre of `p` is
  path connected
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`).
  The fibres of the base change are those of `p`, so they are path connected too, and singular
  cohomology is invariant under the weak homotopy equivalence `f`. The inverse is the edge map,
  which pulls a class of `B` back to `E` through `ΓB`.

These are the cohomological counterparts of
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology` and
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`. The
spectral sequences are indexed as in `TauCeti.filteredSpaceCohomologySpectralSequence`: the
second page is the page numbered `2`, and the classical position `(s, t)` is the position `(s, t)`.

## Main definitions

* `TauCeti.TopCat.pullbackFstCohomologyIso`: `Hⁿ(B'; Hq(F'; M)) ≅ Hⁿ(B; Hq(F; M))` for the base
  change of `p` along a weak homotopy equivalence `g : B' ⟶ B`.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`:
  `E₂^{0,q} ≅ H⁰(B; Hq(F; M))` over an arbitrary base.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology`:
  `E₂^{n,0} ≅ Hⁿ(B; H⁰(F; M))` over an arbitrary base.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`:
  `E₂^{s,0} ≅ Hˢ(B; M)` over an arbitrary base, for path-connected fibres.

## Main results

* `TauCeti.TopCat.pullbackFstCohomologyIso_hom_naturality`: the transfer
  `Hⁿ(B'; Hq(F'; M)) ≅ Hⁿ(B; Hq(F; M))` is natural in maps over `B`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients), and its
  reduction to CW bases through CW approximation.
-/

public section

noncomputable section

universe w w' u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section Transfer

variable {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) {B' : _root_.TopCat.{u}} {g : B' ⟶ B}

/-- **Cohomology with fibre coefficients across a weak equivalence of bases.** Let `p : E ⟶ B` be
a Serre fibration and `g : B' ⟶ B` a weak homotopy equivalence, for instance a CW approximation of
`B`. Then the cohomology of `B'` with values in the local system of fibre cohomology of the base
change of `p` along `g` is the cohomology of `B` with values in the local system of fibre cohomology
of `p`, in every degree:

`Hⁿ(B'; Hq(F'; M)) ≅ Hⁿ(B; Hq(F; M))`. -/
def pullbackFstCohomologyIso (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    (serreFiberCohomologyLocalSystem (mem_serreFibrations_pullbackFst hp g) R k M q).cohomology n ≅
      (serreFiberCohomologyLocalSystem hp R k M q).cohomology n :=
  haveI : IsIso (LocalCoefficientSystem.cohomologyPullback g
      (serreFiberCohomologyLocalSystem hp R k M q) n) := hg.isIso_cohomologyPullback _ n
  (asIso (LocalCoefficientSystem.cohomologyCoefficientMap
      (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g q).hom n)).symm ≪≫
    (asIso (LocalCoefficientSystem.cohomologyPullback g
      (serreFiberCohomologyLocalSystem hp R k M q) n)).symm

/-- The inverse of `TauCeti.TopCat.pullbackFstCohomologyIso` pulls a class of `B` back along `g`
and changes the coefficients along
`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`. -/
theorem pullbackFstCohomologyIso_inv (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    (pullbackFstCohomologyIso hp R k M hg q n).inv =
      LocalCoefficientSystem.cohomologyPullback g
          (serreFiberCohomologyLocalSystem hp R k M q) n ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g q).hom n := by
  simp only [pullbackFstCohomologyIso, Iso.trans_inv, Iso.symm_inv, asIso_hom]

/-- In degree `0`, the inverse of `TauCeti.TopCat.pullbackFstCohomologyIso` pulls a flat section of
the local system of fibre cohomology of `p` back along `g`, and reads its value at `b'`, a class of
the fibre of `p` over `g b'`, on the fibre of the base change over `b'` through
`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`. -/
@[reassoc]
lemma pullbackFstCohomologyIso_inv_cohomology₀Eval (hg : g.hom.IsWeakHomotopyEquivalence)
    (q : ℕ) (b' : B') :
    (pullbackFstCohomologyIso hp R k M hg q 0).inv ≫ LocalCoefficientSystem.cohomology₀Eval _ b' =
      LocalCoefficientSystem.cohomologyPullback g
          (serreFiberCohomologyLocalSystem hp R k M q) 0 ≫
        LocalCoefficientSystem.cohomology₀Eval _ b' ≫
        (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g q).hom.app
          (.mk b') := by
  simp only [pullbackFstCohomologyIso_inv, Category.assoc,
    LocalCoefficientSystem.cohomologyCoefficientMap_cohomology₀Eval]

/-- **The transfer of cohomology with fibre coefficients across a weak equivalence of bases is
natural in maps over the base.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`,
and `g : B' ⟶ B` a weak homotopy equivalence. The identifications
`Hⁿ(B'; Hq(F'; M)) ≅ Hⁿ(B; Hq(F; M))` of `TauCeti.TopCat.pullbackFstCohomologyIso` carry the change
of coefficients along the morphism of local systems induced by the base change of `f` to the change
of coefficients along the morphism `TauCeti.TopCat.serreFiberCohomologyLocalSystemMapOver` induced
by `f`. -/
@[reassoc]
theorem pullbackFstCohomologyIso_hom_naturality {E' : _root_.TopCat.{u}} {p' : E' ⟶ B}
    {f : E ⟶ E'} (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    LocalCoefficientSystem.cohomologyCoefficientMap
        (serreFiberCohomologyLocalSystemMapOver (mem_serreFibrations_pullbackFst hp g)
          (mem_serreFibrations_pullbackFst hp' g) R k M
          (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) q) n ≫
        (pullbackFstCohomologyIso hp R k M hg q n).hom =
      (pullbackFstCohomologyIso hp' R k M hg q n).hom ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (serreFiberCohomologyLocalSystemMapOver hp hp' R k M hf q) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, pullbackFstCohomologyIso_inv,
    pullbackFstCohomologyIso_inv, Category.assoc,
    ← LocalCoefficientSystem.cohomologyCoefficientMap_comp,
    ← serreFiberCohomologyLocalSystemPullbackFstIso_hom_naturality,
    LocalCoefficientSystem.cohomologyCoefficientMap_comp,
    LocalCoefficientSystem.cohomologyPullback_coefficient_naturality_assoc]

end Transfer

section ArbitraryBase

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

/-- **The column `s = 0` of the second page of the cohomological Serre spectral sequence over an
arbitrary base.** For a Serre fibration `p : E ⟶ B` over any space `B`, the object `E₂^{0,q}` of
the second page of the cohomological Serre spectral sequence over the CW approximation of `B`, at
`st = (s, t)` with `s = 0` and `t = q`, is the zeroth cohomology `H⁰(B; Hq(F; M))` of `B` with
values in the local system of fibre cohomology `b ↦ Hq(p⁻¹(b); M)` of `p`. -/
def arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    ((p.arbitraryBaseSerreCohomologySpectralSequence R k M).page 2).X st ≅
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0 :=
  serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) q st hs ht ≪≫
    pullbackFstCohomologyIso hp (ModuleCat.of R R) k M
      (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q 0

/-- `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology` is
the identification of the column `s = 0` over the CW approximation, followed by the transfer
`TauCeti.TopCat.pullbackFstCohomologyIso` to `B`. -/
theorem arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_eq (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology hp R k M q st hs ht =
      serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) q st hs ht ≪≫
        pullbackFstCohomologyIso hp (ModuleCat.of R R) k M
          (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q 0 :=
  (rfl)

/-- **The row `t = 0` of the second page of the cohomological Serre spectral sequence over an
arbitrary base.** Let `p : E ⟶ B` be a Serre fibration with path-connected fibres over any space
`B`. Then `E₂^{s,0} ≅ Hˢ(B; M)`: the object at `st = (s, t)` with `t = 0` of the second page of
the cohomological Serre spectral sequence over the CW approximation `f : ΓB ⟶ B` is the singular
cohomology of `B`. It is the identification over `ΓB`, whose base change of `p` has the fibres of
`p`, followed by the inverse of the isomorphism `Hˢ(B; M) ≅ Hˢ(ΓB; M)` induced by `f`. -/
def arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology
    (hconn : ∀ b, PathConnectedSpace (p.fiber b)) (s : ℕ) (st : ℤ × ℤ) (hs : st.1 = s)
    (ht : st.2 = 0) :
    ((p.arbitraryBaseSerreCohomologySpectralSequence R k M).page 2).X st ≅
      B.singularCohomology (ModuleCat.of R R) k M s :=
  haveI := (isWeakHomotopyEquivalence_sigmaCWApproximationMap B).isIso_singularCohomologyMap
    (ModuleCat.of R R) k M s
  serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology R k M
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B))
      (fun x ↦ haveI := hconn (sigmaCWApproximationMap B x)
        (_root_.TopCat.homeoOfIso (p.fiberPullbackFstIso _ x)).symm.pathConnectedSpace) s
      st hs ht ≪≫
    (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (sigmaCWApproximationMap B) s)).symm

/-- The inverse of
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology` is
the edge map: a class of `B` is pulled back to the CW approximation `ΓB`, identified with the row
`t = 0` of the second page of the skeletal filtration of `ΓB`, and pulled back along the base
change of `p`. -/
lemma arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_inv
    (hconn : ∀ b, PathConnectedSpace (p.fiber b)) (s : ℕ) (st : ℤ × ℤ) (hs : st.1 = s)
    (ht : st.2 = 0) :
    (arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology hp R k M hconn s
        st hs ht).inv =
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (sigmaCWApproximationMap B) s ≫
        (serreCohomologySpectralSequenceIdSecondPageXIsoSingularCohomology R k M s st hs ht).inv ≫
        ((serreCohomologySpectralSequenceProj
          (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p) R k M univ).hom 2).f st := by
  rw [arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology, Iso.trans_inv,
    Iso.symm_inv, asIso_hom, serreCohomologySpectralSequenceSecondPageXIsoSingularCohomology_inv]

end ArbitraryBase

section RowZero

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- **The row `t = 0` of the second page of the cohomological Serre spectral sequence over an
arbitrary base, with local coefficients.** For a Serre fibration `p : E ⟶ B` over any space `B`,
the object `E₂^{n,0}` of the second page of the cohomological Serre spectral sequence over the CW
approximation of `B`, at `st = (s, t)` with `s = n` and `t = 0`, is the cohomology
`Hⁿ(B; H⁰(F; M))` of `B` with values in the local system `b ↦ H⁰(p⁻¹(b); M)` of zeroth cohomology
of the fibres of `p`. Neither `B` nor the fibres need be path connected. -/
def arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    ((p.arbitraryBaseSerreCohomologySpectralSequence R R M).page 2).X st ≅
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).cohomology n :=
  serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) M n st hs ht ≪≫
    pullbackFstCohomologyIso hp (ModuleCat.of R R) R M
      (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) 0 n

/-- `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology` is
the identification of the row `t = 0` over the CW approximation, followed by the transfer
`TauCeti.TopCat.pullbackFstCohomologyIso` to `B`. -/
theorem arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology_eq (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    arbitraryBaseSerreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology hp M n st hs ht =
      serreCohomologySpectralSequenceSecondPageXRowZeroIsoCohomology
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) M n st hs ht ≪≫
        pullbackFstCohomologyIso hp (ModuleCat.of R R) R M
          (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) 0 n :=
  (rfl)

end RowZero

end TauCeti.TopCat
