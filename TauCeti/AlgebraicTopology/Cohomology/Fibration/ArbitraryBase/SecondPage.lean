/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.BaseRow
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ZeroColumn.LocalCoefficients
public import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence

/-!
# The second page of the cohomological Serre spectral sequence over an arbitrary base

Let `p : E ⟶ B` be a Serre fibration over an arbitrary space `B` and `M` a module over a ring `R`.
Its cohomological Serre spectral sequence
(`TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequence`) is that of the base change
`p' : E' ⟶ ΓB` of `p` along the CW approximation `f : ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`).
Over the CW complex `ΓB`, the column `s = 0` of its second page is the zeroth cohomology of `ΓB`
with values in the local system of fibre cohomology of `p'`, and, when the fibres are path
connected, its row `t = 0` is the cohomology of `ΓB`. This file transfers these identifications to
`B` itself, with the local system `Hq(F; M) : b ↦ Hq(p⁻¹(b); M)` of `p`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), whose monodromy is path transport. No CW
structure, connectedness or finiteness is asked of `B`.

* **The column `s = 0`.** `E₂^{0,q} ≅ H⁰(B; Hq(F; M))`
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`).
  The fibre cohomology of the base change is the pullback along `f` of that of `p`
  (`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`), and zeroth cohomology with
  values in a local system, the module of its flat sections, is invariant under the weak homotopy
  equivalence `f` (`TauCeti.TopCat.pullbackFstCohomologyZeroIso`), since `f` induces an equivalence
  of fundamental groupoids
  (`ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_fundamentalGroupoidMap`). So a class
  of `E₂^{0,q}` is a family of classes of the fibres of `p`, one over each point of `B`, carried
  to one another by transport along every path of `B`.
* **The row `t = 0`.** `E₂^{s,0} ≅ Hˢ(B; M)` when every fibre of `p` is path connected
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

* `TauCeti.TopCat.pullbackFstCohomologyZeroIso`: `H⁰(B'; Hq(F'; M)) ≅ H⁰(B; Hq(F; M))` for the
  base change of `p` along a weak homotopy equivalence `g : B' ⟶ B`.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`:
  `E₂^{0,q} ≅ H⁰(B; Hq(F; M))` over an arbitrary base.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXIsoSingularCohomology`:
  `E₂^{s,0} ≅ Hˢ(B; M)` over an arbitrary base, for path-connected fibres.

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

/-- **Zeroth cohomology with fibre coefficients across a weak equivalence of bases.** Let
`p : E ⟶ B` be a Serre fibration and `g : B' ⟶ B` a weak homotopy equivalence, for instance a CW
approximation of `B`. Then the zeroth cohomology of `B'` with values in the local system of fibre
cohomology of the base change of `p` along `g` is the zeroth cohomology of `B` with values in the
local system of fibre cohomology of `p`:

`H⁰(B'; Hq(F'; M)) ≅ H⁰(B; Hq(F; M))`. -/
def pullbackFstCohomologyZeroIso (hg : g.hom.IsWeakHomotopyEquivalence) (q : ℕ) :
    (serreFiberCohomologyLocalSystem (mem_serreFibrations_pullbackFst hp g) R k M q).cohomology 0 ≅
      (serreFiberCohomologyLocalSystem hp R k M q).cohomology 0 :=
  haveI := hg.isEquivalence_fundamentalGroupoidMap
  haveI := LocalCoefficientSystem.isIso_cohomologyPullback_zero
    (serreFiberCohomologyLocalSystem hp R k M q) g
  (asIso (LocalCoefficientSystem.cohomologyCoefficientMap
      (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g q).hom 0)).symm ≪≫
    (asIso (LocalCoefficientSystem.cohomologyPullback g
      (serreFiberCohomologyLocalSystem hp R k M q) 0)).symm

/-- The inverse of `TauCeti.TopCat.pullbackFstCohomologyZeroIso` pulls a flat section of the local
system of fibre cohomology of `p` back along `g`, and reads its value at `b'`, a class of the fibre
of `p` over `g b'`, on the fibre of the base change over `b'` through
`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`. -/
@[reassoc]
lemma pullbackFstCohomologyZeroIso_inv_cohomology₀Eval (hg : g.hom.IsWeakHomotopyEquivalence)
    (q : ℕ) (b' : B') :
    (pullbackFstCohomologyZeroIso hp R k M hg q).inv ≫ LocalCoefficientSystem.cohomology₀Eval _ b' =
      LocalCoefficientSystem.cohomologyPullback g
          (serreFiberCohomologyLocalSystem hp R k M q) 0 ≫
        LocalCoefficientSystem.cohomology₀Eval _ b' ≫
        (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g q).hom.app
          (.mk b') := by
  simp only [pullbackFstCohomologyZeroIso, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Category.assoc, LocalCoefficientSystem.cohomologyCoefficientMap_cohomology₀Eval]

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
    pullbackFstCohomologyZeroIso hp (ModuleCat.of R R) k M
      (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q

/-- `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology` is
the identification of the column `s = 0` over the CW approximation, followed by the transfer
`TauCeti.TopCat.pullbackFstCohomologyZeroIso` to `B`. -/
theorem arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_eq (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    arbitraryBaseSerreCohomologySpectralSequenceSecondPageXZeroIsoCohomology hp R k M q st hs ht =
      serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) q st hs ht ≪≫
        pullbackFstCohomologyZeroIso hp (ModuleCat.of R R) k M
          (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q :=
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

end TauCeti.TopCat
