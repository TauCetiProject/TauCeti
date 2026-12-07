/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Cubical.FilteredSpace
public import TauCeti.AlgebraicTopology.Singular.Fibration.MooreReplacement
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

/-!
# The second page of the Serre spectral sequence of a fibration

Let `p : E → B` be a Serre fibration and `C ⊆ B` a CW complex containing the path component of
a point `b`. The classical computation of the second page of the Serre spectral sequence of `p`,
with the local system of fibre homology `H_q(F) : b' ↦ H_q(p⁻¹(b'); R)` and path transport as its
monodromy, is

`E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

This file proves it in every column `n ≥ 0` and every row `q ≥ 0`, for the Serre spectral
sequence of `p` itself on singular chains (`TauCeti.TopCat.serreSecondPageXIsoTwistedHomology`),
with the same local system `TauCeti.TopCat.serreFiberLocalSystemOn` as the identifications of the
column `n = 0` (`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`) and of the
row `q = 0` (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`), which hold for
every Serre fibration over a relative CW complex but only along that column or row. So for a Serre
fibration over a CW base the whole second page is `E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

The identification is first made for a Hurewicz fibration
(`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`), as the
composite of:

* the isomorphism of the Serre spectral sequence of `p` with that of its Moore-path replacement
  `E' → B`, induced by the fibre homotopy equivalence `E → E'`
  (`TauCeti.FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver`), and the comparison of
  simplicial with cubical chains (`TauCeti.filteredSpaceCubicalSpectralSequenceIso`);
* the identification of the second page of the Serre spectral sequence on cubical chains of
  `E' → B`, in every column, with the homology of `C` with coefficients in any local system
  `L` whose fibre at `b` is the homology of the fibre `F'_b` as a representation of the fundamental
  group (`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`), which goes through
  Brown's model of `C`;
* a change of coefficients (`TopPair.twistedHomologyCoefficientIso`).

The local system `L` is the one of fibre homology. For a lifting function `Λ` of `p`, the
homology of `C_*(F'_b)` in degree `-q` is the homology `H_q(p⁻¹(b))` of the fibre, with the
fundamental group acting through the transport of `Λ`
(`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq`), and the local system of transport
of `Λ` on cubical chains is the local system of fibre homology of the Serre fibration `p` on
singular chains (`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`). A Hurewicz
fibration has a lifting function (`TauCeti.IsHurewiczFibration.nonempty_liftingFunction`); the
statement does not depend on its choice.

A Serre fibration need not have a lifting function, and the inclusion `E → E'` into its Moore-path
replacement need not be a fibre homotopy equivalence. It is still a weak homotopy equivalence on
every fibre, so it induces an isomorphism of Serre spectral sequences
(`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl`) and an isomorphism of
the local systems of fibre homology
(`TauCeti.TopCat.isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl`). The end point map
`E' → B` is a Hurewicz fibration (`TauCeti.MooreReplacement.isHurewiczFibration_endpoint`), so
the identification for Hurewicz fibrations applies to it, and these two isomorphisms carry it to
`p` (`TauCeti.TopCat.serreSecondPageXIsoTwistedHomology`).

## Main definitions

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`: for a Hurewicz
  fibration `p`, the object `E²_{n,q}` of the second page of the Serre spectral sequence is
  `H_n(C; H_q(F)|_C)`, in every column `n` and every row `q`, through a lifting function of `p`.
* `TauCeti.TopCat.serreSecondPageXIsoTwistedHomology`: the same for a Serre fibration `p`, through
  its Moore-path replacement.

## Main results

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_eq`,
  `TauCeti.TopCat.serreSecondPageXIsoTwistedHomology_eq`: the isomorphisms are the composites of
  the comparisons above.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 and its form with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] (R : Type) [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

namespace IsHurewiczFibration

/-- **The second page of the Serre spectral sequence of a Hurewicz fibration.** Let `C ⊆ B` be a
CW complex containing the path component of `b`, with Moore paths `τ` from `b` to the centres of
its cells, and `p : E → B` a Hurewicz fibration. The object at `pq` of the second page (Mathlib's
page `3`) of the Serre spectral sequence of `p` on singular chains, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular homology
`H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. This holds in every column `n` and every row
`q`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomology (hp : IsHurewiczFibration.{0} p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((TopCat.serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (TopCat.serreFiberLocalSystemOn (B := TopCat.of B) C R
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q) n :=
  let Λ : LiftingFunction (TopCat.ofHom p).hom := hp.nonempty_liftingFunction.some
  haveI := (fiberHomotopyEquiv hp).isIso_serreSpectralSequenceMapOver (C := C) R
    (p := TopCat.ofHom p) (p' := TopCat.ofHom (endpoint p))
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (asIso (TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
        (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (fiberHomotopyEquiv hp).toFun)
        (TopCat.hom_ext (fiberHomotopyEquiv hp).comp_toFun)) ≪≫
        (filteredSpaceCubicalSpectralSequenceIso R
          (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))).symm) ≪≫
    cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p pq.1 pq.2 n (by lia)
      (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b q (by lia)) ≪≫
    (complexBasePair C).twistedHomologyCoefficientIso
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
        (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q Λ R).symm)
      n

/-- `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` is the
composite, on the second page, of the isomorphism of Serre spectral sequences induced by the fibre
homotopy equivalence `TauCeti.MooreReplacement.fiberHomotopyEquiv` from `p` to its Moore-path
replacement and of the inverse of the comparison
`TauCeti.filteredSpaceCubicalSpectralSequenceIso` of cubical and simplicial chains, followed by
`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` for the identification
`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq` of the coefficients with fibre
homology, and the change of coefficients along
`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`, all for the lifting function of `p`
chosen by `TauCeti.IsHurewiczFibration.nonempty_liftingFunction`. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_eq (hp : IsHurewiczFibration.{0} p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    hp.serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q pq hb ha =
      haveI := (fiberHomotopyEquiv hp).isIso_serreSpectralSequenceMapOver (C := C) R
        (p := TopCat.ofHom p) (p' := TopCat.ofHom (endpoint p))
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (asIso (TopCat.serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
            (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (fiberHomotopyEquiv hp).toFun)
            (TopCat.hom_ext (fiberHomotopyEquiv hp).comp_toFun)) ≪≫
            (filteredSpaceCubicalSpectralSequenceIso R
              (monotone_preimageSkeleton (C := C) (TopCat.ofHom (endpoint p)))).symm) ≪≫
        cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p pq.1 pq.2 n (by lia)
          (fiberLocalSystemCohomologyRepresentationEquivOfEq R
            (p := TopCat.ofHom p) hp.nonempty_liftingFunction.some b q (by lia)) ≪≫
        (complexBasePair C).twistedHomologyCoefficientIso
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
            (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
              (mem_serreFibrations (p := TopCat.ofHom p) hp) q hp.nonempty_liftingFunction.some
              R).symm)
          n :=
  (rfl)

end IsHurewiczFibration

namespace TopCat

/-- **The second page of the Serre spectral sequence of a Serre fibration.** Let `C ⊆ B` be a CW
complex containing the path component of `b`, with Moore paths `τ` from `b` to the centres of its
cells, and `p : E → B` a Serre fibration. The object at `pq` of the second page (Mathlib's page
`3`) of the Serre spectral sequence of `p` on singular chains, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the singular homology
`H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre homology
`b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. This holds in every column `n` and every row
`q`. -/
def serreSecondPageXIsoTwistedHomology (hp : serreFibrations (TopCat.ofHom p)) (n q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) C R hp q) n :=
  haveI := isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C) R hp
  haveI := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp q
  (((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (asIso (serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
        (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
        (TopCat.hom_ext (endpoint_comp_incl p)))) :
      ((serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
        ((serreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X pq) ≪≫
    (isHurewiczFibration_endpoint p).serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC n q
      pq hb ha ≪≫
    (complexBasePair C).twistedHomologyCoefficientIso
      (asIso (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
        (IsHurewiczFibration.mem_serreFibrations (p := TopCat.ofHom (endpoint p))
          (isHurewiczFibration_endpoint.{0} p))
        (TopCat.hom_ext (endpoint_comp_incl p)) q)).symm n

/-- `TauCeti.TopCat.serreSecondPageXIsoTwistedHomology` is the composite, on the second page, of
the isomorphism of Serre spectral sequences induced by the inclusion `E → E'` of `p` into its
Moore-path replacement, of
`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` for the end point
map `E' → B`, and of the change of coefficients along the inverse of the isomorphism of local
systems of fibre homology induced by the inclusion. -/
theorem serreSecondPageXIsoTwistedHomology_eq (hp : serreFibrations (TopCat.ofHom p)) (n q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    serreSecondPageXIsoTwistedHomology R τ hC hp n q pq hb ha =
      haveI := isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (C := C) R hp
      haveI := isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (B := TopCat.of B) C R hp q
      (((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (asIso (serreSpectralSequenceMapOver C R (p := TopCat.ofHom p)
            (p' := TopCat.ofHom (endpoint p)) (f := TopCat.ofHom (incl p))
            (TopCat.hom_ext (endpoint_comp_incl p)))) :
          ((serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
            ((serreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X pq) ≪≫
        (isHurewiczFibration_endpoint p).serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC
          n q pq hb ha ≪≫
        (complexBasePair C).twistedHomologyCoefficientIso
          (asIso (serreFiberLocalSystemOnMap (B := TopCat.of B) C R hp
            (IsHurewiczFibration.mem_serreFibrations (p := TopCat.ofHom (endpoint p))
              (isHurewiczFibration_endpoint.{0} p))
            (TopCat.hom_ext (endpoint_comp_incl p)) q)).symm n :=
  (rfl)

end TopCat

end TauCeti
