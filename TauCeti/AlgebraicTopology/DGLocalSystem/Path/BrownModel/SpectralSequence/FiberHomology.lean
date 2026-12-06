/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem

/-!
# The second page of the Serre spectral sequence of a Hurewicz fibration

Let `p : E → B` be a Hurewicz fibration and `C ⊆ B` a CW complex containing the path component of
a point `b`. The classical computation of the second page of the Serre spectral sequence of `p`,
with the local system of fibre homology `H_q(F) : b' ↦ H_q(p⁻¹(b'); R)` and path transport as its
monodromy, is

`E²_{n,q} ≅ H_n(C; H_q(F)|_C)`.

This file proves it in the columns `n ≥ 2`, for the Serre spectral sequence of `p` itself on
singular chains (`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`),
with the same local system `TauCeti.TopCat.serreFiberLocalSystemOn` as the identifications of the
column `n = 0` (`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`) and of
the row `q = 0` (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`), which hold
for every Serre fibration. The column `n = 1` is not covered here. The isomorphism is the
composite of:

* Brown's isomorphism of the Serre spectral sequence of `p` with the index spectral sequence of
  Brown's model of `C`, with coefficients in the chains `C_*(F'_b)` on the fibre of the Moore-path
  replacement of `p` (`TauCeti.brownModelFibrationSerreSpectralSequenceIso`);
* the identification of the second page of the index spectral sequence with the homology of the
  classical complex of Brown's cocycle on the cohomology of `C_*(F'_b)`
  (`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`);
* the identification of that homology, in the degrees `n ≥ 2`, with the cellular homology of `C`
  with coefficients in any local system `L` whose fibre at `b` is that cohomology as a
  representation of the fundamental group (`TauCeti.brownModelTwistedCellularHomologyIso`), and
  of cellular with singular homology (`TauCeti.twistedCellularSingularHomologyIso`).

The local system `L` is the one of fibre homology. For a lifting function `Λ` of `p`, the
homology of `C_*(F'_b)` in degree `-q` is the homology `H_q(p⁻¹(b))` of the fibre, with the
fundamental group acting through the transport of `Λ`
(`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq`), and the local system of transport
of `Λ` on cubical chains is the local system of fibre homology of the Serre fibration `p` on
singular chains (`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`). A Hurewicz
fibration has a lifting function (`TauCeti.IsHurewiczFibration.nonempty_liftingFunction`); the
statement does not depend on its choice.

## Main definitions

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`: for a Hurewicz
  fibration `p`, the object `E²_{n,q}` of the second page of the Serre spectral sequence, for
  `n ≥ 2`, is `H_n(C; H_q(F)|_C)`.

## Main results

* `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology_eq`: the
  isomorphism is the composite of the comparisons above.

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

/-- **The second page of the Serre spectral sequence of a Hurewicz fibration, in the columns
`n ≥ 2`.** Let `C ⊆ B` be a CW complex containing the path component of `b`, with Moore paths `τ`
from `b` to the centres of its cells, and `p : E → B` a Hurewicz fibration. The object at `pq` of
the second page (Mathlib's page `3`) of the Serre spectral sequence of `p` on singular chains, with
`pq.2 = n - 1` and `pq.1 + pq.2 = -(q + n)` for `n = m + 2`, which is the classical `E²_{n,q}`, is
the singular homology `H_n(C; H_q(F)|_C)` of `C` with coefficients in the local system of fibre
homology `b' ↦ H_q(p⁻¹(b'); R)` of `p`, restricted to `C`. -/
def serreSpectralSequenceSecondPageXIsoTwistedHomology (hp : IsHurewiczFibration.{0} p)
    (m q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = m + 1) (ha : pq.1 + pq.2 = -(q + m + 2)) :
    ((TopCat.serreSpectralSequence C (TopCat.ofHom p) R).page 3).X pq ≅
      (complexBasePair C).twistedHomology
        (TopCat.serreFiberLocalSystemOn (B := TopCat.of B) C R
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q) (m + 2) :=
  let Λ : LiftingFunction (TopCat.ofHom p).hom := hp.nonempty_liftingFunction.some
  ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
      (brownModelFibrationSerreSpectralSequenceIso (H := PUnit.{1}) (R := R) τ hC hp).symm ≪≫
    RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ pq.1 pq.2 ≪≫
    brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _ (pq.1 + 2 * pq.2 + 1)
      (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ b q (by lia)) m pq.2 (by lia) ≪≫
    twistedCellularSingularHomologyIso C _ (m + 1 + 1) ≪≫
    HomologicalComplex.homologyMapIso ((complexBasePair C).twistedChainComplexCoefficientIso
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
        (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
          (mem_serreFibrations (p := TopCat.ofHom p) hp) q Λ R).symm))
      (m + 1 + 1)

/-- `TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology` is the
composite of the inverse of Brown's isomorphism
`TauCeti.brownModelFibrationSerreSpectralSequenceIso` on the second page, the second-page
isomorphism `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology` of the
index spectral sequence, the comparison `TauCeti.brownModelTwistedCellularHomologyIso` with
cellular homology for the identification
`TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq` of the coefficients with fibre
homology, the comparison `TauCeti.twistedCellularSingularHomologyIso` of cellular with singular
homology, and the change of coefficients along
`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`, all for the lifting function of `p`
chosen by `TauCeti.IsHurewiczFibration.nonempty_liftingFunction`. -/
theorem serreSpectralSequenceSecondPageXIsoTwistedHomology_eq (hp : IsHurewiczFibration.{0} p)
    (m q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = m + 1) (ha : pq.1 + pq.2 = -(q + m + 2)) :
    hp.serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC m q pq hb ha =
      ((SpectralSequence.pageFunctor _ _ 2 3) ⋙ HomologicalComplex.eval _ _ pq).mapIso
          (brownModelFibrationSerreSpectralSequenceIso (H := PUnit.{1}) (R := R) τ hC hp).symm ≪≫
        RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology _ _ pq.1 pq.2 ≪≫
        brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _
          (pq.1 + 2 * pq.2 + 1) (fiberLocalSystemCohomologyRepresentationEquivOfEq R
            (p := TopCat.ofHom p) hp.nonempty_liftingFunction.some b q (by lia))
          m pq.2 (by lia) ≪≫
        twistedCellularSingularHomologyIso C _ (m + 1 + 1) ≪≫
        HomologicalComplex.homologyMapIso ((complexBasePair C).twistedChainComplexCoefficientIso
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).mapIso
            (TopCat.serreFiberLocalSystemIsoFiberLocalSystem
              (mem_serreFibrations (p := TopCat.ofHom p) hp) q hp.nonempty_liftingFunction.some
              R).symm))
          (m + 1 + 1) :=
  (rfl)

end IsHurewiczFibration

end TauCeti
