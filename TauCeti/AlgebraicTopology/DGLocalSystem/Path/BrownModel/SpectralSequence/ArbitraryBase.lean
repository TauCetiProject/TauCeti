/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase.SecondPage

/-!
# The second page of the Serre spectral sequence of a Hurewicz fibration over an arbitrary base

Let `p : E ⟶ B` be a Hurewicz fibration over a space `B` with no CW structure. Its Serre spectral
sequence (`TopCat.Hom.arbitraryBaseSerreSpectralSequence`) is that of the base change `p'` of `p`
along the CW approximation `ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`), which is again a Hurewicz
fibration, over a CW complex. Over a CW complex the columns `n ≥ 2` of the second page of a
Hurewicz fibration are computed through Brown's model
(`TauCeti.IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology`), and the
homology of `ΓB` with coefficients in the fibre homology of `p'` is that of `B` with coefficients
in the fibre homology of `p` (`TauCeti.TopCat.pullbackFstTwistedHomologyIso`). Together they give

`E²_{n,q} ≅ H_n(B; H_q(F))`, for `n ≥ 2`

(`TauCeti.IsHurewiczFibration.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`),
with coefficients in the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` of `p` and its path
transport (`TauCeti.TopCat.serreFiberLocalSystem`). This is the form of the second page that applies
to a base such as a closed manifold, which carries no chosen CW structure. The column `0` and the
row `q = 0` hold for every Serre fibration over every base
(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology`,
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`).

Brown's model is built at one point of `ΓB` and reaches only its path component, so, as over a CW
base, the identification takes Moore paths from a point of `ΓB` to the centres of all its cells.
They exist exactly when `B` is path-connected; for a path-connected base the second page is
therefore always `H_n(B; H_q(F))`
(`nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology` in the namespace
`TauCeti.IsHurewiczFibration`).

## Main definitions

* `TauCeti.IsHurewiczFibration.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`:
  for a Hurewicz fibration, `E²_{n,q} ≅ H_n(B; H_q(F))` for `n ≥ 2`.

## Main results

* `nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology` in the namespace
  `TauCeti.IsHurewiczFibration`: over a path-connected base, `E²_{n,q}` is isomorphic to
  `H_n(B; H_q(F))` for `n ≥ 2`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 with its form with local coefficients,
  and its reduction to CW bases through CW approximation.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.IsHurewiczFibration

variable {E B : _root_.TopCat.{0}} {p : E ⟶ B} (R : Type) [CommRing R]
  {b : sigmaCWApproximation B}
  (τ : ∀ (n : ℕ) (j : cell (univ : Set (sigmaCWApproximation B)) n),
    MoorePathBetween (sigmaCWApproximation B) b (map n j 0))

/-- **The second page of the Serre spectral sequence of a Hurewicz fibration over an arbitrary
base, in the columns `n ≥ 2`.** Let `p : E ⟶ B` be a Hurewicz fibration over a space `B`, and `τ`
Moore paths from a point `b` of the CW approximation `ΓB` of `B` to the centres of the cells of
`ΓB`, which exist exactly when `B` is path-connected. The object at `pq` of the second page
(Mathlib's page `3`) of the Serre spectral sequence of `p` over `ΓB`, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)` for `n = m + 2`, which is the classical `E²_{n,q}`, is the singular
homology `H_n(B; H_q(F))` of `B` with coefficients in the local system of fibre homology
`b ↦ H_q(p⁻¹(b); R)` of `p`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology
    (hp : IsHurewiczFibration.{0} p) (m q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = m + 1)
    (ha : pq.1 + pq.2 = -(q + m + 2)) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (TopCat.serreFiberLocalSystem hp.mem_serreFibrations (ModuleCat.of R R) q).twistedHomology
        (m + 2) :=
  IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology
      (p := (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).hom) R τ (subset_univ _)
      (hp.pullback (sigmaCWApproximationMap B).hom) m q pq hb ha ≪≫
    TopCat.pullbackFstTwistedHomologyIso hp.mem_serreFibrations R
      (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q (m + 2)

/-- `TauCeti.IsHurewiczFibration.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology` is
the identification of the columns `n ≥ 2` of the second page over the CW approximation `ΓB` of the
base change of `p`, a Hurewicz fibration, followed by the transfer
`TauCeti.TopCat.pullbackFstTwistedHomologyIso` from `ΓB` to `B`. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq
    (hp : IsHurewiczFibration.{0} p) (m q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = m + 1)
    (ha : pq.1 + pq.2 = -(q + m + 2)) :
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp m q pq hb ha =
      IsHurewiczFibration.serreSpectralSequenceSecondPageXIsoTwistedHomology
          (p := (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).hom) R τ (subset_univ _)
          (hp.pullback (sigmaCWApproximationMap B).hom) m q pq hb ha ≪≫
        TopCat.pullbackFstTwistedHomologyIso hp.mem_serreFibrations R
          (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q (m + 2) :=
  (rfl)


/-- **The second page of the Serre spectral sequence of a Hurewicz fibration over a path-connected
base, in the columns `n ≥ 2`.** For a Hurewicz fibration `p : E ⟶ B` over a path-connected space
`B`, the object `E²_{n,q}`, `n = m + 2`, of the second page of its Serre spectral sequence is
isomorphic to the homology `H_n(B; H_q(F))` of `B` with coefficients in the local system of fibre
homology of `p`. The CW approximation of `B` is path-connected
(`ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_iff`), which provides the Moore paths
of `TauCeti.IsHurewiczFibration.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`. -/
theorem nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology
    [PathConnectedSpace B] (hp : IsHurewiczFibration.{0} p) (m q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = m + 1) (ha : pq.1 + pq.2 = -(q + m + 2)) :
    Nonempty (((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (TopCat.serreFiberLocalSystem hp.mem_serreFibrations (ModuleCat.of R R) q).twistedHomology
        (m + 2)) := by
  have := (isWeakHomotopyEquivalence_sigmaCWApproximationMap B).pathConnectedSpace_iff.2 ‹_›
  exact ⟨arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R
    (b := Classical.arbitrary _)
    (fun _ _ ↦ (nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined _ _)).some) hp m q pq hb
    ha⟩

end TauCeti.IsHurewiczFibration
