/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.PathComponent
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase.SecondPage

/-!
# The second page of the Serre spectral sequence of a Serre fibration over an arbitrary base

Let `p : E ⟶ B` be a Serre fibration over a space `B` with no CW structure. Its Serre spectral
sequence (`TopCat.Hom.arbitraryBaseSerreSpectralSequence`) is that of the base change `p'` of `p`
along the CW approximation `ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`), which is again a Serre
fibration (`TauCeti.TopCat.mem_serreFibrations_pullbackFst`), over a CW complex. Over a CW complex
every column of the second page of a Serre fibration is computed through Brown's model of the
Moore-path replacement (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`), and
the homology of `ΓB` with coefficients in the fibre homology of `p'` is that of `B` with
coefficients in the fibre homology of `p` (`TauCeti.TopCat.pullbackFstTwistedHomologyIso`).
Together they give

`E²_{n,q} ≅ H_n(B; H_q(F))`, for every `n` and `q`

(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`), with
coefficients in the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` of `p` and its path
transport (`TauCeti.TopCat.serreFiberLocalSystem`). This is the form of the second page that
applies to a base such as a closed manifold, which carries no chosen CW structure, and to every
Hurewicz fibration (`TauCeti.IsHurewiczFibration.mem_serreFibrations`). The column `0` and the row
`q = 0` hold with no connectedness hypothesis and in every universe
(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology`,
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`).

Brown's model is built at one point of `ΓB` and reaches only its path component, so, as over a CW
base, this identification takes Moore paths from a point of `ΓB` to the centres of all its cells,
which exist exactly when `B` is path-connected. Over a base that is not path connected, the second
page over `ΓB` is the direct sum of the second pages over its path components
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology`), and hence
`H_n(ΓB; H_q(F))` (`TauCeti.TopCat.nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology`),
so the second page is `H_n(B; H_q(F))` over every base
(`TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology`).

## Main definitions

* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`: for a Serre
  fibration, `E²_{n,q} ≅ H_n(B; H_q(F))` in every column `n` and every row `q`.

## Main results

* `TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology`:
  over every base, path connected or not, `E²_{n,q}` is isomorphic to `H_n(B; H_q(F))` in every
  column `n` and every row `q`.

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

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{0}} {p : E ⟶ B} (R : Type) [CommRing R]
  {b : sigmaCWApproximation B}
  (τ : ∀ (n : ℕ) (j : cell (univ : Set (sigmaCWApproximation B)) n),
    MoorePathBetween (sigmaCWApproximation B) b (map n j 0))

/-- **The second page of the Serre spectral sequence of a Serre fibration over an arbitrary
base.** Let `p : E ⟶ B` be a Serre fibration over a space `B`, and `τ` Moore paths from a point
`b` of the CW approximation `ΓB` of `B` to the centres of the cells of `ΓB`, which exist exactly
when `B` is path-connected. The object at `pq` of the second page (Mathlib's page `3`) of the
Serre spectral sequence of `p` over `ΓB`, with `pq.2 = n - 1` and `pq.1 + pq.2 = -(q + n)`, which
is the classical `E²_{n,q}`, is the singular homology `H_n(B; H_q(F))` of `B` with coefficients
in the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` of `p`. This holds in every column `n`
and every row `q`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology (hp : serreFibrations p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (serreFiberLocalSystem hp (ModuleCat.of R R) q).twistedHomology n :=
  serreSpectralSequenceSecondPageXIsoTwistedHomology
      (p := (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).hom) R τ (subset_univ _)
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) n q pq hb ha ≪≫
    pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q n

/-- `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology` is the
identification of the second page over the CW approximation `ΓB` of the base change of `p`, a
Serre fibration, followed by the transfer `TauCeti.TopCat.pullbackFstTwistedHomologyIso` from `ΓB`
to `B`. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq
    (hp : serreFibrations p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp n q pq hb ha =
      serreSpectralSequenceSecondPageXIsoTwistedHomology
          (p := (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).hom) R τ (subset_univ _)
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) n q pq hb ha ≪≫
        pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)
          q n :=
  (rfl)

/-- **The second page of the Serre spectral sequence of a Serre fibration over an arbitrary
base, path connected or not.** For a Serre fibration `p : E ⟶ B`, the object `E²_{n,q}` of the
second page of its Serre spectral sequence is isomorphic to the homology `H_n(B; H_q(F))` of `B`
with coefficients in the local system of fibre homology of `p`, in every column `n` and every row
`q`. Over the CW approximation `ΓB`, the second page is the direct sum of the second pages over the
path components (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology`), hence
`H_n(ΓB; H_q(F))` (`TauCeti.TopCat.nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology`),
and the homology of `ΓB` is that of `B` (`TauCeti.TopCat.pullbackFstTwistedHomologyIso`). -/
theorem nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology
    (hp : serreFibrations p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (serreFiberLocalSystem hp (ModuleCat.of R R) q).twistedHomology n) := by
  obtain ⟨e⟩ := nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology
    (p := (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).hom) R
    (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) n q pq hb ha
  exact ⟨e ≪≫ pullbackFstTwistedHomologyIso hp R
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q n⟩

end TauCeti.TopCat
