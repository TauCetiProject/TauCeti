/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients

/-!
# The second page of the Serre spectral sequence over an arbitrary base

Let `p : E ⟶ B` be a Serre fibration over an arbitrary space `B`. Its Serre spectral sequence
(`TopCat.Hom.arbitraryBaseSerreSpectralSequence`) is that of the base change `p' : E' ⟶ ΓB` of `p`
along the CW approximation `f : ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`). Over the CW complex
`ΓB`, the second page of `p'` is homology of `ΓB` with coefficients in the local system of fibre
homology of `p'`. This file transfers these identifications to `B` itself, so that the second page
of the Serre spectral sequence of `p` is the homology of `B` with coefficients in the local system
`H_q(F) : b ↦ H_q(p⁻¹(b); R)` of `p`, with path transport as its monodromy
(`TauCeti.TopCat.serreFiberLocalSystem`). No CW structure, connectedness or finiteness is asked of
`B`.

The transfer has two steps.

* **The fibres of a base change.** The fibre of a base change `B' ×_B E ⟶ B'` of `p` along any map
  `g : B' ⟶ B` over `b'` is the fibre of `p` over `g b'`, so the local system of fibre homology of
  the base change is the pullback along `g` of that of `p`
  (`TauCeti.TopCat.serreFiberLocalSystemPullbackFstIso`, and
  `TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso` on a subspace of `B'`).
* **Weak equivalence invariance.** A weak homotopy equivalence induces isomorphisms on homology with
  local coefficients (`ContinuousMap.IsWeakHomotopyEquivalence.isIso_twistedHomologyMap`). So for a
  weak homotopy equivalence `g : B' ⟶ B` from a CW complex, the homology of `B'` with coefficients
  in the fibre homology of the base change is the homology of `B` with coefficients in the fibre
  homology of `p` (`TauCeti.TopCat.pullbackFstTwistedHomologyIso`). This is natural in maps `f`
  over `B`, which act on both sides by the changes of coefficients they induce
  (`TauCeti.TopCat.pullbackFstTwistedHomologyIso_hom_naturality`).

For the CW approximation, the identifications of the row `q = 0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`) and of the column `0`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`) over a CW base, which hold
for every Serre fibration, then give

* `E²_{n,0} ≅ H_n(B; H_0(F))`
  (`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`);
* `E²_{0,q} ≅ H_0(B; H_q(F))`
  (`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology`).

These two hold in every universe and need no connectedness of `B`. For a Serre fibration over
any base in the lowest universe, path connected or not, every column and every row satisfies
`E²_{n,q} ≅ H_n(B; H_q(F))`
(`TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology` in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.ArbitraryBase`, which
goes through Brown's model). Over a path-connected base, the same file gives this isomorphism
explicitly, through Moore paths
(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`).

## Main definitions

* `TauCeti.TopCat.pullbackFstTwistedHomologyIso`: `H_n(B'; H_q(F')) ≅ H_n(B; H_q(F))` for the base
  change of `p` along a weak homotopy equivalence `g : B' ⟶ B` from a CW complex.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`:
  `E²_{n,0} ≅ H_n(B; H_0(F))` over an arbitrary base.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology`:
  `E²_{0,q} ≅ H_0(B; H_q(F))` over an arbitrary base.

## Main results

* `TauCeti.TopCat.pullbackFstTwistedHomologyIso_hom_naturality`: the transfer
  `H_n(B'; H_q(F')) ≅ H_n(B; H_q(F))` is natural in maps over `B`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 with its form with local coefficients,
  and its reduction to CW bases through CW approximation.
-/

public section

noncomputable section

universe u

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section Transfer

variable (R : Type u) [Ring R] {B' : _root_.TopCat.{u}} [T2Space B'] {D : Set B'}
  [RelCWComplex (univ : Set B') D] [IsEmpty D] {g : B' ⟶ B}

omit [T2Space B'] in
/-- A weak homotopy equivalence `g : B' ⟶ B`, read on `univ ⊆ B'`, is a weak homotopy equivalence
`univ → B`. -/
private lemma isWeakHomotopyEquivalence_comp_subtypeVal_univ
    (hg : g.hom.IsWeakHomotopyEquivalence) :
    (g.hom.comp (⟨Subtype.val, continuous_subtypeVal⟩ :
      C((univ : Set B'), B'))).IsWeakHomotopyEquivalence :=
  hg.comp (Homeomorph.Set.univ B').isWeakHomotopyEquivalence

/-- **Homology with fibre coefficients across a weak equivalence of bases.** Let `p : E ⟶ B` be a
Serre fibration and `g : B' ⟶ B` a weak homotopy equivalence from a CW complex `B'`, for instance a
CW approximation of `B`. Then the homology of `B'` with coefficients in the local system of fibre
homology of the base change of `p` along `g` is the homology of `B` with coefficients in the local
system of fibre homology of `p`:

`H_n(B'; H_q(F')) ≅ H_n(B; H_q(F))`.

The left side is read on the CW complex `univ ⊆ B'` relative to its empty base, as in the
identifications of the second page of the Serre spectral sequence over a CW base. -/
def pullbackFstTwistedHomologyIso (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    (complexBasePair (univ : Set B')).twistedHomology
        (serreFiberLocalSystemOn (univ : Set B') R (mem_serreFibrations_pullbackFst hp g) q) n ≅
      (serreFiberLocalSystem hp (ModuleCat.of R R) q).twistedHomology n :=
  (complexBasePair (univ : Set B')).twistedHomologyCoefficientIso
      (serreFiberLocalSystemOnPullbackFstIso hp R univ g q) n ≪≫
    (asIso ((complexBasePair (univ : Set B')).twistedHomologyπ _ n)).symm ≪≫
    -- The instance is supplied by hand: it is stated for the bundled `TopCat.of B`, which
    -- instance search does not identify with `B`.
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap
      (_root_.TopCat.ofHom (g.hom.comp (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((univ : Set B'), B'))))
      (serreFiberLocalSystem hp (ModuleCat.of R R) q) n)
      ((isWeakHomotopyEquivalence_comp_subtypeVal_univ hg).isIso_twistedHomologyMap (Y := B) _ n)

/-- `TauCeti.TopCat.pullbackFstTwistedHomologyIso` changes the coefficients along
`TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso`, reads the homology of `univ` relative to its
empty base as its absolute homology, and maps it to `B` along `univ → B' → B`. -/
theorem pullbackFstTwistedHomologyIso_hom (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    (pullbackFstTwistedHomologyIso hp R hg q n).hom =
      (complexBasePair (univ : Set B')).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnPullbackFstIso hp R univ g q).hom n ≫
        -- The instance is supplied by hand: instance search does not identify the coefficients,
        -- pulled back to the bundled `TopCat.of univ`, with those of the pair.
        @inv _ _ _ _ ((complexBasePair (univ : Set B')).twistedHomologyπ _ n)
          (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ n) ≫
        LocalCoefficientSystem.twistedHomologyMap
          (_root_.TopCat.ofHom (g.hom.comp (⟨Subtype.val, continuous_subtypeVal⟩ :
            C((univ : Set B'), B'))))
          (serreFiberLocalSystem hp (ModuleCat.of R R) q) n := by
  simp only [pullbackFstTwistedHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  -- The coefficients of the pair are those pulled back to the bundled `TopCat.of univ` only up to
  -- unfolding, so the characteristic lemma of the change of coefficients is applied as a term.
  exact congrArg₂ (· ≫ ·) (TopPair.twistedHomologyCoefficientIso_hom _ n) rfl

/-- **The transfer of homology with fibre coefficients across a weak equivalence of bases is
natural in maps over the base.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`,
and `g : B' ⟶ B` a weak homotopy equivalence from a CW complex. The identifications
`H_n(B'; H_q(F')) ≅ H_n(B; H_q(F))` of `TauCeti.TopCat.pullbackFstTwistedHomologyIso` carry the
change of coefficients along the morphism of local systems induced by the base change of `f` to the
change of coefficients along the morphism `TauCeti.TopCat.serreFiberLocalSystemMapOver` induced by
`f`. -/
@[reassoc]
theorem pullbackFstTwistedHomologyIso_hom_naturality {E' : _root_.TopCat.{u}} {p' : E' ⟶ B}
    {f : E ⟶ E'} (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hg : g.hom.IsWeakHomotopyEquivalence) (q n : ℕ) :
    (complexBasePair (univ : Set B')).twistedHomologyCoefficientMap
        (serreFiberLocalSystemOnMap univ R (mem_serreFibrations_pullbackFst hp g)
          (mem_serreFibrations_pullbackFst hp' g)
          (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) q) n ≫
        (pullbackFstTwistedHomologyIso hp' R hg q n).hom =
      (pullbackFstTwistedHomologyIso hp R hg q n).hom ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q) n := by
  rw [pullbackFstTwistedHomologyIso_hom, pullbackFstTwistedHomologyIso_hom,
    ← TopPair.twistedHomologyCoefficientMap_comp_assoc,
    serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnPullbackFstIso_hom hp R univ g q hp' hf,
    TopPair.twistedHomologyCoefficientMap_comp_assoc, Category.assoc, Category.assoc,
    LocalCoefficientSystem.twistedHomologyMap_naturality]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap _ _ _

end Transfer

section ArbitraryBase

variable (R : Type u) [Ring R]

/-- **The row `q = 0` of the second page of the Serre spectral sequence over an arbitrary base.**
For a Serre fibration `p : E ⟶ B` over any space `B`, the object `E²_{n,0}` of the second page
(numbered `3`) of the Serre spectral sequence over the CW approximation of `B`, at `pq = (a, b)`
with `b = n - 1` and `a + b = -n`, is the homology `H_n(B; H_0(F))` of `B` with coefficients in the
local system `H_0(F) : b ↦ H_0(p⁻¹(b); R)` of the path components of the fibres of `p`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (serreFiberLocalSystem hp (ModuleCat.of R R) 0).twistedHomology n :=
  serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology univ
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) R n pq hb ha ≪≫
    pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) 0 n

/-- `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology` is
the identification of the row `q = 0` over the CW approximation, followed by the transfer
`TauCeti.TopCat.pullbackFstTwistedHomologyIso` to `B`. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_eq (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    arbitraryBaseSerreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology hp R n pq hb ha =
      serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology univ
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) R n pq hb ha ≪≫
        pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)
          0 n :=
  (rfl)

/-- **The column `0` of the second page of the Serre spectral sequence over an arbitrary base.**
For a Serre fibration `p : E ⟶ B` over any space `B`, the object `E²_{0,q}` of the second page
(numbered `3`) of the Serre spectral sequence over the CW approximation of `B`, at `pq = (a, b)`
with `b = -1` and `a + b = -q`, is the homology `H_0(B; H_q(F))` of `B` with coefficients in the
local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` of `p`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology (q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      (serreFiberLocalSystem hp (ModuleCat.of R R) q).twistedHomology 0 :=
  serreSpectralSequenceSecondPageXZeroIsoTwistedHomology univ R
      (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) q pq hb ha ≪≫
    pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) q 0

/-- `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology` is the
identification of the column `0` over the CW approximation, followed by the transfer
`TauCeti.TopCat.pullbackFstTwistedHomologyIso` to `B`. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology_eq (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    arbitraryBaseSerreSpectralSequenceSecondPageXZeroIsoTwistedHomology hp R q pq hb ha =
      serreSpectralSequenceSecondPageXZeroIsoTwistedHomology univ R
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) q pq hb ha ≪≫
        pullbackFstTwistedHomologyIso hp R (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)
          q 0 :=
  (rfl)

end ArbitraryBase

end TauCeti.TopCat
