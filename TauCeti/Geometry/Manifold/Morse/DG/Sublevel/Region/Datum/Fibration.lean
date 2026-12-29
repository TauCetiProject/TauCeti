/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso

/-!
# The fibration theorem for a DG Morse datum of a region

A DG Morse datum (`TauCeti.DGMorseRegionDatum`) of a region `W` of a closed manifold, for a map
`φ : W → Y`, contains a map `θ : W → Y` homotopic to `φ` which sends the critical points in `W` to
the base point `y₀`. Let `W` be a union of path components of a strict sublevel of the Morse
function of the datum. This file states the fibration theorem for a region
(`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting`) for such a
datum, over a ring whose only unit is `1`: the DG Morse homology of the datum with coefficients in
the DG local system of a map `p : Z → Y`, the chains on the homotopy fibre of `p` over `y₀`, is the
homology of the homotopy pullback of `θ` and `p`.

## Main results

* `TauCeti.DGMorseRegionDatum.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom`:
  the comparison with the chains on the homotopy pullback is a quasi-isomorphism, for one cell chain
  system and all maps `p`.
* `TauCeti.DGMorseRegionDatum.nonempty_homology_complexFunctor_fibrationLocalSystem_iso`: the
  resulting identification of homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseRegionDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W : Set M} {k : Type} [CommRing k] [Subsingleton kˣ]
  {Y : Type} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y}
  (D : DGMorseRegionDatum E φ y₀ k) [DecidablePred (· ∈ W)] {b : ℝ}
  (hWb : W ⊆ {m | D.morseFunction m < b})
  (hWp : ∀ x ∈ W, pathComponentIn {m | D.morseFunction m < b} x ⊆ W)

include hWb hWp

/-- **The fibration theorem for a DG Morse datum.** Let `W` be a union of path components of a
strict sublevel of the Morse function of the datum. Over a ring whose only unit is `1`, there is a
cell chain system on the Latour cells for which the fibration comparison is a quasi-isomorphism, for
every map `p : Z → Y`. -/
theorem exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom :
    ∃ Γ : CellChainSystem (D.isAdapted.morseLatourCellComp D.level_ne) D.chainSystem,
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)),
        QuasiIso (D.isAdapted.dgMorseRegionFibrationHom D.isMorse D.subset_closure_range_level
          D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ p) := by
  obtain ⟨Γ, hΓ⟩ :=
    D.isMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom D.isAdapted
      D.isMorse D.subset_closure_range_level D.level_ne D.representsFundamentalClasses
  exact ⟨Γ, hΓ hWb hWp D.isSublevelSaturated D.eval_eq⟩

/-- **The DG Morse homology of a datum with coefficients in the DG local system of a map.** Let `W`
be a union of path components of a strict sublevel of the Morse function of the datum. Over a ring
whose only unit is `1`, the DG Morse homology of the datum with coefficients in the DG local system
of a map `p : Z → Y` is the homology of the homotopy pullback of `p` and the evaluation map of the
datum. -/
theorem nonempty_homology_complexFunctor_fibrationLocalSystem_iso {Z : Type} [TopologicalSpace Z]
    (p : C(Z, Y)) (n : ℕ) :
    Nonempty ((D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n) := by
  obtain ⟨Γ, hΓ⟩ :=
    D.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom hWb hWp
  exact ⟨@asIso _ _ _ _ _ (D.isAdapted.isIso_dgMorseRegionFibrationHomologyMap_of_quasiIso D.isMorse
    D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ
      (hΓ p) n)⟩

end TauCeti.DGMorseRegionDatum
