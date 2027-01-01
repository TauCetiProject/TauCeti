/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# The superlevel complex of a DG Morse datum of a closed manifold

Let `D` be a DG Morse datum of a closed manifold `M` (`TauCeti.DGMorseDatum`) with Morse function
`f`, and `b` a real number. The critical points at which `f` is at least `b` span a quotient of the
DG Morse complex of `D`, the superlevel complex. For a regular value `b` its homology is that of the
pair `({f ≥ b}, {f = b})` with DG coefficients. For fixed Morse data it is
`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`. This file defines it for a datum, as a
functor of the DG local system, with the projection of the DG Morse complex onto it.

## Main definitions

* `TauCeti.DGMorseDatum.dgMorseSuperlevelComplexFunctor`: the superlevel complex of a DG Morse
  datum.
* `TauCeti.DGMorseDatum.superlevelProjection`: the projection of the DG Morse complex onto it.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {k : Type} [CommRing k] {Y : Type*} [TopologicalSpace Y] {p : C(M, Y)} {y₀ : Y}
  (D : DGMorseDatum E p y₀ k) (b : ℝ)

/-- **The superlevel DG Morse complex of a DG Morse datum** of a closed manifold, as a functor of
the DG local system: the quotient of the DG Morse complex spanned by the critical points at which
the Morse function `f` is at least `b`. For a regular value `b` its homology is that of the pair
`({f ≥ b}, {f = b})` with DG coefficients. -/
@[expose] def dgMorseSuperlevelComplexFunctor :
    DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.isAdapted.dgMorseSuperlevelComplexFunctor D.isMorse D.subset_closure_range_level D.evalMap_eq
    D.level_ne D.chainSystem b

/-- The superlevel complex of a datum at a DG local system is that of its Morse function. -/
@[simp]
theorem dgMorseSuperlevelComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.dgMorseSuperlevelComplexFunctor b).obj 𝓕 =
      D.isAdapted.dgMorseSuperlevelComplex D.isMorse D.subset_closure_range_level D.evalMap_eq
        D.level_ne D.chainSystem b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the superlevel complexes of a datum as on those of its
Morse function. -/
@[simp]
theorem dgMorseSuperlevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    (D.dgMorseSuperlevelComplexFunctor b).map ψ =
      (D.isAdapted.dgMorseSuperlevelComplexFunctor D.isMorse D.subset_closure_range_level
        D.evalMap_eq D.level_ne D.chainSystem b).map ψ :=
  (rfl)

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) D.morseFunction)]

/-- **The projection of the DG Morse complex onto the superlevel complex**, natural in the DG local
system. -/
def superlevelProjection : D.dgMorseComplexFunctor.{uM} ⟶ D.dgMorseSuperlevelComplexFunctor b :=
  Functor.whiskerLeft (D.isAdapted.dgMorseStrictSublevelShortComplexFunctor D.isMorse
    D.subset_closure_range_level D.evalMap_eq D.level_ne D.chainSystem b) ShortComplex.π₂Toπ₃

/-- The projection onto the superlevel complex at a DG local system is that of the short complex of
the strict sublevel. -/
@[simp]
theorem superlevelProjection_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.superlevelProjection b).app 𝓕 =
      (D.isAdapted.dgMorseStrictSublevelShortComplex D.isMorse D.subset_closure_range_level
        D.evalMap_eq D.level_ne D.chainSystem b 𝓕).g :=
  (rfl)

end DGMorseDatum

end TauCeti
