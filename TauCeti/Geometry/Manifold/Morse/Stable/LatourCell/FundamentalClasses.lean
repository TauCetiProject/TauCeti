/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting

/-!
# Chain systems representing fundamental classes oriented by the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient.
A twisting chain system `S` on the compactified trajectory spaces `L(x, y)` represents the
fundamental classes (`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses`) when its chains
represent generators of the local homology at every unbroken trajectory. Over a ring with units
other than `1`, such as `ℤ`, these generators involve a choice of signs, and the sign relation at
the broken trajectories does not determine the choice: for the height function on the circle, the
two trajectories from the maximum to the minimum may be given equal or opposite signs. Opposite
signs compute the homology of the circle, and equal signs compute its homology with coefficients in
a nontrivial local system.

The right signs are those induced by orientations of the unstable manifolds, whose
compactifications are the Latour cells `Ū(x)`, with faces `L(x, y) × Ū(y)`. This file states the
condition without choosing orientations: `S` **represents cell-oriented fundamental classes**
(`TauCeti.IsAdaptedPseudoGradient.RepresentsCellOrientedFundamentalClasses`) when it represents
fundamental classes and some cell chain system over `S` represents fundamental classes of the Latour
cells. Under this condition the DG Morse complex of `S` computes the homology of the total spaces of
fibrations over `M`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.RepresentsCellOrientedFundamentalClasses`: the condition on a
  twisting chain system.

## Main results

* `representsCellOrientedFundamentalClasses_iff_representsFundamentalClasses`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: over a ring whose only unit is `1` the condition
  is no stronger than representing the fundamental classes.
* `exists_representsCellOrientedFundamentalClasses`, in the same namespace: for a Morse–Smale
  pseudo-gradient, such chain systems exist over every commutative ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 and Chapter 7.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}

section Defs

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k]

/-- A twisting chain system `S` on the compactified trajectory spaces `L(x, y)` of a Morse function
**represents cell-oriented fundamental classes** if it represents fundamental classes of the
trajectory spaces and some cell chain system over `S` represents fundamental classes of the Latour
cells `Ū(x)` relative to their boundaries. The boundary of the chain of `Ū(x)` is then the sum of
the products of the chains of `S` with the chains of the smaller cells, so the signs of `S` are
those induced by orientations of the unstable manifolds. -/
def RepresentsCellOrientedFundamentalClasses (S : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k) : Prop :=
  hX.RepresentsFundamentalClasses hc S ∧
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν

/-- A twisting chain system represents cell-oriented fundamental classes when it represents
fundamental classes of the trajectory spaces and some cell chain system over it represents
fundamental classes of the Latour cells relative to their boundaries. -/
theorem representsCellOrientedFundamentalClasses_iff {S : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k} :
    hX.RepresentsCellOrientedFundamentalClasses hc S ↔
      hX.RepresentsFundamentalClasses hc S ∧
      ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
          ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
            (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
            (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
        (∀ x, IsFundamentalClassRel (ν x)) ∧
        ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
          CellChainSystem.IsRepresenting
            (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
            (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  Iff.rfl

end Defs

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-- A chain system representing cell-oriented fundamental classes represents fundamental classes of
the trajectory spaces. -/
theorem RepresentsCellOrientedFundamentalClasses.representsFundamentalClasses
    {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x} {k : Type} [CommRing k]
    {S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsCellOrientedFundamentalClasses hc S) :
    hX.RepresentsFundamentalClasses hc S :=
  hS.1

namespace IsMorseSmale

variable [Countable ι] (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hdense

/-- Over a commutative ring whose only unit is `1`, such as `ZMod 2`, there are no signs to choose:
every twisting chain system representing the fundamental classes of the trajectory spaces represents
cell-oriented ones. -/
theorem representsCellOrientedFundamentalClasses_iff_representsFundamentalClasses
    {k : Type} [CommRing k] [Subsingleton kˣ] {S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k} :
    hX.RepresentsCellOrientedFundamentalClasses hc S ↔ hX.RepresentsFundamentalClasses hc S := by
  refine ⟨fun hS ↦ hS.representsFundamentalClasses, fun hS ↦ ⟨hS, ?_⟩⟩
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  exact h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ

/-- **Chain systems representing cell-oriented fundamental classes exist over every commutative
ring**, `ℤ` included (Barraud–Damian–Humilière–Oancea, Proposition 5.2.6), for a Morse–Smale
pseudo-gradient. -/
theorem exists_representsCellOrientedFundamentalClasses (k : Type) [CommRing k] :
    ∃ S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k,
      hX.RepresentsCellOrientedFundamentalClasses hc S :=
  let ⟨μ, hμ, S, hS, hν⟩ :=
    h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting hf hc hdense k
  ⟨S, (hX.representsFundamentalClasses_iff hc).2 ⟨μ, hμ, hS⟩, hν⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
