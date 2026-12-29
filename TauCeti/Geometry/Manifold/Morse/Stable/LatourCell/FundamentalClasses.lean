/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting

/-!
# Twisting chain systems with representing chains on the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
and `S` a twisting chain system on the compactified trajectory spaces `L(x, y)`. The system `S`
**has representing cell chains** (`TauCeti.IsAdaptedPseudoGradient.HasRepresentingCellChains`) when
some cell chain system over `S` represents fundamental classes of the Latour cells `Ū(x)`, the
compactified unstable manifolds, relative to their boundaries. The boundary of the chain of `Ū(x)`
is then the sum of the products of the chains of `S` on `L(x, y)` with the chains of the smaller
cells `Ū(y)`. This is the condition on `S` under which the DG Morse complex computes the homology of
the total space of a fibration, stated without a choice of the classes and of the cell chains.

**Comparison with the fundamental classes of the trajectory spaces.** When `1` is the only unit of
the ring, as in `ZMod 2`, every `S` representing the fundamental classes of the trajectory spaces
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses`) has representing cell chains
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.hasRepresentingCellChains`). Over
other rings this fails, because fundamental classes can be chosen with the wrong signs. For the
height function on the circle, with one maximum `x` and one minimum `y`, the space `L(x, y)` has two
points, and over `ℤ` a fundamental class gives each of them a sign, `1` or `-1`, chosen freely. The
cell `Ū(x)` is a closed interval with these two points as its ends, so the boundary of a fundamental
chain gives them opposite signs, and `S` has representing cell chains only if its two signs are
opposite. With equal signs the Morse complex of the circle would have the differential `2`.

**Existence.** The two conditions hold together for some `S` over every commutative ring
(`exists_representsFundamentalClasses_and_hasRepresentingCellChains`, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`), for a Morse–Smale pseudo-gradient and countably
many levels which avoid the critical values and are dense between them.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 7.
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}

section

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k]

/-- A twisting chain system `S` on the compactified trajectory spaces of a Morse function **has
representing cell chains** if some cell chain system over `S` on the Latour cells `Ū(x)` represents
classes of `H_{ind x}(Ū(x), ∂Ū(x); k)` which generate the local homology at every unbroken
half-trajectory. -/
def HasRepresentingCellChains (S : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k) : Prop :=
  ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
    (∀ x, IsFundamentalClassRel (ν x)) ∧
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν

/-- A twisting chain system has representing cell chains when some cell chain system over it
represents, relative to the boundaries of the Latour cells, a family of fundamental classes. -/
theorem hasRepresentingCellChains_iff {S : TwistingChainSystem
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k} :
    hX.HasRepresentingCellChains hc S ↔ ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  Iff.rfl

end

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} [Countable ι]
  {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x}
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-- **When `1` is the only unit, representing the fundamental classes of the trajectory spaces is
enough**: every twisting chain system which does so has representing cell chains. -/
theorem RepresentsFundamentalClasses.hasRepresentingCellChains {k : Type} [CommRing k]
    [Subsingleton kˣ] {S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    hX.HasRepresentingCellChains hc S :=
  let ⟨_, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ

/-- **Chain systems representing the fundamental classes of the trajectory spaces and of the Latour
cells exist over every commutative ring** (Barraud–Damian–Humilière–Oancea, Proposition 5.2.6 and
Chapter 7): the packaged form of
`exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`. -/
theorem IsMorseSmale.exists_representsFundamentalClasses_and_hasRepresentingCellChains
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (k : Type) [CommRing k] :
    ∃ S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k,
      hX.RepresentsFundamentalClasses hc S ∧ hX.HasRepresentingCellChains hc S :=
  let ⟨μ, hμ, S, hS, hΓ⟩ :=
    h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting hf hc hdense k
  ⟨S, (hX.representsFundamentalClasses_iff hc).2 ⟨μ, hμ, hS⟩, hΓ⟩

end IsAdaptedPseudoGradient

end TauCeti
