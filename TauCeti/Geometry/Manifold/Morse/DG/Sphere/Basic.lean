/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Unbroken
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.Sphere.TrajectorySpace

/-!
# Representing chain systems of the height function on the sphere

For every pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere `Sⁿ`,
every trajectory space has empty boundary
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty`), and
the one from the north pole `v` to the south pole `-v` is a sphere `Sⁿ⁻¹`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_morseBrokenTrajectorySpace_sphereHeight`). So
the results of `TauCeti.Geometry.Manifold.Morse.DG.Unbroken` on Morse functions without broken
trajectories apply in every dimension: representing chain systems exist
(`exists_isRepresenting_sphereHeight`), with coefficients in a commutative ring whose only unit
is `1` also for the fundamental classes of the trajectory spaces
(`exists_isRepresenting_of_subsingleton_units_sphereHeight`), their DG Morse complexes do not
depend on the choice (`nonempty_dgMorseComplex_iso_sphereHeight`), and the chain of every
twisting chain system is a cycle (`cubicalChainDifferential_chain_sphereHeight_eq_zero`): on
`L(v, -v)` it is an `(n - 1)`-cycle of `Sⁿ⁻¹`. Its push-forward to the Moore loops of `Sⁿ`, the
entry of the Barraud–Cornea cocycle from the north pole to the south pole, is then an
`(n - 1)`-cycle of loops, along which the DG Morse differential attaches the north pole to the
south pole. Brown's model of the sphere (`TauCeti.sphereCellCocycle`) attaches its top cell along
the attaching cycle `TauCeti.sphereAttachingCycle` instead, and the class of the evaluated cycle
in `Hₙ₋₁(ΩSⁿ)` is what relates the two.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isRepresenting_sphereHeight`: representing chain systems exist in every dimension.
* `exists_isRepresenting_of_subsingleton_units_sphereHeight`: the fundamental classes of the
  trajectory spaces are represented by a twisting chain system, in every dimension, when `1` is
  the only unit.
* `nonempty_homotopy_sphereHeight`: representing chain systems of the same classes are homotopic.
* `nonempty_dgMorseComplex_iso_sphereHeight`: and their DG Morse complexes are isomorphic.
* `cubicalChainDifferential_chain_sphereHeight_eq_zero`: the chains of every twisting chain system
  are cycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
-/

public section

noncomputable section

open Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type v} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 n) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 n) (sphereHeight v))] {k : Type (max u v)} [CommRing k]
include hc hdense

omit hc hdense [Fintype (criticalPoints (𝓡 n) (sphereHeight v))] in
/-- Every trajectory space of the height function on the sphere has empty boundary, in the form
of the hypothesis of
`exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`. -/
private theorem forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty
    (x y : criticalPoints (𝓡 n) (sphereHeight v)) :
    hX.morseBrokenTrajectorySpaceBoundary c x y = ∅ :=
  hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property)

/-- **Representing chain systems of the height function on the sphere exist** in every dimension:
for every pseudo-gradient adapted to the height function on `Sⁿ`, every family of classes of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)`, such as a fundamental class of the trajectory space
`L(v, -v) ≅ Sⁿ⁻¹`, is represented by a twisting chain system. -/
theorem exists_isRepresenting_sphereHeight
    (μ : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ) -
          manifoldMorseIndex (𝓡 n) (sphereHeight v) y - 1).toNat) :
    ∃ S : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k,
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty hc hdense
    (fun x y _ ↦ forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX x y) μ

/-- **Representing chain systems of the height function on the sphere are unique up to homotopy**
in every dimension: two twisting chain systems on its trajectory spaces representing the same
classes are joined by a homotopy of twisting chain systems. -/
theorem nonempty_homotopy_sphereHeight
    {μ : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ) -
          manifoldMorseIndex (𝓡 n) (sphereHeight v) y - 1).toNat}
    {S S' : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ) :
    Nonempty (S.Homotopy S') :=
  nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty hc hdense
    (fun x y _ ↦ forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX x y) hS hS'

/-- **The DG Morse complex of the height function on the sphere does not depend on the
representing chain system**, in every dimension: two twisting chain systems representing the same
classes give isomorphic DG Morse complexes, with coefficients in any DG local system. -/
theorem nonempty_dgMorseComplex_iso_sphereHeight
    {μ : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ) -
          manifoldMorseIndex (𝓡 n) (sphereHeight v) y - 1).toNat}
    {S S' : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ)
    {Y : Type*} [TopologicalSpace Y] {θ : C(sphere (0 : E) 1, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints (𝓡 n) (sphereHeight v), θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓕 ≅
      hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S' 𝓕) :=
  nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty hc hdense
    (fun x y _ ↦ forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX x y)
    (isMorseSmale_sphereHeight hX) (isMorse_sphereHeight v) hS hS' hθ 𝓕

/-- **The chains of a twisting chain system of the height function on the sphere are cycles.** No
trajectory of the height function breaks, so the twisting equation reads `∂ s x y = 0`. On the
trajectory space `L(v, -v) ≅ Sⁿ⁻¹` from the north pole to the south pole the chain is an
`(n - 1)`-cycle; a representing chain system takes there a cycle representing a given class of
`Hₙ₋₁(L(v, -v))`. -/
theorem cubicalChainDifferential_chain_sphereHeight_eq_zero {R : Type*} [CommRing R]
    (S : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints (𝓡 n) (sphereHeight v)) :
    cubicalChainDifferential (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) R (S.chain x y) =
      0 :=
  S.cubicalChainDifferential_chain_eq_zero_of_eq_empty
    (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense)
    (forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX x y)

end

/-! ### Representing chain systems of the fundamental classes -/

section FundamentalClass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type} [Countable ι] {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 n) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 n) (sphereHeight v))] (k : Type) [CommRing k] [Subsingleton kˣ]
include hdense

/-- **Representing chain systems of the fundamental classes on the sphere.** For every
pseudo-gradient adapted to the height function on `Sⁿ`, and coefficients in a commutative ring
`k` whose only unit is `1`, such as `ZMod 2`, every trajectory space `L(x, y)` with
`ind y < ind x` has its fundamental class `μ x y` relative to the boundary, and some twisting
chain system represents these classes, in every dimension. -/
theorem exists_isRepresenting_of_subsingleton_units_sphereHeight :
    ∃ μ : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ) -
            manifoldMorseIndex (𝓡 n) (sphereHeight v) y - 1).toNat,
      (∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
        manifoldMorseIndex (𝓡 n) (sphereHeight v) y <
          manifoldMorseIndex (𝓡 n) (sphereHeight v) x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
            (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  hX.isMorseSmale_sphereHeight.exists_isRepresenting_of_subsingleton_units_of_forall_eq_empty
    (isMorse_sphereHeight v) hc hdense k fun x y _ ↦
      forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX x y

end FundamentalClass

end IsAdaptedPseudoGradient

end TauCeti
