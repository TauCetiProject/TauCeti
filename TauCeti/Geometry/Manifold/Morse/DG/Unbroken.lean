/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Unbroken
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.Sphere.TrajectorySpace

/-!
# Representing chain systems of Morse functions without broken trajectories

Let `f` be a Morse function on a compact boundaryless manifold, with an adapted pseudo-gradient,
and record the broken trajectories on levels `c i` that avoid the critical values and are dense
between them. Write `L(x, y)` for the compactified space of trajectories from `x` to `y`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and `∂L(x, y)` for its boundary,
the trajectories that break (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).
The DG Morse complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) is built from a twisting
chain system on these spaces representing classes of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y))`,
the fundamental classes relative to the boundary.

In general the existence and uniqueness of such representing chain systems rest on the corner
structure of the compactified trajectory spaces, which is available here in index differences at
most two
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_subsingleton_units`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_of_isRepresenting`). This file
treats, in every index difference, the case in which no trajectory breaks: the boundary
`∂L(x, y)` is empty whenever `ind y < ind x`, as it is when no critical value lies strictly
between two others
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem`).
Then a representing chain system is a choice of a cycle representing each class, and the general
results `TauCeti.TwistingChainSystem.exists_isRepresenting_of_eq_empty` and
`TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_eq_empty` give:

* every family of classes is represented by a twisting chain system
  (`exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`);
* two twisting chain systems representing the same classes are homotopic
  (`nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`),
  so under the Morse–Smale condition their DG Morse complexes are isomorphic, with coefficients in
  any DG local system
  (`nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`).

These three are in the namespace `TauCeti.IsAdaptedPseudoGradient`, as are the results below.

**The height function on the sphere.** For every pseudo-gradient adapted to the height function
`sphereHeight v` on the unit sphere `Sⁿ`, every trajectory space has empty boundary
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty`), and
the one from the north pole `v` to the south pole `-v` is a sphere `Sⁿ⁻¹`
(`exists_homeomorph_morseBrokenTrajectorySpace_sphereHeight`). So in every
dimension representing chain systems exist (`exists_isRepresenting_sphereHeight`), their DG Morse
complexes do not depend on the choice (`nonempty_dgMorseComplex_iso_sphereHeight`), and the chain
of every twisting chain system is a cycle (`cubicalChainDifferential_chain_sphereHeight`): on
`L(v, -v)` it is an `(n - 1)`-cycle of `Sⁿ⁻¹`. Its push-forward to the Moore loops of `Sⁿ`, the
entry of the Barraud–Cornea cocycle from the north pole to the south pole, is then an
`(n - 1)`-cycle of loops, along which the DG Morse differential attaches the north pole to the
south pole. Brown's model of the sphere (`TauCeti.sphereCellCocycle`) attaches its top cell along
the attaching cycle `TauCeti.sphereAttachingCycle` instead, and the class of the evaluated cycle
in `Hₙ₋₁(ΩSⁿ)` is what relates the two.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, every family of classes is represented.
* `nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, representing chain systems of the same classes are homotopic.
* `nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: and their
  DG Morse complexes are isomorphic.
* `exists_isRepresenting_sphereHeight`, `nonempty_homotopy_sphereHeight`,
  `nonempty_dgMorseComplex_iso_sphereHeight`, `cubicalChainDifferential_chain_sphereHeight`: the
  height function on the sphere, in every dimension.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8 and
  Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Morse functions without broken trajectories -/

section Unbroken

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type v}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hb : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
      hX.morseBrokenTrajectorySpaceBoundary c x y = ∅)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type (max u v)} [CommRing k]
include hc hdense hb

/-- **Representing chain systems exist when no trajectory breaks.** If the trajectory space
`L(x, y)` has empty boundary whenever `ind y < ind x`, then every family of classes of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` is represented by a twisting chain system on the
trajectory spaces, in every index difference. -/
theorem exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty
    (μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat) :
    ∃ S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k,
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  TwistingChainSystem.exists_isRepresenting_of_eq_empty
    (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense)
    (fun x y hxy ↦ hb x y (by exact_mod_cast hxy)) μ

/-- **Representing chain systems are unique up to homotopy when no trajectory breaks.** If the
trajectory space `L(x, y)` has empty boundary whenever `ind y < ind x`, then any two twisting
chain systems on the trajectory spaces representing the same classes are joined by a homotopy of
twisting chain systems, in every index difference. -/
theorem nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    {S S' : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ) :
    Nonempty (S.Homotopy S') :=
  hS.nonempty_homotopy_of_eq_empty hS' (hX.morseBrokenTrajectorySpaceComp_assoc hc)
    (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense)
    fun x y hxy ↦ hb x y (by exact_mod_cast hxy)

/-- **The DG Morse complex does not depend on the representing chain system when no trajectory
breaks.** If the trajectory space `L(x, y)` has empty boundary whenever `ind y < ind x`, and the
pseudo-gradient is Morse–Smale, then two twisting chain systems representing the same classes give
isomorphic DG Morse complexes, with coefficients in any DG local system, in every index
difference. A specified isomorphism is
obtained by applying `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy` to a homotopy
given by `nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`. -/
theorem nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    {S S' : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ)
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅ hX.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  classical
  exact (nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty hc hdense hb hS
    hS').map (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h · 𝓕)

end Unbroken

/-! ### The height function on the sphere -/

section Sphere

universe u v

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
theorem cubicalChainDifferential_chain_sphereHeight {R : Type*} [CommRing R]
    (S : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints (𝓡 n) (sphereHeight v)) :
    cubicalChainDifferential (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) R (S.chain x y) =
      0 :=
  S.cubicalChainDifferential_chain_eq_zero_of_isEmpty fun z ↦ ⟨fun p ↦ by
    simpa [forall_morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty hX (c := c) x y] using
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y p⟩

end Sphere

end IsAdaptedPseudoGradient

end TauCeti
