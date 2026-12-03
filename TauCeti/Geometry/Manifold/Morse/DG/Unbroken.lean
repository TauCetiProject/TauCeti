/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Unbroken
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex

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
structure of the compactified trajectory spaces, which gives existence in index differences at
most two
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_subsingleton_units`),
uniqueness up to homotopy of chain systems representing the same classes in index differences at
most three (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_of_isRepresenting`),
and uniqueness of chain systems representing the fundamental classes in index differences at most
two (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_of_subsingleton_units`).
This file treats, in every index difference, the case in which no trajectory breaks: the boundary
`∂L(x, y)` is empty whenever `ind y < ind x`, as it is when no critical value lies strictly
between two others
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem`).
Then a representing chain system is a choice of a cycle representing each class, and the general
results `TauCeti.TwistingChainSystem.exists_isRepresenting_of_eq_empty` and
`TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_eq_empty` give:

* every family of classes is represented by a twisting chain system, which needs the boundary to
  be empty only when `ind y + 1 < ind x`
  (`exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`);
* two twisting chain systems representing the same classes are homotopic
  (`nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`),
  so under the Morse–Smale condition their DG Morse complexes are isomorphic, with coefficients in
  any DG local system
  (`nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`).

These three are in the namespace `TauCeti.IsAdaptedPseudoGradient`. The height function on the
sphere, where every trajectory space has empty boundary, is treated in
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.Basic`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, every family of classes is represented.
* `nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, representing chain systems of the same classes are homotopic.
* `nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: and their
  DG Morse complexes are isomorphic.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8.
-/

public section

noncomputable section

open CategoryTheory Set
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

omit hb in
/-- **Representing chain systems exist when no trajectory breaks.** If the trajectory space
`L(x, y)` has empty boundary whenever `ind y + 1 < ind x`, then every family of classes of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` is represented by a twisting chain system on the
trajectory spaces, in every index difference. -/
theorem exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty
    (hb : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        hX.morseBrokenTrajectorySpaceBoundary c x y = ∅)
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
    (fun x y hxy ↦ hb x y (by omega)) μ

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

end IsAdaptedPseudoGradient

end TauCeti
