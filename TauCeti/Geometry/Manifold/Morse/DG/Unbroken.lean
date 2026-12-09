/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Unbroken
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
import TauCeti.Geometry.Manifold.Boundary.Collar.Global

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
* with coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, a
  trajectory space `L(x, y)` with `ind y < ind x` and empty boundary has exactly one fundamental
  class relative to the boundary, the mod `2` fundamental class of the closed manifold `L(x, y)`
  of dimension `ind x - ind y - 1`
  (`IsMorseSmale.existsUnique_isFundamentalClassRel_of_eq_empty`), so representing chain systems
  of the fundamental classes exist
  (`IsMorseSmale.exists_isRepresenting_of_subsingleton_units_of_forall_eq_empty`);
* two twisting chain systems representing the same classes are homotopic
  (`nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`),
  so under the Morse–Smale condition their DG Morse complexes are isomorphic, with coefficients in
  any DG local system
  (`nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`).

These are in the namespace `TauCeti.IsAdaptedPseudoGradient`. With broken trajectories, the
fundamental classes are known only in index differences at most two
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.existsUnique_isFundamentalClassRel`), where the
boundaries are collared; without them there is no boundary to collar. The height function on the
sphere, where every trajectory space has empty boundary, is treated in
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.Basic`.

With integral coefficients the chains in index difference one should moreover be the fundamental
chains of the oriented finite trajectory spaces: the sum of the trajectories, each with its sign
for a choice of orientations of the unstable manifolds. Between consecutive indices nothing
breaks, and the signed sum of the trajectories is a cycle. So when nothing breaks in index
differences at least two, any twisting chain system can be modified in index difference one to
give each trajectory its sign
(`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_eq_trajectorySign`); combined with
`exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`, the signed system
can represent any given classes in index differences at least two.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, every family of classes is represented.
* `nonempty_homotopy_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: without broken
  trajectories, representing chain systems of the same classes are homotopic.
* `nonempty_dgMorseComplex_iso_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty`: and their
  DG Morse complexes are isomorphic.
* `IsMorseSmale.existsUnique_isFundamentalClassRel_of_eq_empty`: a trajectory space with empty
  boundary has a unique fundamental class when `1` is the only unit.
* `IsMorseSmale.exists_isRepresenting_of_subsingleton_units_of_forall_eq_empty`: without broken
  trajectories, the fundamental classes are represented by a twisting chain system
  when `1` is the only unit.
* `IsMorseSmale.exists_twistingChainSystem_zeroEquiv_eq_trajectorySign`: without broken
  trajectories in index differences at least two, a twisting chain system can be given the signed
  trajectories in index difference one.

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

/-! ### Fundamental classes of trajectory spaces without broken trajectories -/

section FundamentalClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (k : Type) [CommRing k] [Subsingleton kˣ]
include h hf hc hdense

/-- **The fundamental class of a trajectory space without broken trajectories.** Let `X` satisfy
the Morse–Smale condition and record the broken trajectories on countably many levels that avoid
the critical values and are dense between them. If the trajectory space `L(x, y)`, with
`ind y < ind x`, has empty boundary, then with coefficients in a commutative ring `k` whose only
unit is `1`, such as `ZMod 2`, exactly one class of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)`
generates the local homology `H(L(x, y), L(x, y) ∖ {r}; k)` at every trajectory `r`: the mod `2`
fundamental class of the closed manifold `L(x, y)`, in every index difference. -/
theorem IsMorseSmale.existsUnique_isFundamentalClassRel_of_eq_empty
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hb : hX.morseBrokenTrajectorySpaceBoundary c x y = ∅) :
    ∃! μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      IsFundamentalClassRel μ := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x y
  obtain ⟨C⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := x) (y := y) (d := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat) fun _ ↦ by omega
  -- The boundary is empty, so it is collared and its complement is open.
  have : IsEmpty ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) := by
    rw [hb]
    infer_instance
  exact TauCeti.existsUnique_isFundamentalClassRel k finrank_euclideanSpace_fin
    (IsOpen.isOpenEmbedding_subtypeVal (by rw [hb, compl_empty]; exact isOpen_univ))
    Subtype.range_coe (isCollared_of_isEmpty _)

/-- **Representing chain systems of the fundamental classes without broken trajectories.** Let `X`
satisfy the Morse–Smale condition and record the broken trajectories on countably many levels that
avoid the critical values and are dense between them. If no trajectory breaks, that is `L(x, y)`
has empty boundary whenever `ind y < ind x`, then with coefficients in a commutative ring `k`
whose only unit is `1`, such as `ZMod 2`, every trajectory space `L(x, y)` with `ind y < ind x`
has its fundamental class `μ x y` relative to the boundary, and some twisting chain system on the
trajectory spaces represents these classes, in every index difference. -/
theorem IsMorseSmale.exists_isRepresenting_of_subsingleton_units_of_forall_eq_empty
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hb : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        hX.morseBrokenTrajectorySpaceBoundary c x y = ∅) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ := by
  -- The fundamental classes where `ind y < ind x`, and a junk value elsewhere.
  have hμ (x y : criticalPoints 𝓘(ℝ, E) f) : ∃ μ : ((TopPair.ofSubset
      (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel μ := by
    by_cases hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x
    · obtain ⟨μ, hμ, -⟩ :=
        h.existsUnique_isFundamentalClassRel_of_eq_empty hf hc hdense k hyx (hb x y hyx)
      exact ⟨μ, fun _ ↦ hμ⟩
    · exact ⟨0, fun h ↦ absurd h hyx⟩
  choose μ hμ using hμ
  exact ⟨μ, hμ, exists_isRepresenting_of_forall_morseBrokenTrajectorySpaceBoundary_eq_empty hc
    hdense (fun x y hxy ↦ hb x y (by omega)) μ⟩

end FundamentalClass

/-! ### Signed chain systems -/

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} {R : Type*} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-- **The trajectories of index difference one can be given their signs.** Under the Morse–Smale
condition, suppose that no trajectory breaks between critical points whose indices differ by at
least two. Then for every twisting chain system `S₀` on the trajectory spaces, graded by the Morse
index, and every choice `𝔬` of orientations of the unstable manifolds, there is a twisting chain
system `S` which agrees with `S₀` in index differences at least two and whose `0`-chain in index
difference one is the signed sum of the trajectories: it gives each trajectory its sign for `𝔬`,
as the fundamental chain of the oriented finite trajectory space does. This is the hypothesis on a
twisting chain system under which the Barraud–Cornea cocycle recovers the integral Morse boundary
(`classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap` in the namespace
`TauCeti.IsAdaptedPseudoGradient`). -/
theorem IsMorseSmale.exists_twistingChainSystem_zeroEquiv_eq_trajectorySign
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hb : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        hX.morseBrokenTrajectorySpaceBoundary c x y = ∅)
    (𝔬 : MorseOrientation f X)
    (S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    ∃ S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
          S.chain x y = S₀.chain x y) ∧
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
        (w : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  classical
  have hA := hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
  -- The signed `0`-chain of a trajectory space of index difference one, which is finite.
  let σ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) :
      hX.morseBrokenTrajectorySpace c x y →₀ R :=
    have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one hf (c := c) hxy
    Finsupp.equivFunOnFinite.symm fun w ↦
      (hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) : R)
  let s (x y : criticalPoints 𝓘(ℝ, E) f) :
      normalizedCubicalChainAlgebra (hX.morseBrokenTrajectorySpace c x y) R :=
    if hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 then
      cubicalChainLof _ R 0 ((NormalizedCubicalChain.zeroEquiv _ R).symm (σ x y hxy))
    else S₀.chain x y
  have hs (x y : criticalPoints 𝓘(ℝ, E) f) :
      s x y ∈ cubicalChainGrading _ R ((manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f x + 1) := by
    by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
    · have h0 : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f x + 1 =
          -((0 : ℕ) : ℤ) := by
        push_cast [hxy]
        ring
      simp only [s, dite_eq_left_of_eq_true (eq_true hxy), h0]
      exact cubicalChainLof_mem _ R _
    · simp only [s, dite_eq_right_of_eq_false (eq_false hxy)]
      exact S₀.mem_graded x y
  have hd (x y : criticalPoints 𝓘(ℝ, E) f) : cubicalChainDifferential _ R (s x y) = 0 := by
    by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1
    · simp only [s, dite_eq_left_of_eq_true (eq_true hxy), cubicalChainDifferential_lof_zero]
    · simp only [s, dite_eq_right_of_eq_false (eq_false hxy)]
      rcases lt_or_ge ((manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) + 1)
          (manifoldMorseIndex 𝓘(ℝ, E) f x) with hlt | hle
      · exact S₀.cubicalChainDifferential_chain_eq_zero_of_eq_empty hA (hb x y hlt)
      · rw [S₀.chain_eq_zero_of_le (by omega), map_zero]
  refine ⟨TwistingChainSystem.ofCycles hA hb s hs hd, fun x y hxy ↦ ?_, fun x y hxy w ↦ ?_⟩
  · rw [TwistingChainSystem.chain_ofCycles]
    exact dite_eq_right_of_eq_false (eq_false (by omega))
  · rw [TwistingChainSystem.chain_ofCycles]
    simp only [s, dite_eq_left_of_eq_true (eq_true hxy), cubicalChainLof, DirectSum.lof_apply,
      LinearEquiv.apply_symm_apply, σ, Finsupp.equivFunOnFinite_symm_apply_apply]

end Signed

end IsAdaptedPseudoGradient

end TauCeti
