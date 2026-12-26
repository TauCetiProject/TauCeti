/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.Geometry.Manifold.Morse.DG.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CollaredHomotopy
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner

/-!
# Representing chain systems of the Morse trajectory spaces are unique up to homotopy

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record the broken trajectories on levels `c i`
that avoid the critical values and are dense between them. Write `L(x, y)` for the compactified
space of trajectories from `x` to `y` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`)
and `∂L(x, y)` for its boundary, the trajectories that break
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`). The DG Morse complex
`𝓕 ⊗ ⟨Crit f⟩` of Barraud, Damian, Humilière and Oancea
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) is the twisted complex of the Barraud–Cornea
cocycle of a twisting chain system on the trajectory spaces, chosen to represent their
fundamental classes relative to the boundary. This file shows that the choice does not matter
among chain systems representing the same relative classes in index differences at most three,
and among chain systems representing the fundamental classes in every index difference.

Two twisting chain systems representing the same relative classes are joined by a homotopy
(`TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy`) as soon as the composition maps
are associative and land in the boundaries, and the maps
`H_n(L(x, y)) → H_n(L(x, y), ∂L(x, y))`, `n = ind x - ind y - 1`, are injective whenever
`ind y < ind x`. The first two conditions hold for the trajectory spaces in every index difference.
This file checks the third when no two critical points have Morse indices differing by more than
three. By the long exact sequence of the pair it suffices that `H_n(∂L(x, y))` vanishes:

* if `ind x ≤ ind y + 1`, then the boundary is empty
  (`IsMorseSmale.morseBrokenTrajectorySpaceBoundary_eq_empty`);
* if `ind x = ind y + 2` or `ind x = ind y + 3`, then the boundary is a manifold of dimension
  `n - 1` (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`): a discrete set
  of trajectories broken once in index difference two, and a one-dimensional manifold in index
  difference three, also at its corners, the trajectories broken twice. So its cubical homology
  vanishes in degree `n`, above its dimension
  (`TauCeti.isZero_normalizedCubicalChainComplex_homology_of_lt`).

Hence any two representing twisting chain systems of the same classes are homotopic
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_of_isRepresenting`), and the DG
Morse complexes that they define, with coefficients in any DG local system, are isomorphic
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso_of_isRepresenting`). A
specified isomorphism is obtained by applying
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy` to a homotopy given by
`nonempty_homotopy_of_isRepresenting`.

Since the boundary `∂L(x, y)` is collared
(`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`), the injectivity holds in every index
difference: the unbroken trajectories form a manifold of dimension `n`, open in the compact space
`L(x, y)`, and this is the general uniqueness theorem for spaces with collared boundaries
(`TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_isCollared`).
With coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, the
fundamental class relative to the boundary is unique
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.existsUnique_isFundamentalClassRel`).
So any two twisting chain systems representing the fundamental classes are homotopic
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_homotopy_of_subsingleton_units`) and give
isomorphic DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso`), in every index
difference. Such chain systems exist in index differences at most two
(`IsMorseSmale.exists_isRepresenting_of_subsingleton_units`), and in every index difference if the
boundaries are manifolds
(`IsMorseSmale.exists_isRepresenting_of_nonempty_chartedSpace`). So the DG Morse
complex of a representing chain system does not depend on the chain system, up to isomorphism. This
is the uniqueness half of Barraud and Cornea's representing chain systems.

Representing chain systems of the fundamental classes are also natural under diffeomorphisms. Let
`σ : M → M'` be a diffeomorphism intertwining a pseudo-gradient `X` adapted to `f' ∘ σ` with a
pseudo-gradient `X'` adapted to `f'`. The homeomorphisms `L(x, y) ≃ₜ L'(σ x, σ y)` of trajectory
spaces keep the boundaries, so they carry relative classes generating the local homology at every
unbroken trajectory to classes with the same property
(`TauCeti.span_singularHomologyMap_ofSubsetIso_hom_eq_top`), and representing chains to
representing chains (`TauCeti.IsRepresentingChain.map`). So the pullback along `σ` of a twisting
chain system of `X'` representing the fundamental classes
(`TauCeti.IsAdaptedPseudoGradient.chainSystemPullback`) represents the fundamental classes of the
trajectory spaces of `X` (`exists_isFundamentalClassRel_and_isRepresenting_chainSystemPullback`,
in the namespace `TauCeti.IsAdaptedPseudoGradient`).
With coefficients in a ring whose only unit is `1`, the DG Morse
complex of `f' ∘ σ` of any representing chain system is therefore isomorphic to the DG Morse
complex of `f'` of any representing chain system
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso_of_diffeomorph`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `injective_homologyMap_cokernel_π_morseBrokenTrajectorySpaceBoundary`: in index difference at
  most three, `H_n(L(x, y)) → H_n(L(x, y), ∂L(x, y))` is injective for `n = ind x - ind y - 1`.
* `nonempty_homotopy_of_isRepresenting`: in index differences at most three, two twisting chain
  systems representing the same classes are homotopic.
* `nonempty_dgMorseComplex_iso_of_isRepresenting`: so their DG Morse complexes are isomorphic.
* `nonempty_homotopy_of_subsingleton_units`, `nonempty_dgMorseComplex_iso`: in every index
  difference, with coefficients in a ring whose only unit is `1`, two chain systems representing the
  fundamental classes are homotopic and give isomorphic DG Morse complexes.
* `nonempty_dgMorseComplex_iso_of_diffeomorph`: with these coefficients, the DG Morse complexes of
  representing chain systems are invariant under diffeomorphisms.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isFundamentalClassRel_and_isRepresenting_chainSystemPullback`: the pullback along a
  diffeomorphism of a chain system representing the fundamental classes represents the
  fundamental classes.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8 and
  Chapter 6.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section SameClasses

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type v} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hc hdense

/-- **The trajectory spaces satisfy the injectivity condition of homotopy uniqueness** in index
difference at most three: for `n = ind x - ind y - 1`, the map
`H_n(L(x, y)) → H_n(L(x, y), ∂L(x, y))` of normalized cubical homology is injective, with
coefficients in any ring. By the long exact sequence of the pair its kernel comes from
`H_n(∂L(x, y))`, which vanishes because the boundary is empty in index difference at most one, and
a manifold of dimension `n - 1` in index differences two and three. -/
theorem injective_homologyMap_cokernel_π_morseBrokenTrajectorySpaceBoundary
    (k : Type (max u v)) [Ring k] {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3) :
    Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).map))
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat).hom := by
  refine TopPair.injective_homologyMap_cokernel_π_of_isZero k _ _ ?_
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f x) (manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    with h₁ | h₁
  · -- In index difference at most one no trajectory breaks.
    have : IsEmpty (TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).snd :=
      Set.isEmpty_coe_sort.2 (h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf h₁)
    exact isZero_normalizedCubicalChainComplex_homology_of_isEmpty (R := k) _ _
  · -- Otherwise the boundary is a manifold of dimension `ind x - ind y - 2`, one less than the
    -- degree `ind x - ind y - 1`.
    obtain ⟨_⟩ := h.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary hf hc hdense
      (d := manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f y - 2) hxy
      fun _ ↦ by omega
    have : IsZero (((normalizedCubicalChainComplex k).obj
        (TopCat.of (hX.morseBrokenTrajectorySpaceBoundary c x y))).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat) :=
      isZero_normalizedCubicalChainComplex_homology_of_lt k
        (n := manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f y - 2)
        finrank_euclideanSpace_fin (by omega)
    -- The subspace of the pair is the boundary itself, with the subspace topology: the `snd` of
    -- `TopPair.ofSubset` is `TopCat.of` of the subset, by unfolding the abbreviation.
    exact this

/-- **Representing chain systems of the Morse trajectory spaces are unique up to homotopy** in
index differences at most three. If no two critical points have Morse indices differing by more
than three, then any two twisting chain systems on the trajectory spaces representing the same
classes of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` are joined by a homotopy of twisting chain
systems. -/
theorem nonempty_homotopy_of_isRepresenting [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {k : Type (max u v)} [CommRing k]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3)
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
  hS.nonempty_homotopy hS' (hX.morseBrokenTrajectorySpaceComp_assoc hc)
    (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense)
    fun x y _ ↦ h.injective_homologyMap_cokernel_π_morseBrokenTrajectorySpaceBoundary hf hc
      hdense k (hind x y)

/-- **The DG Morse complex does not depend on the representing chain system** in index
differences at most three. If no two critical points have Morse indices differing by more than
three, then two twisting chain systems on the trajectory spaces representing the same classes give
isomorphic DG Morse complexes, with coefficients in any DG local system. A specified isomorphism is
obtained by applying `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy` to a homotopy
given by `nonempty_homotopy_of_isRepresenting`. -/
theorem nonempty_dgMorseComplex_iso_of_isRepresenting [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {k : Type (max u v)} [CommRing k]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3)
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
  exact (h.nonempty_homotopy_of_isRepresenting hf hc hdense hind hS hS').map fun T ↦
    hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h T 𝓕

end SameClasses

/-! ### Chain systems representing the fundamental classes -/

section FundamentalClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hc hdense

/-- **Representing chain systems of the fundamental classes are unique up to homotopy**, in every
index difference (Barraud–Damian–Humilière–Oancea, Proposition 5.2.8). Let `k` be a commutative ring
whose only unit is `1`, such as `ZMod 2`. Let `S` and `S'` be twisting chain systems on the
trajectory spaces representing classes `μ x y` and `μ' x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` that generate the local homology at every unbroken
trajectory. Then these classes agree (`existsUnique_isFundamentalClassRel`), and there is a homotopy
from `S` to `S'`, by `TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_isCollared`
applied to the inclusions of the unbroken trajectories, since the boundaries are collared
(`isCollared_morseBrokenTrajectorySpaceBoundary`). -/
theorem nonempty_homotopy_of_subsingleton_units [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    {μ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y))
    (hμ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ' x y))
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
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ') :
    Nonempty (S.Homotopy S') := by
  -- `S'` represents the classes `μ`, which are the classes `μ'`.
  replace hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ :=
    (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hyx ↦ by
      have hyx' := Nat.cast_lt.1 hyx
      rw [(h.existsUnique_isFundamentalClassRel hf hc hdense k hyx').unique (hμ x y hyx')
        (hμ' x y hyx')]
      exact (TwistingChainSystem.isRepresenting_iff _ _).1 hS' x y hyx
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  -- Write the boundaries as complements of the unbroken trajectories, as the general theorem does.
  suffices ∀ {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))},
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y) →
      ∀ {ν : ∀ x y : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset (A x y)).cubicalChainComplex
        k).homology ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y -
          1).toNat},
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc) A S ν →
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc) A S' ν →
      Nonempty (S.Homotopy S') from this (fun _ _ ↦ by rw [Subtype.range_coe, compl_compl]) hS hS'
  intro A hA ν hS hS'
  obtain rfl := funext₂ hA
  exact hS.nonempty_homotopy_of_isCollared hS'
    (F := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
    (fun x y ↦ (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
      |>.isOpenEmbedding_subtypeVal)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ by
      rw [Subtype.range_coe, compl_compl]
      exact h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
    (hX.morseBrokenTrajectorySpaceComp_assoc hc) fun x z y ↦ by
      rw [Subtype.range_coe, compl_compl]
      exact hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y

/-- **The DG Morse complex does not depend on the representing chain system**, in every index
difference. Let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`. Let `S` and `S'`
be twisting chain systems on the trajectory spaces representing classes of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` that generate the local homology at every unbroken
trajectory, the fundamental classes relative to the boundary. Then for every DG local system `𝓕`
the DG Morse complexes of `S` and `S'` are isomorphic, through the continuation isomorphism
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfHomotopy` of a homotopy from `S` to `S'`
(`nonempty_homotopy_of_subsingleton_units`). -/
theorem nonempty_dgMorseComplex_iso [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    {μ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y))
    (hμ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ' x y))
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
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ')
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅ hX.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  classical
  exact (h.nonempty_homotopy_of_subsingleton_units hf hc hdense k hμ hμ' hS hS').map
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc h · 𝓕)

end FundamentalClasses

end IsMorseSmale

/-! ### Pullbacks along diffeomorphisms -/

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M M' : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'} {ι : Type}
  (hX : IsAdaptedPseudoGradient (f' ∘ σ) X) (hX' : IsAdaptedPseudoGradient f' X')
  (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y))
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f'), c i ≠ f' x)
  [Fintype (criticalPoints 𝓘(ℝ, E) (f' ∘ σ))] [Fintype (criticalPoints 𝓘(ℝ, E) f')]

/-- **The pullback of a representing chain system of the fundamental classes represents the
fundamental classes.** Let `σ : M → M'` be a diffeomorphism intertwining a pseudo-gradient `X`
adapted to `f' ∘ σ` with a pseudo-gradient `X'` adapted to `f'`. If a twisting chain system `S'`
on the trajectory spaces of `X'` represents classes `μ' x y` of
`H_{ind x - ind y - 1}(L'(x, y), ∂L'(x, y); k)` generating the local homology at every unbroken
trajectory, then its pullback along `σ`
(`TauCeti.IsAdaptedPseudoGradient.chainSystemPullback`) represents classes of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` with the same property. The homeomorphisms of
trajectory spaces induced by `σ` keep the boundaries, so they carry relative classes and local
homology at unbroken trajectories to each other. -/
theorem exists_isFundamentalClassRel_and_isRepresenting_chainSystemPullback
    (k : Type) [CommRing k]
    {μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f',
      ((TopPair.ofSubset (X := TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
        (hX'.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f' y - 1).toNat}
    (hμ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f',
      manifoldMorseIndex 𝓘(ℝ, E) f' y < manifoldMorseIndex 𝓘(ℝ, E) f' x →
        IsFundamentalClassRel (μ' x y))
    {S' : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f' ↦ TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f' ↦ (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ))
      (hX'.morseBrokenTrajectorySpaceComp hc) k}
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f' ↦ TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
      (ι := hX'.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX'.morseBrokenTrajectorySpaceBoundary c x y) S' μ') :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ),
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ),
        manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y < manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x →
          IsFundamentalClassRel (μ x y)) ∧
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp (ne_apply_of_comp rfl hc))
        (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y)
        (hX.chainSystemPullback hX' hσX hc S') μ := by
  have key : ∀ x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ),
      ∃ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y - 1).toNat,
        manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y < manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x →
          IsFundamentalClassRel ν ∧
            IsRepresentingChain ((hX.chainSystemPullback hX' hσX hc S').chain x y) ν := by
    intro x y
    by_cases hyx : manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y <
      manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x
    · have hx := hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl x
      have hy := hX'.manifoldMorseIndex_criticalPointsEquivOfComp rfl y
      have hyx' : manifoldMorseIndex 𝓘(ℝ, E) f' (criticalPointsEquivOfComp rfl y) <
          manifoldMorseIndex 𝓘(ℝ, E) f' (criticalPointsEquivOfComp rfl x) := by
        rwa [hx, hy]
      let g := hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y
      have hmaps : Set.MapsTo (TopCat.ofHom g.symm.toContinuousMap)
          (hX'.morseBrokenTrajectorySpaceBoundary c (criticalPointsEquivOfComp rfl x)
            (criticalPointsEquivOfComp rfl y)) (hX.morseBrokenTrajectorySpaceBoundary c x y) :=
        fun w ↦
          (morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_symm_mem_boundary_iff
            hX hX' hσX w).2
      have hrep := (TwistingChainSystem.isRepresenting_iff _ _).1 hS' _ _ (by exact_mod_cast hyx')
      simp only [chainSystemPullback_chain]
      -- The Morse indices agree only propositionally across `σ`, so the degree is rewritten.
      rw [← hx, ← hy]
      exact ⟨_, fun _ ↦ ⟨(hμ' _ _ hyx').map_homeomorph g.symm fun w ↦
        (morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_symm_mem_boundary_iff
          hX hX' hσX w).symm, hrep.map _ hmaps⟩⟩
    · exact ⟨0, fun h ↦ absurd h hyx⟩
  choose μ hμ using key
  exact ⟨μ, fun x y hyx ↦ (hμ x y hyx).1, (TwistingChainSystem.isRepresenting_iff _ _).2
    fun x y hyx ↦ (hμ x y (by exact_mod_cast hyx)).2⟩

include hσX in
/-- **The DG Morse complex is invariant under diffeomorphisms.** Let `σ : M → M'` be a
diffeomorphism intertwining a Morse–Smale pseudo-gradient `X` adapted to `f' ∘ σ` with a
pseudo-gradient `X'` adapted to `f'`, and let `k` be a commutative ring whose only unit is `1`,
such as `ZMod 2`. Then the DG Morse complex of `f' ∘ σ` of any twisting chain system `S`
representing the fundamental classes, evaluated through `θ ∘ σ`, is isomorphic to the DG Morse
complex of `f'` of any twisting chain system `S'` representing the fundamental classes, evaluated
through `θ`, with coefficients in every DG local system `𝓕`. The isomorphism is the continuation
isomorphism from `S` to the pullback of `S'`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso`), followed by
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexChainSystemPullbackIso`. -/
theorem IsMorseSmale.nonempty_dgMorseComplex_iso_of_diffeomorph [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f')
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f', Ioo (f' y) (f' x) ⊆ closure (range c))
    (k : Type) [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ),
      manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) y < manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x →
        IsFundamentalClassRel (μ x y))
    {μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f',
      ((TopPair.ofSubset (X := TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
        (hX'.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f' y - 1).toNat}
    (hμ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f',
      manifoldMorseIndex 𝓘(ℝ, E) f' y < manifoldMorseIndex 𝓘(ℝ, E) f' x →
        IsFundamentalClassRel (μ' x y))
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) (f' ∘ σ) ↦ (manifoldMorseIndex 𝓘(ℝ, E) (f' ∘ σ) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp (ne_apply_of_comp rfl hc)) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp (ne_apply_of_comp rfl hc))
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    {S' : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f' ↦ TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f' ↦ (manifoldMorseIndex 𝓘(ℝ, E) f' x : ℤ))
      (hX'.morseBrokenTrajectorySpaceComp hc) k}
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f' ↦ TopCat.of (hX'.morseBrokenTrajectorySpace c x y))
      (ι := hX'.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX'.morseBrokenTrajectorySpaceBoundary c x y) S' μ')
    {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f', θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex ((isMorse_comp_diffeomorph_iff σ).2 hf)
        (Ioo_subset_closure_range_of_comp rfl hdense) (comp_apply_eq_of_comp rfl hθ)
        (ne_apply_of_comp rfl hc) S 𝓕 ≅
      hX'.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  classical
  obtain ⟨ν, hν, hSν⟩ :=
    exists_isFundamentalClassRel_and_isRepresenting_chainSystemPullback hX hX' hσX hc k hμ' hS'
  exact (h.nonempty_dgMorseComplex_iso ((isMorse_comp_diffeomorph_iff σ).2 hf)
    (ne_apply_of_comp rfl hc) (Ioo_subset_closure_range_of_comp rfl hdense) k hμ hν hS hSν
    (comp_apply_eq_of_comp rfl hθ) 𝓕).map
    (· ≪≫ hX.dgMorseComplexChainSystemPullbackIso hX' hσX hf hdense hc hθ S' 𝓕)

end Diffeomorph

end IsAdaptedPseudoGradient

end TauCeti
