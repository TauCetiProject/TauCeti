/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem

/-!
# Representing chain systems without broken configurations

Let `M x y` be spaces indexed by pairs of elements of a finite graded set `P`, with composition
maps `ι x z y : M x z × M z y → M x y` landing in subsets `A x y`, such as the compactified
trajectory spaces of a Morse function, the composites of trajectories and their boundaries, the
broken trajectories. This file treats the case in which nothing breaks: `A x y` is empty whenever
`ind y < ind x`. The composition maps into such an `A x y` then have empty domains.

* Every term `ι_* (s x z × s z y)` of the twisting sum of such a pair `(x, y)` is a push-forward
  from an empty space, so the twisting sum vanishes (`TauCeti.twistingChainSum_eq_zero_of_eq_empty`,
  in `TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.TwistingChainSystem`).
* The gluing condition of `TauCeti.TwistingChainSystem.exists_isRepresenting`, which concerns
  only index differences at least two, holds trivially, both sides being zero, so every family of
  classes `μ x y` of `H_{ind x - ind y - 1}(M x y, A x y) = H_{ind x - ind y - 1}(M x y)` is
  represented by a twisting chain system
  (`TauCeti.TwistingChainSystem.exists_isRepresenting_of_eq_empty`): a chain system is then a
  choice of a cycle representing each class.
* Explicitly, when `A x y` is empty whenever `ind y + 1 < ind x`, every family of homogeneous
  cycles of the degrees `ind y - ind x + 1` is a twisting chain system
  (`TauCeti.TwistingChainSystem.ofCycles`), since its twisting sums vanish.
* The map `H_n(M x y) → H_n(M x y, A x y)` is an isomorphism, so the injectivity condition of
  `TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy` holds too, and any two twisting
  chain systems representing the same classes are homotopic
  (`TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_eq_empty`).

No condition on the index differences is needed. For the trajectory spaces of a Morse function
this is the situation of a function with no critical value strictly between two others, such as
the height function on a sphere, where the trajectory space from the maximum to the minimum is a
sphere of every dimension.

## Main definitions

* `TauCeti.TwistingChainSystem.ofCycles`: the twisting chain system of a family of homogeneous
  cycles, when nothing breaks.

## Main results

* `TauCeti.TwistingChainSystem.exists_isRepresenting_of_eq_empty`: with empty boundaries, every
  family of classes is represented by a twisting chain system.
* `TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy_of_eq_empty`: with empty
  boundaries, twisting chain systems representing the same classes are homotopic.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti

namespace TwistingChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → TopCat.{u}}
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {k : Type u} [CommRing k] {A : ∀ x y, Set (M x y)}

/-- **Representing chain systems exist when nothing breaks.** If the composition maps land in the
sets `A x y`, and `A x y` is empty whenever `ind y + 1 < ind x`, then every family of classes
`μ x y` of `H_{ind x - ind y - 1}(M x y, A x y)` is represented by a twisting chain system. The
gluing condition of `TauCeti.TwistingChainSystem.exists_isRepresenting`, which only concerns index
differences at least two, holds because both of its sides vanish: the twisting sum, a sum of
push-forwards from the empty products `M x z × M z y`, and the homology of the empty set
`A x y`. -/
theorem exists_isRepresenting_of_eq_empty (hA : ∀ x z y p, ι x z y p ∈ A x y)
    (hempty : ∀ x y, ind y + 1 < ind x → A x y = ∅)
    (μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat) :
    ∃ S : TwistingChainSystem ind ι k, S.IsRepresenting A μ :=
  exists_isRepresenting fun s x y m hm _ _ ↦ by
    have hxy := hempty x y (by omega)
    have : IsEmpty (TopPair.ofSubset (A x y)).snd := Set.isEmpty_coe_sort.2 hxy
    have : Subsingleton
        (((normalizedCubicalChainComplex k).obj (TopPair.ofSubset (A x y)).snd).homology m) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_normalizedCubicalChainComplex_homology_of_isEmpty _ _)
    rw [twistingChainSum_eq_zero_of_eq_empty ind k hA hxy s,
      isRepresentingCycle_iff]
    -- The zero cycle is the zero of the carrier of a `ModuleCat` object, so `map_zero` applies to
    -- its images only up to the identification of that carrier with the module of chains.
    exact ⟨0, by simp only [map_zero]; erw [map_zero, map_zero], Subsingleton.elim _ _⟩

/-- **Representing chain systems are unique up to homotopy when nothing breaks.** If the
composition maps are associative and land in the sets `A x y`, and `A x y` is empty whenever
`ind y < ind x`, then any two twisting chain systems representing the same classes are homotopic.
The injectivity condition of `TauCeti.TwistingChainSystem.IsRepresenting.nonempty_homotopy` holds
because `H_n(M x y) → H_n(M x y, A x y)` is injective when `A x y` has no homology. -/
theorem IsRepresenting.nonempty_homotopy_of_eq_empty
    {μ : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
      (ind x - ind y - 1).toNat}
    {S S' : TwistingChainSystem ind ι k} (hS : S.IsRepresenting A μ)
    (hS' : S'.IsRepresenting A μ)
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))
    (hA : ∀ x z y p, ι x z y p ∈ A x y) (hempty : ∀ x y, ind y < ind x → A x y = ∅) :
    Nonempty (S.Homotopy S') :=
  hS.nonempty_homotopy hS' hι hA fun x y hxy ↦
    have : IsEmpty (TopPair.ofSubset (A x y)).snd := Set.isEmpty_coe_sort.2 (hempty x y hxy)
    TopPair.injective_homologyMap_cokernel_π_of_isZero k _ _
      (isZero_normalizedCubicalChainComplex_homology_of_isEmpty _ _)

end TwistingChainSystem

/-! ### Chain systems of cycles -/

namespace TwistingChainSystem

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {R : Type*}
  [CommRing R] {A : ∀ x y, Set (M x y)}

/-- **When nothing breaks, homogeneous cycles form a twisting chain system.** If the composition
maps land in the sets `A x y`, and `A x y` is empty whenever `ind y + 1 < ind x`, then every family
of cycles `s x y` of cohomological degrees `ind y - ind x + 1` satisfies the twisting equation:
its twisting sums vanish, because nothing composes into `M x y` when `ind y + 1 < ind x`, and
because no index lies strictly between `ind y` and `ind x` otherwise. -/
def ofCycles (hA : ∀ x z y p, ι x z y p ∈ A x y)
    (hempty : ∀ x y, ind y + 1 < ind x → A x y = ∅)
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1))
    (hd : ∀ x y, cubicalChainDifferential (M x y) R (s x y) = 0) :
    TwistingChainSystem ind ι R where
  chain := s
  mem_graded := hs
  twisting x y := by
    rw [hd]
    rcases lt_or_ge (ind y + 1) (ind x) with hxy | hxy
    · exact (twistingChainSum_eq_zero_of_eq_empty ind R hA (hempty x y hxy) s).symm
    · have : IsEmpty {z // ind y < ind z ∧ ind z < ind x} := ⟨fun z ↦ by have := z.prop; omega⟩
      rw [twistingChainSum_eq_sum_subtype hs, Finset.univ_eq_empty, Finset.sum_empty]

/-- The chains of `TauCeti.TwistingChainSystem.ofCycles` are the given cycles. -/
@[simp]
theorem chain_ofCycles (hA : ∀ x z y p, ι x z y p ∈ A x y)
    (hempty : ∀ x y, ind y + 1 < ind x → A x y = ∅)
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1))
    (hd : ∀ x y, cubicalChainDifferential (M x y) R (s x y) = 0) :
    (ofCycles hA hempty s hs hd).chain = s :=
  (rfl)

end TwistingChainSystem

end TauCeti
