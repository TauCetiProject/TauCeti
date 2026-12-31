/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
import TauCeti.Topology.Clopen

/-!
# The Betti numbers of the critical set of a Morse–Bott function

Let finitely many embeddings `i a : S a → M` exhibit `f` as a Morse–Bott function
(`TauCeti.IsMorseBottFamily`). Their images are the connected components of the critical set
`crit f`, and each of them is open in it, so `crit f` is the disjoint union of the pieces as a
topological space. Hence, when `Hⱼ(crit f; K)` is finite-dimensional, its Betti number is the sum of
those of the pieces,

`bⱼ(crit f; K) = ∑ₐ bⱼ(S a; K)`

(`TauCeti.IsMorseBottFamily.bettiNumber_criticalPoints_eq_sum`). This expresses the unshifted sums
`∑ₐ bⱼ(S a; K)`, and so the total Betti number of the pieces, in terms of the space `crit f` alone,
which can be known by other means: for a compact Lie group acting on a symplectic manifold with a
moment map, the critical set of a component of the moment map is the fixed locus of a torus. The
Morse–Bott inequalities themselves shift the degree on each piece by its index, so they are not
statements on the space `crit f`; only their consequence for total Betti numbers is.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace TauCeti.IsMorseBottFamily

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {E' H' : ι → Type*} {S : ι → Type u}
  [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {f : M → ℝ}

/-- **The Betti numbers of the critical set of a Morse–Bott function.** Let finitely many pieces
`i a : S a → M` exhibit `f` as a Morse–Bott function, and let `K` be a division ring such that
`Hⱼ(crit f; K)` is finite-dimensional. Then `bⱼ(crit f; K) = ∑ₐ bⱼ(S a; K)`. -/
theorem bettiNumber_criticalPoints_eq_sum (h : IsMorseBottFamily i f) (K : Type u) [DivisionRing K]
    (j : ℕ) [Module.Finite K (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) j).obj
      (ModuleCat.of K K)).obj (TopCat.of (criticalPoints I f)))] :
    bettiNumber K (criticalPoints I f) j = ∑ a, bettiNumber K (S a) j := by
  -- The images of the pieces, as subsets of the critical set, are open, since they are a finite
  -- pairwise disjoint closed cover. They are indexed by a copy of `ι` in the universe of `M`.
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  let U (a : ι) : Set (criticalPoints I f) := Subtype.val ⁻¹' range (i a)
  have hU : Pairwise (Disjoint on U) := fun _ _ hab ↦ (h.pairwise_disjoint_range hab).preimage _
  have hUuniv : ⋃ a, U a = univ := by
    rw [← preimage_iUnion, h.iUnion_range, Subtype.coe_preimage_self]
  have hUclosed (a : ι) : IsClosed (U a) := by
    -- `U a` is a connected component of the critical set.
    obtain ⟨s⟩ := h.nonempty a
    have hs := h.range_subset_criticalPoints a (mem_range_self s)
    simpa only [U, h.range_eq_connectedComponentIn a s, connectedComponentIn_eq_image hs,
      preimage_image_eq _ Subtype.val_injective] using isClosed_connectedComponent
  have hUopen (a : ι) : IsOpen (U a) :=
    (isClopen_of_finite_pairwiseDisjoint_closed_cover hUclosed hU hUuniv a).isOpen
  -- `S a` is homeomorphic to its image.
  let hS (a : ι) : S a ≃ₜ U a := (i a).isEmbedding.toHomeomorph.trans
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (Subtype.range_coe.symm ▸ h.range_subset_criticalPoints a)).symm
  have hsup : ⨆ b, (⟨U (e b), hUopen _⟩ : Opens _) = ⊤ := by
    refine Opens.ext ?_
    rw [Opens.coe_iSup, Opens.coe_top, ← hUuniv]
    exact e.surjective.iUnion_comp U
  rw [bettiNumber_eq_sum (fun b ↦ ⟨U (e b), hUopen _⟩)
    (fun a b hab ↦ Opens.coe_disjoint.1 (hU (e.injective.ne hab))) hsup j, ← e.sum_comp]
  exact Finset.sum_congr rfl fun b _ ↦ ((hS (e b)).toHomotopyEquiv.bettiNumber_eq K j).symm

end TauCeti.IsMorseBottFamily
