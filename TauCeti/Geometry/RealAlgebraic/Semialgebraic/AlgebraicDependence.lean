/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Sign
import Mathlib.Order.Preorder.Finite
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet

/-!
# Polynomial relations on semialgebraic sets and relative interior

Over a nontrivial linearly ordered topological ring with no zero divisors and the order
topology, a semialgebraic set with empty interior satisfies a nonzero polynomial equation.
A nonempty semialgebraic coordinate image contains a relative neighborhood of one of its
points in the common zero locus of its vanishing ideal.

In a finite sign presentation, choose a point where the set of indices with
nonzero values is maximal. No point in the common zero locus of the vanishing
ideal can have strictly more nonzero indices under inclusion. This gives a
relative neighborhood on which each sign is constant.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Section 2.8 (dimension) and Section 8.1 (Nash functions).
-/

public section

open Filter MvPolynomial Set Topology

namespace TauCeti

variable {σ R G : Type*} [CommRing R] [LinearOrder R] [NoZeroDivisors R]
  {c : G → σ → R} {S : Set G}

private theorem exists_maximal_eval_support [Nontrivial R] {m : ℕ} (p : Fin m → MvPolynomial σ R)
    (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ affineZeroLocus (fun q : coordVanishingIdeal c S ↦ q.val),
      (∀ i, eval (c x) (p i) ≠ 0 → eval y (p i) ≠ 0) →
      ∀ i, eval (c x) (p i) = 0 → eval y (p i) = 0 := by
  classical
  let I (y : σ → R) := Finset.univ.filter fun i ↦ eval y (p i) ≠ 0
  obtain ⟨x, hx, hmax⟩ := Set.Finite.exists_maximalFor' (I ∘ c) S (Set.toFinite _) hne
  refine ⟨x, hx, fun y hy h i hi ↦ ?_⟩
  have hp : ∏ j ∈ I y, p j ∉ coordVanishingIdeal c S := by
    intro hq
    have he := mem_affineZeroLocus.mp hy ⟨_, hq⟩
    rw [map_prod] at he
    exact Finset.prod_ne_zero_iff.mpr (fun j hj ↦ (Finset.mem_filter.mp hj).2) he
  rw [mem_coordVanishingIdeal_iff] at hp
  push Not at hp
  obtain ⟨z, hz, hprod⟩ := hp
  rw [map_prod] at hprod
  have hyz : I y ⊆ I (c z) := fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.prod_ne_zero_iff.mp hprod j hj⟩
  have hxy : I (c x) ⊆ I y := Finset.monotone_filter_right _ (fun j _ ↦ h j)
  have hzx : I (c z) ⊆ I (c x) := hmax hz (hxy.trans hyz)
  by_contra hne'
  exact (Finset.mem_filter.mp (hzx (hyz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)))).2 hi

/-- A nonempty semialgebraic coordinate image contains a relative neighborhood
of one of its points in the common zero locus of its vanishing ideal. -/
theorem IsSemialgebraic.exists_mem_nhdsWithin_affineZeroLocus
    [TopologicalSpace R] [IsTopologicalRing R] [OrderTopology R]
    (hs : IsSemialgebraic (c '' S)) (hne : S.Nonempty) :
    ∃ x ∈ S, c '' S ∈ 𝓝[affineZeroLocus (fun q : coordVanishingIdeal c S ↦ q.val)] (c x) := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, Filter.mem_of_superset univ_mem fun y _ ↦ ?_⟩
    exact ⟨x, hx, Subsingleton.elim _ _⟩
  obtain ⟨m, p, Φ, hpres⟩ := hs.exists_eq_setOf_sign_eval
  obtain ⟨x, hx, hmax⟩ := exists_maximal_eval_support (c := c) p hne
  have hsign (i : Fin m) : ∀ᶠ y in 𝓝 (c x), eval (c x) (p i) ≠ 0 →
      SignType.sign (eval y (p i)) = SignType.sign (eval (c x) (p i)) := by
    by_cases hi : eval (c x) (p i) = 0
    · simp [hi]
    filter_upwards [((continuousAt_sign_of_ne_zero hi).comp
      (f := fun y : σ → R ↦ eval y (p i)) (p i).continuous_eval.continuousAt).preimage_mem_nhds
        ((isOpen_discrete _).mem_nhds (mem_singleton _))] with y hy _
    exact hy
  refine ⟨x, hx, mem_nhdsWithin_iff_eventually.mpr ?_⟩
  filter_upwards [eventually_all.mpr hsign] with y hy hy'
  have he (i : Fin m) : SignType.sign (eval y (p i)) = SignType.sign (eval (c x) (p i)) := by
    by_cases hi : eval (c x) (p i) = 0
    · rw [hmax y hy' (fun j hj h ↦ hj (by simpa [h] using (hy j hj).symm)) i hi, hi]
    exact hy i hi
  have hx' := mem_image_of_mem c hx
  rw [hpres] at hx' ⊢
  simpa only [mem_ofPred_eq, _root_.funext he] using hx'

/-- A semialgebraic set with empty interior satisfies a nonzero polynomial equation.
The index type need not be finite: a semialgebraic presentation uses only finitely many
polynomials, each involving only finitely many coordinates. -/
theorem IsSemialgebraic.exists_ne_zero_polynomial_of_interior_eq_empty
    [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [OrderTopology R]
    {s : Set (σ → R)} (hs : IsSemialgebraic s) (hint : interior s = ∅) :
    ∃ p : MvPolynomial σ R, p ≠ 0 ∧ ∀ x ∈ s, eval x p = 0 := by
  by_contra hbad
  have h (p : MvPolynomial σ R) (hp : p ≠ 0) (hz : ∀ x ∈ s, eval x p = 0) : False :=
    hbad ⟨p, hp, hz⟩
  have hne : s.Nonempty := by
    by_contra he
    exact h 1 one_ne_zero (fun x hx ↦ (he ⟨x, hx⟩).elim)
  have hs' : IsSemialgebraic (id '' s) := by simpa
  obtain ⟨x, -, ht⟩ := hs'.exists_mem_nhdsWithin_affineZeroLocus hne
  have hu : affineZeroLocus (fun q : coordVanishingIdeal id s ↦ q.val) = univ := by
    ext y
    refine iff_of_true (mem_affineZeroLocus.mpr fun q ↦ ?_) (mem_univ _)
    have he : q.val = 0 := by
      by_contra he
      exact h q.val he (mem_coordVanishingIdeal_iff.mp q.property)
    rw [he, map_zero]
  rw [hu, nhdsWithin_univ, image_id] at ht
  exact (Set.eq_empty_iff_forall_notMem.mp hint x) (mem_interior_iff_mem_nhds.mpr ht)

end TauCeti
