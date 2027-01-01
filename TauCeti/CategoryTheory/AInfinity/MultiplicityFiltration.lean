/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Additive
public import TauCeti.CategoryTheory.Graded.MultiplicityFiltration

/-!
# Vanishing of higher operations on filtration-lowering maps

Consider an object of the additive enlargement whose multiplicity modules carry a common
filtration length `N`. A nonempty consecutive block of at least `N` endomorphisms lowering
these filtrations kills a higher operation, even with arbitrary inputs on either side.
This is the triangularity argument for the mixed operations before Lemma 5.3 in
Koenig–Külshammer–Ovsienko, *Quasi-hereditary algebras, exact Borel subalgebras,
A-infinity-categories and boxes*, §5.2 (arXiv:1305.2315).
-/

public section

namespace TauCeti

universe u v w z

open GradedLinearQuiver

namespace GradedLinearQuiver.AdditiveEnlargement.Filtration

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  {X : AdditiveEnlargement.{u, w, z} R C} {N : ℕ} (F : Filtration X N)

/-- Let `F` be a filtration of length `N` on `X`. A nonempty consecutive block of at least
`N` inputs kills the operation if each is the image of an endomorphism of `X` spanned by
tensors with filtration-lowering multiplicity maps. The inputs elsewhere are arbitrary. -/
theorem m_eq_zero_of_mem_loweringComponent_block
    (A : AInfinityCategory R C) {n d : ℕ} (hd : N ≤ d + 1) (p : ℕ) (hp : p + (d + 1) ≤ n)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C))
    (hx : ∀ k : Fin (d + 1), ∃ y : homModule (R := R) X X,
      (∀ i j, projection X X i j y ∈ F.loweringComponent i j) ∧
        homInclusion X X y = x ((k.natAdd p).castLE hp)) :
    A.additiveEnlargement.m n x = 0 := by
  refine A.additiveEnlargement_m_eq_zero_of_compFin_eq_zero p hp (fun _ ↦ X)
    (fun _ i j ↦ F.lowering i j) (F.compFin_eq_zero hd) x ?_
  intro k
  obtain ⟨y, hy, he⟩ := hx k
  exact ⟨y, (F.forall_projection_mem_loweringComponent_iff_mem_span y).mp hy, he⟩

/-- An operation on at least `N` endomorphisms vanishes if all their components lower
the same filtration of length `N`. -/
theorem m_eq_zero_of_mem_loweringComponent
    (A : AInfinityCategory R C) {n : ℕ} (hn : N ≤ n)
    (x : Fin n → homModule (R := R) X X)
    (hx : ∀ k i j, projection X X i j (x k) ∈ F.loweringComponent i j) :
    A.additiveEnlargement.m n (fun k ↦ homInclusion X X (x k)) = 0 := by
  obtain _ | n := n
  · simp
  exact F.m_eq_zero_of_mem_loweringComponent_block A hn 0 (by simp) _ fun _ ↦ ⟨_, hx _, rfl⟩

end GradedLinearQuiver.AdditiveEnlargement.Filtration

end TauCeti
