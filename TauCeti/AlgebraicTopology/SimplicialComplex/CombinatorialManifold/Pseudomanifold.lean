/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# Combinatorial manifolds without boundary are pseudomanifolds

In a combinatorial manifold of positive dimension `n` whose combinatorial boundary is void, every
face with `n` vertices lies in exactly two faces with `n + 1` vertices. This is because the link of
such a face is a combinatorial `0`-sphere, that is a pair of points.

## Main results

* `PreAbstractSimplicialComplex.IsCombinatorialManifold.isPseudomanifoldOfDim`: a combinatorial
  manifold of positive dimension with void boundary satisfies the pseudomanifold condition
  `PreAbstractSimplicialComplex.IsPseudomanifoldOfDim`.
-/

public section

open Set

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- **A combinatorial manifold without boundary is a pseudomanifold.** If the combinatorial boundary
of a combinatorial `n`-manifold is void and `n ≠ 0`, then every face with `n` vertices lies in
exactly two faces with `n + 1` vertices. In dimension zero this fails: any set of points is a
combinatorial `0`-manifold. -/
theorem IsCombinatorialManifold.isPseudomanifoldOfDim [NeZero n] (hK : IsCombinatorialManifold K n)
    (h : manifoldBoundary K = ⊥) : IsPseudomanifoldOfDim K n := by
  refine isPseudomanifoldOfDim_iff.2 fun ρ hρ hcard ↦ ?_
  replace hρ := hρ.resolve_left fun h ↦ NeZero.ne n (by simpa [h] using hcard.symm)
  have hs := (hK.notMem_manifoldBoundary_iff hρ hcard.le).1
    (by rw [h]; exact notMem_bot)
  rw [hcard, Nat.sub_self, isCombinatorialSphere_zero_iff] at hs
  obtain ⟨a, b, hab, hs⟩ := hs
  have hmem (w : ι) : w = a ∨ w = b ↔ w ∉ ρ ∧ insert w ρ ∈ K := by
    have := SetLike.ext_iff.1 hs {w}
    rw [mem_link_nonempty, singleton_mem_simplexBoundary] at this
    have hne : ({a, b} : Finset ι) ≠ {w} := fun h ↦ by
      simpa [hab] using congrArg Finset.card h
    simpa [hne, ← Finset.insert_eq] using this.symm
  have haρ := (hmem a).1 (.inl rfl)
  have hbρ := (hmem b).1 (.inr rfl)
  refine ncard_eq_two.2 ⟨insert a ρ, insert b ρ, fun h ↦ hab ?_, Subset.antisymm ?_ ?_⟩
  · exact (Finset.mem_insert.1 (h ▸ Finset.mem_insert_self a ρ)).resolve_right haρ.1
  · rintro τ ⟨hτ, hρτ, hτc⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (show (τ \ ρ).card = 1 by rw [Finset.card_sdiff_of_subset hρτ]; omega)
    have hτw : τ = insert w ρ := by
      rw [Finset.insert_eq, ← hw, Finset.sdiff_union_of_subset hρτ]
    have hwρ : w ∉ ρ := (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)).2
    rcases (hmem w).2 ⟨hwρ, hτw ▸ hτ⟩ with rfl | rfl
    exacts [.inl hτw, .inr hτw]
  · refine pair_subset ⟨haρ.2, Finset.subset_insert _ _, ?_⟩ ⟨hbρ.2, Finset.subset_insert _ _, ?_⟩
    · rw [Finset.card_insert_of_notMem haρ.1, hcard]
    · rw [Finset.card_insert_of_notMem hbρ.1, hcard]

end PreAbstractSimplicialComplex
