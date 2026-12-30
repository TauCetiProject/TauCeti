/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# Codimension-one faces of combinatorial manifolds

In a combinatorial `n`-manifold every face with `n` vertices lies in one or two faces with `n + 1`
vertices. This is because the link of such a face is a combinatorial `0`-ball, that is a point, or a
combinatorial `0`-sphere, that is a pair of points. The first case occurs exactly for the faces in
the combinatorial boundary. So a combinatorial manifold of positive dimension whose combinatorial
boundary is void satisfies the ridge condition of a pseudomanifold. Strong connectivity, which is
also part of the usual definition, is not claimed.

## Main results

In the namespace `PreAbstractSimplicialComplex.IsCombinatorialManifold`:

* `ncard_cofaces_eq_one`: a face with `n` vertices in the boundary lies in exactly one face with
  `n + 1` vertices.
* `ncard_cofaces_eq_two`: a face with `n` vertices that is not in the boundary lies in exactly two
  faces with `n + 1` vertices.
* `ncard_cofaces_eq_one_or_eq_two`: every face with `n` vertices lies in one or two faces with
  `n + 1` vertices.
* `isPseudomanifoldOfDim`: a combinatorial manifold of positive dimension with void boundary
  satisfies the pseudomanifold condition `PreAbstractSimplicialComplex.IsPseudomanifoldOfDim`.
-/

public section

open Set

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {n : ℕ}

/-- The faces that contain `σ` and have one more vertex are as many as the vertices of the link of
`σ`. -/
private theorem ncard_cofaces_eq_ncard_link (hcard : σ.card = n) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = {w | ({w} : Finset ι) ∈ link K σ}.ncard := by
  subst hcard
  rw [ncard_setOf_subset_card_eq_add_one]
  congr 1
  ext w
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_link_nonempty, Finset.disjoint_singleton_left,
    ← Finset.insert_eq, and_iff_right (Finset.singleton_nonempty w)]

/-- In a combinatorial `n`-manifold, a face with `n` vertices in the combinatorial boundary lies in
exactly one face with `n + 1` vertices. -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_one (hK : IsCombinatorialManifold K n)
    (hcard : σ.card = n) (hσ : σ ∈ manifoldBoundary K) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 1 := by
  have hb := (hK.mem_manifoldBoundary_iff.1 hσ).2
  rw [hcard, Nat.sub_self, isCombinatorialBall_zero_iff] at hb
  obtain ⟨a, ha⟩ := hb
  rw [ncard_cofaces_eq_ncard_link hcard, ha]
  exact ncard_eq_one.2 ⟨a, by ext w; simp⟩

/-- In a combinatorial `n`-manifold, a face with `n` vertices that is not in the combinatorial
boundary lies in exactly two faces with `n + 1` vertices. -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_two (hK : IsCombinatorialManifold K n)
    (hσ : σ ∈ K) (hcard : σ.card = n) (hb : σ ∉ manifoldBoundary K) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 2 := by
  have hs := (hK.notMem_manifoldBoundary_iff hσ hcard.le).1 hb
  rw [hcard, Nat.sub_self, isCombinatorialSphere_zero_iff] at hs
  obtain ⟨a, b, hab, hs⟩ := hs
  rw [ncard_cofaces_eq_ncard_link hcard, hs]
  refine ncard_eq_two.2 ⟨a, b, hab, ?_⟩
  ext w
  have hne : ({a, b} : Finset ι) ≠ {w} := fun h ↦ by simpa [hab] using congrArg Finset.card h
  rw [mem_ofPred_eq, singleton_mem_simplexBoundary]
  simp [hne]

/-- **In a combinatorial `n`-manifold every face with `n` vertices lies in one or two faces with
`n + 1` vertices.** -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_one_or_eq_two (hK : IsCombinatorialManifold K n)
    (hσ : σ ∈ K) (hcard : σ.card = n) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 1 ∨
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 2 :=
  (em (σ ∈ manifoldBoundary K)).imp (hK.ncard_cofaces_eq_one hcard)
    (hK.ncard_cofaces_eq_two hσ hcard)

/-- **A combinatorial manifold without boundary satisfies the ridge condition of a pseudomanifold.**
If the combinatorial boundary of a combinatorial `n`-manifold is void and `n ≠ 0`, then every face
with `n` vertices lies in exactly two faces with `n + 1` vertices. The manifold need not be
connected, so it need not be a pseudomanifold in the usual sense. In dimension zero the ridge
condition fails in general: any set of points is a combinatorial `0`-manifold. -/
theorem IsCombinatorialManifold.isPseudomanifoldOfDim [NeZero n] (hK : IsCombinatorialManifold K n)
    (h : manifoldBoundary K = ⊥) : IsPseudomanifoldOfDim K n :=
  isPseudomanifoldOfDim_iff.2 fun ρ hρ hcard ↦ hK.ncard_cofaces_eq_two
    (hρ.resolve_left fun h ↦ NeZero.ne n (by simpa [h] using hcard.symm)) hcard
    (h ▸ notMem_bot)

end PreAbstractSimplicialComplex
