/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# Two linearly independent roots lie in an open half-space

Let `αᵢ` and `αⱼ` be linearly independent roots of a finite root pairing over a linearly ordered
commutative ring. Their Coxeter weight `⟨αᵢ, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩` is at most four
(`RootPairing.coxeterWeightIn_le_four`) and differs from four
(`RootPairing.coxeterWeight_ne_four_of_linearIndependent`), so the linear functional

  `(2 - ⟨αᵢ, αⱼ^∨⟩) αᵢ^∨ + (2 - ⟨αⱼ, αᵢ^∨⟩) αⱼ^∨`,

which takes the value `4 - ⟨αᵢ, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩` on both roots, is positive on both. No base or
positive system has to be chosen, and the pairing need be neither crystallographic nor reduced.

Such a functional is a degree for which both roots are positive, as needed for the uniqueness of
ordered products of root elements in a Chevalley group
(`TauCeti.DynkinType.ChevalleyDatum.list_prod_map_rootSubgroupPoints_inj_of_degree`).

## Main results

* `RootPairing.exists_dual_pos_of_linearIndependent`: some linear functional is positive on two
  given linearly independent roots.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {i j : ι}

/-- **Two linearly independent roots lie in an open half-space.** For linearly independent roots
`αᵢ` and `αⱼ` of a finite root pairing over a linearly ordered commutative ring, the linear
functional `(2 - ⟨αᵢ, αⱼ^∨⟩) αᵢ^∨ + (2 - ⟨αⱼ, αᵢ^∨⟩) αⱼ^∨` is positive on both: its value on each
is `4 - ⟨αᵢ, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩`, and the Coxeter weight of two linearly independent roots is less
than four. -/
theorem exists_dual_pos_of_linearIndependent (h : LinearIndependent R ![P.root i, P.root j]) :
    ∃ f : Module.Dual R M, 0 < f (P.root i) ∧ 0 < f (P.root j) := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have hle : P.coxeterWeight i j ≤ 4 := by
    rw [← P.algebraMap_coxeterWeightIn R, Algebra.algebraMap_self, RingHom.id_apply]
    exact P.coxeterWeightIn_le_four R i j
  have hw : P.pairing i j * P.pairing j i < 4 :=
    lt_of_le_of_ne hle (P.coxeterWeight_ne_four_of_linearIndependent h)
  refine ⟨(2 - P.pairing i j) • P.coroot' i + (2 - P.pairing j i) • P.coroot' j, ?_, ?_⟩ <;>
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, root_coroot'_eq_pairing, pairing_same,
      smul_eq_mul]
    linarith

end RootPairing
