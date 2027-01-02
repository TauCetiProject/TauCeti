/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# Two roots which are not opposite lie in an open half-space

Let `αᵢ` and `αⱼ` be linearly independent roots of a finite root pairing over a linearly ordered
commutative ring. Their Coxeter weight `⟨αᵢ, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩` is at most four
(`RootPairing.coxeterWeightIn_le_four`) and differs from four
(`RootPairing.coxeterWeight_ne_four_of_linearIndependent`), so the linear functional

  `(2 - ⟨αᵢ, αⱼ^∨⟩) αᵢ^∨ + (2 - ⟨αⱼ, αᵢ^∨⟩) αⱼ^∨`,

which takes the value `4 - ⟨αᵢ, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩` on both roots, is positive on both. No base or
positive system has to be chosen, and the pairing need be neither crystallographic nor reduced.

If `αᵢ` and `αⱼ` are linearly dependent, they are proportional. Then `αᵢ^∨` is positive on both, or
one root is a negative multiple of the other and no functional is positive on both.

Such a functional is a degree for which both roots are positive, as needed for the uniqueness of
ordered products of root elements in a Chevalley group
(`TauCeti.DynkinType.ChevalleyDatum.list_prod_map_rootSubgroupPoints_inj_of_degree`).

## Main results

* `RootPairing.exists_dual_pos_iff`: some linear functional is positive on two given roots exactly
  when no combination of them with positive coefficients is zero.
* `RootPairing.exists_dual_pos_of_linearIndependent`: some linear functional is positive on two
  given linearly independent roots.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {i j : ι}

/-- **Two roots lie in an open half-space if and only if they are not opposite.** Some linear
functional is positive on the roots `αᵢ` and `αⱼ` of a finite root pairing over a linearly ordered
commutative ring exactly when no combination `a αᵢ + b αⱼ` with `a, b > 0` is zero. The roots may be
equal, or positive multiples of each other. -/
theorem exists_dual_pos_iff :
    (∃ f : Module.Dual R M, 0 < f (P.root i) ∧ 0 < f (P.root j)) ↔
      ∀ a b : R, 0 < a → 0 < b → a • P.root i + b • P.root j ≠ 0 := by
  refine ⟨fun ⟨f, hi, hj⟩ a b ha hb h ↦ ?_, fun h ↦ ?_⟩
  · have h₀ := congrArg f h
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h₀
    exact (add_pos (mul_pos ha hi) (mul_pos hb hj)).ne' h₀
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  by_cases hli : LinearIndependent R ![P.root i, P.root j]
  · have hle : P.coxeterWeight i j ≤ 4 := by
      rw [← P.algebraMap_coxeterWeightIn R, Algebra.algebraMap_self, RingHom.id_apply]
      exact P.coxeterWeightIn_le_four R i j
    have hw : P.pairing i j * P.pairing j i < 4 :=
      lt_of_le_of_ne hle (P.coxeterWeight_ne_four_of_linearIndependent hli)
    refine ⟨(2 - P.pairing i j) • P.coroot' i + (2 - P.pairing j i) • P.coroot' j, ?_, ?_⟩ <;>
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, root_coroot'_eq_pairing, pairing_same,
        smul_eq_mul]
      linarith
  · -- The roots are proportional, so they are positive multiples of each other.
    have hp := P.pairing_smul_root_eq_of_not_linearIndependent hli
    refine ⟨P.coroot' i, by simp, ?_⟩
    rw [root_coroot'_eq_pairing]
    by_contra! hle
    obtain hlt | h₀ := hle.lt_or_eq
    · exact h _ 2 (neg_pos.mpr hlt) two_pos (by rw [neg_smul, hp, neg_add_cancel])
    · rw [h₀, zero_smul, eq_comm] at hp
      exact P.ne_zero j ((smul_eq_zero_iff_right two_ne_zero).mp hp)

/-- **Two linearly independent roots lie in an open half-space.** For linearly independent roots
`αᵢ` and `αⱼ` of a finite root pairing over a linearly ordered commutative ring, some linear
functional is positive on both. -/
theorem exists_dual_pos_of_linearIndependent (h : LinearIndependent R ![P.root i, P.root j]) :
    ∃ f : Module.Dual R M, 0 < f (P.root i) ∧ 0 < f (P.root j) :=
  P.exists_dual_pos_iff.mpr fun a b ha _ h₀ ↦ ha.ne' (LinearIndependent.pair_iff.mp h a b h₀).1

end RootPairing
