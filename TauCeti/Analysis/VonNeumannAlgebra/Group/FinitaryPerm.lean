/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Group.Factor
public import TauCeti.Analysis.VonNeumannAlgebra.Group.Subgroup.Expectation
public import TauCeti.GroupTheory.Perm.Finitary
import TauCeti.GroupTheory.GroupAction.FixingSubgroup

/-!
# Group von Neumann algebras of finitary symmetric groups

Let `S` be the group of finitely supported permutations of an infinite type `α`, and for a set `s`
of points let `S_s` be the subgroup of permutations fixing `s` pointwise. This file computes the
inclusion `L(S_s) ⊆ L(S)` of group von Neumann algebras when `s` has infinite complement, for
instance when `s` is finite. The results below assume that multiplication in `S` and singletons in
`S` are measurable. Both hold when `S` is discrete.

* The relative commutant `L(S_s)' ∩ L(S)` is the von Neumann algebra of the group of permutations
  supported in `s`. In particular the inclusion is irreducible when `s` has at most one point.
* `L(S_s)` is a factor. For `s = ∅` this is the factor `L(S)`.
* If `s` is nonempty, the canonical conditional expectation `E : L(S) → L(S_s)` satisfies no
  inequality `E(x) ≥ c x` on positive elements with `c > 0`: its Pimsner–Popa constant is zero. For
  a single point `s = {a}` the inclusion is irreducible, yet of infinite index in this sense.

For `α = ℕ` and `s = {0}` this is the inclusion attached to the regular character of `S_∞`.

## Main results

* `Set.Infinite.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf`: the relative commutant.
* `Set.Subsingleton.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf_eq_bot`:
  irreducibility.
* `Set.Infinite.isFactor_vonNeumannSubalgebra_fixingSubgroup_finitary` and
  `TauCeti.isFactor_groupVonNeumannAlgebra_finitary`: factoriality.
* `Set.Nonempty.nonpos_of_forall_smul_le_vonNeumannExpectation_finitary`: the Pimsner–Popa
  constant.

## References

* F. J. Murray and J. von Neumann, *On rings of operators. IV*, Ann. of Math. (2) **44** (1943),
  716–808, §5.3.
* M. Pimsner and S. Popa, *Entropy and index for subfactors*, Ann. Sci. École Norm. Sup. (4) **19**
  (1986), 57–106, Theorem 2.2.
-/

public section

open Equiv.Perm MeasureTheory VonNeumannAlgebra TauCeti MulAction
open scoped ComplexOrder ENNReal

variable {α : Type*} [MeasurableSpace (finitary α)] [MeasurableMul (finitary α)]
  [MeasurableSingletonClass (finitary α)] {s : Set α}

/-- **The relative commutant of a stabilizer.** For a set `s` of points with infinite complement,
the elements of `L(S)` commuting with the unitaries of the permutations fixing `s` pointwise form
the von Neumann algebra of the group of permutations supported in `s`. -/
theorem Set.Infinite.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf (hs : sᶜ.Infinite) :
    (fixingSubgroup (finitary α) s).vonNeumannSubalgebra.commutant ⊓
        groupVonNeumannAlgebra (finitary α) =
      (fixingSubgroup (finitary α) sᶜ).vonNeumannSubalgebra := by
  rw [← hs.centralizer_fixingSubgroup_finitary,
    Subgroup.commutant_vonNeumannSubalgebra_inf_eq_centralizer_iff,
    hs.centralizer_fixingSubgroup_finitary]
  intro g hg
  rw [mem_fixingSubgroup_finitary_iff] at hg
  push Not at hg
  obtain ⟨a, ha, hga⟩ := hg
  exact hs.infinite_range_conj_fixingSubgroup_finitary ha hga

/-- **Irreducibility.** If `s` is a set of at most one point of an infinite type, the relative
commutant in `L(S)` of the von Neumann algebra of the permutations fixing `s` consists of the
scalars. -/
theorem Set.Subsingleton.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf_eq_bot
    [Infinite α] (hs : s.Subsingleton) :
    (fixingSubgroup (finitary α) s).vonNeumannSubalgebra.commutant ⊓
      groupVonNeumannAlgebra (finitary α) = ⊥ := by
  -- A permutation supported in `s` is trivial.
  have hbot : fixingSubgroup (finitary α) sᶜ = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ eq_of_smul_eq_smul fun a : α ↦ by
      rw [one_smul]
      by_cases ha : a ∈ s
      · exact hs (orbit_fixingSubgroup_compl_subset (finitary α) α ha ⟨⟨g, hg⟩, rfl⟩) ha
      · exact (mem_fixingSubgroup_iff _).1 hg a ha
  rw [hs.finite.infinite_compl.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf, hbot,
    Subgroup.vonNeumannSubalgebra_bot]

/-- **Factoriality of the stabilizers.** For a set `s` of points with infinite complement, the von
Neumann algebra of the finitely supported permutations fixing `s` pointwise is a factor, provided
multiplication and singletons in the group of finitely supported permutations are measurable. -/
theorem Set.Infinite.isFactor_vonNeumannSubalgebra_fixingSubgroup_finitary (hs : sᶜ.Infinite) :
    (fixingSubgroup (finitary α) s).vonNeumannSubalgebra.IsFactor := by
  have hbot : fixingSubgroup (finitary α) s ⊓ fixingSubgroup (finitary α) sᶜ = ⊥ := by
    rw [← fixingSubgroup_union, Set.union_compl_self, TauCeti.fixingSubgroup_univ]
  rw [Subgroup.isFactor_vonNeumannSubalgebra_iff, ← le_bot_iff, ← Subgroup.vonNeumannSubalgebra_bot,
    ← hbot, Subgroup.vonNeumannSubalgebra_inf,
    ← hs.commutant_vonNeumannSubalgebra_fixingSubgroup_finitary_inf]
  exact le_inf inf_le_right (inf_le_inf_left _
    (Subgroup.vonNeumannSubalgebra_le_groupVonNeumannAlgebra _))

variable (α) in
/-- The group von Neumann algebra of the finitary symmetric group of an infinite type, with
measurable multiplication and measurable singletons, is a factor. -/
theorem TauCeti.isFactor_groupVonNeumannAlgebra_finitary [Infinite α] :
    (groupVonNeumannAlgebra (finitary α)).IsFactor := by
  simpa using (Set.finite_empty (α := α)).infinite_compl
    |>.isFactor_vonNeumannSubalgebra_fixingSubgroup_finitary

/-- **The Pimsner–Popa constant is zero.** Let `s` be a nonempty set of points of an infinite
type, and let `E` be the conditional expectation of `L(S)` onto the von Neumann algebra of the
permutations fixing `s` pointwise. If `c x ≤ E(x)` for all positive `x`, then `c ≤ 0`. -/
theorem Set.Nonempty.nonpos_of_forall_smul_le_vonNeumannExpectation_finitary [Infinite α]
    (hs : s.Nonempty) {c : ℝ}
    (hc : ∀ x : (groupVonNeumannAlgebra (finitary α)).toStarSubalgebra, 0 ≤ x →
      (c : ℂ) • x ≤ (fixingSubgroup (finitary α) s).vonNeumannInclusion
        ((fixingSubgroup (finitary α) s).vonNeumannExpectation x)) : c ≤ 0 := by
  refine ge_of_tendsto' (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)|>.comp
    (Filter.tendsto_add_atTop_nat 1)) fun n ↦ ?_
  obtain ⟨K, hK, hdisj⟩ := hs.exists_natCard_eq_disjoint_fixingSubgroup_finitary
    (n := n + 1) (by simp [ENat.card_eq_top_of_infinite])
  have h := Subgroup.mul_natCard_le_one_of_forall_smul_le_vonNeumannExpectation _ hc hdisj
  rw [hK] at h
  exact (le_inv_mul_iff₀' (by positivity)).2 h |>.trans_eq (mul_one _)
