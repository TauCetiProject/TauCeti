/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Commutation of longest elements of standard parabolic subgroups

For disjoint sets of nodes `I` and `J` of a Coxeter system, suppose that the standard
parabolic subgroups `W_I` and `W_J` have longest elements. These two elements commute if
and only if every simple reflection of `I` commutes with every simple reflection of `J`.
Thus folding a Coxeter diagram by replacing each block by its longest element retains
exactly the edges between distinct blocks, ignoring edge labels.

The key step works for arbitrary commuting `u ∈ W_I` and `v ∈ W_J`: every left descent of
`u` commutes with `v`. We use Deodhar's lemma in the form
`CoxeterSystem.IsMinimalCosetRep.simple_mul_or_exists_eq_mul_simple`.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {I J : Set B} {u v : W}

local prefix:100 "ℓ " => cs.length
local prefix:100 "s " => cs.simple

/-- An element of `W_I` has minimal length in its coset modulo `W_J` when the two sets
of nodes are disjoint. -/
theorem isMinimalCosetRep_of_mem_parabolic_of_disjoint (hu : u ∈ cs.parabolic I)
    (hIJ : Disjoint I J) : cs.IsMinimalCosetRep J u := by
  refine cs.isMinimalCosetRep_iff.mpr fun j hj hd ↦ Set.disjoint_left.mp hIJ ?_ hj
  exact cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent (inv_mem hu)
    (cs.isLeftDescent_inv_iff.mpr hd))

/-- If two elements of standard parabolic subgroups on disjoint sets of nodes commute,
every left descent of the first commutes with the second. -/
theorem commute_simple_of_isLeftDescent_of_commute (hIJ : Disjoint I J)
    (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J) (huv : Commute u v)
    {i : B} (hi : cs.IsLeftDescent u i) : Commute (s i) v := by
  have hiI := cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent hu hi)
  have hiJ := Set.disjoint_left.mp hIJ hiI
  have hmin := cs.isMinimalCosetRep_of_mem_parabolic_of_disjoint hv hIJ.symm
  rcases hmin.simple_mul_or_exists_eq_mul_simple cs i with h | ⟨k, _, hk⟩
  · -- The left descent shortens `u * v = v * u`, so `s i * v` cannot be minimal.
    have hlen := cs.length_mul_le (s i * u) v
    rw [mul_assoc, huv.eq, ← mul_assoc, cs.length_mul_of_isMinimalCosetRep h hu] at hlen
    have hshort := cs.isLeftDescent_iff.mp hi
    have hlong := (cs.not_isLeftDescent_iff (w := v) (i := i)).mp fun hd ↦
      hiJ (cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent hv hd))
    omega
  · -- Conjugation by `v ∈ W_J` cannot identify distinct simple reflections outside `J`.
    have hv' := cs.parabolic_mono (Set.subset_insert k J) hv
    have hi' : s i ∈ cs.parabolic (insert k J) := by
      rw [← mul_inv_cancel_right (s i) v, hk]
      exact mul_mem (mul_mem hv' (cs.simple_mem_parabolic (Set.mem_insert k J))) (inv_mem hv')
    have hik := (Set.mem_insert_iff.mp (cs.simple_mem_parabolic_iff.mp hi')).resolve_right hiJ
    exact hik ▸ hk

/-- **Commutation criterion for parabolic longest elements.** For disjoint node sets,
the longest elements commute exactly when all simple reflections across the two sets do. -/
theorem commute_iff_of_forall_length_le (hIJ : Disjoint I J) (hu : u ∈ cs.parabolic I)
    (hmaxu : ∀ x ∈ cs.parabolic I, ℓ x ≤ ℓ u) (hv : v ∈ cs.parabolic J)
    (hmaxv : ∀ x ∈ cs.parabolic J, ℓ x ≤ ℓ v) :
    Commute u v ↔ ∀ i ∈ I, ∀ j ∈ J, Commute (s i) (s j) := by
  constructor
  · intro huv i hi j hj
    have hsi := cs.simple_mem_parabolic hi
    have hiu := cs.length_mul_add_length_of_forall_length_le hu hmaxu hsi
    have hjv := cs.length_mul_add_length_of_forall_length_le hv hmaxv (cs.simple_mem_parabolic hj)
    rw [cs.length_simple] at hiu hjv
    have hiv := cs.commute_simple_of_isLeftDescent_of_commute hIJ hu hv huv
      (cs.isLeftDescent_iff.mpr hiu)
    exact (cs.commute_simple_of_isLeftDescent_of_commute hIJ.symm hv hsi hiv.symm
      (cs.isLeftDescent_iff.mpr hjv)).symm
  · intro h
    obtain ⟨α, hα, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
    obtain ⟨β, hβ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hv
    simp only [wordProd]
    refine Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact h i (hα i hi) j (hβ j hj)

end CoxeterSystem
