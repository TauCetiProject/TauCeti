/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independent initial segments of an orbit

A linearly dependent orbit of a nonzero vector under a map `F : V → V` has a longest
independent initial segment. This segment spans the next iterate. Finite dimensionality
of `V` guarantees the required dependence. For these results no linearity of `F` is assumed.

For a linear endomorphism `f` with `f ^ m v = 0` and `f ^ (m - 1) v ≠ 0`, the segment
`v, …, f ^ (m - 1) v` is linearly independent.

## Main results

* `Function.exists_linearIndependent_iterate_mem_span_of_not_linearIndependent`: extract
  the independent initial segment from a dependent orbit.
* `Function.exists_linearIndependent_iterate_mem_span`: some initial segment `v, …, Fⁿ v` of the
  orbit is linearly independent and spans `Fⁿ⁺¹ v`.
* `Module.End.linearIndependent_pow_apply_of_pow_apply_eq_zero`: if `f ^ m v = 0` and
  `f ^ (m - 1) v ≠ 0`, then `v, …, f ^ (m - 1) v` are linearly independent.
-/

public section

open Function Submodule Module

namespace Function

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A dependent orbit starting at a nonzero vector has a longest independent initial
segment, which spans the next iterate. -/
theorem exists_linearIndependent_iterate_mem_span_of_not_linearIndependent (F : V → V) {v : V}
    (hv : v ≠ 0) (hdep : ¬ LinearIndependent K (fun i : ℕ ↦ F^[i] v)) :
    ∃ n, LinearIndependent K (fun i : Fin (n + 1) ↦ F^[i] v) ∧
      F^[n + 1] v ∈ span K (Set.range fun i : Fin (n + 1) ↦ F^[i] v) := by
  classical
  have key (m : ℕ) (h : ∀ j < m, F^[j] v ∉ span K (Set.range fun i : Fin j ↦ F^[i] v)) :
      LinearIndependent K (fun i : Fin m ↦ F^[i] v) := by
    induction m with
    | zero => exact linearIndependent_empty_type
    | succ m ih =>
      have hsnoc : (fun i : Fin (m + 1) ↦ F^[i] v) =
          Fin.snoc (fun i : Fin m ↦ F^[i] v) (F^[m] v) := by
        funext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
      rw [hsnoc, linearIndependent_finSnoc]
      exact ⟨ih fun j hj ↦ h j (by omega), h m (by omega)⟩
  have hex : ∃ m, F^[m] v ∈ span K (Set.range fun i : Fin m ↦ F^[i] v) := by
    by_contra! h
    apply hdep
    refine linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦ ?_
    let e : s → Fin (s.sup id + 1) :=
      fun i ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    exact (key _ fun j _ ↦ h j).comp e fun _ _ he ↦ Subtype.ext (congrArg Fin.val he)
  obtain ⟨m, hm, hmin⟩ : ∃ m, F^[m] v ∈ span K (Set.range fun i : Fin m ↦ F^[i] v) ∧
      ∀ j < m, F^[j] v ∉ span K (Set.range fun i : Fin j ↦ F^[i] v) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  obtain _ | n := m
  · simp [hv] at hm
  · exact ⟨n, key _ hmin, hm⟩

/-- For a map `F` and a nonzero vector `v` of a finite-dimensional space, some initial segment
`v, F v, …, Fⁿ v` of the orbit is linearly independent and spans `Fⁿ⁺¹ v`. -/
theorem exists_linearIndependent_iterate_mem_span [FiniteDimensional K V] (F : V → V) {v : V}
    (hv : v ≠ 0) :
    ∃ n, LinearIndependent K (fun i : Fin (n + 1) ↦ F^[i] v) ∧
      F^[n + 1] v ∈ span K (Set.range fun i : Fin (n + 1) ↦ F^[i] v) := by
  exact exists_linearIndependent_iterate_mem_span_of_not_linearIndependent F hv
    (Module.Finite.not_linearIndependent_of_infinite _)

end Function

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Iterates of a nilpotent vector.** If `f ^ m` kills `v` but `f ^ (m - 1)` does not, then
`v, f v, …, f ^ (m - 1) v` are linearly independent. -/
theorem linearIndependent_pow_apply_of_pow_apply_eq_zero {f : Module.End K V} {v : V} {m : ℕ}
    (hm : (f ^ m) v = 0) (hne : (f ^ (m - 1)) v ≠ 0) :
    LinearIndependent K fun i : Fin m ↦ (f ^ (i : ℕ)) v := by
  classical
  -- Applying `f ^ (m - 1 - i)` to a relation whose first nonzero coefficient is at `i` leaves that
  -- coefficient times `f ^ (m - 1) v`.
  rw [Fintype.linearIndependent_iff]
  by_contra! h
  obtain ⟨c, hc, hc0⟩ := h
  -- The first index with a nonzero coefficient.
  have hs : (Finset.univ.filter fun i ↦ c i ≠ 0).Nonempty :=
    let ⟨i, hi⟩ := hc0; ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i ↦ c i ≠ 0).min' hs
  have hi₀ : c i₀ ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hs)).2
  have hlt {i : Fin m} (hi : i < i₀) : c i = 0 := by
    by_contra h
    exact (Finset.min'_le _ i (by simpa using h)).not_gt hi
  have key := congrArg (f ^ (m - 1 - i₀)) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i₀] at key
  · rw [map_smul, ← mul_apply_eq_comp, ← pow_add, show m - 1 - i₀ + i₀ = m - 1 by omega] at key
    exact hne ((smul_eq_zero.1 key).resolve_left hi₀)
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [hlt hi, zero_smul, map_zero]
    · rw [map_smul, ← mul_apply_eq_comp, ← pow_add, pow_map_zero_of_le (by omega) hm, smul_zero]
  · simp

end Module.End
