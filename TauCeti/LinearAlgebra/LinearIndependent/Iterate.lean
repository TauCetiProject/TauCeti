/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Independent initial segments of an orbit

A linearly dependent orbit of a nonzero vector under a map `F : V → V` has a longest
independent initial segment. This segment spans the next iterate. Finite dimensionality
of `V` guarantees the required dependence. No linearity of `F` is assumed.

If `F` is semilinear and some iterate multiplies the vector by a nonzero scalar, then every shift of
this segment along the orbit is independent as well, and its span is stable under `F`.

## Main results

* `Function.exists_linearIndependent_iterate_mem_span_of_not_linearIndependent`: extract
  the independent initial segment from a dependent orbit.
* `Function.exists_linearIndependent_iterate_mem_span`: some initial segment `v, …, Fⁿ v` of the
  orbit is linearly independent and spans `Fⁿ⁺¹ v`.
* `LinearMap.exists_linearIndependent_iterate_add`: for a semilinear `φ` with `φˢ x = c • x` and
  `c ≠ 0`, all shifts `φʲ x, …, φʲ⁺ⁿ x` of an initial segment are linearly independent with
  `φ`-stable span.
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

/-- **Shifts of a cyclic basis.** Let `φ` be a semilinear endomorphism of a finite-dimensional space
with `φ ^ s x = c • x` for a nonzero vector `x`, a nonzero scalar `c` and `s > 0`. Then for some `n`
all the families `φʲ x, …, φʲ⁺ⁿ x` are linearly independent and have `φ`-stable span. -/
theorem LinearMap.exists_linearIndependent_iterate_add {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {σ : K →+* K} (φ : V →ₛₗ[σ] V) {s : ℕ}
    (hs : 0 < s) {c : K} (hc : c ≠ 0) {x : V} (hx : x ≠ 0) (hφ : φ^[s] x = c • x) :
    ∃ n : ℕ, ∀ j : ℕ, LinearIndependent K (fun t : Fin (n + 1) ↦ φ^[t + j] x) ∧
      ∀ y ∈ span K (Set.range fun t : Fin (n + 1) ↦ φ^[t + j] x),
        φ y ∈ span K (Set.range fun t : Fin (n + 1) ↦ φ^[t + j] x) := by
  obtain ⟨n, hli, hmem⟩ := exists_linearIndependent_iterate_mem_span (K := K) φ hx
  refine ⟨n, fun j ↦ ?_⟩
  let W := span K (Set.range fun t : Fin (n + 1) ↦ φ^[t + j] x)
  have hW : W ≤ W.comap φ := span_le.2 <| by
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, mem_comap, ← iterate_succ_apply' φ]
    rcases (Nat.lt_succ_iff.1 t.isLt).lt_or_eq with ht | ht
    · exact subset_span ⟨⟨t + 1, by omega⟩, by simp only [add_right_comm]⟩
    · -- `φⁿ⁺¹⁺ʲ x` is the image under `φʲ` of a combination of `x, …, φⁿ x`.
      let φj := φ.semilinearIterate (τ := σ ^ j) (RingHom.coe_pow σ j).symm
      have hspan : span K (Set.range fun i : Fin (n + 1) ↦ φ^[i] x) ≤ W.comap φj :=
        span_le.2 <| by
          rintro _ ⟨t, rfl⟩
          exact subset_span ⟨t, by simp [φj, ← iterate_add_apply, add_comm]⟩
      have := hspan hmem
      rwa [mem_comap, LinearMap.semilinearIterate_apply, ← iterate_add_apply, add_comm,
        add_right_comm, ← ht] at this
  refine ⟨?_, hW⟩
  have hσ (m : ℕ) {a : K} (ha : a ≠ 0) : σ^[m] a ≠ 0 := by
    rw [← RingHom.coe_pow]
    exact (map_ne_zero _).2 ha
  have hmul (m : ℕ) : ∃ a : K, a ≠ 0 ∧ φ^[s * m] x = a • x := by
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha, h⟩ := ih
      refine ⟨σ^[s * m] c * a, mul_ne_zero (hσ _ hc) ha, ?_⟩
      rw [Nat.mul_succ, iterate_add_apply, hφ, TauCeti.iterate_map_smulₛₗ, h, mul_smul]
  -- Going round `j` more periods, the span contains `x, …, φⁿ x`.
  have hle : span K (Set.range fun t : Fin (n + 1) ↦ φ^[t] x) ≤ W := by
    refine span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    have hj : φ^[j] x ∈ W := subset_span ⟨0, by simp⟩
    have hmaps : Set.MapsTo φ W W := fun _ hy ↦ hW hy
    have := hmaps.iterate (t + (s * j - j)) hj
    obtain ⟨a, ha, h⟩ := hmul j
    rw [← iterate_add_apply, add_assoc, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hs),
      iterate_add_apply, h, TauCeti.iterate_map_smulₛₗ] at this
    exact (W.smul_mem_iff (hσ _ ha)).1 this
  rw [linearIndependent_iff_card_le_finrank_span]
  exact (linearIndependent_iff_card_le_finrank_span.1 hli).trans (finrank_mono hle)
