/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Detecting strict bounds by finitely many evaluations

For the pointwise unit ball in a finite-dimensional space of functions into an
ultrametric field, at most the dimension many evaluations detect whether a function
takes values in the open unit ball. No compactness of the domain is needed.
-/

public section

open Module

namespace Submodule

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]

/-- A finite-dimensional space of functions needs at most its dimension many
evaluations to distinguish the zero reduction of every bounded element. -/
theorem exists_finset_norm_lt_one (W : Submodule K (X → K)) [FiniteDimensional K W] :
    ∃ s : Finset X, s.card ≤ finrank K W ∧ ∀ f ∈ W, (∀ x, ‖f x‖ ≤ 1) →
      (∀ x ∈ s, ‖f x‖ < 1) → ∀ x, ‖f x‖ < 1 := by
  classical
  by_cases h : ∀ f ∈ W, (∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖f x‖ < 1
  · exact ⟨∅, Nat.zero_le _, fun f hf hb _ ↦ h f hf hb⟩
  push Not at h
  obtain ⟨f, hf, hb, a, ha⟩ := h
  have hn := (hb a).antisymm ha
  have hne : f a ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  let W' := W ⊓ LinearMap.ker (LinearMap.proj a : (X → K) →ₗ[K] K)
  have hlt : W' < W := lt_of_le_not_ge inf_le_left fun he ↦
    hne (LinearMap.mem_ker.mp (he hf).2)
  have : FiniteDimensional K W' := Submodule.finiteDimensional_of_le hlt.le
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨s, hs, htest⟩ := exists_finset_norm_lt_one W'
  refine ⟨insert a s, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  intro g hg hgb hg' x
  let c := g a / f a
  have hc : ‖c‖ < 1 := by
    unfold c
    rw [norm_div, hn, div_one]
    exact hg' a (Finset.mem_insert_self _ _)
  have hsml (y : X) : ‖(c • f) y‖ < 1 := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (hb y)).trans_lt hc
  have he : g - c • f ∈ W' := by
    refine ⟨W.sub_mem hg (W.smul_mem _ hf), LinearMap.mem_ker.mpr ?_⟩
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm
  -- Eliminate the value at the chosen point and apply the test on the kernel.
  have hr := htest (g - c • f) he
    (fun y ↦ (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le (hgb y) (hsml y).le))
    (fun y hy ↦ (IsUltrametricDist.norm_sub_le_max _ _).trans_lt
      (max_lt (hg' y (Finset.mem_insert_of_mem hy)) (hsml y))) x
  exact sub_add_cancel (g x) ((c • f) x) ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hr (hsml x))
termination_by finrank K W

end Submodule
