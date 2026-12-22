/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Nilradical

/-!
# Nilpotent ideals of a subalgebra and the Killing form

Let `P` be a subalgebra of a Lie algebra `L` containing a submodule `N` whose orthogonal complement
for the Killing form of `L` lies in `P`. This file proves that every nilpotent ideal `I` of `P` is
orthogonal to `P` for the Killing form of `L`
(`LieSubalgebra.killingForm_eq_zero_of_mem_isNilpotent_ideal`).

The model is a parabolic subalgebra `P` of a semisimple Lie algebra, with `N = P^⊥` its nilradical:
there the statement says that every nilpotent ideal of `P` lies in `P^⊥`. The proof uses no root
decomposition. For `x ∈ I` and `y ∈ P`, the operators `ad x ∘ ad y` and `ad y ∘ ad x` map `P` down
the lower central series of `I`, so a power `k` of each kills `P`. By invariance,
`B((ad x ∘ ad y)^k v, n) = B(v, (ad y ∘ ad x)^k n) = 0` for all `v ∈ L` and `n ∈ N`, so
`(ad x ∘ ad y)^k` maps `L` into `P`. Hence `ad x ∘ ad y` is nilpotent on `L`, and its trace
`B(x, y)` vanishes.
-/

public section

open LieAlgebra Module

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {P : LieSubalgebra R L}

/-- For a nilpotent ideal `I` of a subalgebra `P`, `x ∈ I` and `y ∈ P`, a common power of
`ad x ∘ ad y` and `ad y ∘ ad x` kills `P`. -/
private theorem exists_pow_ad_mul_ad_apply_eq_zero (I : LieIdeal R P) [LieRing.IsNilpotent I]
    {x y : P} (hx : x ∈ I) : ∃ k : ℕ, ∀ z ∈ P,
      ((ad R L x * ad R L y) ^ k) z = 0 ∧ ((ad R L y * ad R L x) ^ k) z = 0 := by
  obtain ⟨k, hk⟩ := I.isNilpotent_iff_exists_lcs_eq_bot.mp ‹_›
  have key (i : ℕ) (z : P) :
      (∃ w ∈ I.lcs P i, ((ad R L x * ad R L y) ^ i) z = (w : L)) ∧
        ∃ w ∈ I.lcs P i, ((ad R L y * ad R L x) ^ i) z = (w : L) := by
    induction i with
    | zero => exact ⟨⟨z, by simp, by simp⟩, ⟨z, by simp, by simp⟩⟩
    | succ i ih =>
      obtain ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩ := ih
      refine ⟨⟨⁅x, ⁅y, w⁆⁆, ?_, ?_⟩, ⟨⁅y, ⁅x, w'⁆⁆, ?_, ?_⟩⟩
      · rw [LieIdeal.lcs_succ]
        exact LieSubmodule.lie_mem_lie hx (LieSubmodule.lie_mem _ hw)
      · rw [pow_succ', mul_apply_eq_comp, h]
        simp
      · rw [LieIdeal.lcs_succ]
        exact LieSubmodule.lie_mem _ (LieSubmodule.lie_mem_lie hx hw')
      · rw [pow_succ', mul_apply_eq_comp, h']
        simp
  refine ⟨k, fun z hz ↦ ?_⟩
  obtain ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩ := key k ⟨z, hz⟩
  rw [hk, LieSubmodule.mem_bot] at hw hw'
  exact ⟨by simpa [hw] using h, by simpa [hw'] using h'⟩

/-- **Nilpotent ideals of a subalgebra are orthogonal to it.** Let `P` be a subalgebra of `L`
containing a submodule `N` whose orthogonal complement for the Killing form of `L` lies in `P`. Then
every nilpotent ideal of `P` is orthogonal to `P` for the Killing form of `L`. -/
theorem killingForm_eq_zero_of_mem_isNilpotent_ideal [IsReduced R] {N : Submodule R L}
    (hN : N ≤ P.toSubmodule) (hP : ∀ v : L, (∀ n ∈ N, killingForm R L v n = 0) → v ∈ P)
    (I : LieIdeal R P) [LieRing.IsNilpotent I] {x y : P} (hx : x ∈ I) :
    killingForm R L x y = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_ad_mul_ad_apply_eq_zero I (y := y) hx
  -- The Killing form adjoint of `ad x ∘ ad y` is `ad y ∘ ad x`.
  have hadj (i : ℕ) (v w : L) : killingForm R L (((ad R L x * ad R L y) ^ i) v) w =
      killingForm R L v (((ad R L y * ad R L x) ^ i) w) := by
    induction i generalizing v w with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      simp only [mul_apply_eq_comp, ad_apply]
      rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_apply_lie_apply', neg_neg]
  have hnil : IsNilpotent (ad R L x * ad R L y) := by
    refine ⟨k + k, LinearMap.ext fun v ↦ ?_⟩
    rw [pow_add, mul_apply_eq_comp, LinearMap.zero_apply]
    exact (hk _ (hP _ fun n hn ↦ by rw [hadj, (hk n (hN hn)).2, map_zero])).1
  rw [killingForm_apply_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

end LieSubalgebra
