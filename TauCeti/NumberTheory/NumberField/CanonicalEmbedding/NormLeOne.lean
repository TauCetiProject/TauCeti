/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
# Reflecting real coordinates preserves the fundamental cone

Membership in Mathlib's `NumberField.mixedEmbedding.fundamentalCone K` depends on a point only
through its norms at the infinite places, and so does its mixed norm. Reflecting the real
coordinates at a set of real places with `negAt` changes none of these norms, so it preserves the
fundamental cone and every unit translate of the norm-≤-one region `normLeOne K`.

## Main results

* `TauCeti.NumberField.mixedEmbedding.negAt_mem_fundamentalCone_iff`: `negAt s x` lies in the
  fundamental cone exactly when `x` does.
* `TauCeti.NumberField.mixedEmbedding.negAt_mem_unit_smul_normLeOne_iff`: the same for the
  translate `u • normLeOne K` by a unit `u`.
* `TauCeti.NumberField.mixedEmbedding.pos_of_forall_normAtPlace_lt`: any uniform upper bound on
  `normAtPlace v x` over `normLeOne K` is strictly positive.
* `TauCeti.NumberField.mixedEmbedding.exists_unit_mul_lt_norm_of_le_absNorm`: an algebraic integer
  of large absolute norm can be scaled by a unit so every complex embedding exceeds a target
  bound.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Pointwise

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

/-- Reflecting real coordinates preserves Mathlib's fundamental cone. -/
@[simp]
theorem negAt_mem_fundamentalCone_iff (s : Set {w : InfinitePlace K // w.IsReal})
    (x : mixedSpace K) : negAt s x ∈ fundamentalCone K ↔ x ∈ fundamentalCone K :=
  ⟨fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ (normAtPlace_negAt s x w).symm,
    fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h (normAtPlace_negAt s x)⟩

/-- Reflecting real coordinates preserves each unit translate `u • normLeOne K` of the
norm-≤-one region. -/
@[simp]
theorem negAt_mem_unit_smul_normLeOne_iff (s : Set {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (x : mixedSpace K) :
    negAt s x ∈ u • fundamentalCone.normLeOne K ↔ x ∈ u • fundamentalCone.normLeOne K := by
  simp only [Set.mem_smul_set_iff_inv_smul_mem, unitSMul_smul, fundamentalCone.mem_normLeOne,
    map_mul, norm_negAt]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ by simp,
    fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ by simp⟩

/-- A uniform upper bound `C` on `normAtPlace v x` over `fundamentalCone.normLeOne K` is
strictly positive. -/
theorem pos_of_forall_normAtPlace_lt {C : ℝ}
    (hC : ∀ x ∈ fundamentalCone.normLeOne K, ∀ v : InfinitePlace K, normAtPlace v x < C) :
    0 < C := by
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding K 1) (by simp)
  exact (fundamentalCone.normAtPlace_pos_of_mem hu (.mk (Classical.arbitrary (K →+* ℂ)))).trans
    (hC _ (fundamentalCone.mem_normLeOne.mpr ⟨hu, by simp [norm_eq_norm]⟩) _)

/-- Scale a nonzero algebraic integer `a : 𝓞 K` of large absolute norm by a unit `u` so that
every complex embedding of `u * a` exceeds `B` in norm, using a positive uniform bound `C` on
`fundamentalCone.normLeOne K`. -/
theorem exists_unit_mul_lt_norm_of_le_absNorm {C B : ℝ} (hC_pos : 0 < C)
    (hC : ∀ x ∈ fundamentalCone.normLeOne K, ∀ v : InfinitePlace K, normAtPlace v x < C)
    (hB : 0 < B) {a : 𝓞 K} (ha : a ≠ 0)
    (hnorm : (C * B) ^ Module.finrank ℚ K ≤ |(Algebra.norm ℤ a : ℝ)|) :
    ∃ u : (𝓞 K)ˣ, ∀ σ : K →+* ℂ, B < ‖σ ((u : 𝓞 K) * a)‖ := by
  have hCB : 0 < C * B := mul_pos hC_pos hB
  have hnorm_ne : mixedEmbedding.norm (mixedEmbedding K (a : K)⁻¹) ≠ 0 := by
    simp [mixedEmbedding.norm_eq_norm, ha]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem hnorm_ne
  have h_cone : (C * B) • u • mixedEmbedding K (a : K)⁻¹ ∈ fundamentalCone K :=
    fundamentalCone.smul_mem_of_mem hu hCB.ne'
  have h_le : mixedEmbedding.norm ((C * B) • u • mixedEmbedding K (a : K)⁻¹) ≤ 1 := by
    calc mixedEmbedding.norm ((C * B) • u • mixedEmbedding K (a : K)⁻¹)
        = |C * B| ^ Module.finrank ℚ K *
            mixedEmbedding.norm (u • mixedEmbedding K (a : K)⁻¹) := by
          rw [mixedEmbedding.norm_smul]
      _ = (C * B) ^ Module.finrank ℚ K / |(Algebra.norm ℤ a : ℝ)| := by
          rw [abs_of_pos hCB, norm_unit_smul, norm_eq_norm, Algebra.norm_inv,
            ← Algebra.coe_norm_int, div_eq_mul_inv]
          simp
      _ ≤ 1 := div_le_one_of_le₀ hnorm (abs_nonneg _)
  refine ⟨u⁻¹, fun σ ↦ ?_⟩
  have h_lt := hC _ (fundamentalCone.mem_normLeOne.mpr ⟨h_cone, h_le⟩) (.mk σ)
  have hu_mul : ((u : 𝓞 K) : K) * (a : K)⁻¹ = (((u⁻¹ : (𝓞 K)ˣ) * a : 𝓞 K) : K)⁻¹ := by
    have hu_inv : ((u⁻¹ : (𝓞 K)ˣ) : K) = ((u : 𝓞 K) : K)⁻¹ := by
      simp [RingOfIntegers.coe_eq_algebraMap]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hu_inv,
      mul_inv_rev, inv_inv, mul_comm]
  have h_val :
      normAtPlace (.mk σ) ((C * B) • u • mixedEmbedding K (a : K)⁻¹) =
        C * B * ‖σ ((u⁻¹ : (𝓞 K)ˣ) * a : 𝓞 K)‖⁻¹ := by
    rw [normAtPlace_smul, abs_of_pos hCB, unitSMul_smul, ← RingOfIntegers.coe_eq_algebraMap,
      ← map_mul, hu_mul, normAtPlace_apply, InfinitePlace.apply]
    simp
  rw [h_val] at h_lt
  have hσ_pos : 0 < ‖σ ((u⁻¹ : (𝓞 K)ˣ) * a : 𝓞 K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (Units.coe_ne_zero _)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)))
  rw [mul_assoc, mul_lt_iff_lt_one_right hC_pos, ← div_eq_mul_inv, div_lt_one hσ_pos] at h_lt
  exact h_lt

end TauCeti.NumberField.mixedEmbedding
