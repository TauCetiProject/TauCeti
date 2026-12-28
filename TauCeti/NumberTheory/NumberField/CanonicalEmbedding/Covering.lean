/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.Covering

/-!
# Covering the mixed space by a lattice

Let `L` be a discrete `ℤ`-submodule of the mixed space of a number field `K`, with the Euclidean
pairing `mixedInner` and the dual `mixedDual K L`. If every nonzero vector of the dual has squared
length at least `σ > 0`, every point of the mixed space lies within squared Euclidean distance
`[K : ℚ] ^ 2 / σ` of `L`
(`TauCeti.NumberField.mixedEmbedding.exists_mem_mixedInner_sub_le_of_forall_mixedDual`). This is
Regev's covering bound (`Submodule.exists_mem_norm_sub_le_finrank_div_of_le_norm_dual`) read
through Mathlib's Euclidean model `NumberField.mixedEmbedding.euclidean.mixedSpace` of the mixed
space. It bounds the covering radius of the lattices of the mixed space attached to adelic balls,
whose duals are scaled trace duals of fractional ideals.

## References

* O. Regev, *Transference theorems*, Lecture 11 of *Lattices in Computer Science* (2004),
  Theorem 4.
-/

public section

open Module NumberField NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- **Covering the mixed space by a lattice whose dual has no short vectors.** Let `L` be a
discrete `ℤ`-submodule of the mixed space and `σ > 0`. If every nonzero vector of the Euclidean dual
of `L` has squared length at least `σ`, every point of the mixed space lies within squared
Euclidean distance `[K : ℚ] ^ 2 / σ` of `L`. This is Regev's covering bound
(`Submodule.exists_mem_norm_sub_le_finrank_div_of_le_norm_dual`) read through Mathlib's Euclidean
model of the mixed space. -/
theorem exists_mem_mixedInner_sub_le_of_forall_mixedDual (L : Submodule ℤ (mixedSpace K))
    [DiscreteTopology L] {σ : ℝ} (hσ : 0 < σ)
    (hdual : ∀ y ∈ mixedDual K L, y ≠ 0 → σ ≤ mixedInner K y y) (x : mixedSpace K) :
    ∃ ℓ ∈ L, mixedInner K (x - ℓ) (x - ℓ) ≤ (finrank ℚ K : ℝ) ^ 2 / σ := by
  set e := euclidean.toMixed K
  -- the dual of `L` read in the Euclidean model has no nonzero vector shorter than `√σ`
  have hdual' (y : euclidean.mixedSpace K)
      (hy : y ∈ ZLattice.dual (ZLattice.comap ℝ L e.toLinearMap)) (hy0 : y ≠ 0) : √σ ≤ ‖y‖ := by
    rw [← comap_mixedDual, ZLattice.mem_comap] at hy
    have h := hdual _ hy (by simpa [e] using hy0)
    rw [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, mixedInner_toMixed,
      real_inner_self_eq_norm_sq] at h
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg y, h⟩
  obtain ⟨z, hz, hxz⟩ :=
    (ZLattice.comap ℝ L e.toLinearMap).exists_mem_norm_sub_le_finrank_div_of_le_norm_dual
      (Real.sqrt_pos.mpr hσ) hdual' (e.symm x)
  refine ⟨e z, by simpa using hz, ?_⟩
  have hsub : x - e z = e (e.symm x - z) := by simp
  rw [hsub, mixedInner_toMixed, real_inner_self_eq_norm_sq, ← euclidean.finrank K,
    ← Real.sq_sqrt hσ.le, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hxz 2

end TauCeti.NumberField.mixedEmbedding
