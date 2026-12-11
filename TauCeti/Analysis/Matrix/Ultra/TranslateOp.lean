/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.LinearAlgebra.Matrix.TranslateOp

import TauCeti.Analysis.Matrix.Ultra.Mul

/-!
# Ultrametric contraction of matrix-weighted translation operators

Over an ultrametric seminormed commutative ring `k`, the operator
`TauCeti.matrixTranslateOp s tr A` multiplies uniform bounds by at most the largest norm of an
entry of the matrices `A u`, `u ∈ s`, since the ultrametric inequality removes the factors coming
from the number of terms. Over an ultrametric normed field, rescaling by the inverse of an entry
of largest norm (or of `1`, if larger) gives a contraction for the uniform norm. The scalar can
be taken to be `-1` when every `A u` with `u ∈ s` is the identity.

## Main results

* `TauCeti.norm_matrixTranslateOp_apply_le`: if the entries of the `A u`, `u ∈ s`, have norm
  at most `c`, the operator multiplies uniform bounds by at most `c`.
* `TauCeti.exists_ultrametric_contraction_matrixTranslateOp`: there is `a ≠ 0`, equal to `-1`
  when `A u = 1` for every `u ∈ s`, such that `a • matrixTranslateOp s tr A` does not increase
  uniform bounds.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.GaloisRep.exists_padicModel_hecke_contraction` in
`src/Lib/GaloisRep/WeightCongruence.lean`.
Ports the approach of @weiwensangsang,
[Tau Ceti PR #54323](https://github.com/TauCetiProject/TauCeti/pull/54323).
-/

public section

namespace TauCeti

open Matrix Finset

variable {k G ι α : Type*} [Fintype ι]

/-- **Ultrametric bound.** Over an ultrametric seminormed commutative ring, if every entry of every
`A u` with `u ∈ s` has norm at most `c`, then `matrixTranslateOp s tr A` multiplies uniform bounds
by at most `c`. -/
theorem norm_matrixTranslateOp_apply_le [SeminormedCommRing k] [IsUltrametricDist k]
    (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ u ∈ s, ∀ i b, ‖A u i b‖ ≤ c) {φ : G × ι → k} {r : ℝ} (hφ : ∀ z, ‖φ z‖ ≤ r)
    (z : G × ι) : ‖matrixTranslateOp s tr A φ z‖ ≤ c * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hφ z)
  rw [matrixTranslateOp_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u hu ↦ ?_
  rw [← mulVec_apply_eq_sum]
  refine (norm_le_pi_norm _ _).trans <| (norm_mulVec_le_of_norm_le hc (hA u hu) _).trans ?_
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hr).2 fun b ↦ hφ _) hc

/-- **Ultrametric contraction normalization.** Over an ultrametric normed field, there is a
scalar `a ≠ 0`, equal to `-1` when every `A u` with `u ∈ s` is the identity, such that
`a • matrixTranslateOp s tr A` maps functions bounded by `r` to functions bounded by `r`. -/
theorem exists_ultrametric_contraction_matrixTranslateOp [NormedField k] [IsUltrametricDist k]
    [DecidableEq ι] (s : Finset α) (tr : α → G → G)
    (A : α → Matrix ι ι k) :
    ∃ a : k, a ≠ 0 ∧ ((∀ u ∈ s, A u = 1) → a = -1) ∧
      ∀ (φ : G × ι → k) (r : ℝ), (∀ z, ‖φ z‖ ≤ r) →
        ∀ z, ‖(a • matrixTranslateOp s tr A) φ z‖ ≤ r := by
  classical
  obtain ⟨y, hy, hmax⟩ := (insert 1 ((s ×ˢ univ ×ˢ univ).image fun p : α × ι × ι ↦
    A p.1 p.2.1 p.2.2)).exists_max_image norm ⟨1, mem_insert_self _ _⟩
  have hpos : 0 < ‖y‖ := one_pos.trans_le (by simpa using hmax 1 (mem_insert_self _ _))
  have hA (u : α) (hu : u ∈ s) (i b : ι) : ‖A u i b‖ ≤ ‖y‖ :=
    hmax _ (mem_insert_of_mem (mem_image_of_mem _
      (mk_mem_product hu (mk_mem_product (mem_univ i) (mem_univ b)))))
  refine ⟨-y⁻¹, neg_ne_zero.2 (inv_ne_zero (norm_pos_iff.1 hpos)), fun h1 ↦ ?_,
    fun φ r hφ z ↦ ?_⟩
  · obtain rfl | ⟨⟨u, i, b⟩, hp, rfl⟩ := by simpa only [mem_insert, mem_image] using hy
    · simp
    · dsimp only at hpos ⊢
      rw [h1 u (mem_product.1 hp).1] at hpos ⊢
      obtain rfl | hib := eq_or_ne i b
      · simp
      · simp [one_apply_ne hib] at hpos
  · rw [LinearMap.smul_apply, Pi.smul_apply, norm_smul, norm_neg, norm_inv, inv_mul_le_iff₀ hpos]
    exact norm_matrixTranslateOp_apply_le s tr A hpos.le hA hφ z

end TauCeti
