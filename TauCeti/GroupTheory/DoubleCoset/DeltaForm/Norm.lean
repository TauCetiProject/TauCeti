/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Group.Seminorm
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm

/-!
# Gauge bounds for delta forms

A delta form is a sum of transports of a single coefficient. The usual triangle inequality
charges one copy of its size per element of the stabilizer. A nonarchimedean gauge charges
only the largest term, so there is no stabilizer factor in the local bound. The seminorm may
vary with the evaluation point, as happens when measuring coefficients in local frames.

These estimates follow the argument for `New.Rows.weylGauge_deltaForm_le` and
`New.Rows.weylNormSq_deltaForm_le` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(Apache 2.0, Copyright 2026 Anthropic, PBC). This file ports TauCetiProject/TauCeti#49227 by
sqrt-of-2.

## Main results

* `TauCeti.seminorm_deltaForm_le_natCard_mul`: a delta form is at most the stabilizer order times
  the size of its coefficient, for pointwise seminorms nonincreasing under the transports.
* `TauCeti.seminorm_deltaForm_le_of_isNonarchimedean`: for nonarchimedean seminorms, the bound
  holds with no stabilizer factor.
-/

public section

namespace TauCeti

variable {G M W F : Type*} [Group G] {Γ K : Subgroup G} [Monoid M]
  [AddCommGroup W] [SMul M W] [SMul Γ W] [FunLike F W ℝ] [AddGroupSeminormClass F W ℝ]

omit [AddCommGroup W] [AddGroupSeminormClass F W ℝ] in
/-- The seminorm of each summand is controlled by that of the vector at the base point. -/
private theorem deltaForm_summand_le (χ : K →* M) (p : G → F) {x y : G} {v : W}
    (h : ∀ (γ : Γ) (k : K), p ((γ : G) * x * k) (χ k • γ • v) ≤ p x v)
    (γ : {γ : Γ // x⁻¹ * γ * y ∈ K}) :
    p y (χ ⟨_, γ.property⟩ • (γ : Γ)⁻¹ • v) ≤ p x v := by
  simpa [mul_assoc] using h (γ : Γ)⁻¹ ⟨_, γ.property⟩

/-- The size of a delta form at any point is at most the order of the stabilizer of its base
point times the size of its defining coefficient. The pointwise seminorms need only be
nonincreasing under the transports of that coefficient. -/
theorem seminorm_deltaForm_le_natCard_mul (χ : K →* M) (p : G → F) (x : G) (v : W)
    [Finite (mackeySubgroup x K Γ)]
    (h : ∀ (γ : Γ) (k : K), p ((γ : G) * x * k) (χ k • γ • v) ≤ p x v) (y : G) :
    p y (deltaForm Γ χ x v y) ≤ Nat.card (mackeySubgroup x K Γ) * p x v := by
  by_cases heq : DoubleCoset.mk Γ K y = DoubleCoset.mk Γ K x
  · have := finite_inv_mul_mul_mem (s := x) (H := K) (K := Γ) y
    let := Fintype.ofFinite {γ : Γ // x⁻¹ * γ * y ∈ K}
    rw [deltaForm_def, finsum_eq_sum_of_fintype]
    refine (Finset.map_sum_le_sum (p y) _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun γ _ ↦ deltaForm_summand_le χ p h γ).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_inv_mul_mul_mem heq.symm]
  · rw [deltaForm_eq_zero_of_mk_ne χ v heq, map_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (apply_nonneg (p x) v)

/-- If the pointwise seminorms are nonincreasing under the transports of the coefficient, a
nonarchimedean gauge of a delta form is at most the gauge of its defining coefficient, with no
stabilizer-order factor. The pointwise seminorm can vary with the evaluation point,
and only the seminorm at the evaluation point `y` need be nonarchimedean. No finiteness
assumption is needed: if the sum has infinitely many nonzero terms, the delta form is zero by
the convention for `finsum`. -/
theorem seminorm_deltaForm_le_of_isNonarchimedean (χ : K →* M) (p : G → F) (x : G) (v : W)
    (h : ∀ (γ : Γ) (k : K), p ((γ : G) * x * k) (χ k • γ • v) ≤ p x v) (y : G)
    (hp : IsNonarchimedean (p y)) : p y (deltaForm Γ χ x v y) ≤ p x v := by
  rw [deltaForm_def]
  let f (γ : {γ : Γ // x⁻¹ * γ * y ∈ K}) : W := χ ⟨_, γ.property⟩ • (γ : Γ)⁻¹ • v
  by_cases hs : (Function.support f).Finite
  · rw [finsum_eq_sum _ hs]
    rcases hs.toFinset.eq_empty_or_nonempty with he | he
    · simp [he, apply_nonneg]
    · obtain ⟨γ, _, hγ⟩ := hp.finset_image_add_of_nonempty f he
      exact hγ.trans (deltaForm_summand_le χ p h γ)
  · rw [finsum_of_infinite_support hs, map_zero]
    exact apply_nonneg (p x) v

end TauCeti
