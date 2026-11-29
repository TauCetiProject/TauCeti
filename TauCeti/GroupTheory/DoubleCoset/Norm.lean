/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Norm bounds for weighted class sums

A uniform bound on the values of a function bounds its stabiliser-weighted class sum by the
mass of the class set times that bound. Since each stabiliser has reciprocal order at most one,
the number of double cosets gives a coarser bound. Infinite stabilisers contribute zero, so no
finiteness assumption on stabilisers is needed. Only the class set must be finite.

These estimates apply in particular to algebraic modular forms and to their values after a
field embedding: use `TauCeti.map_doubleCosetClassSum` to move an additive map through the sum
before estimating the norm. Bounds at the chosen representatives suffice; invariance of the
function is not required for the estimates themselves.

The cardinality bound is the archimedean class-sum estimate of [ShortProof],
`New.sqrt_weylNormSq_classSum_le` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
The proof here uses the triangle inequality directly and also gives the sharper mass bound.
-/

public section

open MulAction

namespace TauCeti

variable {G W : Type*} [Group G] [SeminormedAddCommGroup W] [NormedSpace ℚ W]
  {Γ K : Subgroup G} [Finite (DoubleCoset.Quotient (Γ : Set G) K)]

/-- A uniform bound at representatives bounds the weighted class sum by the mass of the
class set times that bound. Infinite stabilisers are allowed and have weight zero. -/
theorem norm_doubleCosetClassSum_le_mass_mul {f : G → W} {B : ℝ}
    (hf : ∀ q : DoubleCoset.Quotient (Γ : Set G) K, ‖f q.out‖ ≤ B) :
    ‖doubleCosetClassSum Γ K f‖ ≤ (orbitMass K (G ⧸ Γ) : ℝ) * B := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq',
    doubleCosetClassSum_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hf q) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- A uniform bound at representatives bounds the weighted class sum by the number of double
cosets times that bound. No finiteness assumption on the stabilisers is needed. -/
theorem norm_doubleCosetClassSum_le_natCard_mul {f : G → W} {B : ℝ}
    (hf : ∀ q : DoubleCoset.Quotient (Γ : Set G) K, ‖f q.out‖ ≤ B) :
    ‖doubleCosetClassSum Γ K f‖ ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * B := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf (DoubleCoset.mk Γ K 1))
  refine (norm_doubleCosetClassSum_le_mass_mul hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ hB
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq',
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    ∑ q : DoubleCoset.Quotient (Γ : Set G) K,
        (Nat.card (mackeySubgroup q.out K Γ) : ℝ)⁻¹ ≤ ∑ _q :
          DoubleCoset.Quotient (Γ : Set G) K, (1 : ℝ) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases h : Nat.card (mackeySubgroup q.out K Γ) = 0
      · simp only [h, Nat.cast_zero, inv_zero, zero_le_one]
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    _ = _ := by simp

end TauCeti
