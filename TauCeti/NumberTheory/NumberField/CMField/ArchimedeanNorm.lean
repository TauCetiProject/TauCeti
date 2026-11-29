/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.Analysis.Complex.Norm
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Archimedean norms from a rational conjugate product

An element of a CM field whose product with its complex conjugate is rational has the same
squared absolute value at every embedding. For a monomial in its conjugates, only the sum
of the exponents matters for the squared absolute value. This computes the size of a
normalizing scalar built from different powers at different places, even after applying
an arbitrary field automorphism of `ℂ` to the scalar.

The applications to the auxiliary and branching normalizations are
`New.Data.norm_map_star_piMBar_sq` and the level-prime factor in
`New.Data.weylNormSq_restrictToY_le`, in `New/UpperBound/Size/Estimates.lean` and
`New/UpperBound/Divisibility/ChainValuation.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open NumberField NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The squared absolute value at any complex embedding equals the rational conjugate product. -/
theorem RingHom.norm_sq_eq_of_mul_complexConj (φ : E →+* ℂ) {z : E} {q : ℚ}
    (hz : z * complexConj E z = (q : E)) : ‖φ z‖ ^ 2 = (q : ℝ) := by
  have h := congrArg φ hz
  rw [map_mul, complexEmbedding_complexConj, Complex.mul_conj, map_ratCast] at h
  simpa only [Complex.ofReal_re, Complex.ratCast_re, Complex.normSq_eq_norm_sq] using
    congrArg Complex.re h

/-- In a monomial in the complex images of a nonzero element with rational conjugate
product `q`, the squared norm is `q` to the sum of the exponents. The formula holds after
any automorphism of `ℂ`; the automorphism need not be continuous or isometric. -/
theorem RingEquiv.norm_map_prod_zpow_embedding_sq_eq_of_mul_complexConj (σ : ℂ ≃+* ℂ)
    {ι : Type*} (s : Finset ι) (φ : ι → E →+* ℂ) (n : ι → ℤ) {z : E} (hz : z ≠ 0) {q : ℚ}
    (hq : z * complexConj E z = (q : E)) :
    ‖σ (∏ i ∈ s, φ i z ^ n i)‖ ^ 2 = (q : ℝ) ^ (∑ i ∈ s, n i) := by
  have hq₀ : (q : ℝ) ≠ 0 := by
    intro h
    have hq' : q = 0 := by exact_mod_cast h
    rw [hq', Rat.cast_zero] at hq
    exact (mul_ne_zero hz ((map_ne_zero (complexConj E)).mpr hz)) hq
  simp only [map_prod, map_zpow₀, Complex.norm_prod, norm_zpow, ← Finset.prod_pow]
  calc
    _ = ∏ i ∈ s, (q : ℝ) ^ n i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast, zpow_comm, zpow_natCast]
      exact congrArg (· ^ n i) ((σ.toRingHom.comp (φ i)).norm_sq_eq_of_mul_complexConj hq)
    _ = _ := Finset.prod_zpow_eq_zpow_sum_of_isUnit s hq₀.isUnit n
