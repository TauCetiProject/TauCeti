/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Instances.Rat
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.Analysis.Normed.Field.NatCast

/-!
# Complete archimedean normed fields

A normed field, or more generally a normed division ring, `K` with `1 < ‖2‖` is *archimedean*.
Its characteristic is zero (`NormedField.charZero_of_one_lt_norm_two`), and by Ostrowski's theorem
the norm restricts on `ℚ` to a power of the usual absolute value: with `α = log₂ ‖2‖`, which lies
in `(0, 1]`, every rational `q` has `‖(q : K)‖ = |q| ^ α` (`NormedField.norm_ratCast_eq_rpow`).

If `K` is a complete normed field, this is the whole story (Ostrowski's second theorem): `K` is
isomorphic to `ℝ` or to `ℂ` by a ring isomorphism `e` with `‖x‖ = ‖e x‖ ^ α` for every `x`
(`NormedField.exists_ringEquiv_real_or_complex_norm_eq_rpow`), and `α` is the only exponent in
`(0, 1]` for which such an isomorphism exists
(`NormedField.existsUnique_rpow_ringEquiv_real_or_complex`). In the norm-sensitive setting of
Banach rings this is the classification of the archimedean complete absolute-valued fields: the
completed residue field of a point of a Berkovich spectrum with `1 < |2|` is `ℝ` or `ℂ` with a
power of the usual absolute value.

The proof extends the inclusion of `ℚ` by continuity to a ring homomorphism `ℝ →+* K` with
`‖r‖ = |r| ^ α` (`NormedField.exists_ringHom_real_norm_eq_rpow`). The power `x ↦ ‖x‖ ^ α⁻¹` is
again an absolute value, since it is at most the usual absolute value on the natural numbers
(`AbsoluteValue.rpow_add_le_of_forall_natCast`), and for it the homomorphism `ℝ →+* K` preserves
norms, so the isometric real Gelfand–Mazur theorem (`RingHom.exists_ringEquiv_real_or_complex`)
applies.

Completeness is needed: `ℚ` with its usual absolute value has `‖2‖ = 2` and is neither `ℝ` nor `ℂ`.

## Main results

* `NormedField.norm_ratCast_eq_rpow`: `‖(q : K)‖ = |q| ^ log₂ ‖2‖` when `1 < ‖2‖`.
* `NormedField.exists_ringHom_real_norm_eq_rpow`: a complete normed division ring with
  `1 < ‖2‖` contains `ℝ`, with norm `|r| ^ log₂ ‖2‖`.
* `NormedField.exists_ringEquiv_real_or_complex_norm_eq_rpow`: a complete normed field with
  `1 < ‖2‖` is `ℝ` or `ℂ` with the norm `‖·‖ ^ log₂ ‖2‖`.
* `NormedField.existsUnique_rpow_ringEquiv_real_or_complex`: the exponent is unique.

## References

* A. Ostrowski, *Über einige Lösungen der Funktionalgleichung φ(x)·φ(y) = φ(xy)*, Acta Math. 41
  (1916), 271–284.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, Theorem 4.2.
* P. Scholze, *Berkovich motives*, preprint, 2024, Theorem 2.12,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
-/

public section

namespace NormedField

section DivisionRing

variable {K : Type*} [NormedDivisionRing K]

/-- A normed division ring with `1 < ‖2‖` has characteristic zero. -/
theorem charZero_of_one_lt_norm_two (h : 1 < ‖(2 : K)‖) : CharZero K :=
  charZero_of_norm_natCast_ne_one (n := 2) (by simpa using h.ne')
    (by simpa using norm_ne_zero_iff.mp (one_pos.trans h).ne')

/-- In a normed division ring with `1 < ‖2‖`, the norm of a rational number `q` is
`|q| ^ log₂ ‖2‖`. -/
theorem norm_ratCast_eq_rpow (h : 1 < ‖(2 : K)‖) (q : ℚ) :
    ‖(q : K)‖ = |(q : ℝ)| ^ Real.logb 2 ‖(2 : K)‖ := by
  have := charZero_of_one_lt_norm_two h
  -- By Ostrowski's theorem the restriction of the norm to `ℚ` is a power of `|·|`.
  set v := (IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)).comp (f := Rat.castHom K)
    Rat.cast_injective
  have hv (q : ℚ) : v q = ‖(q : K)‖ := (rfl)
  have hequiv : v.IsEquiv Rat.AbsoluteValue.real :=
    Rat.AbsoluteValue.equiv_real_of_unbounded fun hb ↦ (hb 2).not_gt (by simpa [hv] using h)
  obtain ⟨c, -, hcv⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hequiv.symm
  have key (q : ℚ) : ‖(q : K)‖ = |(q : ℝ)| ^ c := by
    rw [← hv, ← hcv]
    simp only [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]
  have hc : c = Real.logb 2 ‖(2 : K)‖ := by
    have h2c := key 2
    rw [Rat.cast_ofNat, Rat.cast_ofNat, abs_two] at h2c
    rw [h2c, Real.logb_rpow two_pos one_lt_two.ne']
  rw [key, hc]

/-- A complete normed division ring with `1 < ‖2‖` contains `ℝ`: there is a ring homomorphism
`ι : ℝ →+* K` with `‖ι r‖ = |r| ^ log₂ ‖2‖`. -/
theorem exists_ringHom_real_norm_eq_rpow [CompleteSpace K] (h : 1 < ‖(2 : K)‖) :
    ∃ ι : ℝ →+* K, ∀ r : ℝ, ‖ι r‖ = |r| ^ Real.logb 2 ‖(2 : K)‖ := by
  have := charZero_of_one_lt_norm_two h
  have hα : 0 < Real.logb 2 ‖(2 : K)‖ := Real.logb_pos one_lt_two h
  have hcont : Continuous (Rat.castHom K) := by
    refine continuous_of_continuousAt_zero (Rat.castHom K) ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have : Continuous fun q : ℚ ↦ |(q : ℝ)| ^ Real.logb 2 ‖(2 : K)‖ :=
      (continuous_abs.comp Rat.continuous_coe_real).rpow_const fun _ ↦ .inr hα.le
    simpa [norm_ratCast_eq_rpow h, Real.zero_rpow hα.ne'] using this.tendsto 0
  let ι := IsDenseInducing.extendRingHom (i := Rat.castHom ℝ)
    Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast
    (uniformContinuous_addMonoidHom_of_continuous hcont)
  refine ⟨ι, fun r ↦ ?_⟩
  refine Rat.denseRange_cast.induction_on r (isClosed_eq (by fun_prop) (by fun_prop)) fun q ↦ ?_
  rw [← eq_ratCast (Rat.castHom ℝ), IsDenseInducing.extendRingHom_eq]
  simpa only [eq_ratCast] using norm_ratCast_eq_rpow h q

end DivisionRing

variable {K : Type*} [NormedField K]

/-- **Ostrowski's theorem for complete archimedean fields.** A complete normed field `K` with
`1 < ‖2‖` is isomorphic to `ℝ` or to `ℂ` by a ring isomorphism `e` with `‖x‖ = ‖e x‖ ^ α` for
`α = log₂ ‖2‖`. -/
theorem exists_ringEquiv_real_or_complex_norm_eq_rpow [CompleteSpace K] (h : 1 < ‖(2 : K)‖) :
    (∃ e : K ≃+* ℝ, ∀ x : K, ‖x‖ = ‖e x‖ ^ Real.logb 2 ‖(2 : K)‖) ∨
      ∃ e : K ≃+* ℂ, ∀ x : K, ‖x‖ = ‖e x‖ ^ Real.logb 2 ‖(2 : K)‖ := by
  set α := Real.logb 2 ‖(2 : K)‖
  have hα : 0 < α := Real.logb_pos one_lt_two h
  obtain ⟨ι, hι⟩ := exists_ringHom_real_norm_eq_rpow h
  -- The power `‖·‖ ^ α⁻¹` is an absolute value, at most `|·|` on the natural numbers.
  have hn (n : ℕ) : toAbsoluteValue K n ^ α⁻¹ ≤ n := by
    have hnα := norm_ratCast_eq_rpow h n
    rw [Rat.cast_natCast, Rat.cast_natCast, Nat.abs_cast] at hnα
    rw [toAbsoluteValue_apply, hnα, ← Real.rpow_mul (Nat.cast_nonneg n), mul_inv_cancel₀ hα.ne',
      Real.rpow_one]
  let w := (toAbsoluteValue K).rpow (inv_pos.mpr hα)
    ((toAbsoluteValue K).rpow_add_le_of_forall_natCast (inv_pos.mpr hα) hn)
  have hw (x : K) : ‖(WithAbs.equiv w).symm x‖ = ‖x‖ ^ α⁻¹ := by
    simp [w, WithAbs.norm_eq_apply_ofAbs]
  have hpow (x : K) : (‖x‖ ^ α⁻¹) ^ α = ‖x‖ := by
    rw [← Real.rpow_mul (norm_nonneg x), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  -- For this absolute value `ℝ →+* K` preserves norms, so real Gelfand–Mazur applies.
  let ι' : ℝ →+* WithAbs w := (WithAbs.equiv w).symm.toRingHom.comp ι
  have hι' (r : ℝ) : ‖ι' r‖ = |r| := by
    rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hw, hι,
      ← Real.rpow_mul (abs_nonneg r), mul_inv_cancel₀ hα.ne', Real.rpow_one]
  rcases ι'.exists_ringEquiv_real_or_complex hι' with ⟨e, -, he⟩ | ⟨e, -, he⟩
  · exact .inl ⟨(WithAbs.equiv w).symm.trans e,
      fun x ↦ by rw [RingEquiv.trans_apply, he, hw, hpow]⟩
  · exact .inr ⟨(WithAbs.equiv w).symm.trans e,
      fun x ↦ by rw [RingEquiv.trans_apply, he, hw, hpow]⟩

/-- **Classification of complete archimedean fields.** A complete normed field `K` with
`1 < ‖2‖` is isomorphic to `ℝ` or to `ℂ` with a power `‖·‖ ^ α` of the usual absolute value, for
a unique exponent `0 < α ≤ 1`. -/
theorem existsUnique_rpow_ringEquiv_real_or_complex [CompleteSpace K] (h : 1 < ‖(2 : K)‖) :
    ∃! α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ((∃ e : K ≃+* ℝ, ∀ x : K, ‖x‖ = ‖e x‖ ^ α) ∨ ∃ e : K ≃+* ℂ, ∀ x : K, ‖x‖ = ‖e x‖ ^ α) := by
  refine ⟨Real.logb 2 ‖(2 : K)‖, ⟨Real.logb_pos one_lt_two h, ?_,
    exists_ringEquiv_real_or_complex_norm_eq_rpow h⟩, ?_⟩
  · simpa using (toAbsoluteValue K).logb_two_apply_two_le_one
  -- Any admissible exponent `β` satisfies `‖2‖ = 2 ^ β`.
  rintro β ⟨-, -, ⟨e, he⟩ | ⟨e, he⟩⟩
  · rw [he 2, map_ofNat, Real.norm_ofNat, Real.logb_rpow two_pos one_lt_two.ne']
  · rw [he 2, map_ofNat, Complex.norm_ofNat, Real.logb_rpow two_pos one_lt_two.ne']

end NormedField
