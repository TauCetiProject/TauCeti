/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# The Cordes inequality

For nonnegative elements `a` and `b` of a unital C⋆-algebra and `s ∈ [0, 1]`, the Cordes inequality
is `‖a ^ s * b ^ s‖ ≤ ‖a * b‖ ^ s`. For `1 ≤ s` the inequality is reversed. The same two statements
hold for the spectral radius in place of the norm. For positive semidefinite complex matrices the
spectral radius of `a * b` is its largest eigenvalue.

## Main results

* `CFC.norm_mul_le_iff_rpow_two_le`: for strictly positive `a`, the bound `‖a * b‖ ≤ c` is the
  order relation `b ^ 2 ≤ c ^ 2 • a ^ (-2)`.
* `CFC.norm_rpow_mul_rpow_le`: the Cordes inequality.
* `CFC.norm_mul_rpow_le_norm_rpow_mul_rpow`: the reversed inequality for `1 ≤ s`.
* `CFC.spectralRadius_mul_eq_eNorm_sqrt_mul_sqrt_sq`: for nonnegative `a` and `b` the spectral
  radius of `a * b` is `‖√a * √b‖ ^ 2`.
* `CFC.spectralRadius_rpow_mul_rpow_le`,
  `CFC.spectralRadius_mul_rpow_le_spectralRadius_rpow_mul_rpow`: the two inequalities for the
  spectral radius.

## Implementation notes

For strictly positive `a` the Cordes inequality is the operator monotonicity of `x ↦ x ^ s` applied
to `b ^ 2 ≤ ‖a * b‖ ^ 2 • a ^ (-2)`. For nonnegative `a` it is applied to `a + ε` and `ε` tends
to `0`. The spectral radius form is the Cordes inequality for the square roots of `a` and `b`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IX.2.1,
  p. 255, Theorem IX.2.6 and Exercise IX.2.7, p. 257.
-/

public section

open Filter Ring Set
open scoped ENNReal NNReal Topology

namespace CFC

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A} {c s : ℝ}

/-- For strictly positive `a`, nonnegative `b` and `0 ≤ c`, the norm bound `‖a * b‖ ≤ c` is
equivalent to the order relation `b ^ 2 ≤ c ^ 2 • a ^ (-2)`. -/
theorem norm_mul_le_iff_rpow_two_le (hc : 0 ≤ c) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) :
    ‖a * b‖ ≤ c ↔ b ^ (2 : ℝ) ≤ c ^ 2 • a ^ (-2 : ℝ) := by
  have hinv : (a ^ (-2 : ℝ))⁻¹ʳ = a ^ (2 : ℝ) := by rw [inverse_rpow a (-2) ha, neg_neg]
  have hsqrt : sqrt (a ^ (2 : ℝ)) = a := by
    rw [sqrt_rpow ha.isUnit, div_self two_ne_zero, rpow_one a ha.nonneg]
  have hb2 : b ^ (2 : ℝ) = b * b := by
    rw [← Nat.cast_ofNat, rpow_natCast b 2 hb, sq]
  have hconj : conjSqrt (a ^ (-2 : ℝ))⁻¹ʳ (b ^ (2 : ℝ)) = a * b * star (a * b) := by
    rw [conjSqrt_apply, hinv, hsqrt, hb2, star_mul, ha.isSelfAdjoint.star_eq,
      hb.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  rw [← conjSqrt_ringInverse_le_algebraMap_iff (ha.rpow a (-2)), hconj,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c) (mul_star_self_nonneg _),
    CStarRing.norm_self_mul_star, ← sq, sq_le_sq₀ (norm_nonneg _) hc]

/-- The Cordes inequality for strictly positive `a`. -/
private theorem norm_rpow_mul_rpow_le_of_isStrictlyPositive (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : IsStrictlyPositive a) (hb : 0 ≤ b) : ‖a ^ s * b ^ s‖ ≤ ‖a * b‖ ^ s := by
  have h := rpow_le_rpow hs <|
    (norm_mul_le_iff_rpow_two_le (norm_nonneg (a * b)) ha hb).1 le_rfl
  rw [norm_mul_le_iff_rpow_two_le (by positivity) (ha.rpow a s) rpow_nonneg,
    rpow_rpow_of_exponent_nonneg b s 2 hs.1 zero_le_two hb, rpow_rpow a s (-2) ha]
  rw [rpow_rpow_of_exponent_nonneg b 2 s zero_le_two hs.1 hb,
    smul_rpow (sq_nonneg _) _ _ rpow_nonneg, rpow_rpow a (-2) s ha] at h
  rwa [Real.rpow_pow_comm (norm_nonneg _), mul_comm s 2, mul_comm s (-2)]

/-- If `a` or `b` is not nonnegative, the product of their powers has the junk value `0`. -/
private theorem rpow_mul_rpow_of_not_nonneg (s : ℝ) (h : ¬0 ≤ a ∨ ¬0 ≤ b) :
    a ^ s * b ^ s = 0 := by
  rcases h with h | h
  · rw [rpow_def (a := a), cfc_apply_of_not_predicate a h, zero_mul]
  · rw [rpow_def (a := b), cfc_apply_of_not_predicate b h, mul_zero]

/-- **The Cordes inequality.** For `a` and `b` in a unital C⋆-algebra and `s ∈ [0, 1]`,
`‖a ^ s * b ^ s‖ ≤ ‖a * b‖ ^ s`. The content is in the case of nonnegative `a` and `b`; a power of
an element that is not nonnegative has the junk value `0`. -/
theorem norm_rpow_mul_rpow_le (hs : s ∈ Icc (0 : ℝ) 1) (a b : A) :
    ‖a ^ s * b ^ s‖ ≤ ‖a * b‖ ^ s := by
  by_cases! hab : ¬0 ≤ a ∨ ¬0 ≤ b
  · rw [rpow_mul_rpow_of_not_nonneg s hab, norm_zero]
    positivity
  obtain ⟨ha, hb⟩ := hab
  obtain rfl | hs0 := hs.1.eq_or_lt
  · rcases subsingleton_or_nontrivial A with _ | _
    · simp [Subsingleton.elim (a ^ (0 : ℝ)) 0]
    · simp [rpow_zero a ha, rpow_zero b hb]
  -- Both sides are continuous along `a + ε` as `ε` decreases to `0`.
  have hlim : Tendsto (fun ε : ℝ ↦ a + algebraMap ℝ A ε) (𝓝[>] 0) (𝓝[{x | 0 ≤ x}] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun ε : ℝ ↦ a + algebraMap ℝ A ε := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact add_nonneg ha (algebraMap_nonneg A (le_of_lt hε))
  have hpow : Tendsto (fun ε : ℝ ↦ (a + algebraMap ℝ A ε) ^ s) (𝓝[>] 0) (𝓝 (a ^ s)) := by
    lift s to ℝ≥0 using hs.1
    simp only [← nnrpow_eq_rpow (NNReal.coe_pos.1 hs0)]
    exact (continuousOn_nnrpow s a ha).tendsto.comp hlim
  have hmul : Tendsto (fun ε : ℝ ↦ ‖(a + algebraMap ℝ A ε) * b‖ ^ s) (𝓝[>] 0)
      (𝓝 (‖a * b‖ ^ s)) :=
    ((hlim.mono_right nhdsWithin_le_nhds).mul_const b).norm.rpow_const (.inr hs.1)
  refine le_of_tendsto_of_tendsto (hpow.mul_const _).norm hmul ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact norm_rpow_mul_rpow_le_of_isStrictlyPositive hs
    (.nonneg_add ha (isStrictlyPositive_algebraMap hε)) hb

/-- **The Cordes inequality for exponents at least `1`.** For nonnegative `a` and `b` in a unital
C⋆-algebra and `1 ≤ s`, `‖a * b‖ ^ s ≤ ‖a ^ s * b ^ s‖`. -/
theorem norm_mul_rpow_le_norm_rpow_mul_rpow (hs : 1 ≤ s) (ha : 0 ≤ a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) : ‖a * b‖ ^ s ≤ ‖a ^ s * b ^ s‖ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hle := norm_rpow_mul_rpow_le ⟨by positivity, inv_le_one_of_one_le₀ hs⟩ (a ^ s) (b ^ s)
  rw [rpow_rpow_inv_of_pos hs0 ha, rpow_rpow_inv_of_pos hs0 hb] at hle
  exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) hs0).1 hle

/-- For nonnegative `a` and `b` in a unital C⋆-algebra, the spectral radius of `a * b` is
`‖√a * √b‖ ^ 2`. -/
theorem spectralRadius_mul_eq_eNorm_sqrt_mul_sqrt_sq (ha : 0 ≤ a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) : spectralRadius ℂ (a * b) = ‖sqrt a * sqrt b‖ₑ ^ 2 := by
  have h : sqrt b * (a * sqrt b) = star (sqrt a * sqrt b) * (sqrt a * sqrt b) := by
    rw [star_mul, (sqrt_nonneg a).isSelfAdjoint.star_eq, (sqrt_nonneg b).isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (sqrt a), sqrt_mul_sqrt_self a ha]
  have hcomm : spectralRadius ℂ (a * b) = spectralRadius ℂ (sqrt b * (a * sqrt b)) := by
    rw [spectralRadius_def, spectralRadius_def, quasispectrum.mul_comm (sqrt b), mul_assoc,
      sqrt_mul_sqrt_self b hb]
  rw [hcomm, h, (IsSelfAdjoint.star_mul_self _).spectralRadius_eq_nnNorm,
    CStarRing.nnNorm_star_mul_self, ENNReal.coe_mul, ← sq, eNorm_eq_nnNorm]

/-- **The Cordes inequality for the spectral radius.** For `a` and `b` in a unital C⋆-algebra and
`s ∈ [0, 1]`, the spectral radius of `a ^ s * b ^ s` is at most the `s`-th power of the spectral
radius of `a * b`. The content is in the case of nonnegative `a` and `b`; a power of an element that
is not nonnegative has the junk value `0`. -/
theorem spectralRadius_rpow_mul_rpow_le (hs : s ∈ Icc (0 : ℝ) 1) (a b : A) :
    spectralRadius ℂ (a ^ s * b ^ s) ≤ spectralRadius ℂ (a * b) ^ s := by
  by_cases! hab : ¬0 ≤ a ∨ ¬0 ≤ b
  · rw [rpow_mul_rpow_of_not_nonneg s hab, spectralRadius_zero]
    exact zero_le
  obtain ⟨ha, hb⟩ := hab
  have hsqrt {x : A} (hx : 0 ≤ x) : sqrt (x ^ s) = sqrt x ^ s := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, rpow_rpow_of_exponent_nonneg x _ _ hs.1 one_half_pos.le hx,
      rpow_rpow_of_exponent_nonneg x _ _ one_half_pos.le hs.1 hx, mul_comm]
  rw [spectralRadius_mul_eq_eNorm_sqrt_mul_sqrt_sq rpow_nonneg rpow_nonneg,
    spectralRadius_mul_eq_eNorm_sqrt_mul_sqrt_sq ha hb, hsqrt ha, hsqrt hb,
    ← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.1]
  exact ENNReal.ofReal_le_ofReal (norm_rpow_mul_rpow_le hs (sqrt a) (sqrt b))

/-- For nonnegative `a` and `b` in a unital C⋆-algebra and `1 ≤ s`, the `s`-th power of the spectral
radius of `a * b` is at most the spectral radius of `a ^ s * b ^ s`. -/
theorem spectralRadius_mul_rpow_le_spectralRadius_rpow_mul_rpow (hs : 1 ≤ s)
    (ha : 0 ≤ a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    spectralRadius ℂ (a * b) ^ s ≤ spectralRadius ℂ (a ^ s * b ^ s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hle := spectralRadius_rpow_mul_rpow_le ⟨by positivity, inv_le_one_of_one_le₀ hs⟩
    (a ^ s) (b ^ s)
  rw [rpow_rpow_inv_of_pos hs0 ha, rpow_rpow_inv_of_pos hs0 hb] at hle
  exact (ENNReal.le_rpow_inv_iff hs0).1 hle

end CFC
