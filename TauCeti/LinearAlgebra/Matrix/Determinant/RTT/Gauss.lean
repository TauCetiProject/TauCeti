/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.RTT.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Gauss decomposition of a two-by-two RTT family

At an invertible lower-right entry, the Schur complement times the lower-right entry at the
next spectral parameter is the quantum determinant. This gives the upper–diagonal–lower
factorization with the quantum determinant in the first diagonal factor. The lower Gauss
coordinate satisfies the quadratic exchange relation in Drinfeld's presentation.

For the Gauss coordinates of the RTT presentation, see J. Ding and I. B. Frenkel,
*Isomorphism of two realizations of quantum affine algebra* (1993), and A. Molev,
*Yangians and Classical Lie Algebras* (2007), Chapter 1. We use the size-two adjacent-parameter
identities in `TauCeti.IsRTT`, which use the column-ordered convention for the quantum determinant.
-/

public section

open scoped Matrix Ring

namespace TauCeti

/-- The lower Gauss coordinate `t₁₁(v)⁻¹ t₁₀(v)` of a size-two family, with `Ring.inverse` as
the inverse, so it is junk (zero) when the pivot `t v 1 1` is not a unit. -/
noncomputable def lowerGaussTwo {K A : Type*} [Ring A] (t : K → Matrix (Fin 2) (Fin 2) A)
    (v : K) : A :=
  (t v 1 1)⁻¹ʳ * t v 1 0

/-- The defining formula for the lower Gauss coordinate. -/
theorem lowerGaussTwo_def {K A : Type*} [Ring A] (t : K → Matrix (Fin 2) (Fin 2) A) (v : K) :
    lowerGaussTwo t v = (t v 1 1)⁻¹ʳ * t v 1 0 := (rfl)

/-- At a unit pivot, the pivot times the lower Gauss coordinate is the lower-left entry. -/
theorem mul_lowerGaussTwo {K A : Type*} [Ring A] {t : K → Matrix (Fin 2) (Fin 2) A} {v : K}
    (h : IsUnit (t v 1 1)) : t v 1 1 * lowerGaussTwo t v = t v 1 0 :=
  Ring.mul_inverse_cancel_left _ _ h

namespace IsRTT

/-- The Schur complement at `v`, multiplied on the right by the pivot at `v + 1`, is the
quantum determinant at `v`. The shifted pivot need not be invertible. -/
theorem schurComplement_mul_eq_quantumDetTwo {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (v : K) (h : IsUnit (t v 1 1)) :
    (t v 0 0 - t v 0 1 * (t v 1 1)⁻¹ʳ * t v 1 0) * t (v + 1) 1 1 = quantumDetTwo t v := by
  have hq := ht.minor_eq_reverse v 1 0 1 0
  have hswap := ht.minor_eq_neg_swap_cols v 0 1 0 1
  have hc : t v 0 0 * t (v + 1) 1 1 - t v 0 1 * t (v + 1) 1 0 = quantumDetTwo t v := by
    rw [quantumDetTwo_def]
    linear_combination (norm := abel) -hq - hswap
  calc
    _ = t v 0 0 * t (v + 1) 1 1 - t v 0 1 * t (v + 1) 1 0 := by
      rw [sub_mul, mul_assoc (t v 0 1 * _), ht.mul_adjacent_same_row v 1 0 1,
        ← mul_assoc, Ring.inverse_mul_cancel_right _ _ h]
    _ = _ := hc

/-- Gauss decomposition with the quantum determinant in the first diagonal factor. Both pivots
are units, and no condition is imposed on the determinant. -/
theorem eq_gauss_decomposition {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (v : K) (h : IsUnit (t v 1 1))
    (hnext : IsUnit (t (v + 1) 1 1)) :
    t v = !![1, t v 0 1 * (t v 1 1)⁻¹ʳ; 0, 1] *
      !![quantumDetTwo t v * (t (v + 1) 1 1)⁻¹ʳ, 0; 0, t v 1 1] *
      !![1, 0; lowerGaussTwo t v, 1] := by
  have hd := congrArg (· * (t (v + 1) 1 1)⁻¹ʳ) (ht.schurComplement_mul_eq_quantumDetTwo v h)
  rw [Ring.mul_inverse_cancel_right _ _ hnext] at hd
  conv_lhs => rw [Matrix.eta_fin_two (t v)]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, ← hd]
  simp [lowerGaussTwo_def, ← mul_assoc, Ring.inverse_mul_cancel_right _ _ h,
    Ring.mul_inverse_cancel _ h]

/-- The mixed exchange relation between the pivot `t u 1 1` at `u` and the lower Gauss
coordinate at `v`. If the pivot at `u` is also a unit, the right-hand side is
`t u 1 1 * (lowerGaussTwo t v - lowerGaussTwo t u)`. -/
theorem smul_commutator_pivot_lowerGaussTwo {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (u v : K) (hv : IsUnit (t v 1 1)) :
    (u - v) • (t u 1 1 * lowerGaussTwo t v - lowerGaussTwo t v * t u 1 1) =
      t u 1 1 * lowerGaussTwo t v - t u 1 0 := by
  set l := lowerGaussTwo t v
  have hl : t v 1 1 * l = t v 1 0 := mul_lowerGaussTwo hv
  have hd : (u - v) • (t u 1 1 * t v 1 1 - t v 1 1 * t u 1 1) =
      t u 1 1 * t v 1 1 - t v 1 1 * t u 1 1 :=
    isRTT_iff.mp ht u v 1 1 1 1
  have hc : (u - v) • (t u 1 1 * t v 1 0 - t v 1 0 * t u 1 1) =
      t u 1 1 * t v 1 0 - t v 1 1 * t u 1 0 :=
    isRTT_iff.mp ht u v 1 1 1 0
  apply hv.mul_left_cancel
  calc
    _ = (u - v) • (t u 1 1 * t v 1 0 - t v 1 0 * t u 1 1) -
        ((u - v) • (t u 1 1 * t v 1 1 - t v 1 1 * t u 1 1)) * l := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← hl]
      congr 1
      noncomm_ring
    _ = _ := by rw [hd, hc, ← hl]; noncomm_ring

/-- The lower Gauss coordinate `l = t₁₁⁻¹ t₁₀` satisfies the quadratic Drinfeld relation
`(u - v) • [l u, l v] = (l u - l v) ^ 2`. It holds at coincident parameters as well, since the
formula does not divide by `u - v`. -/
theorem smul_commutator_lowerGaussTwo_eq_sq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (h₂ : IsSMulRegular A (2 : K))
    (u v : K) (hu : IsUnit (t u 1 1)) (hv : IsUnit (t v 1 1)) :
    (u - v) • (lowerGaussTwo t u * lowerGaussTwo t v - lowerGaussTwo t v * lowerGaussTwo t u) =
      (lowerGaussTwo t u - lowerGaussTwo t v) ^ 2 := by
  let l (w : K) := lowerGaussTwo t w
  let d (w : K) := t w 1 1
  have hdu (w : K) (hw : IsUnit (d w)) : d w * l w = t w 1 0 := mul_lowerGaussTwo hw
  have hd : d u * d v = d v * d u := ht.commute_apply_same_entry h₂ u v 1 1
  have hc : (d u * l u) * (d v * l v) = (d v * l v) * (d u * l u) := by
    rw [hdu u hu, hdu v hv]
    exact ht.commute_apply_same_entry h₂ u v 1 0
  have hmixed (s w : K) (hs : IsUnit (d s)) (hw : IsUnit (d w)) :
      (s - w) • (d s * l w - l w * d s) = d s * (l w - l s) := by
    rw [mul_sub, hdu s hs]
    exact ht.smul_commutator_pivot_lowerGaussTwo s w hw
  have h₂' : (u - v) • (l u * d v - d v * l u) = d v * (l u - l v) := by
    have h := hmixed v u hv hu
    rw [← neg_sub u v, neg_smul, ← smul_neg, neg_sub] at h
    exact h
  -- Expand the commutator of the two entries `d u * l u` and `d v * l v`, keeping the
  -- two mixed commutators separate so the preceding pivot relation can be applied to each.
  have h₃ : (u - v) • ((d u * l u) * (d v * l v) - (d v * l v) * (d u * l u)) =
      (d u * d v) * ((u - v) • (l u * l v - l v * l u)) +
      d u * ((u - v) • (l u * d v - d v * l u)) * l v +
      d v * ((u - v) • (d u * l v - l v * d u)) * l u := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    linear_combination (norm := noncomm_ring) (hd * (l v * l u))
  rw [hc, sub_self, smul_zero, hmixed u v hu hv, h₂', ← mul_assoc (d u), ← mul_assoc (d v),
    ← hd] at h₃
  apply (hu.mul hv).mul_left_cancel
  linear_combination (norm := noncomm_ring) -h₃

end IsRTT

end TauCeti
