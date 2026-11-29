/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Regular.SMul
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

namespace TauCeti.IsRTT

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
      !![1, 0; (t v 1 1)⁻¹ʳ * t v 1 0, 1] := by
  have hd := congrArg (· * (t (v + 1) 1 1)⁻¹ʳ) (ht.schurComplement_mul_eq_quantumDetTwo v h)
  rw [Ring.mul_inverse_cancel_right _ _ hnext] at hd
  conv_lhs => rw [Matrix.eta_fin_two (t v)]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, ← hd]
  simp [← mul_assoc, Ring.inverse_mul_cancel_right _ _ h, Ring.mul_inverse_cancel _ h]

/-- At any two spectral parameters, entries in a fixed position of an RTT family commute if
multiplication by two is injective on the coefficient algebra. -/
theorem commute_apply_same_entry {K A ι : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix ι ι A} (ht : IsRTT t) (h₂ : IsSMulRegular A (2 : K)) (u v : K) (i j : ι) :
    Commute (t u i j) (t v i j) := by
  let c := t u i j * t v i j - t v i j * t u i j
  have hu : (u - v) • c = c := isRTT_iff.mp ht u v i j i j
  have hv : (u - v) • c = -c := by
    have h := isRTT_iff.mp ht v u i j i j
    rw [← neg_sub (t u i j * t v i j), ← neg_sub u v, neg_smul, smul_neg, neg_neg] at h
    exact h
  have hc : (2 : K) • c = (2 : K) • (0 : A) := calc
    _ = (u - v) • c + c := by rw [two_smul, hu]
    _ = _ := by rw [hv, neg_add_cancel, smul_zero]
  exact sub_eq_zero.mp (h₂ hc)

/-- The mixed exchange relation between the pivot at `u` and the lower Gauss coordinate at
`v`. If the pivot at `u` is also a unit, the right-hand side is `d u * (l v - l u)`. -/
theorem smul_commutator_lowerGauss {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (u v : K) (hv : IsUnit (t v 1 1)) :
    let d (w : K) := t w 1 1
    let l := (d v)⁻¹ʳ * t v 1 0
    (u - v) • (d u * l - l * d u) = d u * l - t u 1 0 := by
  intro d l
  have hl : d v * l = t v 1 0 := Ring.mul_inverse_cancel_left _ _ hv
  have hd : (u - v) • (d u * d v - d v * d u) = d u * d v - d v * d u :=
    isRTT_iff.mp ht u v 1 1 1 1
  have hc : (u - v) • (d u * t v 1 0 - t v 1 0 * d u) = d u * t v 1 0 - d v * t u 1 0 :=
    isRTT_iff.mp ht u v 1 1 1 0
  apply hv.mul_left_cancel
  calc
    _ = (u - v) • (d u * t v 1 0 - t v 1 0 * d u) -
        ((u - v) • (d u * d v - d v * d u)) * l := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← hl]
      congr 1
      noncomm_ring
    _ = _ := by rw [hd, hc, ← hl]; noncomm_ring

/-- The lower Gauss coordinate `l = t₁₁⁻¹ t₁₀` satisfies the quadratic Drinfeld relation.
It holds at coincident parameters as well, since the formula does not divide by `u - v`. -/
theorem smul_commutator_lowerGauss_eq_sq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {t : K → Matrix (Fin 2) (Fin 2) A} (ht : IsRTT t) (h₂ : IsSMulRegular A (2 : K))
    (u v : K) (hu : IsUnit (t u 1 1)) (hv : IsUnit (t v 1 1)) :
    let l (w : K) := (t w 1 1)⁻¹ʳ * t w 1 0
    (u - v) • (l u * l v - l v * l u) = (l u - l v) ^ 2 := by
  intro l
  let d (w : K) := t w 1 1
  have hdu (w : K) (hw : IsUnit (d w)) : d w * l w = t w 1 0 :=
    Ring.mul_inverse_cancel_left _ _ hw
  have hd : d u * d v = d v * d u := ht.commute_apply_same_entry h₂ u v 1 1
  have hc : (d u * l u) * (d v * l v) = (d v * l v) * (d u * l u) := by
    rw [hdu u hu, hdu v hv]
    exact ht.commute_apply_same_entry h₂ u v 1 0
  have hmixed (s w : K) (hs : IsUnit (d s)) (hw : IsUnit (d w)) :
      (s - w) • (d s * l w - l w * d s) = d s * (l w - l s) := by
    rw [mul_sub, hdu s hs]
    exact ht.smul_commutator_lowerGauss s w hw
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

end TauCeti.IsRTT
