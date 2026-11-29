/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EffectiveBounds.IdealCount.NormFiber
public import TauCeti.RingTheory.DedekindDomain.SubmoduleCount
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Sublattices of given index over number fields

For a lattice over the ring of integers of a number field `E`,
`TauCeti.card_submodule_cardQuot_eq_sum_gaussianBinomial` counts submodules of positive index
`i` in positive rank by summing products of Gaussian binomials over the ideals of norm `i`.
`TauCeti.card_submodule_cardQuot_le_rpow` bounds the count by `i ^ (r + log₂ [E : ℚ])` for
every lattice rank `r`.
-/

public section

open scoped NumberField nonZeroDivisors
open Ideal IsDedekindDomain Module Submodule

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E]

/-- A finite flat module of rank `j + 1` has a number of submodules of positive index
`i` determined by its rank and the ideals of norm `i`. The factor for a prime of norm `q`
occurring with multiplicity `e` is the Gaussian binomial `[e + j, j]_q`. -/
theorem card_submodule_cardQuot_eq_sum_gaussianBinomial
    (L : Type*) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L]
    [Module.Flat (𝓞 E) L] {i j : ℕ} (hi : i ≠ 0) (hL : finrank (𝓞 E) L = j + 1) :
    Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} =
      ∑ J ∈ normFiber E i, ∏ᶠ P : HeightOneSpectrum (𝓞 E),
        gaussianBinomial (absNorm P.asIdeal)
          ((Associates.mk P.asIdeal).count (Associates.mk (J : Ideal (𝓞 E))).factors + j) j := by
  classical
  have hFiber : ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 E) i).preimage
      (f := fun J : (Ideal (𝓞 E))⁰ ↦ (J : Ideal (𝓞 E)))
      Subtype.val_injective.injOn).toFinset = normFiber E i := by
    ext J
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, mem_normFiber]
  simpa only [hFiber] using
    card_submodule_cardQuot_eq_sum_gaussianBinomial_of_isDedekindDomain L hi hL

/-- For a finite flat module of rank `r` over the ring of integers of
`E`, the number of submodules of positive index `i` is at most
`i ^ (r + log₂ [E : ℚ])`. -/
theorem card_submodule_cardQuot_le_rpow
    (L : Type*) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L]
    [Module.Flat (𝓞 E) L] {i : ℕ} (hi : i ≠ 0) :
    (Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} : ℝ) ≤
      (i : ℝ) ^ ((finrank (𝓞 E) L : ℝ) + Real.logb 2 (finrank ℚ E)) := by
  classical
  rcases Nat.eq_zero_or_pos (finrank (𝓞 E) L) with hL | hL
  · have ht := Module.finrank_eq_zero_iff_isTorsion.mp hL
    have hsub : Subsingleton L := subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨a, ha⟩ := ht (x := x)
      exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero a.property)).mp ha
    have hcard : Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} ≤ 1 :=
      haveI := Submodule.subsingleton_iff (R := 𝓞 E) (M := L) |>.mpr hsub
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    refine (by exact_mod_cast hcard : (_ : ℝ) ≤ 1).trans (Real.one_le_rpow ?_ ?_)
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    · rw [hL, Nat.cast_zero, zero_add]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E))
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [hj]
  have hsum : Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} ≤
      (normFiber E i).card * i ^ (j + 1) := by
    rw [card_submodule_cardQuot_eq_sum_gaussianBinomial E L hi hj,
      ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    rw [← (mem_normFiber E).mp hJ]
    exact Ideal.finprod_gaussianBinomial_le_absNorm_pow (J : Ideal (𝓞 E))
      (mem_nonZeroDivisors_iff_ne_zero.mp J.property) j
  calc
    _ ≤ ((normFiber E i).card : ℝ) * (i : ℝ) ^ (j + 1) := by exact_mod_cast hsum
    _ ≤ (i : ℝ) ^ Real.logb 2 (finrank ℚ E) * (i : ℝ) ^ (j + 1) := by
      rw [card_normFiber_eq_dedekindZetaCoeff E hi]
      exact mul_le_mul_of_nonneg_right
        (dedekindZetaCoeff_le_rpow_logb_finrank (K := E) hi) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hi), Real.rpow_natCast, mul_comm]

end TauCeti
