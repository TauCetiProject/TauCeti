/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.NumberTheory.Maynard.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# Maynard's functionals on the simplex

First restrict both integrals to the coordinate simplex. For a test function
depending only on the sum of coordinates, pushing forward by that sum now
gives the one-dimensional integrals of Goldston, Pintz and Yıldırım.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  remark after Lemma 6.3.
-/

public section

namespace TauCeti.SieveMaynard

open MeasureTheory Set

variable {k : ℕ}

/-- For a function extended by zero, integrate its square over the simplex. -/
theorem maynardI_indicator (F : (Fin k → ℝ) → ℝ) :
    maynardI k ((coordinateSimplex (Fin k)).indicator F) =
      ∫ t in coordinateSimplex (Fin k), F t ^ 2 := by
  have h (t : Fin k → ℝ) : ((coordinateSimplex (Fin k)).indicator F t) ^ 2 =
      (coordinateSimplex (Fin k)).indicator (fun x ↦ F x ^ 2) t := by
    by_cases ht : t ∈ coordinateSimplex (Fin k) <;> simp only [indicator, ht, ↓reduceIte,
      zero_pow (by decide : 2 ≠ 0)]
  simp only [maynardI, h, setIntegral_indicator (isClosed_coordinateSimplex _).measurableSet,
    inter_eq_self_of_subset_right (coordinateSimplex_subset_Icc _)]

/-- Slicing the simplex leaves an interval whose length is the unused mass. -/
theorem maynardJ_indicator (m : Fin (k + 1)) (F : (Fin (k + 1) → ℝ) → ℝ) :
    maynardJ (k + 1) m ((coordinateSimplex (Fin (k + 1))).indicator F) =
      ∫ t in coordinateSimplex (Fin k),
        (∫ s in (0 : ℝ)..(1 - ∑ i, t i), F (m.insertNth s t)) ^ 2 := by
  have mem (t : Fin k → ℝ) (s : ℝ) :
      m.insertNth s t ∈ coordinateSimplex (Fin (k + 1)) ↔
        t ∈ coordinateSimplex (Fin k) ∧ s ∈ Icc 0 (1 - ∑ i, t i) := by
    simpa only [mem_fullSimplex_iff, mem_coordinateSimplex, WithLp.ofLp_toLp,
      PiLp.toLp_apply] using toLp_insertNth_mem_fullSimplex_iff m s t
  rw [maynardJ_eq_integral_insertNth,
    ← inter_eq_self_of_subset_right (coordinateSimplex_subset_Icc (Fin k)),
    ← setIntegral_indicator (isClosed_coordinateSimplex _).measurableSet]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  by_cases ht : t ∈ coordinateSimplex (Fin k)
  · rw [indicator_of_mem ht]
    obtain ⟨ht₀, ht₁⟩ := (mem_coordinateSimplex _ _).mp ht
    have hb : 1 - ∑ i, t i ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht₁, sub_le_self _ (Finset.sum_nonneg fun i _ ↦ ht₀ i)⟩
    rw [← intervalIntegral.integral_indicator hb]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp only [indicator, mem, ht, mem_Icc, hs.1, true_and, mem_ofPred_eq]
  rw [indicator_of_notMem ht]
  have hz (s : ℝ) : (coordinateSimplex (Fin (k + 1))).indicator F (m.insertNth s t) = 0 :=
    indicator_of_notMem (fun h ↦ ht ((mem t s).mp h).1) _
  simp [hz]

/-- Push the radial integral on the simplex to the unit interval. -/
theorem integral_coordinateSimplex_sum (k : ℕ) (G : C(ℝ, ℝ)) :
    ∫ t in coordinateSimplex (Fin (k + 1)), G (∑ i, t i) =
      ∫ s in (0 : ℝ)..1, G s * s ^ k / k.factorial := by
  let S := fun x : Fin (k + 1) → ℝ ↦ ∑ i, x i
  have hs : Measurable S := by
    unfold S
    fun_prop
  let Q := univ.pi fun _ : Fin (k + 1) ↦ Ici (0 : ℝ)
  have he : coordinateSimplex (Fin (k + 1)) = S ⁻¹' Iic 1 ∩ Q := by
    ext x
    simp [S, Q, and_comm, Pi.le_def]
  have hh := setIntegral_map (μ := volume.restrict Q) measurableSet_Iic
    G.continuous.aestronglyMeasurable hs.aemeasurable (s := Iic 1)
  rw [Measure.restrict_restrict (hs measurableSet_Iic)] at hh
  rw [he, ← hh]
  unfold Q S
  rw [map_volume_restrict_pi_Ici_sum, restrict_withDensity measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  rw [Fintype.card_fin, Nat.add_sub_cancel, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg hs.1 _) (Nat.cast_nonneg _)), smul_eq_mul]
  ring

/-- The first Goldston–Pintz–Yıldırım integral for a continuous radial profile. -/
theorem maynardI_radial (k : ℕ) (G : C(ℝ, ℝ)) :
    maynardI (k + 1) ((coordinateSimplex (Fin (k + 1))).indicator fun t ↦ G (∑ i, t i)) =
      ∫ s in (0 : ℝ)..1, G s ^ 2 * s ^ k / k.factorial := by
  rw [maynardI_indicator]
  exact integral_coordinateSimplex_sum k ⟨fun x ↦ G x ^ 2, by fun_prop⟩

/-- The second Goldston–Pintz–Yıldırım integral for a continuous radial profile. -/
theorem maynardJ_radial (m : Fin (k + 2)) (G : C(ℝ, ℝ)) :
    maynardJ (k + 2) m ((coordinateSimplex (Fin (k + 2))).indicator fun t ↦ G (∑ i, t i)) =
      ∫ s in (0 : ℝ)..1, (∫ u in s..1, G u) ^ 2 * s ^ k / k.factorial := by
  have hc : Continuous fun s ↦ ∫ u in s..(1 : ℝ), G u := by
    simp_rw [intervalIntegral.integral_symm (1 : ℝ)]
    exact (intervalIntegral.continuous_primitive G.continuous.intervalIntegrable 1).neg
  rw [maynardJ_indicator]
  simp only [Fin.sum_insertNth, intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  exact integral_coordinateSimplex_sum k ⟨fun s ↦ (∫ u in s..1, G u) ^ 2, hc.pow 2⟩

end TauCeti.SieveMaynard
