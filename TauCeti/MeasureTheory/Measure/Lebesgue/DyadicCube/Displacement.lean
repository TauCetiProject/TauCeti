/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import TauCeti.Topology.Algebra.Order.Field

/-!
# Displacing finite frequency sets off dyadic cube boundaries

A dilation arbitrarily close to one from above samples symmetric open cubes through the
half-open central dyadic cubes. The same dilation works for finitely many real sample points
and cube scales, and membership is locally constant at every sample. Differences of these
cube indicators therefore sample symmetric shells, including their boundary frequencies.
-/

open Filter Set
open scoped Topology

public section

namespace TauCeti

variable {d : Type*}

/-- Away from its coordinate boundary hyperplanes, membership in a central dyadic cube is
locally constant, in Euclidean coordinates. -/
theorem eventually_mem_dyadicFrequencyCube_iff [Finite d] (k : ℤ) {x : EuclideanSpace ℝ d}
    (hx : ∀ i, x i ≠ -(2 : ℝ) ^ k ∧ x i ≠ (2 : ℝ) ^ k) :
    ∀ᶠ y in 𝓝 x, (WithLp.ofLp y ∈ dyadicFrequencyCube k ↔
      WithLp.ofLp x ∈ dyadicFrequencyCube k) := by
  have h (i : d) (a : ℝ) (ha : x i ≠ a) :
      ∀ᶠ y in 𝓝 x, (y i < a ↔ x i < a) := by
    by_cases hlt : x i < a
    · filter_upwards [((PiLp.continuous_apply 2 _ i).continuousAt).eventually
        (eventually_lt_nhds hlt)] with y hy
      exact iff_of_true hy hlt
    · have hgt : a < x i := lt_of_le_of_ne (le_of_not_gt hlt) ha.symm
      filter_upwards [((PiLp.continuous_apply 2 _ i).continuousAt).eventually
        (eventually_gt_nhds hgt)] with y hy
      exact iff_of_false (not_lt.mpr hy.le) hlt
  have hcoord := eventually_all.mpr fun i ↦
    (h i _ (hx i).1).and (h i _ (hx i).2)
  filter_upwards [hcoord] with y hy
  simp only [mem_dyadicFrequencyCube]
  exact forall_congr' fun i ↦ by
    have hl := (hy i).1.not
    simpa only [not_lt] using hl.and (hy i).2

/-- A common dilation arbitrarily close to one from above samples symmetric open cubes
using the existing half-open Euclidean cubes. Membership is locally constant at every sample,
including zero; boundary points on both faces are excluded from the symmetric cube. -/
theorem exists_one_lt_forall_eventually_mem_dyadicFrequencyCube_iff_abs_lt [Finite d]
    (s : Finset (EuclideanSpace ℝ d)) (K : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 1 < t ∧ t < 1 + ε ∧ ∀ x ∈ s, ∀ k ∈ K,
      ∀ᶠ y in 𝓝 (t • x), (WithLp.ofLp y ∈ dyadicFrequencyCube k ↔
        ∀ i, |x i| < (2 : ℝ) ^ k) := by
  have hcoord : ∀ᶠ t in 𝓝[>] (1 : ℝ), ∀ x ∈ s, ∀ k ∈ K, ∀ i : d,
      (-(2 : ℝ) ^ k ≤ t * x i ∧ t * x i < (2 : ℝ) ^ k ↔
        |x i| < (2 : ℝ) ^ k) ∧
      t * x i ≠ -(2 : ℝ) ^ k ∧ t * x i ≠ (2 : ℝ) ^ k :=
    s.eventually_all.mpr fun x _ ↦ K.eventually_all.mpr fun k _ ↦
      eventually_all.mpr fun i ↦ eventually_mul_mem_Ico_iff_abs_lt (x i) _ (by positivity)
  obtain ⟨t, ht, htε⟩ := (hcoord.and (Ioo_mem_nhdsGT (by linarith : 1 < 1 + ε))).exists
  refine ⟨t, htε.1, htε.2, fun x hx k hk ↦ ?_⟩
  have heq : WithLp.ofLp (t • x) ∈ dyadicFrequencyCube k ↔
      ∀ i, |x i| < (2 : ℝ) ^ k := by
    simp only [mem_dyadicFrequencyCube, PiLp.smul_apply, smul_eq_mul]
    exact forall_congr' fun i ↦ (ht x hx k hk i).1
  exact (eventually_mem_dyadicFrequencyCube_iff k (fun i ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul] using (ht x hx k hk i).2)).mono
      fun _ hy ↦ hy.trans heq

end TauCeti
