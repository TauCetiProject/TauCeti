/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.PrefixDomination
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.GaltonWatson.TailBounds

/-!
# Examples: two reference laws and two lengths for prefixes of the conditioned tree

`MeasureTheory.Measure.exists_sizeConditionedLaw_take_le` bounds the density of the first `k ≤ a n`
letters of the depth-first word of the tree conditioned to have `n` vertices, for `a < 1`, with
respect to independent letters whose walk is conditioned to be nonnegative before time `n`. For a
critical offspring law of finite variance other than `δ₁`, neither the conditioning nor the
hypothesis `a < 1` can be dropped. For `δ₁` the conditioned laws are `0` and both bounds hold.

* With respect to independent letters without conditioning, the density of the first `n / 2` letters
  is not bounded: the walk is nonnegative before time `n / 2` with probability `1` for the
  conditioned tree and with probability tending to `0` for independent letters.
* For `k = n` the density is not bounded: the walk ends at `-1` with probability `1` for the
  conditioned tree, and with probability at most `C / n` for the reference law.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, arXiv:1109.4138v3, Lemma 2, p. 7.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.GaltonWatsonPrefixDomination

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For a critical offspring law other than `δ₁`, of finite variance or not, the density of the
first `k` letters, `2 k ≤ n`, with respect to independent letters without conditioning is not
bounded uniformly in `n`. -/
example (hcrit : ν.offspringMean = 1) (h0 : ν {0} ≠ 0) :
    ¬∃ C : ℝ≥0, ∀ n k : ℕ, 2 * k ≤ n → ∀ A : Set (List ℕ),
      ν.sizeConditionedLaw n {t | t.degrees.take k ∈ A} ≤
        C * infinitePi (fun _ : ℕ ↦ ν) {x | (List.range k).map x ∈ A} := by
  rintro ⟨C, hC⟩
  -- The probability that the walk is nonnegative up to time `n / 2` tends to `0`.
  have hlim : Tendsto (fun n : ℕ ↦ bgwLaw ν {T | ((n / 2 + 1 : ℕ) : ℕ∞) ≤ T.vertexCount}) atTop
      (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le hcrit.le
      fun h ↦ h0 (by simp [eq_dirac_of_measure_singleton_eq_one h])
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2 + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop two_ne_zero)
    have h : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (K / √(m : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp hdiv)
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 (hK _))
  have hC0 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hlim (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hC0
  have hsize := tendsto_offspringSpan_mul_add_one (ν := ν) (by simp [hcrit])
  refine absurd (ge_of_tendsto (hC0.comp hsize) ?_) (by simp : ¬(1 : ℝ≥0∞) ≤ 0)
  filter_upwards [eventually_bgwLaw_vertexCount_ne_zero h0] with j hj
  set n := ν.offspringSpan * j + 1
  have hone := sizeConditionedLaw_eq_one_of_forall hj (s := {t | t.degrees.take (n / 2) ∈
    {w | ∀ i < n / 2 + 1, 0 ≤ w.lukasiewiczPath i}}) fun t ht i hi ↦ by
      have h := (List.isForestCode_iff.1 t.isForestCode_degrees).1 i (by simp; omega)
      rw [List.lukasiewiczPath_def, List.take_take, min_eq_left (by omega),
        ← List.lukasiewiczPath_def]
      omega
  rw [← hone, Function.comp_apply, bgwLaw_setOf_le_vertexCount]
  refine (hC n (n / 2) (Nat.mul_div_le n 2) _).trans_eq ?_
  congr 2
  ext x
  refine forall₂_congr fun i hi ↦ ?_
  rw [lukasiewiczPath_eq_forestWalk (x := x) (PiNat.mem_wordCylinder_map_range _ _)
    (by simp; omega)]

/-- For a critical offspring law of finite variance other than `δ₁`, the bound fails for `k = n`, so
the hypothesis `a < 1` is needed. -/
example (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ¬∃ C : ℝ≥0, ∀ (n : ℕ) (A : Set (List ℕ)),
      ν.sizeConditionedLaw n {t | t.degrees ∈ A} ≤
        C * (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
          {x | (List.range n).map x ∈ A} := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ := exists_natCast_mul_bgwForestLaw_sum_vertexCount_le hcrit.ge hν
  -- At every size `n` of positive probability, the two bounds give `n ≤ C K`.
  have hle (n : ℕ) (hn : bgwLaw ν {T | T.vertexCount = n} ≠ 0) : (n : ℝ≥0∞) ≤ C * K := by
    have hone := sizeConditionedLaw_eq_one_of_forall hn
      (s := {t | t.degrees ∈ {w : List ℕ | w.IsForestCode 1}}) fun t _ ↦ t.isForestCode_degrees
    have hK1 : n * bgwLaw ν {T | T.vertexCount = n} ≤
        K * bgwLaw ν {T | (n : ℕ∞) ≤ T.vertexCount} := by
      rw [← bgwForestLaw_one_preimage, ← bgwForestLaw_one_preimage]
      simpa using hK 1 n
    have hinter : infinitePi (fun _ : ℕ ↦ ν) ({x | ∀ j < n, 0 ≤ forestWalk x j} ∩
        {x | (List.range n).map x ∈ {w : List ℕ | w.IsForestCode 1}}) ≤
          bgwLaw ν {T | T.vertexCount = n} := by
      rw [bgwLaw_vertexCount_eq_hittingAfter]
      refine measure_mono fun x hx ↦ ?_
      have h := (isForestCode_iff_forestWalk (x := x) (PiNat.mem_wordCylinder_map_range _ _)).1 hx.2
      simpa using hittingAfter_forestWalk_eq_natCast_iff_forestWalk.2 h
    set F := {x : ℕ → ℕ | ∀ j < n, 0 ≤ forestWalk x j}
    set P := infinitePi fun _ : ℕ ↦ ν
    have ht : MeasurableSet {x : ℕ → ℕ | (List.range n).map x ∈ {w : List ℕ | w.IsForestCode 1}} :=
      measurable_list_map (List.range n) (.of_discrete (s := {w : List ℕ | w.IsForestCode 1}))
    rw [bgwLaw_setOf_le_vertexCount] at hK1
    calc (n : ℝ≥0∞)
        = n * ν.sizeConditionedLaw n {t | t.degrees ∈ {w : List ℕ | w.IsForestCode 1}} := by
          rw [hone, mul_one]
      _ ≤ n * (C * ((P F)⁻¹ * bgwLaw ν {T | T.vertexCount = n})) := by
          gcongr
          refine (hC n _).trans (mul_le_mul_right ?_ _)
          rw [cond_apply' ht]
          exact mul_le_mul_right hinter _
      _ = C * ((P F)⁻¹ * (n * bgwLaw ν {T | T.vertexCount = n})) := by ring
      _ ≤ C * ((P F)⁻¹ * (K * P F)) := by gcongr
      _ = C * K * ((P F)⁻¹ * P F) := by ring
      _ ≤ C * K := mul_le_of_le_one_right zero_le (ENNReal.inv_mul_le_one _)
  have htop : (⊤ : ℝ≥0∞) ≤ C * K := by
    refine le_of_tendsto (ENNReal.tendsto_nat_nhds_top.comp
      (tendsto_offspringSpan_mul_add_one (ν := ν) (by simp [hcrit]))) ?_
    filter_upwards [eventually_bgwLaw_vertexCount_ne_zero h0] with j hj
    exact hle _ hj
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top (top_le_iff.1 htop)

end TauCeti.Examples.GaltonWatsonPrefixDomination
