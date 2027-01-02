/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.Normed.Ring.Lipschitz

/-!
# Positive series of multipliers

The action on the embedded algebra determines a multiplier. The results here use norm
convergence after multiplying on the right by any element of that algebra. For self-adjoint
terms and limit, taking adjoints gives the other half of strict convergence.

## Main declarations

* `TauCeti.CStarAlgebra.mul_mem_coeTwoSidedIdeal_of_summable` and
  `TauCeti.CStarAlgebra.commutator_mem_coeTwoSidedIdeal_of_summable`: a summable
  series of products or commutators in the ideal has its sum in the ideal.
* `TauCeti.CStarAlgebra.exists_isSelfAdjoint_hasSum`:
  uniformly bounded self-adjoint partial sums converging pointwise define a multiplier.
* `TauCeti.CStarAlgebra.exists_nonneg_hasSum`: comparison for positive series.
* `TauCeti.CStarAlgebra.IsStrictlyPositive.hasSum_sub_mul_coe`: convergence to the identity tested
  on a strictly positive element.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti.CStarAlgebra

variable {J : Type*} [NonUnitalCStarAlgebra J]

private theorem mem_coeTwoSidedIdeal_of_summable {ι : Type*} {g : ι → 𝓜(ℂ, J)} {P : 𝓜(ℂ, J)}
    (hg : ∀ i, g i ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    (hP : ∀ x : J, HasSum (fun i => g i * (x : 𝓜(ℂ, J))) (P * x))
    (hs : Summable g) : P ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  have h : ∑' i, g i = P := by
    refine sub_eq_zero.mp (DoubleCentralizer.eq_zero_of_forall_mul_coe_eq_zero fun x => ?_)
    rw [sub_mul, (hs.hasSum.mul_right (x : 𝓜(ℂ, J))).unique (hP x), sub_self]
  exact h ▸ tsum_mem DoubleCentralizer.isClosed_coeTwoSidedIdeal hg

/-- If a series sums pointwise to `P` and its products with `z` form a norm summable series
in the ideal, then `P * z` lies in the ideal. -/
theorem mul_mem_coeTwoSidedIdeal_of_summable {ι : Type*} {g : ι → 𝓜(ℂ, J)}
    {P z : 𝓜(ℂ, J)} (hg : ∀ i, g i * z ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    (hP : ∀ x : J, HasSum (fun i => g i * (x : 𝓜(ℂ, J))) (P * x))
    (hz : Summable fun i => g i * z) : P * z ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  refine mem_coeTwoSidedIdeal_of_summable hg (fun x ↦ ?_) hz
  simp only [mul_assoc, DoubleCentralizer.mul_coe_eq_coe_fst z x]
  exact hP _

/-- A norm summable series of commutators with terms in the ideal gives a commutator in
the ideal for the pointwise sum. -/
theorem commutator_mem_coeTwoSidedIdeal_of_summable {ι : Type*} {g : ι → 𝓜(ℂ, J)}
    {P y : 𝓜(ℂ, J)} (hg : ∀ i, g i * y - y * g i ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J)
    (hP : ∀ x : J, HasSum (fun i => g i * (x : 𝓜(ℂ, J))) (P * x))
    (hy : Summable fun i => g i * y - y * g i) :
    P * y - y * P ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J := by
  refine mem_coeTwoSidedIdeal_of_summable hg (fun x ↦ ?_) hy
  have hyx := hP (y.fst x)
  rw [← DoubleCentralizer.mul_coe_eq_coe_fst] at hyx
  simpa only [sub_mul, mul_assoc] using hyx.sub ((hP x).mul_left y)

/-- Pointwise summability on the embedded algebra defines a map on that algebra. -/
private theorem exists_coe_hasSum {ι : Type*} {f : ι → 𝓜(ℂ, J)}
    (hfx : ∀ x : J, Summable fun n => f n * (x : 𝓜(ℂ, J))) :
    ∃ L : J → J, ∀ x : J, HasSum (fun n => f n * (x : 𝓜(ℂ, J))) (L x) := by
  have hmem : ∀ x : J, ∃ y : J, (y : 𝓜(ℂ, J)) = ∑' n, f n * (x : 𝓜(ℂ, J)) := fun x =>
    DoubleCentralizer.mem_coeTwoSidedIdeal.mp <|
      tsum_mem DoubleCentralizer.isClosed_coeTwoSidedIdeal fun n =>
        DoubleCentralizer.mem_coeTwoSidedIdeal.mpr
          ⟨(f n).fst x, (DoubleCentralizer.mul_coe_eq_coe_fst _ _).symm⟩
  choose L hL using hmem
  exact ⟨L, fun x => (hL x).symm ▸ (hfx x).hasSum⟩

/-- Partial sums of self-adjoint multipliers bounded in norm by `C` which converge on the
embedded algebra determine a self-adjoint multiplier of norm at most `C`. -/
theorem exists_isSelfAdjoint_hasSum {ι : Type*} {f : ι → 𝓜(ℂ, J)} (hf : ∀ n, IsSelfAdjoint (f n))
    {C : ℝ} (hf1 : ∀ s : Finset ι, ‖∑ n ∈ s, f n‖ ≤ C)
    (hfx : ∀ x : J, Summable fun n => f n * (x : 𝓜(ℂ, J))) :
    ∃ N : 𝓜(ℂ, J), IsSelfAdjoint N ∧ ‖N‖ ≤ C ∧
      ∀ x : J, HasSum (fun n => f n * (x : 𝓜(ℂ, J))) (N * x) := by
  obtain ⟨L, hL⟩ := exists_coe_hasSum hfx
  have hLnorm : ∀ x : J, ‖L x‖ ≤ C * ‖x‖ := fun x => by
    rw [← DoubleCentralizer.norm_coe (𝕜 := ℂ)]
    refine le_of_tendsto' (hL x).norm fun s => ?_
    rw [← Finset.sum_mul, ← DoubleCentralizer.norm_coe (𝕜 := ℂ) x]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hf1 s) (norm_nonneg _))
  have hadj : ∀ x y : J, star (L x) * y = star x * L y := fun x y => by
    refine DoubleCentralizer.coe_injective (𝕜 := ℂ) ?_
    rw [DoubleCentralizer.coe_mul, DoubleCentralizer.coe_mul, DoubleCentralizer.coe_star,
      DoubleCentralizer.coe_star]
    refine ((hL x).star.mul_right (y : 𝓜(ℂ, J))).unique
      (((hL y).mul_left (star (x : 𝓜(ℂ, J)))).congr_fun fun n => ?_)
    rw [star_mul, (hf n).star_eq, mul_assoc]
  refine ⟨DoubleCentralizer.ofCentral ℂ L (fun x => star (L (star x)))
    fun x y => by simpa using hadj (star x) y, ?_, ?_, fun x => ?_⟩
  · exact DoubleCentralizer.ext_fst fun x => by simp [DoubleCentralizer.star_fst]
  · rw [← DoubleCentralizer.norm_fst]
    have hC := (norm_nonneg _).trans (hf1 ∅)
    exact ContinuousLinearMap.opNorm_le_bound _ hC fun x => by simpa using hLnorm x
  · rw [DoubleCentralizer.mul_coe_eq_coe_fst, DoubleCentralizer.coe_ofCentral_fst]
    exact hL x

variable [PartialOrder 𝓜(ℂ, J)] [StarOrderedRing 𝓜(ℂ, J)]

/-- The pointwise limit of positive partial sums bounded by `C` lies within `C` of `C • 1`. -/
theorem norm_algebraMap_sub_le_of_hasSum {ι : Type*} {f : ι → 𝓜(ℂ, J)} {N : 𝓜(ℂ, J)}
    (hf0 : ∀ n, 0 ≤ f n) {C : ℝ} (hf : ∀ s : Finset ι, ‖∑ n ∈ s, f n‖ ≤ C)
    (hN : ∀ x : J, HasSum (fun n => f n * (x : 𝓜(ℂ, J))) (N * x)) :
    ‖algebraMap ℝ 𝓜(ℂ, J) C - N‖ ≤ C := by
  have hC := (norm_nonneg _).trans (hf ∅)
  let a := algebraMap ℝ 𝓜(ℂ, J) C
  rw [← DoubleCentralizer.norm_fst]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [← DoubleCentralizer.norm_coe (𝕜 := ℂ), ← DoubleCentralizer.norm_coe (𝕜 := ℂ) x,
    ← DoubleCentralizer.mul_coe_eq_coe_fst, sub_mul]
  refine le_of_tendsto' ((hN x).const_sub (a * x)).norm fun s => ?_
  have hs0 : 0 ≤ ∑ n ∈ s, f n := Finset.sum_nonneg fun n _ => hf0 n
  have hsub : ‖a - ∑ n ∈ s, f n‖ ≤ C :=
    (hs0.isSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le (hf s)).mp hs0
  rw [← Finset.sum_mul, ← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg _))

/-- Suppose `0 ≤ f n ≤ t n`, the partial sums of `f` have norm at most `C`, and `∑ t n * x`
converges for every `x : J`. Then a positive multiplier `N` of norm at most `C` satisfies
`∑ f n * x = N * x` for every `x : J`. -/
theorem exists_nonneg_hasSum {ι : Type*} {f t : ι → 𝓜(ℂ, J)} (hf0 : ∀ n, 0 ≤ f n)
    (hft : ∀ n, f n ≤ t n) {C : ℝ} (hf : ∀ s : Finset ι, ‖∑ n ∈ s, f n‖ ≤ C)
    (htx : ∀ x : J, Summable fun n => t n * (x : 𝓜(ℂ, J))) :
    ∃ N : 𝓜(ℂ, J), 0 ≤ N ∧ ‖N‖ ≤ C ∧
      ∀ x : J, HasSum (fun n => f n * (x : 𝓜(ℂ, J))) (N * x) := by
  obtain ⟨N, hNsa, hN1, hN⟩ := exists_isSelfAdjoint_hasSum (fun n => .of_nonneg (hf0 n)) hf
    fun x => TauCeti.CStarAlgebra.summable_mul_of_nonneg_of_le hf0 hft hf (htx x)
  exact ⟨N, (hNsa.nonneg_iff_norm_algebraMap_sub_le hN1).mpr
    (norm_algebraMap_sub_le_of_hasSum hf0 hf hN), hN1, hN⟩

/-- If increasing contractions starting at zero approximate a strictly positive element
in the sense that `v n * k → k`, their increments sum to the identity on the embedded algebra. -/
theorem IsStrictlyPositive.hasSum_sub_mul_coe [PartialOrder J] {k : J}
    (hk : TauCeti.CStarAlgebra.IsStrictlyPositive k) {v : ℕ → 𝓜(ℂ, J)} (hv0 : v 0 = 0)
    (hv1 : ∀ n, ‖v n‖ ≤ 1) (hmono : ∀ n, v n ≤ v (n + 1))
    (hvk : Tendsto (fun n => v n * (k : 𝓜(ℂ, J))) atTop (𝓝 k)) (x : J) :
    HasSum (fun n => (v (n + 1) - v n) * (x : 𝓜(ℂ, J))) x := by
  have hvk' : Tendsto (fun n => v (n + 1) * (k : 𝓜(ℂ, J))) atTop (𝓝 k) :=
    (tendsto_add_atTop_iff_nat 1).mpr hvk
  have hnorm : ∀ᶠ e in atTop.map fun n => v (n + 1), ‖e‖₊ ≤ 1 :=
    eventually_map.mpr (.of_forall fun n => hv1 (n + 1))
  have hx : (x : 𝓜(ℂ, J)) ∈ closure (Set.range fun a => (k : 𝓜(ℂ, J)) * a) := by
    refine map_mem_closure (DoubleCentralizer.isometry_coe (𝕜 := ℂ)).continuous
      (hk.dense_range_mul_left x) ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a, (DoubleCentralizer.coe_mul k a).symm⟩
  have hvx : Tendsto (fun n => v (n + 1) * (x : 𝓜(ℂ, J))) atTop (𝓝 x) :=
    tendsto_map'_iff.mp <| TauCeti.tendsto_mul_right_of_mem_closure_range_mul_left hnorm
      (tendsto_map'_iff.mpr hvk') hx
  refine TauCeti.CStarAlgebra.hasSum_mul_of_nonneg (fun n => sub_nonneg.mpr (hmono n))
    (TauCeti.CStarAlgebra.norm_sum_sub_le hv0.ge hv1 hmono) fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hvx ε hε).exists
  refine ⟨Finset.range (n + 1), ?_⟩
  rw [Finset.sum_range_sub v, hv0, sub_zero, ← dist_eq_norm']
  exact hn

end TauCeti.CStarAlgebra
