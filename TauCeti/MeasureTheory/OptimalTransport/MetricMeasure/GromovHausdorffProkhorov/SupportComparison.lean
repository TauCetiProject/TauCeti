/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.SupportConvergence
import Mathlib.Order.Filter.AtTopBot.ModEq
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Convergence of whole carriers and convergence on supports

A sequence of compact metric probability spaces can converge in `TauCeti.GHPSpace`, where the whole
carriers count, or in the measured Gromov–Hausdorff sense on supports
(`TauCeti.TendstoMeasuredGHOnSupports`), where a space counts only through the support of its
measure. This file shows that neither convergence implies the other, even for measures on one fixed
compact carrier.

* Points of the carrier can leave the support in the limit. If `ν` does not have full support, it
  is a limit in `TauCeti.GHPSpace` of measures of full support on the same carrier, and these never
  converge to `ν` on supports.
* The supports do not determine the carrier around them. All point masses on `[0, 1]` have the same
  support up to isometry, but the classes of the point masses at `0` and at `1 / 2` differ, so a
  sequence alternating between them converges on supports and not in `TauCeti.GHPSpace`.

## Main results

* `TauCeti.exists_tendsto_toGHPSpace_not_tendstoMeasuredGHOnSupports`: convergence of classes
  without convergence on supports, to any measure that does not have full support.
* `TauCeti.exists_tendstoMeasuredGHOnSupports_not_tendsto_toGHPSpace`: convergence on supports
  without convergence of classes, for point masses on the unit interval.

## References

* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553, Section 5, for the two notions of
  equivalence of measured spaces, by their supports or by their whole carriers.
* H. He and M. Winkel, *Gromov–Hausdorff–Prokhorov convergence of vertex cut-trees of n-leaf
  Galton–Watson trees*, arXiv:1704.00044v1, Appendix A, pp. 19–20, for the contrast between
  classes of whole carriers and classes of supports.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal unitInterval

universe u

namespace TauCeti

/-- **Convergence of classes does not imply convergence on supports.** On a compact metric space
`X`, every probability measure `ν` without full support is the limit, in the
Gromov–Hausdorff–Prokhorov space, of measures of full support on `X`, which do not converge to `ν`
in the measured Gromov–Hausdorff sense on supports. -/
theorem exists_tendsto_toGHPSpace_not_tendstoMeasuredGHOnSupports {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {ν : ProbabilityMeasure X}
    (hν : (ν : Measure X).support ≠ univ) :
    ∃ μ : ℕ → ProbabilityMeasure X, (∀ n, (μ n : Measure X).support = univ) ∧
      Tendsto (fun n ↦ toGHPSpace X (μ n)) atTop (𝓝 (toGHPSpace X ν)) ∧
      ¬ TendstoMeasuredGHOnSupports μ ν := by
  obtain ⟨ρ, _, _⟩ := Measure.exists_isProbabilityMeasure_isOpenPosMeasure X
  -- Mix `ν` with a vanishing proportion `t n` of a measure `ρ` of full support.
  let t (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have ht (n : ℕ) : 1 - t n + t n = 1 := tsub_add_cancel_of_le (by simp [t])
  have ht0 (n : ℕ) : t n ≠ 0 := by simp [t]
  let μ (n : ℕ) : ProbabilityMeasure X := ProbabilityMeasure.convexComb (ht n) ν ⟨ρ, inferInstance⟩
  have hμ (n : ℕ) : (μ n : Measure X) = (1 - t n) • (ν : Measure X) + t n • ρ :=
    ProbabilityMeasure.toMeasure_convexComb (ht n) ν ⟨ρ, inferInstance⟩
  have hfull (n : ℕ) : (μ n : Measure X).support = univ := by
    rw [hμ, Measure.support_add, Measure.support_smul_measure _ ρ (ht0 n),
      Measure.support_eq_univ (μ := ρ), union_univ]
  have hdist (n : ℕ) : edist (toGHPSpace X (μ n)) (toGHPSpace X ν) ≤ t n := by
    have hπ := (Measure.isCoupling_diagonalCoupling (ν : Measure X)).smul_add_smul_left
      (isCoupling_prod ρ (ν : Measure X)) (ht n)
    rw [ProbabilityMeasure.edist_toGHPSpace, hμ]
    refine (ghpEDist_le_levyProkhorovEDist _ _).trans
      (hπ.levyProkhorovEDist_le_measure_compl_diagonal.trans ?_)
    rw [add_apply, smul_apply, smul_apply,
      Measure.diagonalCoupling_apply _ measurableSet_diagonal.compl]
    simpa using mul_le_of_le_one_right' prob_le_one
  refine ⟨μ, hfull, tendsto_iff_edist_tendsto_0.2 ?_, fun h ↦ hν ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero) (fun _ ↦ zero_le) hdist
  · exact h.support_eq_univ tendsto_const_nhds (Frequently.of_forall hfull)

/-- **Convergence on supports does not imply convergence of classes.** On the unit interval there is
a sequence of probability measures that converges in the measured Gromov–Hausdorff sense on
supports, but whose classes have no limit at all in the Gromov–Hausdorff–Prokhorov space: the point
masses alternately at `0` and at `1 / 2`. -/
theorem exists_tendstoMeasuredGHOnSupports_not_tendsto_toGHPSpace :
    ∃ (μ : ℕ → ProbabilityMeasure I) (ν : ProbabilityMeasure I),
      TendstoMeasuredGHOnSupports μ ν ∧
      ∀ p, ¬ Tendsto (fun n ↦ toGHPSpace I (μ n)) atTop (𝓝 p) := by
  -- No isometry of the interval onto itself sends `0` to `1 / 2`: the point `1` is at distance `1`
  -- from `0`, and no point is that far from `1 / 2`.
  have hne : toGHPSpace I (diracProba 0) ≠ toGHPSpace I (diracProba unitInterval.half) := fun h ↦ by
    obtain ⟨e, he⟩ : ∃ e : I ≃ᵢ I, e 0 = unitInterval.half := by simpa using h
    have h1 := e.dist_eq 0 1
    simp only [he, Subtype.dist_eq, Real.dist_eq, unitInterval.coe_half] at h1
    norm_num at h1
    grind
  let x (n : ℕ) : I := if Even n then 0 else unitInterval.half
  refine ⟨fun n ↦ diracProba (x n), diracProba 0, tendstoMeasuredGHOnSupports_diracProba x 0,
    fun p hp ↦ hne ?_⟩
  -- Each of the two classes occurs infinitely often, so the limit would be equal to both.
  have h0 : p = toGHPSpace I (diracProba 0) :=
    tendsto_nhds_unique_of_frequently_eq hp tendsto_const_nhds
      (Nat.frequently_even.mono fun n hn ↦ by simp [x, hn])
  have h1 : p = toGHPSpace I (diracProba unitInterval.half) :=
    tendsto_nhds_unique_of_frequently_eq hp tendsto_const_nhds
      (Nat.frequently_odd.mono fun n hn ↦ by simp [x, Nat.not_even_iff_odd.2 hn])
  exact h0.symm.trans h1

end TauCeti
