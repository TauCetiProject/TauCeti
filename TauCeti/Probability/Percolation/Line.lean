/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BooleanModel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Probability.PointProcess.Finite.PointMeasure
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The Poisson Boolean model on the line does not percolate

On the line the Poisson Boolean model never percolates: `criticalIntensityAt 1 r = ∞` for every
radius `r`, and in particular the threshold `z₁` is `∞` (`TauCeti.criticalIntensity_one`).

A Poisson random measure has, almost surely, an empty set among any infinite disjoint family of
measurable sets of uniformly bounded intensity
(`TauCeti.Probability.IsPoissonRandomMeasure.ae_exists_eq_zero`): each set is empty with
probability at least `e^{-a}`, independently, so the probability that the first `n` are all
occupied is at most `(1 - e^{-a})^n`. Applied to the intervals `(kL, (k + 1)L)` of length
`L > 2r`, `k ∈ ℤ`, beyond every bound on both sides, it gives gaps longer than `2r` arbitrarily
far out on both sides. An infinite chain of distinct atoms with steps at most `2r` cannot cross
such a gap, so it stays in a bounded interval, which holds only finitely many atoms
(`TauCeti.not_percolates_of_forall_exists_gap`).

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_exists_eq_zero`: some set of an infinite
  disjoint family of bounded intensity receives no point, almost surely.
* `TauCeti.not_percolates_of_forall_exists_gap`: a configuration on the line with empty
  intervals longer than `2r` beyond every bound on both sides does not percolate.
* `TauCeti.ae_not_percolates_of_le_smul_volume`: a Poisson point process on the line whose
  intensity is at most a multiple of Lebesgue measure almost surely does not percolate.
* `TauCeti.criticalIntensityAt_one`, `TauCeti.criticalIntensity_one`: the percolation thresholds
  on the line are `∞`.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  the discussion before Proposition 5.13, p. 206.
* R. Meester and R. Roy, *Continuum Percolation*, Cambridge University Press, 1996, §3.1.
-/

public section

open MeasureTheory Set Function Filter ProbabilityTheory
open TauCeti.Probability (IsPoissonRandomMeasure IsPoissonPointProcess)
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- **An infinite family of disjoint sets of bounded intensity has an empty member.** For a
Poisson random measure and a pairwise disjoint sequence of measurable sets whose intensities are
bounded by some `a < ∞`, almost surely some set of the sequence receives no point: the first `n`
sets are all occupied with probability at most `(1 - e^{-a})^n`. -/
theorem IsPoissonRandomMeasure.ae_exists_eq_zero (h : IsPoissonRandomMeasure P N Λ)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) {a : ℝ≥0∞}
    (ha : a ≠ ∞) (hΛ : ∀ n, Λ (A n) ≤ a) : ∀ᵐ ω ∂P, ∃ n, N ω (A n) = 0 := by
  have := h.isProbabilityMeasure
  have hind := h.iIndepFun_restrict hA hd
  set p : ℝ≥0∞ := (ENNReal.expNeg a : ℝ≥0∞)
  have hp : p ≠ 0 := by simpa [p] using ha
  have hT : MeasurableSet {μ : Measure X | μ univ ≠ 0} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0).compl
  -- Each set is occupied with probability at most `1 - p`.
  have hstep (n : ℕ) :
      P ((fun ω ↦ (N ω).restrict (A n)) ⁻¹' {μ | μ univ ≠ 0}) ≤ 1 - p := by
    have hm : MeasurableSet {ω | N ω (A n) = 0} :=
      ((Measure.measurable_coe (hA n)).comp h.measurable) (measurableSet_singleton 0)
    have hpre : (fun ω ↦ (N ω).restrict (A n)) ⁻¹' {μ | μ univ ≠ 0} = {ω | N ω (A n) = 0}ᶜ := by
      ext ω
      simp
    rw [hpre, prob_compl_eq_one_sub hm, h.measure_apply_eq_zero_eq_expNeg (hA n)]
    exact tsub_le_tsub_left (ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (hΛ n))) 1
  rw [ae_iff]
  simp only [not_exists]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp)) fun n ↦ ?_) zero_le
  calc P {ω | ∀ n, N ω (A n) ≠ 0}
      ≤ P (⋂ i ∈ Finset.range n, (fun ω ↦ (N ω).restrict (A i)) ⁻¹' {μ | μ univ ≠ 0}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [mem_iInter, mem_preimage, mem_ofPred_eq, Measure.restrict_apply_univ]
        exact fun i _ ↦ hω i
    _ = ∏ i ∈ Finset.range n,
        P ((fun ω ↦ (N ω).restrict (A i)) ⁻¹' {μ | μ univ ≠ 0}) :=
      hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ hT
    _ ≤ (1 - p) ^ n := by
      simpa using Finset.prod_le_pow_card (Finset.range n) _ _ fun i _ ↦ hstep i

end TauCeti.Probability

namespace TauCeti

/-! ### Gaps stop chains on the line -/

/-- On the line `EuclideanSpace ℝ (Fin 1)` the distance is that of the coordinates. -/
private theorem dist_eq_abs_sub_apply_zero (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

/-- **Gaps stop percolation on the line.** If beyond every bound, on the right and on the left,
there is an open interval of length `L > 2r` that contains no atom of `γ`, then `γ` does not
percolate at radius `r`: a chain of atoms with steps at most `2r` cannot cross such a gap, so it
stays in a bounded interval, which contains only finitely many atoms. -/
theorem not_percolates_of_forall_exists_gap {γ : PointMeasure (EuclideanSpace ℝ (Fin 1))}
    {r L : ℝ} (hL : 2 * r < L)
    (hright : ∀ a : ℝ, ∃ u, a ≤ u ∧
      (γ : Measure (EuclideanSpace ℝ (Fin 1))) {x | x 0 ∈ Ioo u (u + L)} = 0)
    (hleft : ∀ a : ℝ, ∃ u, u + L ≤ a ∧
      (γ : Measure (EuclideanSpace ℝ (Fin 1))) {x | x 0 ∈ Ioo u (u + L)} = 0) :
    ¬ Percolates r γ := by
  intro hperc
  obtain ⟨s, hs, hat, hstep⟩ := percolates_iff.1 hperc
  obtain ⟨u, hu, hγu⟩ := hright (s 0 0)
  obtain ⟨v, hv, hγv⟩ := hleft (s 0 0)
  have hgap {w : ℝ}
      (hw : (γ : Measure (EuclideanSpace ℝ (Fin 1))) {x | x 0 ∈ Ioo w (w + L)} = 0) (n : ℕ) :
      s n 0 ∉ Ioo w (w + L) :=
    fun h ↦ hat n (measure_mono_null (singleton_subset_iff.2 h) hw)
  -- The chain cannot cross either gap, so it stays in `[v + L, u]`.
  have hmem (n : ℕ) : s n 0 ∈ Icc (v + L) u := by
    induction n with
    | zero => exact ⟨hv, hu⟩
    | succ n ih =>
      have h1 := hstep n
      rw [dist_eq_abs_sub_apply_zero, abs_le] at h1
      refine ⟨not_lt.1 fun h ↦ hgap hγv (n + 1) ⟨by linarith [ih.1], h⟩,
        not_lt.1 fun h ↦ hgap hγu (n + 1) ⟨h, by linarith [ih.2]⟩⟩
  have hfin := γ.isIntegerValued.finite_inter_positiveSingletons
    (isCompact_closedBall (s 0) (u - (v + L))).measure_lt_top.ne
  refine infinite_range_of_injective hs (hfin.subset fun _ ⟨n, hn⟩ ↦ hn ▸ ⟨?_,
    (Measure.mem_positiveSingletons_iff _ _).2 (hat n)⟩)
  rw [Metric.mem_closedBall, dist_eq_abs_sub_apply_zero, abs_sub_le_iff]
  constructor <;> linarith [(hmem n).1, (hmem n).2, (hmem 0).1, (hmem 0).2]

/-! ### The Poisson Boolean model on the line -/

/-- The coordinate of the line `EuclideanSpace ℝ (Fin 1)` preserves Lebesgue measure. -/
private theorem measurePreserving_apply_zero :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin 1))}

/-- **A Poisson point process on the line does not percolate.** If the intensity of a Poisson
point process on the line is at most a finite multiple of Lebesgue measure, then almost surely
its Boolean model does not percolate, at any radius. -/
theorem ae_not_percolates_of_le_smul_volume {Λ : Measure (EuclideanSpace ℝ (Fin 1))}
    {c : ℝ≥0} (hΛ : Λ ≤ (c : ℝ≥0∞) • volume) (h : IsPoissonPointProcess P N Λ) (r : ℝ) :
    ∀ᵐ ω ∂P, ¬ Percolates r (N ω) := by
  set L := 2 * |r| + 1
  have hL : 2 * r < L := by linarith [le_abs_self r]
  have hL0 : 0 < L := by positivity
  set G : ℤ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦ {x | x 0 ∈ Ioo (k * L) (k * L + L)}
  have hG (k : ℤ) : MeasurableSet (G k) :=
    measurePreserving_apply_zero.measurable measurableSet_Ioo
  have hGd : Pairwise (Disjoint on G) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun x ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ?_
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
      nlinarith
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      nlinarith
  have hΛG (k : ℤ) : Λ (G k) ≤ c * ENNReal.ofReal L := by
    refine (Measure.le_iff'.1 hΛ _).trans_eq ?_
    rw [show G k = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Ioo (k * L) (k * L + L) from rfl,
      smul_apply, smul_eq_mul, measurePreserving_apply_zero.measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo, add_sub_cancel_left]
  -- Almost surely there are gaps beyond every bound, on both sides.
  have hside (g : ℕ → ℤ) (hg : Injective g) : ∀ᵐ ω ∂P, ∃ n, (N ω : Measure _) (G (g n)) = 0 :=
    h.ae_exists_eq_zero (fun n ↦ hG (g n)) (hGd.comp_of_injective hg)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) fun n ↦ hΛG (g n)
  have hR : ∀ᵐ ω ∂P, ∀ m : ℤ, ∃ n : ℕ, (N ω : Measure _) (G (m + n)) = 0 :=
    ae_all_iff.2 fun m ↦ hside (fun n ↦ m + n) fun a b hab ↦ by simpa using hab
  have hL' : ∀ᵐ ω ∂P, ∀ m : ℤ, ∃ n : ℕ, (N ω : Measure _) (G (m - n)) = 0 :=
    ae_all_iff.2 fun m ↦ hside (fun n ↦ m - n) fun a b hab ↦ by simpa using hab
  filter_upwards [hR, hL'] with ω hR hL'
  refine not_percolates_of_forall_exists_gap hL (fun a ↦ ?_) (fun a ↦ ?_)
  · obtain ⟨n, hn⟩ := hR ⌈a / L⌉
    refine ⟨((⌈a / L⌉ + n : ℤ) : ℝ) * L, ?_, hn⟩
    have h1 := Int.le_ceil (a / L)
    have h2 : (⌈a / L⌉ : ℝ) ≤ ((⌈a / L⌉ + n : ℤ) : ℝ) := by
      push_cast
      linarith [n.cast_nonneg' (α := ℝ)]
    calc a = a / L * L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans h2) hL0.le
  · obtain ⟨n, hn⟩ := hL' (⌊a / L⌋ - 1)
    refine ⟨((⌊a / L⌋ - 1 - n : ℤ) : ℝ) * L, ?_, hn⟩
    have h1 := Int.floor_le (a / L)
    have h2 : ((⌊a / L⌋ - 1 - n : ℤ) : ℝ) + 1 ≤ ⌊a / L⌋ := by
      push_cast
      linarith [n.cast_nonneg' (α := ℝ)]
    calc ((⌊a / L⌋ - 1 - n : ℤ) : ℝ) * L + L = (((⌊a / L⌋ - 1 - n : ℤ) : ℝ) + 1) * L := by ring
      _ ≤ a / L * L := mul_le_mul_of_nonneg_right (h2.trans h1) hL0.le
      _ = a := by field_simp

/-- **The Poisson Boolean model on the line does not percolate**: `criticalIntensityAt 1 r = ∞`
for every radius `r`. -/
@[simp]
theorem criticalIntensityAt_one (r : ℝ) : criticalIntensityAt 1 r = ∞ := by
  refine top_unique (le_criticalIntensityAt fun z Q hQ hpos ↦ ?_)
  have hae := ae_not_percolates_of_le_smul_volume le_rfl hQ r
  rw [ae_iff] at hae
  simp only [not_not, id_eq] at hae
  exact absurd hae hpos.ne'

/-- **The percolation threshold on the line**: `z₁ = ∞`. -/
@[simp]
theorem criticalIntensity_one : criticalIntensity 1 = ∞ := by
  rw [criticalIntensity_def, criticalIntensityAt_one]

end TauCeti
