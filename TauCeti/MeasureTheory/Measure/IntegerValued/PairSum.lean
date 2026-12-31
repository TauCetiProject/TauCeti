/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Pair sums over distinct occurrences of a measure

The pair sum `∑^{≠}_{x, y ∈ μ} f(x, y)` of a function `f ≥ 0` over a measure `μ` is the iterated
integral `∫ ∫ f(x, y) (μ - δₓ)(dy) μ(dx)`, in which one occurrence of the point `x` is erased
before the second integration. When singletons are measurable, for a sum of point masses
`∑ᵢ δ_{xᵢ}` it is the sum of
`f(xᵢ, xⱼ)` over ordered pairs of distinct indices `i ≠ j`: a point of multiplicity `k`
contributes `k (k - 1)` pairs with itself. Every σ-finite integer-valued measure on a standard Borel
space is such a sum, and for these the pair sum of `f` is its integral against the second factorial
power `μ⁽²⁾` (`MeasureTheory.Measure.factorialMeasure`), so that all rules for integrals apply to
it. No topology is involved.

## Main definitions

* `MeasureTheory.Measure.pairSum μ f`: sum over ordered pairs of distinct occurrences.

## Main results

The two sums of point masses below assume measurable singletons. The integer-valued measure
results assume a standard Borel space and, except for the rectangle formula, σ-finiteness.

* `MeasureTheory.Measure.pairSum_sum_dirac`: for `∑ᵢ δ_{xᵢ}`, the pair sum is `∑_{i ≠ j} f(xᵢ, xⱼ)`.
* `MeasureTheory.Measure.pairSum_sum_dirac_add_tsum`: adding the diagonal gives all pairs.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_add_lintegral_diag`: adding the diagonal
  `∫ f(x, x) dμ` to the pair sum gives the iterated integral `∫ ∫ f(x, y) μ(dy) μ(dx)`.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_eq_lintegral_factorialMeasure`: the pair sum is
  the integral against the second factorial power.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_indicator_mul`: on a measurable rectangle `A × B`
  with `μ(A ∩ B)` finite, the pair sum is `μ(A) μ(B) - μ(A ∩ B)`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 4.1 (sums over pairs of distinct points).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.5)–(4.7), p. 28 (the factorial measure of order two).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The **pair sum** `∑^{≠}_{x, y ∈ μ} f(x, y)` of `f` over the ordered pairs of distinct
occurrences of `μ`: the iterated integral of `f` against `μ` and against the measure `μ - δₓ`,
in which one occurrence of `x` is erased. For a sum of point masses on a space with measurable
singletons it sums `f` over distinct indices (`MeasureTheory.Measure.pairSum_sum_dirac`). -/
def pairSum (μ : Measure X) (f : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, f x y ∂(μ - Measure.dirac x) ∂μ

theorem pairSum_def (μ : Measure X) (f : X → X → ℝ≥0∞) :
    pairSum μ f = ∫⁻ x, ∫⁻ y, f x y ∂(μ - Measure.dirac x) ∂μ :=
  (rfl)

/-- The zero measure has no pairs. -/
@[simp]
theorem pairSum_zero_measure (f : X → X → ℝ≥0∞) : pairSum (0 : Measure X) f = 0 := by
  simp [pairSum_def]

/-- The pair sum of the zero function is zero. -/
@[simp]
theorem pairSum_zero (μ : Measure X) : pairSum μ (fun _ _ ↦ 0) = 0 := by
  simp [pairSum_def]

/-- A single point mass has no pairs of distinct occurrences. -/
@[simp]
theorem pairSum_dirac (a : X) (f : X → X → ℝ≥0∞) : pairSum (Measure.dirac a) f = 0 := by
  rw [pairSum_def]
  refine nonpos_iff_eq_zero.mp ((lintegral_dirac_le a _).trans ?_)
  simp

/-- The pair sum is monotone in the function. -/
@[gcongr]
theorem pairSum_mono (μ : Measure X) {f g : X → X → ℝ≥0∞}
    (h : ∀ x y, f x y ≤ g x y) :
    pairSum μ f ≤ pairSum μ g :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ h x y

/-- A finite constant factors out of a pair sum, even for nonmeasurable functions. -/
theorem pairSum_const_mul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ∞) (f : X → X → ℝ≥0∞) :
    pairSum μ (fun x y ↦ c * f x y) = c * pairSum μ f := by
  simp_rw [pairSum_def, lintegral_const_mul' c _ hc]

/-- Restricting the measure to a measurable window keeps exactly the pairs in that window. -/
theorem pairSum_restrict (μ : Measure X) {W : Set X} (hW : MeasurableSet W)
    (f : X → X → ℝ≥0∞) :
    pairSum (μ.restrict W) f =
      pairSum μ fun x y ↦ W.indicator 1 x * W.indicator 1 y * f x y := by
  classical
  rw [pairSum_def, pairSum_def, ← lintegral_indicator hW]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ W
  · have he : (μ - dirac x).restrict W = μ.restrict W - dirac x := by
      rw [restrict_sub_eq_restrict_sub_restrict hW, restrict_dirac' hW, ite_eq_left hx]
    rw [indicator_of_mem hx, ← he, ← lintegral_indicator hW]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ W <;> simp [hx, hy]
  · simp [hx]

open scoped Classical in
/-- With measurable singletons, the pair sum of a sum of point masses `∑ᵢ δ_{xᵢ}` is the sum of
`f(xᵢ, xⱼ)` over ordered pairs of distinct indices `i ≠ j`. Repeated points count separately. -/
theorem pairSum_sum_dirac [MeasurableSingletonClass X] {ι : Type*} (x : ι → X)
    (f : X → X → ℝ≥0∞) :
    pairSum (Measure.sum fun i ↦ Measure.dirac (x i)) f =
      ∑' i, ∑' j, if j = i then 0 else f (x i) (x j) := by
  rw [pairSum_def, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  -- Erasing the occurrence `i` leaves the point masses at the other indices.
  have hsplit : Measure.sum (fun j ↦ Measure.dirac (x j)) =
      Measure.sum (fun j ↦ if j = i then 0 else Measure.dirac (x j)) + Measure.dirac (x i) := by
    ext s hs
    rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
      tsum_eq_add_tsum_ite i, add_comm]
    simp only [apply_ite (fun μ : Measure X ↦ μ s), FunLike.coe_zero, Pi.zero_apply]
  rw [lintegral_dirac, hsplit, Measure.add_sub_cancel, lintegral_sum_measure]
  refine tsum_congr fun j ↦ ?_
  split_ifs <;> simp [lintegral_dirac]

/-- With measurable singletons, the pair sum plus the diagonal sum `∑ᵢ f(xᵢ, xᵢ)` is the sum of
`f(xᵢ, xⱼ)` over all ordered pairs of indices. -/
theorem pairSum_sum_dirac_add_tsum [MeasurableSingletonClass X] {ι : Type*} (x : ι → X)
    (f : X → X → ℝ≥0∞) :
    pairSum (Measure.sum fun i ↦ Measure.dirac (x i)) f + ∑' i, f (x i) (x i) =
      ∑' i, ∑' j, f (x i) (x j) := by
  rw [pairSum_sum_dirac, ← tsum_add]
  exact tsum_congr fun i ↦ by rw [tsum_eq_add_tsum_ite i (f := fun j ↦ f (x i) (x j)),
    add_comm]

end MeasureTheory.Measure

namespace MeasureTheory.Measure.IsIntegerValued

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}

/-- Adding the diagonal `∫ f(x, x) dμ` to the pair sum of a σ-finite integer-valued measure gives
the iterated integral `∫ ∫ f(x, y) μ(dy) μ(dx)`; `f` need not be measurable. -/
theorem pairSum_add_lintegral_diag [SigmaFinite μ] (hμ : μ.IsIntegerValued)
    (f : X → X → ℝ≥0∞) :
    pairSum μ f + ∫⁻ x, f x x ∂μ = ∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ := by
  obtain ⟨x, hx⟩ := hμ.exists_eq_sum_dirac_lt_floor
  rw [hx]
  simp only [lintegral_sum_measure, lintegral_dirac]
  exact pairSum_sum_dirac_add_tsum x f

/-- **Pair sums and the second factorial power.** The pair sum of `f` over a σ-finite
integer-valued measure `μ` is the integral of `f(z₀, z₁)` against the second factorial power
`μ⁽²⁾`; `f` need not be measurable. -/
theorem pairSum_eq_lintegral_factorialMeasure [SigmaFinite μ] (hμ : μ.IsIntegerValued)
    (f : X → X → ℝ≥0∞) :
    pairSum μ f = ∫⁻ z, f (z 0) (z 1) ∂μ.factorialMeasure 2 := by
  classical
  obtain ⟨x, hx⟩ := hμ.exists_eq_sum_dirac_lt_floor
  -- The pairs of distinct indices, as a measure on two-entry tuples.
  let τ : Measure (Fin 2 → X) := .sum fun i ↦ .sum fun j ↦
    if j = i then 0 else dirac ![x i, x j]
  have hτ (g : (Fin 2 → X) → ℝ≥0∞) : ∫⁻ z, g z ∂τ = pairSum μ fun a b ↦ g ![a, b] := by
    rw [hx, pairSum_sum_dirac]
    simp only [τ, lintegral_sum_measure]
    refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
    split_ifs <;> simp
  have hdiag : Measurable fun a : X ↦ ![a, a] :=
    measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_id, measurable_id⟩)
  have hpair : Measurable fun p : X × X ↦ ![p.1, p.2] :=
    measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_fst, measurable_snd⟩)
  -- Together with the diagonal they give all pairs.
  have hsplit : (μ.prod μ).map (fun p ↦ ![p.1, p.2]) = τ + μ.map fun a ↦ ![a, a] := by
    refine ext_of_lintegral _ fun g hg ↦ ?_
    rw [lintegral_add_measure, hτ, lintegral_map hg hdiag, lintegral_map hg hpair,
      lintegral_prod (fun p : X × X ↦ g ![p.1, p.2]) (hg.comp hpair).aemeasurable,
      hμ.pairSum_add_lintegral_diag]
  have : SigmaFinite (μ.map fun a ↦ ![a, a]) := by
    refine SigmaFinite.of_map _ (measurable_pi_apply 0).aemeasurable ?_
    rw [map_map (measurable_pi_apply 0) hdiag]
    simpa [Function.comp_def]
  rw [factorialMeasure_two, hsplit, add_sub_cancel_of_sigmaFinite, hτ]
  simp

/-- **Pair sums over rectangles**: for measurable `A`, `B` with `μ(A ∩ B)` finite, the number of
ordered pairs of distinct occurrences in `A × B` of an integer-valued measure `μ` is
`μ(A) μ(B) - μ(A ∩ B)`. -/
theorem pairSum_indicator_mul (hμ : μ.IsIntegerValued) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : μ (A ∩ B) < ∞) :
    pairSum μ (fun x y ↦ A.indicator 1 x * B.indicator 1 y) = μ A * μ B - μ (A ∩ B) := by
  refine ENNReal.eq_sub_of_add_eq hAB.ne ?_
  -- Almost every point of `B` is counted in `μ(B)`, so its erased occurrence can be put back.
  have hB1 : ∀ᵐ x ∂μ, B.indicator 1 x ≤ μ B := by
    rcases eq_or_ne (μ B) 0 with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simp [hx]
    · exact .of_forall fun x ↦ (indicator_le_self' (by simp) x).trans (hμ.one_le_apply h0)
  rw [pairSum_def, ← lintegral_indicator_one (hA.inter hB),
    ← lintegral_add_right _ (measurable_one.indicator (hA.inter hB)),
    ← lintegral_indicator_one hA, ← lintegral_mul_const _ (measurable_one.indicator hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hB1, hμ.ae_sub_dirac_apply hB] with x hx hsub
  rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB, hsub,
    inter_indicator_one, Pi.mul_apply, ← mul_add, tsub_add_cancel_of_le hx]

end MeasureTheory.Measure.IsIntegerValued
