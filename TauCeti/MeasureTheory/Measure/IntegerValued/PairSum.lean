/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Pair sums over distinct occurrences of an integer-valued measure

The pair sum `∑^{≠}_{x, y ∈ μ} f(x, y)` of a function `f ≥ 0` over a measure `μ` is the iterated
integral `∫ ∫ f(x, y) (μ - δₓ)(dy) μ(dx)`, in which one occurrence of the point `x` is erased
before the second integration. For a sum of point masses `∑ᵢ δ_{xᵢ}` it is the sum of
`f(xᵢ, xⱼ)` over the ordered pairs of distinct indices `i ≠ j`: a point of multiplicity `k`
contributes `k (k - 1)` pairs with itself. Every σ-finite integer-valued measure on a standard Borel
space is such a sum, so for these the pair sum is additive, countably additive and continuous along
monotone directed families in `f`.

## Main definitions

* `TauCeti.pairSum μ f`: the sum of `f` over ordered pairs of distinct occurrences of `μ`.

## Main results

* `TauCeti.pairSum_sum_dirac`: for `∑ᵢ δ_{xᵢ}`, the pair sum is `∑_{i ≠ j} f(xᵢ, xⱼ)`.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_eq_lintegral_factorialMeasure`: the pair sum
  integrates against the second factorial power.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_add_lintegral_diag`: adding the diagonal
  `∫ f(x, x) dμ` to the pair sum gives the iterated integral `∫ ∫ f(x, y) μ(dy) μ(dx)`.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_indicator_mul`: on a rectangle `A × B` with
  `μ(A ∩ B)` finite, the pair sum is `μ(A) μ(B) - μ(A ∩ B)`.
* `MeasureTheory.Measure.IsIntegerValued.pairSum_add`,
  `MeasureTheory.Measure.IsIntegerValued.pairSum_const_mul`,
  `MeasureTheory.Measure.IsIntegerValued.pairSum_tsum`,
  `MeasureTheory.Measure.IsIntegerValued.pairSum_iSup`: additivity, homogeneity, countable
  additivity and monotone convergence in `f`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 4.1 (sums over pairs of distinct points).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.5)–(4.7), p. 28 (the factorial measure of order two).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The **pair sum** `∑^{≠}_{x, y ∈ μ} f(x, y)` of `f` over the ordered pairs of distinct
occurrences of `μ`: the iterated integral of `f` against `μ` and against the measure `μ - δₓ`,
in which one occurrence of `x` is erased. For a sum of point masses it is the sum of `f` over the
pairs of distinct indices (`TauCeti.pairSum_sum_dirac`). -/
def pairSum (μ : Measure X) (f : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, f x y ∂(μ - Measure.dirac x) ∂μ

theorem pairSum_def (μ : Measure X) (f : X → X → ℝ≥0∞) :
    pairSum μ f = ∫⁻ x, ∫⁻ y, f x y ∂(μ - Measure.dirac x) ∂μ :=
  (rfl)

/-- The zero measure has no pairs. -/
@[simp]
theorem pairSum_zero_measure (f : X → X → ℝ≥0∞) : pairSum (0 : Measure X) f = 0 := by
  simp [pairSum_def]

/-- The zero integrand has zero pair sum. -/
@[simp]
theorem pairSum_zero (μ : Measure X) : pairSum μ (fun _ _ ↦ 0) = 0 := by
  simp [pairSum_def]

/-- A single point mass has no pairs of distinct occurrences. -/
@[simp]
theorem pairSum_dirac [MeasurableSingletonClass X] (a : X) (f : X → X → ℝ≥0∞) :
    pairSum (Measure.dirac a) f = 0 := by
  simp [pairSum_def, lintegral_dirac]

/-- The pair sum is monotone in the function. -/
@[gcongr]
theorem pairSum_mono (μ : Measure X) {f g : X → X → ℝ≥0∞} (h : f ≤ g) :
    pairSum μ f ≤ pairSum μ g :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ h x y

open scoped Classical in
/-- The pair sum of a sum of point masses `∑ᵢ δ_{xᵢ}` is the sum of `f(xᵢ, xⱼ)` over the ordered
pairs of distinct indices `i ≠ j`. Repeated points count once for each pair of their indices. -/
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

/-- For a sum of point masses, the pair sum plus the diagonal sum `∑ᵢ f(xᵢ, xᵢ)` is the sum of
`f(xᵢ, xⱼ)` over all ordered pairs of indices. -/
theorem pairSum_sum_dirac_add_tsum [MeasurableSingletonClass X] {ι : Type*} (x : ι → X)
    (f : X → X → ℝ≥0∞) :
    pairSum (Measure.sum fun i ↦ Measure.dirac (x i)) f + ∑' i, f (x i) (x i) =
      ∑' i, ∑' j, f (x i) (x j) := by
  rw [pairSum_sum_dirac, ← tsum_add]
  exact tsum_congr fun i ↦ by rw [tsum_eq_add_tsum_ite i (f := fun j ↦ f (x i) (x j)),
    add_comm]

end TauCeti

namespace MeasureTheory.Measure.IsIntegerValued

open TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ]

/-- A σ-finite integer-valued measure on a standard Borel space is a sum of point masses, indexed by
a type without a fixed decidable equality, so that the classical one of
`TauCeti.pairSum_sum_dirac` applies. -/
private theorem exists_eq_sum_dirac' (hμ : μ.IsIntegerValued) :
    ∃ (ι : Type) (x : ι → X), μ = Measure.sum fun i ↦ Measure.dirac (x i) :=
  let ⟨x, hx⟩ := hμ.exists_eq_sum_dirac_lt_floor
  ⟨_, x, hx⟩

/-- Adding the diagonal `∫ f(x, x) dμ` to the pair sum of a σ-finite integer-valued measure gives
the iterated integral `∫ ∫ f(x, y) μ(dy) μ(dx)`; `f` need not be measurable. -/
theorem pairSum_add_lintegral_diag (hμ : μ.IsIntegerValued) (f : X → X → ℝ≥0∞) :
    pairSum μ f + ∫⁻ x, f x x ∂μ = ∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ := by
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  simp only [hx, lintegral_sum_measure, lintegral_dirac]
  exact pairSum_sum_dirac_add_tsum x f

open TauCeti.MeasureTheory in
/-- The pair sum is integration against the second factorial power. -/
theorem pairSum_eq_lintegral_factorialMeasure (hμ : μ.IsIntegerValued) (f : X → X → ℝ≥0∞) :
    pairSum μ f = ∫⁻ p, f (p 0) (p 1) ∂μ.factorialMeasure 2 := by
  let t (x y : X) : Fin 2 → X := Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x) y
  have ht0 (a b) : t a b 0 = a := Fin.snoc_apply_zero ..
  have ht1 (a b) : t a b 1 = b := Fin.snoc_last ..
  have ht : Measurable (uncurry t) :=
    (measurable_finSnoc 1).comp ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd)
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  let ν := Measure.sum fun i ↦ (μ - dirac (x i)).map (t (x i))
  have hint (g : (Fin 2 → X) → ℝ≥0∞) :
      ∫⁻ p, g p ∂ν = pairSum μ (fun a b ↦ g (t a b)) := by
    unfold ν
    rw [pairSum_def, lintegral_sum_measure]
    simp only [hx, lintegral_sum_measure, lintegral_dirac]
    refine tsum_congr fun i ↦ ?_
    have he : MeasurableEmbedding (t (x i)) :=
      (ht.of_uncurry_left (x := x i)).measurableEmbedding
        fun a b h ↦ by simpa only [ht1] using congrFun h 1
    exact he.lintegral_map g
  let d (a : X) := t a a
  have hd : Measurable d := ht.comp (measurable_id.prodMk measurable_id)
  have hc : Measurable fun (x : X) (_ : Fin 1) ↦ x := Measurable.of_eval fun _ ↦ measurable_id
  have he : ((μ.factorialMeasure 1).prod μ).map
      (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) = ν + μ.map d := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    have hm : Measurable fun p : (Fin 1 → X) × X ↦ g (Fin.snoc p.1 p.2) :=
      hg.comp (measurable_finSnoc 1 (α := X))
    calc
      _ = ∫⁻ a, ∫⁻ b, g (t a b) ∂μ ∂μ := by
        rw [factorialMeasure_one, lintegral_map hg (measurable_finSnoc _),
          lintegral_prod _ hm.aemeasurable, lintegral_map hm.lintegral_prod_right' hc]
      _ = _ := by
        rw [lintegral_add_measure, hint g, lintegral_map hg hd, hμ.pairSum_add_lintegral_diag]
  -- Cancel the diagonal locally, where its mass is finite.
  have : SigmaFinite (μ.map d) :=
    (hd.measurableEmbedding fun a b h ↦ by simpa only [d, ht1] using congrFun h 1).sigmaFinite_map
  have hdiag : (fun z : Fin 1 → X ↦ Fin.snoc (α := fun _ ↦ X) z (z default)) ∘
      (fun a _ ↦ a) = d := rfl
  have heq : μ.factorialMeasure 2 = ν := by
    rw [factorialMeasure_succ, he, Fintype.sum_unique, factorialMeasure_one,
      map_map (measurable_finSnoc_apply_self _) hc, hdiag]
    refine Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets (μ.map d)) fun n ↦ ?_
    have : IsFiniteMeasure ((μ.map d).restrict (spanningSets (μ.map d) n)) :=
      ⟨by rw [restrict_apply_univ]; exact measure_spanningSets_lt_top _ _⟩
    rw [restrict_sub_eq_restrict_sub_restrict (measurableSet_spanningSets _ _),
      restrict_add, Measure.add_sub_cancel]
  rw [heq, hint]
  simp only [ht0, ht1]

/-- **Pair sums over rectangles**: for measurable `A`, `B` with `μ(A ∩ B)` finite, the number of
ordered pairs of distinct occurrences in `A × B` is `μ(A) μ(B) - μ(A ∩ B)`. -/
theorem pairSum_indicator_mul (hμ : μ.IsIntegerValued) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : μ (A ∩ B) < ∞) :
    pairSum μ (fun x y ↦ A.indicator 1 x * B.indicator 1 y) = μ A * μ B - μ (A ∩ B) := by
  refine ENNReal.eq_sub_of_add_eq hAB.ne ?_
  have hdiag : ∫⁻ x, A.indicator 1 x * B.indicator 1 x ∂μ = μ (A ∩ B) := by
    simp_rw [← lintegral_indicator_one (hA.inter hB), inter_indicator_one, Pi.mul_apply]
  rw [← hdiag, hμ.pairSum_add_lintegral_diag]
  simp_rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB,
    lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]

/-- The pair sum of a σ-finite integer-valued measure is additive in the function. -/
theorem pairSum_add (hμ : μ.IsIntegerValued) (f g : X → X → ℝ≥0∞) :
    pairSum μ (fun x y ↦ f x y + g x y) = pairSum μ f + pairSum μ g := by
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  simp only [hx, pairSum_sum_dirac, ← tsum_add]
  exact tsum_congr fun i ↦ tsum_congr fun j ↦ by split_ifs <;> simp

/-- The pair sum of a σ-finite integer-valued measure commutes with multiplication by a
constant. -/
theorem pairSum_const_mul (hμ : μ.IsIntegerValued) (c : ℝ≥0∞) (f : X → X → ℝ≥0∞) :
    pairSum μ (fun x y ↦ c * f x y) = c * pairSum μ f := by
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  simp only [hx, pairSum_sum_dirac, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

/-- The pair sum of a σ-finite integer-valued measure is countably additive in the function. -/
theorem pairSum_tsum (hμ : μ.IsIntegerValued) {κ : Type*} (f : κ → X → X → ℝ≥0∞) :
    pairSum μ (fun x y ↦ ∑' k, f k x y) = ∑' k, pairSum μ (f k) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  have hite (i j) : (if j = i then 0 else ∑' k, f k (x i) (x j)) =
      ∑' k, if j = i then 0 else f k (x i) (x j) := by
    split_ifs <;> simp
  simp only [hx, pairSum_sum_dirac, hite]
  conv_lhs => enter [1, i]; rw [tsum_comm (α := ℝ≥0∞)]
  rw [tsum_comm (α := ℝ≥0∞)]

/-- **Monotone convergence** for the pair sum of a σ-finite integer-valued measure: for a
monotone directed family, the pair sum of the supremum is the supremum of the pair sums. -/
theorem pairSum_iSup (hμ : μ.IsIntegerValued) {κ : Type*} [Preorder κ] [IsDirectedOrder κ]
    {f : κ → X → X → ℝ≥0∞} (hf : Monotone f) :
    pairSum μ (fun x y ↦ ⨆ n, f n x y) = ⨆ n, pairSum μ (f n) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_eq_sum_dirac' hμ
  have hite (i j) : (if j = i then 0 else ⨆ n, f n (x i) (x j)) =
      ⨆ n, if j = i then 0 else f n (x i) (x j) := by
    split_ifs <;> simp
  have hmono (i j) : Monotone fun n ↦ if j = i then 0 else f n (x i) (x j) :=
    fun _ _ hmn ↦ by split_ifs <;> simp [hf hmn _ _]
  simp only [hx, pairSum_sum_dirac, hite, ENNReal.tsum_iSup_of_monotone (hmono _)]
  exact ENNReal.tsum_iSup_of_monotone fun i _ _ hmn ↦ tsum_le_tsum fun j ↦ hmono i j hmn

end MeasureTheory.Measure.IsIntegerValued
