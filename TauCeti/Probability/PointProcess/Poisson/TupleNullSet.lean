/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.ProductMeasure

/-!
# Tuples of distinct atoms of a Poisson random measure

Let `N` be a Poisson random measure with σ-finite intensity `Λ` on a space with measurable diagonal.
A family of distinct atoms of `N`, indexed by a finite type `ι`, almost surely avoids any given set
of families that is null for the product measure `Λ^ι`. Such null sets are the exceptional
configurations in statements on general position. The intensity may have atoms, and then the
multiplicities of the atoms of `N` play no role.

When `Λ` is finite, `N` has the law of a Poisson number of independent points with the normalized
law `Q = Λ / Λ(X)`, and any family of distinct indices picks a family of points with law `Q^ι`. A
σ-finite intensity is restricted to the sets of an exhausting sequence of finite intensity.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_pi_eq_zero`: almost surely no family of
  distinct atoms lies in a given `Λ^ι`-null set.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero` specializes this to pairs
  with the measure `Λ ⊗ Λ` on `X × X`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Corollary 4.10, p. 34 (the factorial moment measures `Λ^m`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X} {T : Set (ι → X)}

/-- If no family of points of the sequence `x` with distinct indices lies in a set `T` of injective
families, then `T` is null for the power of the sum of the point masses at `x 0, …, x (n - 1)`. -/
private theorem pi_sum_dirac_apply_eq_zero (hT : MeasurableSet T) (hinj : ∀ p ∈ T, Injective p)
    {x : ℕ → X} (hx : ∀ σ : ι → ℕ, Injective σ → x ∘ σ ∉ T) (n : ℕ) :
    Measure.pi (fun _ : ι ↦ ∑ i ∈ Finset.range n, Measure.dirac (x i)) T = 0 := by
  classical
  rw [Measure.pi_finsetSum (fun _ : ι ↦ Finset.range n) fun _ i ↦ Measure.dirac (x i)]
  simp only [Measure.pi_dirac, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hσ : (fun i ↦ x (σ i)) ∉ T := fun h ↦ hx σ (hinj _ h).of_comp h
  simp [Measure.dirac_apply' _ hT, hσ]

/-- The normalization of a measure `μ` of finite nonzero mass; for other measures the given
probability measure `Q`. -/
private def normalizeOr (Q : ProbabilityMeasure X) (μ : Measure X) : ProbabilityMeasure X :=
  open Classical in
  ⟨if μ univ ≠ 0 ∧ μ univ ≠ ∞ then (μ univ)⁻¹ • μ else Q, by
    split_ifs with h
    · exact ⟨by simp [ENNReal.inv_mul_cancel h.1 h.2]⟩
    · infer_instance⟩

/-- The normalization depends measurably on the measure. -/
private theorem measurable_normalizeOr (Q : ProbabilityMeasure X) :
    Measurable (normalizeOr Q) := by
  classical
  have hu : Measurable fun μ : Measure X ↦ μ univ := Measure.measurable_coe .univ
  refine Measurable.subtype_mk (Measurable.ite ?_ ?_ measurable_const)
  · exact (hu (measurableSet_singleton 0).compl).inter (hu (measurableSet_singleton ∞).compl)
  · simpa only [Measure.restrict_univ] using
      Measure.measurable_inv_smul_restrict (X := X) MeasurableSet.univ

/-- Let `Q` be a probability measure and `T` a `Q^ι`-null set of injective families. For the Poisson
law with intensity `r Q`, almost every `μ` has the property that `T` is null for the power of the
normalization of `μ`. -/
private theorem ae_finitePoissonLaw_pi_normalizeOr (r : ℝ≥0) (Q : ProbabilityMeasure X)
    (hT : MeasurableSet T) (hinj : ∀ p ∈ T, Injective p)
    (hQ : Measure.pi (fun _ : ι ↦ (Q : Measure X)) T = 0) :
    ∀ᵐ μ ∂finitePoissonLaw r (Q : Measure X),
      Measure.pi (fun _ : ι ↦ (normalizeOr Q μ : Measure X)) T = 0 := by
  -- The property is measurable, so it can be checked for a Poisson number of independent points.
  have hG : MeasurableSet {μ : Measure X |
      Measure.pi (fun _ : ι ↦ (normalizeOr Q μ : Measure X)) T = 0} := by
    simp only [← ProbabilityMeasure.toMeasure_pi]
    exact (Measure.measurable_coe hT).comp
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure _
        (measurable_normalizeOr Q)) (measurableSet_singleton 0)
  have hsample : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ (Q : Measure X),
      ∀ σ : ι → ℕ, Injective σ → x ∘ σ ∉ T := by
    refine ae_all_iff.2 fun σ ↦ ?_
    by_cases hσ : Injective σ
    · have := (measurePreserving_infinitePi_pi_comp_of_injective
        (fun _ : ℕ ↦ (Q : Measure X)) hσ).quasiMeasurePreserving.ae
          (measure_eq_zero_iff_ae_notMem.1 hQ)
      exact this.mono fun x hx _ ↦ hx
    · exact .of_forall fun x h ↦ absurd h hσ
  rw [finitePoissonLaw_eq_map_prod_infinitePi]
  refine (ae_map_iff (Measurable.aemeasurable ?_) hG).2 ?_
  · exact measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsample] with z hz
  simp only [normalizeOr, ProbabilityMeasure.coe_mk]
  split_ifs with hn
  · have : IsFiniteMeasure (((∑ i ∈ Finset.range z.1, Measure.dirac (z.2 i)) univ)⁻¹ •
        ∑ i ∈ Finset.range z.1, Measure.dirac (z.2 i)) :=
      Measure.smul_finite _ (ENNReal.inv_ne_top.2 hn.1)
    exact Measure.AbsolutelyContinuous.pi (fun _ ↦ Measure.smul_absolutelyContinuous)
      (pi_sum_dirac_apply_eq_zero hT hinj hz z.1)
  · exact hQ

/-- For a Poisson random measure `N` of finite intensity `Λ` and a `Λ^ι`-null set `T` of injective
families, almost surely no family of atoms of `N` lies in `T`. -/
private theorem ae_notMem_of_pi_eq_zero_of_isFiniteMeasure [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (hT : MeasurableSet T) (hinj : ∀ p ∈ T, Injective p)
    (h0 : Measure.pi (fun _ : ι ↦ Λ) T = 0) :
    ∀ᵐ ω ∂P, ∀ p : ι → X, (∀ i, p i ∈ (N ω).positiveSingletons) → p ∉ T := by
  -- A family of points of positive mass has positive mass for the product measure.
  have hatom {μ : Measure X} [SigmaFinite μ] {p : ι → X} (hp : ∀ i, μ {p i} ≠ 0)
      (hpT : p ∈ T) : Measure.pi (fun _ : ι ↦ μ) T ≠ 0 := fun h ↦ by
    have := measure_mono_null (singleton_subset_iff.2 hpT) h
    rw [Measure.pi_singleton, Finset.prod_eq_zero_iff] at this
    exact this.elim fun i hi ↦ hp i hi.2
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · filter_upwards [h.ae_eq_zero_measure] with ω hω p hp hpT
    simp only [hω, Measure.mem_positiveSingletons_iff] at hp
    exact hatom hp hpT h0
  have : NeZero Λ := ⟨hΛ⟩
  let Q : ProbabilityMeasure X := ⟨(Λ univ)⁻¹ • Λ, inferInstance⟩
  have hΛQ : ((Λ univ).toNNReal : ℝ≥0∞) • (Q : Measure X) = Λ := by
    rw [ProbabilityMeasure.coe_mk, ← join_finitePoissonLaw, ← Measure.finitePoissonLawOf_def,
      Measure.join_finitePoissonLawOf]
  have hP := isPoissonRandomMeasure_finitePoissonLaw (Λ univ).toNNReal (Q : Measure X)
  rw [hΛQ] at hP
  have hlaw := ae_finitePoissonLaw_pi_normalizeOr (Λ univ).toNNReal Q hT hinj
    (Measure.AbsolutelyContinuous.pi (fun _ ↦ Measure.smul_absolutelyContinuous) h0)
  rw [← Measure.map_id (μ := finitePoissonLaw _ _), ← (h.identDistrib hP).map_eq] at hlaw
  filter_upwards [ae_of_ae_map h.measurable.aemeasurable hlaw,
    h.ae_lt_top .univ (measure_lt_top Λ _)] with ω hω hfin p hp hpT
  simp only [Measure.mem_positiveSingletons_iff] at hp
  refine hatom (fun i ↦ ?_) hpT hω
  have hne : N ω univ ≠ 0 := fun h ↦ hp i (measure_mono_null (subset_univ _) h)
  simp [normalizeOr, hne, hfin.ne, hp i]

/-- **Families of distinct atoms avoid null sets.** For a Poisson random measure `N` with σ-finite
intensity `Λ` on a space with measurable diagonal, a finite type `ι` and a set `T` of families
`ι → X` that is null for the product of copies of `Λ`, almost surely no family of distinct atoms of
`N` lies in `T`. -/
theorem IsPoissonRandomMeasure.ae_notMem_of_pi_eq_zero [SigmaFinite Λ] [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) (h0 : Measure.pi (fun _ : ι ↦ Λ) T = 0) :
    ∀ᵐ ω ∂P, ∀ p : ι → X, Injective p → (∀ i, p i ∈ (N ω).positiveSingletons) → p ∉ T := by
  obtain ⟨S, hTS, hS, h0⟩ := exists_measurable_superset_of_null h0
  have hI : MeasurableSet {p : ι → X | Injective p} := by
    simp only [Injective, ofPred_forall]
    refine .iInter fun i ↦ .iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  have (n : ℕ) : IsFiniteMeasure (Λ.restrict (spanningSets Λ n)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top Λ n).ne
  have hn (n : ℕ) := ae_notMem_of_pi_eq_zero_of_isFiniteMeasure (T := S ∩ {p | Injective p})
    (Λ := Λ.restrict (spanningSets Λ n))
    (h.restrict (measurableSet_spanningSets Λ n)) (hS.inter hI) (fun p hp ↦ hp.2)
    (measure_mono_null inter_subset_left
      (nonpos_iff_eq_zero.1 ((Measure.pi_mono (fun _ ↦ Measure.restrict_le_self) S).trans h0.le)))
  filter_upwards [ae_all_iff.2 hn] with ω hω p hp hatom hpT
  -- All the atoms lie in the spanning set whose index is the largest of theirs.
  let n := Finset.univ.sup fun i ↦ spanningSetsIndex Λ (p i)
  refine hω n p (fun i ↦ ?_) ⟨hTS hpT, hp⟩
  have hi : p i ∈ spanningSets Λ n := monotone_spanningSets Λ
    (Finset.le_sup (f := fun i ↦ spanningSetsIndex Λ (p i)) (Finset.mem_univ i))
    (mem_spanningSetsIndex Λ (p i))
  rw [Measure.mem_positiveSingletons_iff,
    Measure.restrict_eq_self _ (singleton_subset_iff.2 hi)]
  exact (Measure.mem_positiveSingletons_iff _ _).1 (hatom i)

/-- **Distinct atoms avoid null sets of pairs.** For a Poisson random measure `N` with σ-finite
intensity `Λ` on a space with measurable diagonal, and a set `B` of pairs with
`(Λ ⊗ Λ)(B) = 0`, almost surely no two distinct atoms `x ≠ y` of `N` form a pair `(x, y) ∈ B`. -/
theorem IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero [SigmaFinite Λ] [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) {B : Set (X × X)} (hB : Λ.prod Λ B = 0) :
    ∀ᵐ ω ∂P, ∀ x ∈ (N ω).positiveSingletons, ∀ y ∈ (N ω).positiveSingletons, x ≠ y →
      (x, y) ∉ B := by
  have h0 := (measurePreserving_finTwoArrow Λ).measure_preimage_equiv B
  filter_upwards [h.ae_notMem_of_pi_eq_zero (h0.trans hB)] with ω hω x hx y hy hxy
  refine hω ![x, y] (Matrix.injective_pair_iff_ne.mpr hxy) ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy

end TauCeti.Probability
