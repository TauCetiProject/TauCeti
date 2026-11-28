/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
public import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian
public import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Weighted.Interval
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Checks for Gaussian clusters

For the Gaussian weight on a finite-dimensional real inner product space `E` and a unit vector `ν`:

* the two half-spaces `({⟪x, ν⟫ < s}, {⟪x, ν⟫ > s})` form a `2`-cluster
  (`TauCeti.Examples.GaussianClusters.halfSpaces`) of total perimeter `φ(s)`
  (`TauCeti.Examples.GaussianClusters.perimeter_halfSpaces`): the hyperplane between them is a null
  set, and the total perimeter of a `2`-cluster is the perimeter of either cell;
* `(E, ∅)` is a `2`-cluster (`TauCeti.Examples.GaussianClusters.univEmpty`) of total perimeter `0`
  and measure vector `(1, 0)`;
* the `1`-cluster `(E)` has total perimeter `0` and measure vector `(1)`, while the half-space
  `{⟪x, ν⟫ < 0}` is not the cell of any `1`-cluster: it leaves the set `{⟪x, ν⟫ ≥ 0}`, which
  has positive measure, uncovered
  (`TauCeti.Examples.GaussianClusters.not_exists_cluster_one_halfSpace`);
* the successive open intervals cut by `a < b` on the line form a `3`-cluster
  (`TauCeti.Examples.GaussianClusters.threeIntervals`) of total perimeter `φ(a) + φ(b)`
  (`TauCeti.Examples.GaussianClusters.perimeter_threeIntervals`);
* overlapping cells such as `((−∞, 1), (0, ∞))` in `ℝ` are excluded by disjointness
  (`TauCeti.Examples.GaussianClusters.not_exists_cluster_Iio_Ioi`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

public noncomputable section

namespace TauCeti.Examples.GaussianClusters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The two half-spaces form a `2`-cluster.** For a unit vector `ν` and a real `s`, the cells
`{⟪x, ν⟫ < s}` and `{⟪x, ν⟫ > s}` form a `2`-cluster for the Gaussian weight. -/
def halfSpaces {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) : Cluster (gaussianWeight E) 2 where
  cell := ![{x | ⟪x, ν⟫ < s}, {x | s < ⟪x, ν⟫}]
  nullMeasurableSet_cell i := by
    have hc : Continuous fun x : E => ⟪x, ν⟫ := continuous_id.inner continuous_const
    fin_cases i
    · exact (isOpen_lt hc continuous_const).measurableSet.nullMeasurableSet
    · exact (isOpen_lt continuous_const hc).measurableSet.nullMeasurableSet
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simpa [disjoint_left] using fun _ => le_of_lt
  volume_compl_iUnion := by
    refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_setOf_inner_eq volume
      (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)) s)
    simp [Fin.forall_fin_two] at hx ⊢
    linarith
  weightedPerimeter_lt_top i := by
    rw [← gaussianPerimeter_def]
    fin_cases i
    · simp [gaussianPerimeter_setOf_inner_lt hν]
    · simp [gaussianPerimeter_setOf_lt_inner hν]

/-- The cells of `halfSpaces hν s` are `{⟪x, ν⟫ < s}` and `{⟪x, ν⟫ > s}`. -/
@[simp]
theorem halfSpaces_cell {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) (i : Fin 2) :
    (halfSpaces hν s).cell i = ![{x | ⟪x, ν⟫ < s}, {x | s < ⟪x, ν⟫}] i :=
  (rfl)

/-- **The total perimeter of the two half-spaces** is `φ(s)`. -/
theorem perimeter_halfSpaces {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (halfSpaces hν s).perimeter = ENNReal.ofReal (gaussianPDFReal 0 1 s) := by
  rw [Cluster.perimeter_eq_weightedPerimeter_cell_zero contDiff_gaussianWeight,
    ← gaussianPerimeter_def]
  exact gaussianPerimeter_setOf_inner_lt hν s

/-- The pair `(E, ∅)` is a `2`-cluster for the Gaussian weight. -/
def univEmpty : Cluster (gaussianWeight E) 2 where
  cell := ![univ, ∅]
  nullMeasurableSet_cell i := by
    fin_cases i
    · exact .univ
    · exact .empty
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact (hij rfl).elim
  volume_compl_iUnion := by
    refine measure_mono_null (fun x hx => ?_) measure_empty
    exact hx (mem_iUnion.2 ⟨0, mem_univ x⟩)
  weightedPerimeter_lt_top i := by
    fin_cases i
    · simp [weightedPerimeter_univ contDiff_gaussianWeight]
    · simp [weightedPerimeter_empty]

/-- The cells of `univEmpty` are `E` and `∅`. -/
@[simp]
theorem univEmpty_cell (i : Fin 2) : (univEmpty (E := E)).cell i = ![univ, ∅] i :=
  (rfl)

/-- The cluster `(E, ∅)` has total perimeter `0`. -/
theorem perimeter_univEmpty : (univEmpty (E := E)).perimeter = 0 := by
  rw [Cluster.perimeter_eq_weightedPerimeter_cell_zero contDiff_gaussianWeight]
  exact weightedPerimeter_univ contDiff_gaussianWeight

/-- The cluster `(E, ∅)` has measure vector `(1, 0)`. -/
theorem weightedMeasure_univEmpty_cell :
    (fun i => weightedMeasure (gaussianWeight E) ((univEmpty (E := E)).cell i)) = ![1, 0] := by
  ext i
  fin_cases i <;> simp [univEmpty_cell, weightedMeasure_def, withDensity_exp_neg_gaussianWeight]

/-- The `1`-cluster `(E)` has total perimeter `0` and measure vector `(1)`. -/
theorem perimeter_univ_and_weightedMeasure_cell :
    (Cluster.univ (contDiff_gaussianWeight (E := E))).perimeter = 0 ∧
      ∀ i, weightedMeasure (gaussianWeight E) ((Cluster.univ (contDiff_gaussianWeight
        (E := E))).cell i) = 1 :=
  ⟨Cluster.perimeter_eq_zero_of_one contDiff_gaussianWeight _, fun i => by
    simp [Cluster.univ_cell, weightedMeasure_def, withDensity_exp_neg_gaussianWeight]⟩

/-- **A half-space is not a `1`-cluster.** No `1`-cluster for the Gaussian weight has the
half-space `{⟪x, ν⟫ < 0}` as its cell: the set `{⟪x, ν⟫ ≥ 0}`, which has positive volume, would be
left uncovered. -/
theorem not_exists_cluster_one_halfSpace (ν : E) :
    ¬ ∃ Ω : Cluster (gaussianWeight E) 1, Ω.cell 0 = {x | ⟪x, ν⟫ < 0} := by
  rintro ⟨Ω, hΩ⟩
  have hc : Continuous fun x : E => ⟪x, ν⟫ := continuous_id.inner continuous_const
  have hpos : 0 < volume {x : E | 0 ≤ ⟪x, ν⟫} := by
    rcases eq_or_ne ν 0 with rfl | hν
    · simpa using isOpen_univ.measure_pos (volume : Measure E) univ_nonempty
    · exact ((isOpen_lt continuous_const hc).measure_pos volume
        ⟨ν, by simpa only [mem_ofPred_eq] using real_inner_self_pos.2 hν⟩).trans_le
          (measure_mono fun x hx => by
            simp only [mem_ofPred_eq] at hx ⊢
            exact hx.le)
  have h0 : volume (Ω.cell 0)ᶜ = 0 := ae_eq_univ.1 (Ω.cell_ae_eq_univ 0)
  rw [hΩ] at h0
  exact hpos.ne' (measure_mono_null (fun x hx => by simpa using hx) h0)

/-- **Overlapping cells are excluded.** No `2`-cluster on `ℝ` has the overlapping cells
`(−∞, 1)` and `(0, ∞)`. -/
theorem not_exists_cluster_Iio_Ioi (W : ℝ → ℝ) :
    ¬ ∃ Ω : Cluster W 2, Ω.cell 0 = Iio 1 ∧ Ω.cell 1 = Ioi 0 := by
  rintro ⟨Ω, h0, h1⟩
  have h : Disjoint (Ω.cell 0) (Ω.cell 1) := Ω.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [h0, h1] at h
  exact disjoint_left.1 h (show (1 / 2 : ℝ) ∈ Iio 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)

private theorem gaussianPerimeter_intervalCells {a b : ℝ} (hab : a < b) (i : Fin 3) :
    gaussianPerimeter (![Iio a, Ioo a b, Ioi b] i) =
      ![ENNReal.ofReal (gaussianPDFReal 0 1 a),
        ENNReal.ofReal (gaussianPDFReal 0 1 a) + ENNReal.ofReal (gaussianPDFReal 0 1 b),
        ENNReal.ofReal (gaussianPDFReal 0 1 b)] i := by
  fin_cases i
  · change gaussianPerimeter (Iio a) = ENNReal.ofReal (gaussianPDFReal 0 1 a)
    simpa [Iio] using gaussianPerimeter_setOf_inner_lt (ν := (1 : ℝ)) (by simp) a
  · change gaussianPerimeter (Ioo a b) =
      ENNReal.ofReal (gaussianPDFReal 0 1 a) + ENNReal.ofReal (gaussianPDFReal 0 1 b)
    have hρ (x : ℝ) : Real.exp (-gaussianWeight ℝ x) = gaussianPDFReal 0 1 x := by
      rw [exp_neg_gaussianWeight_of_norm_eq (Real.norm_eq_abs x),
        Probability.gaussianPDFReal_zero_one]
      simp [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), neg_div]
    rw [gaussianPerimeter_def, Real.weightedPerimeter_Ioo contDiff_gaussianWeight hab, hρ, hρ]
  · change gaussianPerimeter (Ioi b) = ENNReal.ofReal (gaussianPDFReal 0 1 b)
    simpa [Ioi] using gaussianPerimeter_setOf_lt_inner (ν := (1 : ℝ)) (by simp) b

/-- The cells `(−∞, a)`, `(a, b)`, and `(b, ∞)` form a Gaussian cluster when `a < b`.
The omitted endpoints have zero volume. -/
def threeIntervals {a b : ℝ} (hab : a < b) : Cluster (gaussianWeight ℝ) 3 where
  cell := ![Iio a, Ioo a b, Ioi b]
  nullMeasurableSet_cell i := by
    fin_cases i
    · exact measurableSet_Iio.nullMeasurableSet
    · exact measurableSet_Ioo.nullMeasurableSet
    · exact measurableSet_Ioi.nullMeasurableSet
  pairwise_disjoint i j hij := by
    apply disjoint_left.2
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  volume_compl_iUnion := by
    refine measure_mono_null (t := ({a, b} : Set ℝ)) (fun x hx ↦ ?_)
      ((finite_singleton b |>.insert a).countable.measure_zero _)
    have hnot (i : Fin 3) : x ∉ ![Iio a, Ioo a b, Ioi b] i :=
      fun hi ↦ hx (mem_iUnion.2 ⟨i, hi⟩)
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl rfl
    rcases eq_or_ne x b with rfl | hxb
    · exact Or.inr rfl
    by_cases hlt : x < a
    · exact (hnot 0 hlt).elim
    by_cases hub : x < b
    · exact (hnot 1 ⟨lt_of_le_of_ne (le_of_not_gt hlt) hxa.symm, hub⟩).elim
    · exact (hnot 2 (lt_of_le_of_ne (le_of_not_gt hub) hxb.symm)).elim
  weightedPerimeter_lt_top i := by
    rw [← gaussianPerimeter_def, gaussianPerimeter_intervalCells hab]
    fin_cases i <;> simp [ENNReal.add_lt_top]

/-- The cells of the three-interval cluster are the successive open intervals cut by `a` and `b`. -/
@[simp]
theorem threeIntervals_cell {a b : ℝ} (hab : a < b) (i : Fin 3) :
    (threeIntervals hab).cell i = ![Iio a, Ioo a b, Ioi b] i :=
  (rfl)

/-- The total perimeter of the three-interval cluster is `φ(a) + φ(b)`. -/
theorem perimeter_threeIntervals {a b : ℝ} (hab : a < b) :
    (threeIntervals hab).perimeter =
      ENNReal.ofReal (gaussianPDFReal 0 1 a) + ENNReal.ofReal (gaussianPDFReal 0 1 b) := by
  simp only [Cluster.perimeter_def, Fin.sum_univ_three, threeIntervals_cell,
    ← gaussianPerimeter_def,
    gaussianPerimeter_intervalCells hab, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  set pa := ENNReal.ofReal (gaussianPDFReal 0 1 a)
  set pb := ENNReal.ofReal (gaussianPDFReal 0 1 b)
  change (pa + (pa + pb) + pb) / 2 = pa + pb
  rw [show pa + (pa + pb) + pb = (pa + pb) * 2 by ring,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end TauCeti.Examples.GaussianClusters
