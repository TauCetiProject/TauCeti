/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.LinearAlgebra.Lagrange.Interlacing
import TauCeti.MeasureTheory.Integral.Selberg.DixonAnderson
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# The Dirichlet law of the Lagrange weights of interlacing points

Let `a₀, …, aₙ` be strictly monotone nodes and `sⱼ > 0`. Under the Dixon–Anderson density, which
is proportional to `|∏_{i<j} (xⱼ - xᵢ)| ∏ᵢ ∏ⱼ |xᵢ - aⱼ| ^ (sⱼ - 1)` on the points `x₁, …, xₙ` that
strictly interlace the nodes, the Lagrange weights `wⱼ = ∏ᵢ (aⱼ - xᵢ) / ∏_{k ≠ j} (aⱼ - aₖ)` have
the Dirichlet law with parameters `s₀, …, sₙ`. In particular their law does not depend on the
nodes.

Conversely, the zeros of the rational function `∑ⱼ wⱼ / (X - aⱼ)` with Dirichlet weights have the
Dixon–Anderson density. When the `aⱼ` are the eigenvalues of a symmetric matrix and the `wⱼ` the
squares of the first coordinates of its eigenvectors, these zeros are the eigenvalues of the matrix
with its first row and column deleted.

## Main results

* `TauCeti.Probability.lintegral_dirichletMeasure_fin_succ`: integrals against a Dirichlet law on
  `Fin (n + 1)`, in the last `n` coordinates.
* `TauCeti.Probability.lintegral_dixonAnderson_mul_of_strictMono`,
  `TauCeti.Probability.lintegral_dixonAnderson_mul_of_strictAnti`: the integral of a function of
  the Lagrange weights against the Dixon–Anderson density is, up to the value of the Dixon–Anderson
  integral, its integral against the Dirichlet law, for increasing and for decreasing nodes.

## References

* G. W. Anderson, *A short proof of Selberg's generalized beta formula*, Forum Math. 3 (1991),
  415–417.
* P. J. Forrester, E. M. Rains, *Interpretations of some parameter dependent generalizations of
  classical matrix ensembles*, Probab. Theory Related Fields 131 (2005), 1–61, §3.
-/

public section

noncomputable section

open Finset MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ}

/-- Integrals against a Dirichlet law on `Fin (n + 1)`, in the last `n` coordinates: the first
coordinate is `1 - ∑ᵢ wᵢ`. -/
theorem lintegral_dirichletMeasure_fin_succ {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ w, f w ∂dirichletMeasure s =
      ENNReal.ofReal (Real.Gamma (∑ j, s j) / ∏ j, Real.Gamma (s j)) *
        ∫⁻ w in {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1},
          ENNReal.ofReal ((1 - ∑ i, w i) ^ (s 0 - 1) * ∏ i, w i ^ (s i.succ - 1)) *
            f (WithLp.toLp 2 (Fin.cons (1 - ∑ i, w i) w)) := by
  have hregion : MeasurableSet {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    measurability
  set σ := finSuccAboveEquiv (0 : Fin (n + 1))
  have hσ (w : Fin n → ℝ) (i : Fin n) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ w (σ i) = w i :=
    Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) σ w i
  have hσ' (i : Fin n) : ((σ i : {j : Fin (n + 1) // j ≠ 0}) : Fin (n + 1)) = i.succ := by
    simp [σ, finSuccAboveEquiv_apply]
  have hsum (w : Fin n → ℝ) :
      ∑ j, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ w j = ∑ i, w i := by
    rw [← σ.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ hσ w i
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF hs 0,
    (measurable_dirichletChart.measurableEmbedding (dirichletChart_injective 0)).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_dirichletChartPDF s 0)
      (.of_forall fun x ↦ by simp [dirichletChartPDF_eq_ofReal]),
    ← (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hregion]
  refine lintegral_congr fun w ↦ ?_
  have hmem : MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ w ∈ dirichletChartRegion (0 : Fin (n + 1)) ↔
      w ∈ {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1} := by
    rw [mem_dirichletChartRegion_iff, hsum, ← σ.forall_congr_right]
    simp only [hσ, Set.mem_ofPred_eq]
  by_cases hw : w ∈ {w : Fin n → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < 1}
  · have hchart : dirichletChart 0 (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ w) =
        WithLp.toLp 2 (Fin.cons (1 - ∑ i, w i) w) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [hsum]
      · rw [← hσ', dirichletChart_apply_coe, hσ, hσ', PiLp.toLp_apply, Fin.cons_succ]
    have hΓ : 0 ≤ Real.Gamma (∑ j, s j) / ∏ j, Real.Gamma (s j) :=
      div_nonneg (Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty)).le
        (Finset.prod_nonneg fun j _ ↦ (Real.Gamma_pos_of_pos (hs j)).le)
    rw [Set.indicator_of_mem hw, Pi.mul_apply, hchart,
      dirichletChartPDF_of_mem s (hmem.2 hw), hsum, ← mul_assoc, ← ENNReal.ofReal_mul hΓ,
      ← σ.prod_comp]
    simp only [hσ, hσ']
    ring_nf
  · rw [Set.indicator_of_notMem hw, Pi.mul_apply, dirichletChartPDF_of_notMem s (mt hmem.1 hw),
      zero_mul]

/-- **The Lagrange weights of Dixon–Anderson points are Dirichlet distributed**, for increasing
nodes. -/
theorem lintegral_dixonAnderson_mul_of_strictMono {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin n → ℝ | ∀ i, a i.castSucc < x i ∧ x i < a i.succ},
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) *
          f (WithLp.toLp 2 fun j ↦
            Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j)) =
      ENNReal.ofReal ((∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j) *
        ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)) *
          ∫⁻ w, f w ∂dirichletMeasure s := by
  have hbox : {x : Fin n → ℝ | ∀ i, a i.castSucc < x i ∧ x i < a i.succ} =
      Set.univ.pi fun i : Fin n ↦ Set.Ioo (a i.castSucc) (a i.succ) := by
    ext x
    simp only [Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq]
  have hΓ : 0 < Real.Gamma (∑ j, s j) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty)
  have hΓ' : 0 < ∏ j, Real.Gamma (s j) :=
    Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hs j)
  rw [hbox, lintegral_dixonAnderson_mul ha s fun w ↦ f (WithLp.toLp 2 w),
    lintegral_dirichletMeasure_fin_succ hs f, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hΓ'.le hΓ.le) (by positivity))]
  congr 2
  field_simp

/-- **The Lagrange weights of Dixon–Anderson points are Dirichlet distributed**, for decreasing
nodes. -/
theorem lintegral_dixonAnderson_mul_of_strictAnti {a : Fin (n + 1) → ℝ} (ha : StrictAnti a)
    {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin n → ℝ | ∀ i, a i.succ < x i ∧ x i < a i.castSucc},
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) *
          f (WithLp.toLp 2 fun j ↦
            Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j)) =
      ENNReal.ofReal ((∏ j, Real.Gamma (s j)) / Real.Gamma (∑ j, s j) *
        ∏ i, ∏ j ∈ Finset.Ioi i, |a i - a j| ^ (s i + s j - 1)) *
          ∫⁻ w, f w ∂dirichletMeasure s := by
  have hset : MeasurableSet {x : Fin n → ℝ | ∀ i, a i.succ < x i ∧ x i < a i.castSucc} := by
    measurability
  have hset' : MeasurableSet {x : Fin n → ℝ | ∀ i, -a i.castSucc < x i ∧ x i < -a i.succ} := by
    measurability
  have hV (x : Fin n → ℝ) : |(vandermonde (-x)).det| = |(vandermonde x).det| := by
    have h := abs_det_vandermonde_const_mul_add_rpow (-1) 0 x 1
    simpa [Pi.neg_def] using h
  -- Reflect the nodes and the points.
  have h := lintegral_dixonAnderson_mul_of_strictMono (a := fun j ↦ -a j) ha.neg hs f
  simp only [neg_sub_neg, abs_sub_comm (a _) (a _)] at h
  rw [← lintegral_indicator hset', ← lintegral_neg_eq_self] at h
  rw [← lintegral_indicator hset]
  refine Eq.trans (lintegral_congr fun x ↦ ?_) h
  by_cases hx : x ∈ {x : Fin n → ℝ | ∀ i, a i.succ < x i ∧ x i < a i.castSucc}
  · have hx' : -x ∈ {x : Fin n → ℝ | ∀ i, -a i.castSucc < x i ∧ x i < -a i.succ} := fun i ↦
      ⟨neg_lt_neg (hx i).2, neg_lt_neg (hx i).1⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', hV]
    congr 2
    · simp only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    · congr 2
      funext j
      exact (Lagrange.nodalWeight_neg_mul_eval_nodal_neg (by simp) x (mem_univ j)).symm
  · have hx' : -x ∉ {x : Fin n → ℝ | ∀ i, -a i.castSucc < x i ∧ x i < -a i.succ} := fun h ↦
      hx fun i ↦ ⟨neg_lt_neg_iff.1 (h i).2, neg_lt_neg_iff.1 (h i).1⟩
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

end TauCeti.Probability
