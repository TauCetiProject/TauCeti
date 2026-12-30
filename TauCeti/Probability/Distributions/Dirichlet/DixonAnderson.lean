/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.LinearAlgebra.Lagrange.Interlacing
import TauCeti.MeasureTheory.Integral.Selberg.DixonAnderson
import TauCeti.MeasureTheory.Polynomial.Lagrange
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

## Main definitions

* `TauCeti.Probability.interlacingWeight`: the vector of the Lagrange weights.

## Main results

* `TauCeti.Probability.measurable_interlacingWeight`: it is a jointly measurable function of the
  points and the nodes.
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

/-- The Lagrange weights `wⱼ = ∏ᵢ (aⱼ - xᵢ) / ∏_{k ≠ j} (aⱼ - aₖ)` of the points `x₁, …, xₙ` at the
nodes `a₀, …, aₙ`, as a vector of the Euclidean space. If the points strictly interlace the nodes,
then the weights are positive with sum `1`
(`Lagrange.bijOn_nodalWeight_mul_eval_nodal_of_strictMono`). -/
def interlacingWeight (x : Fin n → ℝ) (a : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j)

/-- Defining formula for `TauCeti.Probability.interlacingWeight`. -/
theorem interlacingWeight_def (x : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    interlacingWeight x a = WithLp.toLp 2 fun j ↦
      Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j) :=
  (rfl)

/-- The coordinates of `TauCeti.Probability.interlacingWeight`. -/
@[simp]
theorem interlacingWeight_apply (x : Fin n → ℝ) (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    interlacingWeight x a j = Lagrange.nodalWeight univ a j * (Lagrange.nodal univ x).eval (a j) :=
  (rfl)

/-- The Lagrange weights are jointly measurable in the points and the nodes. -/
@[fun_prop]
theorem measurable_interlacingWeight :
    Measurable fun z : (Fin n → ℝ) × (Fin (n + 1) → ℝ) ↦ interlacingWeight z.1 z.2 := by
  simp only [interlacingWeight_def]
  exact (WithLp.measurable_toLp 2 _).comp
    ((Lagrange.measurable_nodalWeight_mul_eval_nodal univ univ).comp measurable_swap)

/-- **The Lagrange weights of Dixon–Anderson points are Dirichlet distributed**, for increasing
nodes. -/
theorem lintegral_dixonAnderson_mul_of_strictMono {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin n → ℝ | ∀ i, a i.castSucc < x i ∧ x i < a i.succ},
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - a j| ^ (s j - 1)) *
          f (interlacingWeight x a) =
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
  simp only [interlacingWeight_def]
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
          f (interlacingWeight x a) =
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
    · refine PiLp.ext fun j ↦ ?_
      rw [interlacingWeight_apply, interlacingWeight_apply]
      exact (Lagrange.nodalWeight_neg_mul_eval_nodal_neg (by simp) x (mem_univ j)).symm
  · have hx' : -x ∉ {x : Fin n → ℝ | ∀ i, -a i.castSucc < x i ∧ x i < -a i.succ} := fun h ↦
      hx fun i ↦ ⟨neg_lt_neg_iff.1 (h i).2, neg_lt_neg_iff.1 (h i).1⟩
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

end TauCeti.Probability
