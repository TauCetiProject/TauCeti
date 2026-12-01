/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Combinatorics.Optimization.MaxCut.GoemansWilliamsonConstant
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Cuts
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Sheppard

/-!
# The semidefinite relaxation of Max-Cut and hyperplane rounding

The semidefinite relaxation of Max-Cut for a real weight matrix `w` maximizes
`cutRelaxation w X = ∑ i, ∑ j, w i j * (1 - X i j) / 4` over the **elliptope**, the set of real
positive semidefinite matrices `X` with unit diagonal. These are exactly the Gram matrices
`X i j = ⟪u i, u j⟫` of families of unit vectors. For symmetric `w`, the cut weight of a
configuration `x` is the value of the relaxation at the rank-one matrix of its spins, so the
relaxation bounds every cut from above.

Goemans and Williamson round a family of unit vectors `u` to a cut by a random hyperplane: for a
standard Gaussian vector `g`, `hyperplaneCut u g` puts `i` on the `true` side when `⟪g, u i⟫ < 0`.
By the one-sided form of Sheppard's formula, an ordered pair `(i, j)` is cut from the `true` to the
`false` side with probability `arccos ⟪u i, u j⟫ / (2π)`, which for nonnegative weights is at
least `gwConstant` times its contribution `(1 - ⟪u i, u j⟫) / 4` to the relaxation. Hence the
expected weight of the rounded cut is at least `gwConstant` times the value of the relaxation at
the Gram matrix of `u`, and some cut does at least as well. Since the elliptope is compact, the
relaxation attains its maximum, and the maximum cut weight lies between `gwConstant` times that
maximum and the maximum itself.

All statements are for sums over ordered pairs, so the rounding guarantee needs no symmetry of
`w`; only the comparison of cuts with the relaxation uses it.

## Main definitions

* `TauCeti.elliptope`: the positive semidefinite real matrices with unit diagonal.
* `TauCeti.cutRelaxation`: the objective `∑ i, ∑ j, w i j * (1 - X i j) / 4`.
* `TauCeti.hyperplaneCut`: the configuration cut out of a family of vectors by a hyperplane.

## Main results

* `TauCeti.mem_elliptope_iff_exists_eq_gram`: the elliptope consists of the Gram matrices of
  families of unit vectors; `TauCeti.isCompact_elliptope`: it is compact;
  `TauCeti.exists_isMaxOn_cutRelaxation`: the relaxation attains its maximum on it.
* `Matrix.IsSymm.cutWeight_eq_cutRelaxation`: for symmetric `w`, the cut weight of `x` is the
  relaxation at the rank-one matrix of the spins of `x`, which lies in the elliptope.
* `TauCeti.integral_cutWeight_hyperplaneCut`: the expected weight of the hyperplane cut is
  `∑ i, ∑ j, w i j * (arccos ⟪u i, u j⟫ / (2π))`.
* `TauCeti.gwConstant_mul_cutRelaxation_le_integral`: for nonnegative weights, the expected weight
  of the hyperplane cut is at least `gwConstant` times the relaxation at the Gram matrix.
* `TauCeti.exists_gwConstant_mul_cutRelaxation_le_cutWeight`: for nonnegative weights, every point
  of the elliptope is beaten, up to the factor `gwConstant`, by some cut.
* `TauCeti.gwConstant_mul_cutRelaxation_le_iSup_cutWeight`,
  `TauCeti.iSup_cutWeight_le_cutRelaxation`: the maximum cut weight lies between `gwConstant`
  times the maximum of the relaxation and that maximum.

## References

* M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming*, J. ACM **42** (1995), 1115–1145.
* D. P. Williamson and D. B. Shmoys, *The design of approximation algorithms*, Cambridge
  University Press, 2011, Section 6.2, Theorem 6.9.
* M. Laurent and S. Poljak, *On a positive semidefinite relaxation of the cut polytope*, Linear
  Algebra Appl. **223/224** (1995), 439–461, for the elliptope.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### The elliptope and the relaxation -/

section Elliptope

variable {ι : Type*}

variable (ι) in
/-- The **elliptope**: the real positive semidefinite matrices with unit diagonal. It is the
feasible set of the semidefinite relaxation of Max-Cut, and consists of the Gram matrices of
families of unit vectors (`TauCeti.mem_elliptope_iff_exists_eq_gram`). -/
def elliptope : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem mem_elliptope_iff {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ X.PosSemidef ∧ ∀ i, X i i = 1 :=
  Iff.rfl

/-- The Gram matrix of a family of unit vectors lies in the elliptope. -/
theorem gram_mem_elliptope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) : gram ℝ u ∈ elliptope ι :=
  ⟨posSemidef_gram ℝ u, fun i ↦ by simp [hu]⟩

/-- The rank-one matrix of the spins of a configuration lies in the elliptope. -/
theorem vecMulVec_spin_mem_elliptope (x : ι → Bool) :
    vecMulVec (spin x) (spin x) ∈ elliptope ι :=
  ⟨posSemidef_vecMulVec_self_star (spin x), fun i ↦ by simp [vecMulVec_apply, spin_mul_spin]⟩

/-- The elliptope is closed. -/
theorem isClosed_elliptope : IsClosed (elliptope ι) := by
  simp only [elliptope, ofPred_and, ofPred_forall]
  exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i ↦
    isClosed_eq (continuous_id.matrix_elem i i) continuous_const

/-- The elliptope consists of the Gram matrices of families of unit vectors in the Euclidean
space `EuclideanSpace ℝ ι`. -/
theorem mem_elliptope_iff_exists_eq_gram [Fintype ι] {X : Matrix ι ι ℝ} :
    X ∈ elliptope ι ↔ ∃ u : ι → EuclideanSpace ℝ ι, (∀ i, ‖u i‖ = 1) ∧ X = gram ℝ u := by
  refine ⟨fun ⟨hX, hdiag⟩ ↦ ?_, fun ⟨u, hu, hX⟩ ↦ hX ▸ gram_mem_elliptope hu⟩
  obtain ⟨u, rfl⟩ := posSemidef_iff_exists_eq_gram.mp hX
  refine ⟨u, fun i ↦ ?_, rfl⟩
  have h := hdiag i
  rw [gram_apply, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The elliptope is compact: it is closed, and its entries lie in `[-1, 1]`. -/
theorem isCompact_elliptope : IsCompact (elliptope ι) := by
  have hK : IsCompact (Set.pi univ fun _ : ι ↦ Set.pi univ fun _ : ι ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset isClosed_elliptope fun X hX i _ j _ ↦ abs_le.1 ?_
  simpa using hX.1.norm_le_one_of_apply_self_eq_one (hX.2 i) (hX.2 j)

end Elliptope

section Relaxation

variable {ι : Type*} [Fintype ι]

/-- The objective of the semidefinite relaxation of Max-Cut with weights `w` at a matrix `X`:
`∑ i, ∑ j, w i j * (1 - X i j) / 4`. -/
def cutRelaxation (w X : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (1 - X i j) / 4

theorem cutRelaxation_def (w X : Matrix ι ι ℝ) :
    cutRelaxation w X = ∑ i, ∑ j, w i j * (1 - X i j) / 4 :=
  (rfl)

@[fun_prop]
theorem continuous_cutRelaxation (w : Matrix ι ι ℝ) : Continuous (cutRelaxation w) := by
  unfold cutRelaxation
  fun_prop

/-- The relaxation attains its maximum on the elliptope. -/
theorem exists_isMaxOn_cutRelaxation (w : Matrix ι ι ℝ) :
    ∃ X ∈ elliptope ι, IsMaxOn (cutRelaxation w) (elliptope ι) X :=
  isCompact_elliptope.exists_isMaxOn ⟨_, vecMulVec_spin_mem_elliptope fun _ ↦ false⟩
    (continuous_cutRelaxation w).continuousOn

end Relaxation

/-- For symmetric weights `w`, the cut weight of a configuration `x` is the value of the
semidefinite relaxation at the rank-one matrix of the spins of `x`, a point of the elliptope
(`TauCeti.vecMulVec_spin_mem_elliptope`). -/
theorem _root_.Matrix.IsSymm.cutWeight_eq_cutRelaxation {ι : Type*} [Fintype ι]
    {w : Matrix ι ι ℝ} (hw : w.IsSymm) (x : ι → Bool) :
    cutWeight w x = cutRelaxation w (vecMulVec (spin x) (spin x)) := by
  rw [hw.cutWeight_eq_const_sub_ising, ising_def, cutRelaxation_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
    vecMulVec_apply, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Hyperplane rounding -/

section Rounding

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cut of a family of vectors `u` by the hyperplane orthogonal to `g`: the configuration that
is `true` at `i` when `⟪g, u i⟫ < 0`. -/
def hyperplaneCut (u : ι → E) (g : E) : ι → Bool :=
  fun i ↦ decide (⟪g, u i⟫ < 0)

@[simp]
theorem hyperplaneCut_eq_true_iff {u : ι → E} {g : E} {i : ι} :
    hyperplaneCut u g i = true ↔ ⟪g, u i⟫ < 0 := by
  simp [hyperplaneCut]

@[simp]
theorem hyperplaneCut_eq_false_iff {u : ι → E} {g : E} {i : ι} :
    hyperplaneCut u g i = false ↔ 0 ≤ ⟪g, u i⟫ := by
  simp [hyperplaneCut]

/-- The ordered pair `(i, j)` is cut by `hyperplaneCut u g` exactly when
`⟪g, u i⟫ < 0 ≤ ⟪g, u j⟫`. -/
private theorem bit_hyperplaneCut_mul_one_sub_bit (u : ι → E) (g : E) (i j : ι) :
    bit (hyperplaneCut u g) i * (1 - bit (hyperplaneCut u g) j) =
      {g : E | ⟪g, u i⟫ < 0 ∧ 0 ≤ ⟪g, u j⟫}.indicator 1 g := by
  by_cases hi : ⟪g, u i⟫ < 0 <;> by_cases hj : ⟪g, u j⟫ < 0 <;>
    simp [hyperplaneCut, indicator, hi, hj]

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_inner_neg_and_inner_nonneg (u v : E) :
    MeasurableSet {g : E | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, v⟫} := by
  measurability

/-- The weight of a hyperplane cut is integrable for every finite measure. -/
theorem integrable_cutWeight_hyperplaneCut (μ : Measure E) [IsFiniteMeasure μ] (w : Matrix ι ι ℝ)
    (u : ι → E) : Integrable (fun g ↦ cutWeight w (hyperplaneCut u g)) μ := by
  simp_rw [cutWeight_def, mul_assoc, bit_hyperplaneCut_mul_one_sub_bit]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_const 1).indicator (measurableSet_inner_neg_and_inner_nonneg _ _)).const_mul _

variable [FiniteDimensional ℝ E]

/-- **The expected weight of a hyperplane cut.** For unit vectors `u i` and a standard Gaussian
vector `g`, the expected weight of `hyperplaneCut u g` is
`∑ i, ∑ j, w i j * (arccos ⟪u i, u j⟫ / (2π))`. -/
theorem integral_cutWeight_hyperplaneCut (w : Matrix ι ι ℝ) {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) :
    ∫ g, cutWeight w (hyperplaneCut u g) ∂stdGaussian E =
      ∑ i, ∑ j, w i j * (arccos ⟪u i, u j⟫ / (2 * π)) := by
  have hint (i j : ι) : Integrable (fun g ↦ w i j *
      {g : E | ⟪g, u i⟫ < 0 ∧ 0 ≤ ⟪g, u j⟫}.indicator 1 g) (stdGaussian E) :=
    ((integrable_const 1).indicator (measurableSet_inner_neg_and_inner_nonneg _ _)).const_mul _
  simp_rw [cutWeight_def, mul_assoc, bit_hyperplaneCut_mul_one_sub_bit]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (measurableSet_inner_neg_and_inner_nonneg _ _),
    Probability.measureReal_stdGaussian_inner_neg_and_inner_nonneg (hu i) (hu j)]

/-- **The Goemans–Williamson rounding bound.** For nonnegative weights `w` and unit vectors `u i`,
the expected weight of the hyperplane cut is at least `gwConstant` times the value of the
semidefinite relaxation at the Gram matrix of `u`. -/
theorem gwConstant_mul_cutRelaxation_le_integral {w : Matrix ι ι ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) :
    gwConstant * cutRelaxation w (gram ℝ u) ≤
      ∫ g, cutWeight w (hyperplaneCut u g) ∂stdGaussian E := by
  rw [integral_cutWeight_hyperplaneCut w hu, cutRelaxation_def, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left
    (gwConstant_mul_le_arccos (neg_one_le_real_inner_of_norm_eq_one (hu i) (hu j))) (hw i j)
  rw [gram_apply]
  calc gwConstant * (w i j * (1 - ⟪u i, u j⟫) / 4)
      = w i j * (gwConstant * (1 - ⟪u i, u j⟫) / 2) / 2 := by ring
    _ ≤ w i j * (arccos ⟪u i, u j⟫ / π) / 2 := by gcongr
    _ = w i j * (arccos ⟪u i, u j⟫ / (2 * π)) := by ring

end Rounding

section Guarantee

variable {ι : Type*} [Fintype ι] {w X : Matrix ι ι ℝ}

/-- **The Goemans–Williamson guarantee.** For nonnegative weights `w`, every point `X` of the
elliptope admits a configuration whose cut weight is at least `gwConstant * cutRelaxation w X`:
a hyperplane cut of a family of unit vectors with Gram matrix `X`. -/
theorem exists_gwConstant_mul_cutRelaxation_le_cutWeight (hw : ∀ i j, 0 ≤ w i j)
    (hX : X ∈ elliptope ι) : ∃ x, gwConstant * cutRelaxation w X ≤ cutWeight w x := by
  obtain ⟨u, hu, rfl⟩ := mem_elliptope_iff_exists_eq_gram.1 hX
  obtain ⟨g, hg⟩ := exists_integral_le
    (integrable_cutWeight_hyperplaneCut (stdGaussian (EuclideanSpace ℝ ι)) w u)
  exact ⟨hyperplaneCut u g, (gwConstant_mul_cutRelaxation_le_integral hw hu).trans hg⟩

/-- For nonnegative weights `w`, the maximum cut weight is at least `gwConstant` times the value of
the relaxation at any point of the elliptope. -/
theorem gwConstant_mul_cutRelaxation_le_iSup_cutWeight (hw : ∀ i j, 0 ≤ w i j)
    (hX : X ∈ elliptope ι) : gwConstant * cutRelaxation w X ≤ ⨆ x, cutWeight w x :=
  let ⟨x, hx⟩ := exists_gwConstant_mul_cutRelaxation_le_cutWeight hw hX
  hx.trans (le_ciSup (Finite.bddAbove_range _) x)

/-- For symmetric weights `w`, the maximum cut weight is at most the maximum of the relaxation on
the elliptope. -/
theorem iSup_cutWeight_le_cutRelaxation (hw : w.IsSymm)
    (hX : IsMaxOn (cutRelaxation w) (elliptope ι) X) : ⨆ x, cutWeight w x ≤ cutRelaxation w X :=
  ciSup_le fun x ↦ (hw.cutWeight_eq_cutRelaxation x).trans_le
    (isMaxOn_iff.1 hX _ (vecMulVec_spin_mem_elliptope x))

end Guarantee

end TauCeti
