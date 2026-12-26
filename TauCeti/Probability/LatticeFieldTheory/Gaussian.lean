/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Weighted
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
public import TauCeti.Probability.LatticeFieldTheory.SingleSite

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.DiagonallyDominant
import TauCeti.Analysis.SpecialFunctions.Gaussian.Pi
import TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.LatticeFieldTheory.Correlation

/-!
# Gaussian lattice fields

For `b < 0` the single-site measure `γ_b = ρ_{0,b}` (`TauCeti.LatticeFieldTheory.phi4Measure 0 b`)
is the centred Gaussian of variance `1 / (2 |b|)`. It is not admissible, so a lattice field with
this single-site measure is stable only for some couplings. With `J⁰` the symmetric matrix of the
coupling `J` with zero diagonal, the density of the lattice field is proportional to
`exp (-½ φᵀ (2 |b| I - J⁰) φ)`. Hence it is stable exactly when the matrix `2 |b| I - J⁰` is
positive definite, and then it is the centred Gaussian law with covariance `(2 |b| I - J⁰)⁻¹`.
For the nearest-neighbour coupling of strength one on a box of `ℤ^d` and `2 |b| = 2 d + μ²`, this
matrix is `μ² - Δ` with `Δ` the Dirichlet Laplacian of the box: these are the free lattice fields.

## Main declarations

* `hamiltonian_eq_weightMatrix_top`: `H(φ) = -½ φᵀ J⁰ φ`, where the symmetric matrix `J⁰` of the
  coupling, with zero diagonal, is the weight matrix `(⊤ : SimpleGraph V).weightMatrix J` of `J` on
  the complete graph.
* `partitionFunction_phi4Measure_zero_left_ne_top_iff`: the Gaussian lattice field is stable
  exactly when `2 |b| I - J⁰` is positive definite.
* `posDef_smul_one_sub_weightMatrix_top`: this holds if `∑_{y ≠ x} |J_{xy}| < 2 |b|` for all `x`.
* `gibbsMeasure_phi4Measure_zero_left`: its Gibbs measure is then the centred Gaussian law with
  covariance `(2 |b| I - J⁰)⁻¹`, and `integral_mul_gibbsMeasure_phi4Measure_zero_left` is its
  two-point function. That the mean is zero, for every `b` and `J`, is the case `ρ = γ_b` of
  `TauCeti.LatticeFieldTheory.integral_eval_gibbsMeasure`.
* `memLp_eval_gibbsMeasure_phi4Measure_zero_left`: the spins of a Gaussian lattice field have
  moments of all orders.

## References

* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), Section 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [DecidableEq V]

/-! ### The matrix of a coupling

The symmetric matrix `J⁰` of a coupling `J` is `(⊤ : SimpleGraph V).weightMatrix J`: its entries
are `J_{xy}` for `x ≠ y`, and its diagonal is zero, since the diagonal values of `J` do not enter
the Hamiltonian. -/

variable [Fintype V]

/-- The Hamiltonian is minus one half of the quadratic form of the matrix of the coupling. -/
theorem hamiltonian_eq_weightMatrix_top (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian J φ = -(φ ⬝ᵥ (⊤ : SimpleGraph V).weightMatrix J *ᵥ φ) / 2 := by
  rw [hamiltonian_eq_sum_sum]
  congr 2
  simp only [dotProduct, mulVec, mul_sum, SimpleGraph.weightMatrix_apply, SimpleGraph.top_adj,
    ite_not]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-! ### Gaussian lattice fields -/

variable {b : ℝ}

omit [DecidableEq V] in
/-- The product of the Gaussian single-site measures as a tilt of Lebesgue measure. -/
private theorem pi_phi4Measure_zero_left (b : ℝ) :
    Measure.pi (fun _ : V ↦ phi4Measure 0 b) = volume.tilted fun φ ↦ ∑ x, b * φ x ^ 2 := by
  simp only [phi4Measure_def, neg_zero, zero_mul, zero_add]
  rw [Measure.pi_tilted, volume_pi]

omit [DecidableEq V] in
/-- The weight of the product of the Gaussian single-site measures is integrable. -/
private theorem integrable_exp_sum_mul_sq (hb : b < 0) :
    Integrable fun φ : V → ℝ ↦ Real.exp (∑ x, b * φ x ^ 2) := by
  simpa using integrable_exp_neg_sum_mul_sq (c := fun _ : V ↦ -b) fun _ ↦ neg_pos.mpr hb

/-- The exponent of the Gaussian lattice field is the quadratic form of `2 |b| I - J⁰`. -/
private theorem sum_mul_sq_sub_hamiltonian (hb : b < 0) (J : Sym2 V → ℝ) (φ : V → ℝ) :
    ∑ x, b * φ x ^ 2 + -hamiltonian J φ =
      -(φ ⬝ᵥ ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J) *ᵥ φ) / 2 := by
  have hsq : φ ⬝ᵥ φ = ∑ x, φ x ^ 2 := by simp [dotProduct, sq]
  rw [hamiltonian_eq_weightMatrix_top, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, hsq, smul_eq_mul, abs_of_neg hb, ← mul_sum]
  ring

omit [Fintype V] in
/-- The matrix `2 |b| I - J⁰` is symmetric. -/
private theorem isHermitian_smul_one_sub (b : ℝ) (J : Sym2 V → ℝ) :
    ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J).IsHermitian :=
  (isHermitian_one.smul (.all _)).sub
    (isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_weightMatrix J))

/-- **Stability of Gaussian lattice fields.** For `b < 0`, the partition function of the lattice
field with coupling `J` and the Gaussian single-site measure `γ_b` is finite exactly when the matrix
`2 |b| I - J⁰` is positive definite. -/
theorem partitionFunction_phi4Measure_zero_left_ne_top_iff (hb : b < 0) {J : Sym2 V → ℝ} :
    partitionFunction J (phi4Measure 0 b) ≠ ∞ ↔
      ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J).PosDef := by
  rw [partitionFunction_ne_top_iff, pi_phi4Measure_zero_left,
    integrable_tilted_iff (integrable_exp_sum_mul_sq hb)]
  simp_rw [smul_eq_mul, ← Real.exp_add, sum_mul_sq_sub_hamiltonian hb]
  exact (isHermitian_smul_one_sub b J).integrable_exp_neg_half_quadratic_iff

/-- A Gaussian lattice field is stable as soon as `∑_{y ≠ x} |J_{xy}| < 2 |b|` at every site `x`.
The massive free field on a finite subgraph of `ℤ^d` is an instance: there `J` is the adjacency
coupling, the sum is at most `2 d`, and `2 |b| = 2 d + μ²`. -/
theorem posDef_smul_one_sub_weightMatrix_top {J : Sym2 V → ℝ}
    (hJ : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| < 2 * |b|) :
    ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J).PosDef := by
  refine (isHermitian_smul_one_sub b J).posDef_of_sum_row_lt_diag fun x ↦ ?_
  convert hJ x using 1
  · refine sum_congr rfl fun y hy ↦ ?_
    simp [(ne_of_mem_erase hy).symm]
  · simp

/-- **Gaussian lattice fields.** For `b < 0` and a coupling `J` with `2 |b| I - J⁰` positive
definite, the Gibbs measure with the Gaussian single-site measure `γ_b` is the centred Gaussian law
with covariance `(2 |b| I - J⁰)⁻¹`. -/
theorem gibbsMeasure_phi4Measure_zero_left (hb : b < 0) {J : Sym2 V → ℝ}
    (hJ : ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J).PosDef) :
    gibbsMeasure J (phi4Measure 0 b) =
      (multivariateGaussian 0
        ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J)⁻¹).map
          WithLp.ofLp := by
  set A := (2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J
  have hA : A⁻¹⁻¹ = A := nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hJ.isUnit)
  have hexp : (fun x : EuclideanSpace ℝ V ↦
      -inner ℝ (x - 0) (A⁻¹⁻¹.toEuclideanLin (x - 0)) / 2) =
        (fun φ : V → ℝ ↦ -(φ ⬝ᵥ A *ᵥ φ) / 2) ∘ WithLp.ofLp := by
    ext x
    simp [hA, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [Probability.multivariateGaussian_eq_tilted hJ.inv, hexp, Measure.map_tilted _ (by fun_prop)
    (by fun_prop), (PiLp.volume_preserving_ofLp V).map_eq, gibbsMeasure_def,
    pi_phi4Measure_zero_left, tilted_tilted (integrable_exp_sum_mul_sq hb)]
  congr with φ
  exact sum_mul_sq_sub_hamiltonian hb J φ

/-- **The two-point function of a Gaussian lattice field.** For `b < 0` and `2 |b| I - J⁰` positive
definite, `⟨φ_x φ_y⟩` is the entry at `(x, y)` of `(2 |b| I - J⁰)⁻¹`. -/
theorem integral_mul_gibbsMeasure_phi4Measure_zero_left (hb : b < 0) {J : Sym2 V → ℝ}
    (hJ : ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J).PosDef)
    (x y : V) :
    ∫ φ, φ x * φ y ∂gibbsMeasure J (phi4Measure 0 b) =
      ((2 * |b|) • (1 : Matrix V V ℝ) - (⊤ : SimpleGraph V).weightMatrix J)⁻¹ x y := by
  have hx := integral_eval_gibbsMeasure (ρ := phi4Measure 0 b) J x
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hJ.inv.posSemidef x y
  rw [gibbsMeasure_phi4Measure_zero_left hb hJ, integral_map (by fun_prop)
    (by fun_prop : Measurable fun φ : V → ℝ ↦ φ x).aestronglyMeasurable] at hx
  rw [gibbsMeasure_phi4Measure_zero_left hb hJ, integral_map (by fun_prop)
    (by fun_prop : Measurable fun φ : V → ℝ ↦ φ x * φ y).aestronglyMeasurable]
  rw [← hcov, covariance_eq_sub, hx, zero_mul, sub_zero]
  · simp only [Pi.mul_apply]
  · exact (EuclideanSpace.proj (𝕜 := ℝ) x).comp_memLp' IsGaussian.memLp_two_id
  · exact (EuclideanSpace.proj (𝕜 := ℝ) y).comp_memLp' IsGaussian.memLp_two_id

/-- The spins of a Gaussian lattice field have moments of all orders. This needs no stability: for an
unstable coupling, and for `b ≥ 0`, the Gibbs measure is zero. -/
theorem memLp_eval_gibbsMeasure_phi4Measure_zero_left (b : ℝ) (J : Sym2 V → ℝ) (x : V) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun φ : V → ℝ ↦ φ x) p (gibbsMeasure J (phi4Measure 0 b)) := by
  by_cases hZ : partitionFunction J (phi4Measure 0 b) = ∞
  · simp [gibbsMeasure_of_partitionFunction_eq_top hZ]
  rcases le_or_gt 0 b with hb | hb
  · have : Measure.pi (fun _ : V ↦ phi4Measure 0 b) = 0 := by
      rw [phi4Measure_eq_zero_iff.mpr (.inr ⟨rfl, hb⟩), ← Measure.measure_univ_eq_zero,
        Measure.pi_univ]
      exact prod_eq_zero (mem_univ x) (by simp)
    simp [gibbsMeasure_def, this]
  have hJ := (partitionFunction_phi4Measure_zero_left_ne_top_iff hb).mp hZ
  rw [gibbsMeasure_phi4Measure_zero_left hb hJ]
  refine (memLp_map_measure_iff (g := fun φ : V → ℝ ↦ φ x)
    (measurable_pi_apply x).aestronglyMeasurable (by fun_prop)).mpr ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) x).comp_memLp' (IsGaussian.memLp_id _ p hp)

end TauCeti.LatticeFieldTheory
