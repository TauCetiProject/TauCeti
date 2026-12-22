/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
public import TauCeti.Probability.LatticeFieldTheory.SingleSite

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.DiagonallyDominant
import TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Density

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

* `couplingMatrix J`: the symmetric matrix `J⁰` of a coupling, with zero diagonal, and
  `hamiltonian_eq_couplingMatrix`: `H(φ) = -½ φᵀ J⁰ φ`.
* `partitionFunction_phi4Measure_zero_ne_top_iff`: the Gaussian lattice field is stable exactly
  when `2 |b| I - J⁰` is positive definite.
* `posDef_smul_one_sub_couplingMatrix`: this holds if `∑_{y ≠ x} |J_{xy}| < 2 |b|` for all `x`.
* `gibbsMeasure_phi4Measure_zero`: its Gibbs measure is then the centred Gaussian law with
  covariance `(2 |b| I - J⁰)⁻¹`, with mean `integral_eval_gibbsMeasure_phi4Measure_zero` and
  two-point function `integral_mul_gibbsMeasure_phi4Measure_zero`.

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

/-! ### The matrix of a coupling -/

/-- The symmetric matrix `J⁰` of a coupling `J`: its entries are `J_{xy}` for `x ≠ y`, and its
diagonal is zero, since the diagonal values of `J` do not enter the Hamiltonian. -/
def couplingMatrix (J : Sym2 V → ℝ) : Matrix V V ℝ :=
  .of fun x y ↦ if x = y then 0 else J s(x, y)

/-- The entries of the matrix of a coupling. -/
theorem couplingMatrix_apply (J : Sym2 V → ℝ) (x y : V) :
    couplingMatrix J x y = if x = y then 0 else J s(x, y) := by
  rw [couplingMatrix, of_apply]

/-- The diagonal of the matrix of a coupling is zero. -/
@[simp]
theorem couplingMatrix_apply_self (J : Sym2 V → ℝ) (x : V) : couplingMatrix J x x = 0 := by
  simp [couplingMatrix_apply]

/-- Off the diagonal, the matrix of a coupling `J` has the entries `J_{xy}`. -/
@[simp]
theorem couplingMatrix_apply_of_ne (J : Sym2 V → ℝ) {x y : V} (h : x ≠ y) :
    couplingMatrix J x y = J s(x, y) := by
  simp [couplingMatrix_apply, h]

/-- The matrix of the zero coupling is zero. -/
@[simp]
theorem couplingMatrix_zero : couplingMatrix (0 : Sym2 V → ℝ) = 0 := by
  ext x y
  simp [couplingMatrix_apply]

/-- The matrix of a coupling is symmetric. -/
theorem isHermitian_couplingMatrix (J : Sym2 V → ℝ) : (couplingMatrix J).IsHermitian := by
  ext x y
  simp [couplingMatrix_apply, eq_comm (a := y), Sym2.eq_swap (a := y)]

variable [Fintype V]

/-- The Hamiltonian is minus one half of the quadratic form of the matrix of the coupling. -/
theorem hamiltonian_eq_couplingMatrix (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian J φ = -(φ ⬝ᵥ couplingMatrix J *ᵥ φ) / 2 := by
  rw [hamiltonian_eq_sum_sum]
  congr 2
  simp only [dotProduct, mulVec, mul_sum, couplingMatrix_apply]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-! ### Gaussian lattice fields -/

variable {b : ℝ}

omit [DecidableEq V] in
/-- The product of the Gaussian single-site measures as a tilt of Lebesgue measure. -/
private theorem pi_phi4Measure_zero (b : ℝ) :
    Measure.pi (fun _ : V ↦ phi4Measure 0 b) = volume.tilted fun φ ↦ ∑ x, b * φ x ^ 2 := by
  simp only [phi4Measure_def, neg_zero, zero_mul, zero_add]
  rw [Measure.pi_tilted _ fun _ ↦ by fun_prop, volume_pi]

omit [DecidableEq V] in
/-- The weight of the product of the Gaussian single-site measures is integrable. -/
private theorem integrable_exp_sum_mul_sq (hb : b < 0) :
    Integrable fun φ : V → ℝ ↦ Real.exp (∑ x, b * φ x ^ 2) := by
  simp_rw [Real.exp_sum]
  exact Integrable.fintype_prod (f := fun _ t ↦ Real.exp (b * t ^ 2)) fun _ ↦ by
    simpa using integrable_exp_neg_mul_sq (neg_pos.mpr hb)

/-- The exponent of the Gaussian lattice field is the quadratic form of `2 |b| I - J⁰`. -/
private theorem sum_mul_sq_sub_hamiltonian (hb : b < 0) (J : Sym2 V → ℝ) (φ : V → ℝ) :
    ∑ x, b * φ x ^ 2 + -hamiltonian J φ =
      -(φ ⬝ᵥ ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J) *ᵥ φ) / 2 := by
  have hsq : φ ⬝ᵥ φ = ∑ x, φ x ^ 2 := by simp [dotProduct, sq]
  rw [hamiltonian_eq_couplingMatrix, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, hsq, smul_eq_mul, abs_of_neg hb, ← mul_sum]
  ring

omit [Fintype V] in
/-- The matrix `2 |b| I - J⁰` is symmetric. -/
private theorem isHermitian_smul_one_sub (b : ℝ) (J : Sym2 V → ℝ) :
    ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).IsHermitian :=
  (isHermitian_one.smul (.all _)).sub (isHermitian_couplingMatrix J)

/-- **Stability of Gaussian lattice fields.** For `b < 0`, the partition function of the lattice
field with coupling `J` and the Gaussian single-site measure `γ_b` is finite exactly when the matrix
`2 |b| I - J⁰` is positive definite. -/
theorem partitionFunction_phi4Measure_zero_ne_top_iff (hb : b < 0) {J : Sym2 V → ℝ} :
    partitionFunction J (phi4Measure 0 b) ≠ ∞ ↔
      ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).PosDef := by
  rw [partitionFunction_ne_top_iff, pi_phi4Measure_zero,
    integrable_tilted_iff (integrable_exp_sum_mul_sq hb)]
  simp_rw [smul_eq_mul, ← Real.exp_add, sum_mul_sq_sub_hamiltonian hb]
  exact (isHermitian_smul_one_sub b J).integrable_exp_neg_half_quadratic_iff

/-- A Gaussian lattice field is stable as soon as `∑_{y ≠ x} |J_{xy}| < 2 |b|` at every site `x`.
The massive free field on a finite subgraph of `ℤ^d` is an instance: there `J` is the adjacency
coupling, the sum is at most `2 d`, and `2 |b| = 2 d + μ²`. -/
theorem posDef_smul_one_sub_couplingMatrix {J : Sym2 V → ℝ}
    (hJ : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| < 2 * |b|) :
    ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).PosDef := by
  refine (isHermitian_smul_one_sub b J).posDef_of_sum_row_lt_diag fun x ↦ ?_
  convert hJ x using 1
  · refine sum_congr rfl fun y hy ↦ ?_
    simp [(ne_of_mem_erase hy).symm]
  · simp

/-- **Gaussian lattice fields.** For `b < 0` and a coupling `J` with `2 |b| I - J⁰` positive
definite, the Gibbs measure with the Gaussian single-site measure `γ_b` is the centred Gaussian law
with covariance `(2 |b| I - J⁰)⁻¹`. -/
theorem gibbsMeasure_phi4Measure_zero (hb : b < 0) {J : Sym2 V → ℝ}
    (hJ : ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).PosDef) :
    gibbsMeasure J (phi4Measure 0 b) =
      (multivariateGaussian 0 ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J)⁻¹).map
        WithLp.ofLp := by
  set A := (2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J
  have hA : A⁻¹⁻¹ = A := nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hJ.isUnit)
  have hexp : (fun x : EuclideanSpace ℝ V ↦
      -inner ℝ (x - 0) (A⁻¹⁻¹.toEuclideanLin (x - 0)) / 2) =
        (fun φ : V → ℝ ↦ -(φ ⬝ᵥ A *ᵥ φ) / 2) ∘ WithLp.ofLp := by
    ext x
    simp [hA, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [Probability.multivariateGaussian_eq_tilted hJ.inv, hexp, Measure.map_tilted _ (by fun_prop)
    (by fun_prop), (PiLp.volume_preserving_ofLp V).map_eq, gibbsMeasure_def, pi_phi4Measure_zero,
    tilted_tilted (integrable_exp_sum_mul_sq hb)]
  congr with φ
  exact sum_mul_sq_sub_hamiltonian hb J φ

/-- A Gaussian lattice field is centred. No stability is needed: in the unstable case, and for
`b ≥ 0`, the Gibbs measure is zero. -/
theorem integral_eval_gibbsMeasure_phi4Measure_zero (b : ℝ) (J : Sym2 V → ℝ) (x : V) :
    ∫ φ, φ x ∂gibbsMeasure J (phi4Measure 0 b) = 0 := by
  rcases le_or_gt 0 b with hb | hb
  · rw [gibbsMeasure_def, Measure.pi_eq_zero_of_eq_zero (k := x)
      (phi4Measure_eq_zero_iff.mpr (.inr ⟨rfl, hb⟩))]
    simp
  by_cases hJ : ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).PosDef
  · rw [gibbsMeasure_phi4Measure_zero hb hJ, integral_map (by fun_prop)
      (by fun_prop : Measurable fun φ : V → ℝ ↦ φ x).aestronglyMeasurable]
    simp
  · rw [gibbsMeasure_of_partitionFunction_eq_top
      (not_ne_iff.mp ((partitionFunction_phi4Measure_zero_ne_top_iff hb).not.mpr hJ)),
      integral_zero_measure]

/-- **The two-point function of a Gaussian lattice field.** For `b < 0` and `2 |b| I - J⁰` positive
definite, `⟨φ_x φ_y⟩` is the entry at `(x, y)` of `(2 |b| I - J⁰)⁻¹`. -/
theorem integral_mul_gibbsMeasure_phi4Measure_zero (hb : b < 0) {J : Sym2 V → ℝ}
    (hJ : ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J).PosDef) (x y : V) :
    ∫ φ, φ x * φ y ∂gibbsMeasure J (phi4Measure 0 b) =
      ((2 * |b|) • (1 : Matrix V V ℝ) - couplingMatrix J)⁻¹ x y := by
  have hx := integral_eval_gibbsMeasure_phi4Measure_zero b J x
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hJ.inv.posSemidef x y
  rw [gibbsMeasure_phi4Measure_zero hb hJ, integral_map (by fun_prop)
    (by fun_prop : Measurable fun φ : V → ℝ ↦ φ x).aestronglyMeasurable] at hx
  rw [gibbsMeasure_phi4Measure_zero hb hJ, integral_map (by fun_prop)
    (by fun_prop : Measurable fun φ : V → ℝ ↦ φ x * φ y).aestronglyMeasurable]
  rw [← hcov, covariance_eq_sub, hx, zero_mul, sub_zero]
  · rfl
  · exact (EuclideanSpace.proj (𝕜 := ℝ) x).comp_memLp' IsGaussian.memLp_two_id
  · exact (EuclideanSpace.proj (𝕜 := ℝ) y).comp_memLp' IsGaussian.memLp_two_id

end TauCeti.LatticeFieldTheory
