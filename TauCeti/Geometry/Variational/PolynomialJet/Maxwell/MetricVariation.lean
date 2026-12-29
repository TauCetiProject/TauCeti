/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell.Stress
public import TauCeti.Analysis.Calculus.FDeriv.Det.Rpow
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The Hilbert stress of the Maxwell Lagrangian

Here `g` denotes the **inverse** metric. We vary it along a real matrix curve, keeping the
potential jet fixed. The density factor is `|det g|^(-1/2)`. We take twice the variation of
the density divided by that factor, with sign corresponding to signature `(+,-,…,-)`.

## Main results

* `PolynomialJet.hasDerivAt_abs_det_rpow_mul_maxwellLagrangian` obtains the covariant
  tensor `-Fᵢₐ Fⱼᵃ - (g⁻¹)ᵢⱼ L` from the derivative of the density.
* `PolynomialJet.maxwellHilbertStress_swap` proves symmetry for a symmetric inverse metric.
* `PolynomialJet.sum_smul_maxwellHilbertStress` recovers the improved translation current
  by raising the first index. This requires symmetry and invertibility of the determinant.
* `PolynomialJet.hasDerivAt_abs_det_rpow_mul_maxwellLagrangian_inv` gives the equivalent
  variation with respect to the covariant metric.

The algebraic results allow commutative rings with two invertible. The real matrix curves
need symmetry and nonsingularity only at the point of differentiation.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial
open scoped Matrix.Norms.Operator

noncomputable section

variable {R ι β : Type*} [CommRing R] [Fintype ι]

/-- Contract the second indices of two field strengths against the inverse metric `g`. -/
def maxwellFieldContraction (g : Matrix ι ι R) (i j : ι) : PolynomialJet R ι (ι ⊕ β) :=
  ∑ a, ∑ b, g a b • (fieldStrength i a * fieldStrength j b)

theorem maxwellFieldContraction_def (g : Matrix ι ι R) (i j : ι) :
    maxwellFieldContraction (β := β) g i j =
      ∑ a, ∑ b, g a b • (fieldStrength i a * fieldStrength j b) :=
  (rfl)

@[simp]
theorem maxwellGaugeShift_maxwellFieldContraction (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) (i j : ι) :
    maxwellGaugeShift ε (maxwellFieldContraction g i j) = maxwellFieldContraction g i j := by
  simp only [maxwellFieldContraction_def, map_sum, map_smul, map_mul,
    maxwellGaugeShift_fieldStrength]

@[simp]
theorem evolutionaryDeriv_maxwellGauge_maxwellFieldContraction (g : Matrix ι ι R)
    (ε : PolynomialJet R ι (ι ⊕ β)) (i j : ι) :
    evolutionaryDeriv (maxwellGauge ε) (maxwellFieldContraction g i j) = 0 := by
  simp [maxwellFieldContraction_def, Derivation.leibniz]

theorem maxwellFieldContraction_swap {g : Matrix ι ι R} (hg : g.IsSymm) (i j : ι) :
    maxwellFieldContraction (β := β) g j i = maxwellFieldContraction g i j := by
  rw [maxwellFieldContraction, maxwellFieldContraction, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hg.apply a b, mul_comm]

/-- The two contributions to the derivative of the quadratic form in `g` coincide.
The matrices here can be arbitrary since each field strength is alternating. -/
theorem sum_smul_maxwellFieldContraction_comm (g h : Matrix ι ι R) :
    ∑ i, ∑ j, g i j • maxwellFieldContraction (β := β) h i j =
      ∑ i, ∑ j, h i j • maxwellFieldContraction g i j := by
  have expand (u v : Matrix ι ι R) :
      ∑ i, ∑ j, u i j • maxwellFieldContraction (β := β) v i j =
        ∑ p : ι × ι, ∑ q : ι × ι, (u p.1 p.2 * v q.1 q.2) •
          (fieldStrength p.1 q.1 * fieldStrength p.2 q.2) := by
    simp only [Fintype.sum_prod_type, maxwellFieldContraction, Finset.smul_sum, smul_smul]
  rw [expand, expand h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [fieldStrength_swap p.1 q.1, fieldStrength_swap p.2 q.2, neg_mul_neg, mul_comm]

variable [Invertible (2 : R)]

theorem maxwellLagrangian_eq_sum_smul_maxwellFieldContraction (g : Matrix ι ι R) :
    maxwellLagrangian (β := β) g =
      -(⅟2 * ⅟2 : R) • ∑ i, ∑ j, g i j • maxwellFieldContraction g i j := by
  simp only [maxwellLagrangian_def, raisedFieldStrength_def, maxwellFieldContraction,
    Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- The Hilbert stress with both indices down. The second term is the contribution of
the volume density to the variation with respect to the inverse metric. -/
def maxwellHilbertStress [DecidableEq ι] (g : Matrix ι ι R) (i j : ι) :
    PolynomialJet R ι (ι ⊕ β) :=
  -maxwellFieldContraction g i j - g⁻¹ i j • maxwellLagrangian g

theorem maxwellHilbertStress_def [DecidableEq ι] (g : Matrix ι ι R) (i j : ι) :
    maxwellHilbertStress (β := β) g i j =
      -maxwellFieldContraction g i j - g⁻¹ i j • maxwellLagrangian g :=
  (rfl)

/-- Finite gauge invariance of the stress obtained by metric variation. -/
@[simp]
theorem maxwellGaugeShift_maxwellHilbertStress [DecidableEq ι]
    (ε : PolynomialJet R ι (ι ⊕ β)) (g : Matrix ι ι R) (i j : ι) :
    maxwellGaugeShift ε (maxwellHilbertStress g i j) = maxwellHilbertStress g i j := by
  simp [maxwellHilbertStress_def]

/-- The Hilbert stress is invariant also under the infinitesimal gauge action. -/
@[simp]
theorem evolutionaryDeriv_maxwellGauge_maxwellHilbertStress [DecidableEq ι]
    (g : Matrix ι ι R) (ε : PolynomialJet R ι (ι ⊕ β)) (i j : ι) :
    evolutionaryDeriv (maxwellGauge ε) (maxwellHilbertStress g i j) = 0 := by
  simp [maxwellHilbertStress_def]

/-- The Hilbert stress is symmetric when the inverse metric is symmetric. -/
theorem maxwellHilbertStress_swap [DecidableEq ι] {g : Matrix ι ι R} (hg : g.IsSymm) (i j : ι) :
    maxwellHilbertStress (β := β) g j i = maxwellHilbertStress g i j := by
  rw [maxwellHilbertStress, maxwellHilbertStress, maxwellFieldContraction_swap hg, hg.inv.apply]

/-- Raising the first index of the Hilbert tensor gives exactly the improved translation
current. This is an identity of jets, independent of the Maxwell equations. -/
theorem sum_smul_maxwellHilbertStress [DecidableEq ι] {g : Matrix ι ι R} (hg : g.IsSymm)
    (hdet : IsUnit g.det) (i j : ι) :
    ∑ k, g i k • maxwellHilbertStress (β := β) g k j = maxwellStress g j i := by
  have h : ∑ k, g i k • maxwellFieldContraction (β := β) g k j =
      ∑ a, raisedFieldStrength g i a * fieldStrength j a := by
    simp only [maxwellFieldContraction, raisedFieldStrength_def, Finset.smul_sum, smul_smul,
      Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm (f := fun a k ↦ ∑ b, (g i k * g a b) •
      (fieldStrength (β := β) k b * fieldStrength j a))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hg.apply a b]
  simp only [maxwellHilbertStress, smul_sub, smul_neg, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, h, ← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv g hdet,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, maxwellStress_apply]

/-- The Hilbert tensor vanishes on jets with symmetric first derivatives of the
potential, in particular on the second derivatives of a gauge parameter. -/
theorem aeval_maxwellHilbertStress_eq_zero_of_symmetric [DecidableEq ι]
    {A : Type*} [CommRing A] [Algebra R A] (z : ι ⊕ (ι ⊕ β) × (ι →₀ ℕ) → A)
    (u : Matrix ι ι R)
    (hs : ∀ i j : ι, z (Sum.inr (Sum.inl j, Finsupp.single i 1)) =
      z (Sum.inr (Sum.inl i, Finsupp.single j 1))) (i j : ι) :
    aeval z (maxwellHilbertStress u i j) = 0 := by
  have hf (a b : ι) : aeval z (fieldStrength (R := R) a b) = 0 := by
    rw [fieldStrength_def, map_sub, aeval_X, aeval_X, hs a b, sub_self]
  simp only [maxwellHilbertStress, maxwellFieldContraction, maxwellLagrangian_def,
    map_sub, map_neg, map_sum, map_smul, map_mul, hf, zero_mul, smul_zero, Finset.sum_const_zero,
    neg_zero, sub_zero]

variable (z : ι ⊕ (ι ⊕ β) × (ι →₀ ℕ) → ℝ) {g : ℝ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ}
  {t : ℝ}

/-- Differentiate the Maxwell Lagrangian with respect to the inverse metric, at fixed jet.
Both inverse metrics in the raised field strength are varied. -/
theorem hasDerivAt_maxwellLagrangian (h : HasDerivAt g H t) :
    HasDerivAt (fun s ↦ aeval z (maxwellLagrangian (g s)))
      (-(1 / 2) * ∑ i, ∑ j, H i j * aeval z (maxwellFieldContraction (g t) i j)) t := by
  have entry (i j : ι) : HasDerivAt (fun s ↦ g s i j) (H i j) t := by
    simpa only [Function.comp_def, Matrix.coe_entryContinuousLinearMap] using!
      (Matrix.entryContinuousLinearMap ℝ ℝ i j).hasFDerivAt.comp_hasDerivAt t h
  have contraction (i j : ι) :
      HasDerivAt (fun s ↦ aeval z (maxwellFieldContraction (g s) i j))
        (aeval z (maxwellFieldContraction H i j)) t := by
    simp only [maxwellFieldContraction, map_sum, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (entry a b).mul_const _
  have hsum : HasDerivAt
      (fun s ↦ ∑ i, ∑ j, g s i j * aeval z (maxwellFieldContraction (g s) i j))
      (∑ i, ∑ j, (H i j * aeval z (maxwellFieldContraction (g t) i j) +
        g t i j * aeval z (maxwellFieldContraction H i j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (entry i j).mul (contraction i j)
  have hswap := congrArg (aeval z)
    (sum_smul_maxwellFieldContraction_comm (β := β) (g t) H)
  simp only [map_sum, map_smul, smul_eq_mul] at hswap
  simp only [maxwellLagrangian_eq_sum_smul_maxwellFieldContraction, map_smul, map_sum, smul_eq_mul]
  refine (hsum.const_mul _).congr_deriv ?_
  simp only [Finset.sum_add_distrib, hswap, invOf_eq_inv]
  ring

/-- **Metric variation of the Maxwell density.** Twice its derivative divided by the density
factor pairs the variation of the inverse metric with the symmetric Hilbert stress. -/
theorem hasDerivAt_abs_det_rpow_mul_maxwellLagrangian [DecidableEq ι] (h : HasDerivAt g H t)
    (hs : (g t).IsSymm) (hne : (g t).det ≠ 0) :
    HasDerivAt (fun s ↦ |(g s).det| ^ (-(1 : ℝ) / 2) * aeval z (maxwellLagrangian (g s)))
      (|(g t).det| ^ (-(1 : ℝ) / 2) / 2 *
        ∑ i, ∑ j, H i j * aeval z (maxwellHilbertStress (g t) i j)) t := by
  have htr : (H * (g t)⁻¹).trace = ∑ i, ∑ j, H i j * (g t)⁻¹ i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hs.inv.apply i j]
  have hv := Matrix.hasDerivAt_abs_det_rpow (r := -(1 : ℝ) / 2) h hne
  refine (hv.mul (hasDerivAt_maxwellLagrangian z h)).congr_deriv ?_
  simp only [htr, maxwellHilbertStress, map_sub, map_neg, map_smul, smul_eq_mul,
    mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- The equivalent **covariant metric variation**. Here `g` is the metric itself, so
the Lagrangian takes its inverse. Varying the inverse introduces a minus sign, and both
indices of the stress contracted with `H` are now raised. -/
theorem hasDerivAt_abs_det_rpow_mul_maxwellLagrangian_inv [DecidableEq ι] (h : HasDerivAt g H t)
    (hs : (g t).IsSymm) (hne : (g t).det ≠ 0) :
    HasDerivAt (fun s ↦ |(g s).det| ^ ((1 : ℝ) / 2) * aeval z (maxwellLagrangian (g s)⁻¹))
      (-(|(g t).det| ^ ((1 : ℝ) / 2) / 2) * ∑ a, ∑ b, H a b *
        ((g t)⁻¹ * Matrix.of (fun i j ↦ aeval z (maxwellHilbertStress (g t)⁻¹ i j)) *
          (g t)⁻¹) a b) t := by
  have hvol (u : Matrix ι ι ℝ) : |u⁻¹.det| ^ (-(1 : ℝ) / 2) = |u.det| ^ ((1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, ← Real.rpow_neg_eq_inv_rpow,
      neg_div, neg_neg]
  have hv := hasDerivAt_abs_det_rpow_mul_maxwellLagrangian z (h.matrix_inv hne.isUnit) hs.inv
    ((g t).isUnit_nonsing_inv_det hne.isUnit).ne_zero
  simp only [hvol, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at hv
  let T := Matrix.of (fun i j ↦ aeval z (maxwellHilbertStress (g t)⁻¹ i j))
  have hpair : ∑ i, ∑ j, ((g t)⁻¹ * H * (g t)⁻¹) i j * T i j =
      ∑ i, ∑ j, H i j * ((g t)⁻¹ * T * (g t)⁻¹) i j := by
    rw [← Matrix.trace_transpose_mul_eq_sum, ← Matrix.trace_transpose_mul_eq_sum,
      Matrix.transpose_mul, Matrix.transpose_mul, hs.inv.eq,
      Matrix.mul_assoc (g t)⁻¹, Matrix.trace_mul_comm (g t)⁻¹]
    simp only [Matrix.mul_assoc]
  rw [← hpair, neg_mul, ← mul_neg]
  exact hv

end

end TauCeti.PolynomialJet
