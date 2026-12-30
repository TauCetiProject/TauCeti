/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.MeasureTheory.Integral.Selberg.Secular
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.Order.Fin.Interlacing
import TauCeti.Probability.Distributions.Dirichlet.DixonAnderson
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Normalization
import TauCeti.Topology.Order.FiniteFamily

/-!
# The eigenvalues and spectral weights of the Dumitriu–Edelman matrices

For `β > 0` and `r > 0`, let `T` be the random symmetric tridiagonal matrix of size `n` whose
entries on and above the diagonal are independent, with the law `N(0, 1/r)` on the diagonal and the
laws of `χ_{β (n - 1)}, χ_{β (n - 2)}, …, χ_β`, divided by `√(2r)`, next to it. Dumitriu and Edelman
proved that its decreasing eigenvalues are independent of its spectral weights, the squares of the
first coordinates of its unit eigenvectors, that they have the law of the decreasing rearrangement
of the beta ensemble with density proportional to

`exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β`,

and that the weights have the Dirichlet law with all parameters `β / 2`. For `r = 1` this is the
normalization of Dumitriu and Edelman; `r = β n / 2` gives the Hermite beta ensemble, see
`TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Eigenvalues`.

## Strategy

The proof is by induction on the size, and needs no Jacobian of the map from the matrix to its
eigenvalues and weights. Let `x` and `w'` be the eigenvalues and the weights of the matrix without
its first row and column, which has the law of the model of the next smaller size, let `(a, b)` be
the first diagonal and off-diagonal entries, and let `y` and `w` be the eigenvalues and the weights
of the whole matrix.

* By induction, `x` and `w'` are independent and `w'` has a Dirichlet law. As `b²` has a Gamma law
  whose shape is the sum of the parameters of `w'`, the vector `b² w'` has independent Gamma
  coordinates. So the law of `(x, a, b² w')` has an explicit density.
* The pair `(a, b² w')` consists of the secular coefficients of `y` relative to `x`. The change of
  variables of `TauCeti.lintegral_image_secularCoeff` gives the joint density of `(x, y)`, which is
  proportional to the product of a function of `y` and a Dixon–Anderson density in `x`.
* The weights `w` are the Lagrange weights of `x` at `y`. By the Dixon–Anderson change of variables
  `TauCeti.Probability.lintegral_dixonAnderson_mul_of_strictAnti`, they have a Dirichlet law for
  each `y`, and integrating over `x` leaves the claimed density of `y`.

## Main definitions

* `TauCeti.Probability.tridiagonalEntryLaw`: the law of the entries of `T`.

## Main results

* `TauCeti.Probability.map_orderedEigenvalues_tridiagonalWeight`: **the Dumitriu–Edelman theorem**,
  the joint law of the eigenvalues and the weights.
* `TauCeti.Probability.map_orderedEigenvalues_tridiagonalModel`,
  `TauCeti.Probability.map_tridiagonalWeight`: the two marginals. The law of the eigenvalues is also
  found for `β = 0`, where the matrix is diagonal.
* `TauCeti.Probability.map_comp_orderedEigenvalues_tridiagonalModel`: symmetric statistics of the
  eigenvalues have the law of the same statistics of the beta ensemble.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* P. J. Forrester, E. M. Rains, *Interpretations of some parameter dependent generalizations of
  classical matrix ensembles*, Probab. Theory Related Fields 131 (2005), 1–61.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.
-/

public section

noncomputable section

open Finset Lagrange MeasureTheory Matrix ProbabilityTheory selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ} {β r : ℝ}

/-- The law of the parameters `((a₀, b₀), …, (aₙ₋₁, bₙ₋₁))` of the Dumitriu–Edelman matrix of size
`n`: all coordinates are independent, `aₖ` is Gaussian with mean `0` and variance `1 / r`, and `bₖ`
is a chi variable with `β (n - 1 - k)` degrees of freedom divided by `√(2r)`. The last coordinate
`bₙ₋₁`, which `TauCeti.Probability.tridiagonalModel` does not use, is zero. -/
def tridiagonalEntryLaw (β r : ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun k ↦ (gaussianReal 0 r⁻¹.toNNReal).prod
    (chiMeasure (β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)

/-- Defining formula for `TauCeti.Probability.tridiagonalEntryLaw`. -/
theorem tridiagonalEntryLaw_def (β r : ℝ) (n : ℕ) :
    tridiagonalEntryLaw β r n = Measure.pi fun k : Fin n ↦ (gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹) :=
  (rfl)

private theorem isProbabilityMeasure_entry (hβ : 0 ≤ β) (hr : 0 < r) (k : Fin n) :
    IsProbabilityMeasure ((gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)) := by
  have hk : (0 : ℝ) ≤ (n : ℝ) - 1 - (k : ℕ) := by
    have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith
  have := isProbabilityMeasure_chiMeasure (mul_nonneg hβ hk)
    (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr)))
  infer_instance

/-- The law of the entries is a probability measure for `β ≥ 0` and `r > 0`. -/
theorem isProbabilityMeasure_tridiagonalEntryLaw (hβ : 0 ≤ β) (hr : 0 < r) (n : ℕ) :
    IsProbabilityMeasure (tridiagonalEntryLaw β r n) := by
  have (k : Fin n) := isProbabilityMeasure_entry (n := n) hβ hr k
  rw [tridiagonalEntryLaw]
  infer_instance

/-- For `r ≤ 0` the scale of the chi laws is zero, and so is the law of the entries. -/
theorem tridiagonalEntryLaw_of_nonpos (β : ℝ) (hr : r ≤ 0) (n : ℕ) :
    tridiagonalEntryLaw β r (n + 1) = 0 := by
  have h (k : ℝ) : chiMeasure k (√(2 * r))⁻¹ = 0 :=
    chiMeasure_of_scale_nonpos (by rw [Real.sqrt_eq_zero_of_nonpos (by linarith), _root_.inv_zero])
  rw [tridiagonalEntryLaw, ← Measure.measure_univ_eq_zero]
  simp only [h, Measure.prod_zero, Measure.pi_univ]
  simp

/-- The off-diagonal entries are almost surely positive. -/
theorem ae_snd_castSucc_pos_tridiagonalEntryLaw (hβ : 0 < β) (r : ℝ) (n : ℕ) :
    ∀ᵐ p ∂tridiagonalEntryLaw β r (n + 1), ∀ i : Fin n, 0 < (p i.castSucc).2 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [tridiagonalEntryLaw_of_nonpos β hr]
  have (k : Fin (n + 1)) := isProbabilityMeasure_entry (n := n + 1) hβ.le hr k
  refine ae_all_iff.2 fun i ↦ ?_
  have hi : 0 < ((n + 1 : ℕ) : ℝ) - 1 - (i.castSucc : ℕ) := by
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [Fin.val_castSucc]
    push_cast
    linarith
  have h : ∀ᵐ z ∂(gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (i.castSucc : ℕ))) (√(2 * r))⁻¹), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiMeasure (mul_pos hβ hi))
  rw [tridiagonalEntryLaw]
  exact (measurePreserving_eval (fun k : Fin (n + 1) ↦ (gaussianReal 0 r⁻¹.toNNReal).prod
    (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹))
      i.castSucc).quasiMeasurePreserving.ae h

/-- The first pair of entries and the others are independent, and the others have the law of the
entries of the next smaller size. -/
private theorem lintegral_tridiagonalEntryLaw_succ (hβ : 0 ≤ β) (hr : 0 < r)
    (f : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ p, f p ∂tridiagonalEntryLaw β r (n + 1) =
      ∫⁻ z, f (Fin.cons z.1 z.2) ∂((gaussianReal 0 r⁻¹.toNNReal).prod
        (chiMeasure (β * n) (√(2 * r))⁻¹)).prod (tridiagonalEntryLaw β r n) := by
  have (k : Fin (n + 1)) := isProbabilityMeasure_entry (n := n + 1) hβ hr k
  have h := measurePreserving_piFinSuccAbove (fun k : Fin (n + 1) ↦
    (gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)) 0
  have h' := h.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f
  rw [tridiagonalEntryLaw, ← h', tridiagonalEntryLaw]
  simp only [Fin.succAbove_zero, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, sub_zero, add_sub_cancel_right, sub_add_eq_sub_sub_swap,
    MeasurableEquiv.coe_piFinSuccAbove_zero_symm]

/-- The square of the chi law of the off-diagonal entries is a Gamma law. -/
private theorem map_sq_chiMeasure_eq_gammaMeasure {k : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (chiMeasure k (√(2 * r))⁻¹).map (fun b ↦ b ^ 2) = gammaMeasure (k / 2) r := by
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  rw [chiMeasure_map_sq (inv_pos.2 (Real.sqrt_pos.2 h2r)), chiSquaredMeasure_eq_gammaMeasure hk,
    inv_pow, Real.sq_sqrt h2r.le, gammaMeasure_map_const_mul (inv_pos.2 h2r)]
  congr 1
  field_simp

/-- A squared chi variable times an independent Dirichlet vector is a vector of independent Gamma
variables. -/
private theorem map_sq_mul_prod_dirichletMeasure (hβ : 0 < β) (hr : 0 < r) (n : ℕ) :
    ((chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹).prod
      (dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2)).map (fun z i ↦ z.1 ^ 2 * z.2 i) =
        Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure (β / 2) r := by
  have hβ' : 0 < β / 2 := half_pos hβ
  have := isProbabilityMeasure_gammaMeasure hβ' hr
  have hk : 0 < β * (n + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_chiMeasure hk.le (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr)))
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ hβ'
  have hsum : ∑ _i : Fin (n + 1), β / 2 = β * (n + 1 : ℕ) / 2 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h := map_dirichletNormalize_sum_pi_gammaMeasure (fun _ : Fin (n + 1) ↦ hβ') hr
  rw [hsum, ← map_sq_chiMeasure_eq_gammaMeasure hk hr] at h
  calc _ = ((dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2).prod
        ((chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹).map fun b ↦ b ^ 2)).map
          (fun z i ↦ z.2 * z.1 i) := by
        rw [← Measure.map_id (μ := dirichletMeasure _), Measure.map_prod_map _ _ measurable_id
          (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id,
          ← Measure.prod_swap, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = _ := by
        rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
        refine (Measure.map_congr ?_).trans Measure.map_id
        filter_upwards [ae_pos_pi_gammaMeasure (fun _ : Fin (n + 1) ↦ β / 2) fun _ ↦ r] with x hx
        have hx' : ∑ i, x i ≠ 0 := (sum_pos (fun i _ ↦ hx i) univ_nonempty).ne'
        funext i
        simp only [Function.comp_apply, dirichletNormalize_apply, id_eq]
        field_simp

/-- Integrals against the joint law of the secular coefficients `(a, b² w)`, where `a` is the first
diagonal entry, `b` the first off-diagonal entry and `w` an independent Dirichlet vector. -/
private theorem lintegral_corner (hβ : 0 < β) (hr : 0 < r) {g : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, ∫⁻ w, g (Fin.cons z.1 fun i ↦ z.2 ^ 2 * w i)
        ∂(dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2)
        ∂(gaussianReal 0 r⁻¹.toNNReal).prod (chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹) =
      ∫⁻ z, (gaussianPDF 0 r⁻¹.toNNReal (z 0) *
        ∏ i : Fin (n + 1), gammaPDF (β / 2) r (z i.succ)) * g z := by
  have hβ' : 0 < β / 2 := half_pos hβ
  have := isProbabilityMeasure_gammaMeasure hβ' hr
  have := isProbabilityMeasure_chiMeasure (by positivity : 0 ≤ β * (n + 1 : ℕ))
    (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr)))
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ hβ'
  have hcons : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) ↦ (Fin.cons z.1 z.2 : Fin (n + 2) → ℝ) :=
    (MeasureTheory.measurableEmbedding_finCons (α := fun _ ↦ ℝ)).measurable
  have hv : r⁻¹.toNNReal ≠ 0 := by simpa using hr
  have hpdf : Measurable fun c : Fin (n + 1) → ℝ ↦ ∏ i, gammaPDF (β / 2) r (c i) :=
    measurable_fun_prod _ fun i _ ↦ (measurable_gammaPDF _ _).comp (measurable_pi_apply i)
  have hinner (a : ℝ) : ∫⁻ b, ∫⁻ w, g (Fin.cons a fun i ↦ b ^ 2 * w i)
      ∂(dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2) ∂chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹ =
        ∫⁻ c : Fin (n + 1) → ℝ, (∏ i, gammaPDF (β / 2) r (c i)) * g (Fin.cons a c) := by
    have hga : Measurable fun c : Fin (n + 1) → ℝ ↦ g (Fin.cons a c) :=
      hg.comp (hcons.comp measurable_prodMk_left)
    rw [← lintegral_prod (f := fun z : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        g (Fin.cons a fun i ↦ z.1 ^ 2 * z.2 i)) (hga.comp (by fun_prop)).aemeasurable,
      ← lintegral_map (f := fun c ↦ g (Fin.cons a c))
        (g := fun (z : ℝ × EuclideanSpace ℝ (Fin (n + 1))) i ↦ z.1 ^ 2 * z.2 i) hga (by fun_prop),
      map_sq_mul_prod_dirichletMeasure hβ hr n, pi_gammaMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hpdf hga]
    rfl
  have hgw : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      g (Fin.cons z.1.1 fun i ↦ z.1.2 ^ 2 * z.2 i) :=
    hg.comp (hcons.comp (g := fun z : ℝ × (Fin (n + 1) → ℝ) ↦ (Fin.cons z.1 z.2 : Fin (n + 2) → ℝ))
      (f := fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        (z.1.1, fun i ↦ z.1.2 ^ 2 * z.2 i)) (by fun_prop))
  rw [lintegral_prod _ hgw.lintegral_prod_right'.aemeasurable]
  simp only [hinner]
  have hmeas : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) ↦
      (∏ i, gammaPDF (β / 2) r (z.2 i)) * g (Fin.cons z.1 z.2) :=
    (hpdf.comp measurable_snd).mul (hg.comp hcons)
  have hdens : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) ↦ gaussianPDF 0 r⁻¹.toNNReal z.1 *
      ((∏ i, gammaPDF (β / 2) r (z.2 i)) * g (Fin.cons z.1 z.2)) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul hmeas
  rw [gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) hmeas.lintegral_prod_right', ← (volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 2) ↦ ℝ) 0).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp only [MeasurableEquiv.coe_piFinSuccAbove_zero_symm, Fin.cons_zero, Fin.cons_succ, mul_assoc,
    Pi.mul_apply]
  rw [Measure.volume_eq_prod, lintegral_prod _ hdens.aemeasurable]
  exact lintegral_congr fun a ↦ (lintegral_const_mul _ (hmeas.comp measurable_prodMk_left)).symm

/-- The density of the corner coefficient and the squared border entries, at positive border
entries. -/
private theorem gaussianPDF_mul_prod_gammaPDF (hr : 0 < r) (β : ℝ) :
    ∃ K : ℝ≥0∞, ∀ z : Fin (n + 1) → ℝ, (∀ i : Fin n, 0 < z i.succ) →
      gaussianPDF 0 r⁻¹.toNNReal (z 0) * ∏ i : Fin n, gammaPDF (β / 2) r (z i.succ) =
        K * ENNReal.ofReal (Real.exp (-(r / 2) * z 0 ^ 2) *
          ∏ i : Fin n, (z i.succ ^ (β / 2 - 1) * Real.exp (-(r * z i.succ)))) := by
  refine ⟨ENNReal.ofReal (√(2 * Real.pi * r⁻¹))⁻¹ *
    ENNReal.ofReal (r ^ (β / 2) / Real.Gamma (β / 2)) ^ n, fun z hz ↦ ?_⟩
  have hgauss : gaussianPDF 0 r⁻¹.toNNReal (z 0) =
      ENNReal.ofReal (√(2 * Real.pi * r⁻¹))⁻¹ * ENNReal.ofReal (Real.exp (-(r / 2) * z 0 ^ 2)) := by
    rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (inv_pos.2 hr).le,
      ENNReal.ofReal_mul (by positivity)]
    congr 3
    field_simp
    ring
  have hgamma (i : Fin n) : gammaPDF (β / 2) r (z i.succ) =
      ENNReal.ofReal (r ^ (β / 2) / Real.Gamma (β / 2)) *
        ENNReal.ofReal (z i.succ ^ (β / 2 - 1) * Real.exp (-(r * z i.succ))) := by
    rw [gammaPDF_of_nonneg (hz i).le, mul_assoc, ENNReal.ofReal_mul' (mul_nonneg
      (Real.rpow_nonneg (hz i).le _) (Real.exp_nonneg _))]
  rw [hgauss, prod_congr rfl fun i _ ↦ hgamma i, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_prod_of_nonneg
      fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hz i).le _) (Real.exp_nonneg _)]
  ring

/-- The pairs `(x, y)` such that `x` strictly interlaces `y`, both in decreasing order. -/
private def interlacingPairs (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) :=
  {z | ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc}

private theorem measurableSet_interlacingPairs (n : ℕ) : MeasurableSet (interlacingPairs n) := by
  simp only [interlacingPairs, Set.ofPred_forall, Set.ofPred_and]
  exact .iInter fun i ↦ (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The Lagrange weights of `x` at the nodes `y`, as a vector of the Euclidean space. -/
private def interlacingWeight (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun j ↦ nodalWeight univ y j * (nodal univ x).eval (y j)

private theorem measurable_interlacingWeight :
    Measurable fun z : (Fin n → ℝ) × (Fin (n + 1) → ℝ) ↦ interlacingWeight z.1 z.2 := by
  simp only [interlacingWeight, nodalWeight, eval_nodal]
  fun_prop

/-- The unnormalized density `exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` of the eigenvalues. -/
private def eigenvalueWeight (β r : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(r / 2) * ∑ i, x i ^ 2) * |(vandermonde x).det| ^ β

private theorem eigenvalueWeight_nonneg (β r : ℝ) (x : Fin n → ℝ) : 0 ≤ eigenvalueWeight β r x :=
  mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem measurable_eigenvalueWeight (β r : ℝ) :
    Measurable (eigenvalueWeight (n := n) β r) := by
  unfold eigenvalueWeight
  fun_prop

/-- The unnormalized joint density of the eigenvalues `y` of the matrix and the eigenvalues `x` of
the matrix without its first row and column. -/
private def pairWeight (β r : ℝ) (z : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  Real.exp (-(r / 2) * ∑ j, z.2 j ^ 2) * |(vandermonde z.2).det| *
    (|(vandermonde z.1).det| * ∏ i, ∏ j, |z.1 i - z.2 j| ^ (β / 2 - 1))

private theorem measurable_pairWeight (β r : ℝ) :
    Measurable (pairWeight (n := n) β r) := by
  unfold pairWeight
  fun_prop

/-- The normalizing constant of the Dirichlet law with all parameters `β / 2`. -/
private def dirichletConst (β : ℝ) (n : ℕ) : ℝ :=
  (∏ _j : Fin (n + 1), Real.Gamma (β / 2)) / Real.Gamma (∑ _j : Fin (n + 1), β / 2)

/-- For fixed eigenvalues `y` of the larger matrix, the integral over the eigenvalues of the smaller
matrix, by the Dixon–Anderson change of variables. -/
private theorem lintegral_pairWeight_of_strictAnti (hβ : 0 < β) (r : ℝ) {y : Fin (n + 1) → ℝ}
    (hy : StrictAnti y) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin n → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc},
        ENNReal.ofReal (pairWeight β r (x, y)) * f (interlacingWeight x y) =
      ENNReal.ofReal (dirichletConst β n) * (ENNReal.ofReal (eigenvalueWeight β r y) *
        ∫⁻ w, f w ∂dirichletMeasure fun _ ↦ β / 2) := by
  have hβ' : 0 < β / 2 := half_pos hβ
  have hK : 0 ≤ dirichletConst β n := div_nonneg
    (prod_nonneg fun _ _ ↦ (Real.Gamma_pos_of_pos hβ').le)
      (Real.Gamma_pos_of_pos (sum_pos (fun _ _ ↦ hβ') univ_nonempty)).le
  have hV : 0 < |(vandermonde y).det| := abs_pos.2 (det_vandermonde_ne_zero_iff.2 hy.injective)
  have hconst : ENNReal.ofReal (Real.exp (-(r / 2) * ∑ j, y j ^ 2) * |(vandermonde y).det|) *
      ENNReal.ofReal (dirichletConst β n *
        ∏ i, ∏ j ∈ Ioi i, |y i - y j| ^ (β / 2 + β / 2 - 1)) =
          ENNReal.ofReal (dirichletConst β n) * ENNReal.ofReal (eigenvalueWeight β r y) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK, add_halves,
      ← abs_det_vandermonde_rpow_eq_prod, Real.rpow_sub_one hV.ne', eigenvalueWeight]
    congr 1
    field_simp
  have hsplit (x : Fin n → ℝ) : ENNReal.ofReal (pairWeight β r (x, y)) =
      ENNReal.ofReal (Real.exp (-(r / 2) * ∑ j, y j ^ 2) * |(vandermonde y).det|) *
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - y j| ^ (β / 2 - 1)) := by
    rw [pairWeight, ENNReal.ofReal_mul (by positivity)]
  simp only [hsplit, mul_assoc, interlacingWeight]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_dixonAnderson_mul_of_strictAnti hy (fun _ ↦ hβ') f, ← dirichletConst, ← mul_assoc,
    hconst, mul_assoc]

/-- **Integrating out the eigenvalues of the smaller matrix.** The weights are independent of the
eigenvalues, with a Dirichlet law. -/
private theorem lintegral_pairWeight (hβ : 0 < β) (r : ℝ)
    {F : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, (interlacingPairs n).indicator (fun z ↦ ENNReal.ofReal (pairWeight β r z) *
        F (z.2, interlacingWeight z.1 z.2)) (x, y) =
      ENNReal.ofReal (dirichletConst β n) *
        ∫⁻ y in {y | StrictAnti y}, ENNReal.ofReal (eigenvalueWeight β r y) *
          ∫⁻ w, F (y, w) ∂dirichletMeasure fun _ ↦ β / 2 := by
  have hJ : Measurable ((interlacingPairs n).indicator fun z ↦ ENNReal.ofReal (pairWeight β r z) *
      F (z.2, interlacingWeight z.1 z.2)) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul (hF.comp
      (measurable_snd.prodMk measurable_interlacingWeight))).indicator
        (measurableSet_interlacingPairs n)
  rw [lintegral_lintegral_swap (f := fun x y ↦ (interlacingPairs n).indicator (fun z ↦
      ENNReal.ofReal (pairWeight β r z) * F (z.2, interlacingWeight z.1 z.2)) (x, y))
        hJ.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator isOpen_setOf_strictAnti.measurableSet]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : StrictAnti y
  · have hsec : MeasurableSet {x : Fin n → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} :=
      measurable_prodMk_right (measurableSet_interlacingPairs n)
    rw [Set.indicator_of_mem (by exact hy), ← lintegral_pairWeight_of_strictAnti hβ r hy
      fun w ↦ F (y, w), ← lintegral_indicator hsec]
    rfl
  · rw [Set.indicator_of_notMem (by exact hy)]
    refine (lintegral_congr fun x ↦ Set.indicator_of_notMem (fun h ↦ hy ?_) _).trans
      lintegral_zero
    exact strictAnti_right_of_strictInterlacing h

/-- The ordered eigenvalues are a measurable function of the entries. -/
theorem measurable_orderedEigenvalues_tridiagonalModel :
    Measurable fun p : Fin n → ℝ × ℝ ↦ orderedEigenvalues (tridiagonalModel p) :=
  (continuous_orderedEigenvalues.comp continuous_tridiagonalModel).measurable

private theorem toLp_tridiagonalWeight_ae_eq (hβ : 0 < β) (r : ℝ) (n : ℕ) :
    (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p)) =ᵐ[tridiagonalEntryLaw β r (n + 1)]
      fun p ↦ interlacingWeight (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))
        (orderedEigenvalues (tridiagonalModel p)) := by
  filter_upwards [ae_snd_castSucc_pos_tridiagonalEntryLaw hβ r n] with p hp
  exact congrArg _ (funext (tridiagonalWeight_eq fun i ↦ (hp i).ne'))

private theorem aemeasurable_tridiagonalWeight (hβ : 0 < β) (r : ℝ) (n : ℕ) :
    AEMeasurable (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p))
      (tridiagonalEntryLaw β r (n + 1)) := by
  refine ⟨_, ?_, toLp_tridiagonalWeight_ae_eq hβ r n⟩
  have h : Measurable fun p : Fin (n + 1) → ℝ × ℝ ↦
      orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ) :=
    measurable_orderedEigenvalues_tridiagonalModel.comp (by fun_prop)
  exact measurable_interlacingWeight.comp
    (h.prodMk measurable_orderedEigenvalues_tridiagonalModel)

/-- The coordinates `(x, a, c)` of a pair `(x, y)`, with the secular coefficients of `y` at `x`. -/
private def secularPair (z : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) :
    (Fin n → ℝ) × (Fin (n + 1) → ℝ) :=
  (z.1, secularCoeff z.1 z.2)

private theorem measurable_secularPair : Measurable (secularPair (n := n)) :=
  measurable_fst.prodMk measurable_secularCoeff

private theorem injOn_secularPair : Set.InjOn secularPair (interlacingPairs n) := by
  rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact congrArg _ (injOn_secularCoeff (strictAnti_left_of_strictInterlacing hz).injective
    (strictAnti_right_of_strictInterlacing hz).antitone
    (strictAnti_right_of_strictInterlacing hz').antitone h)

/-- Measurable functions of an interlacing pair are measurable functions of its secular
coordinates. -/
private theorem exists_measurable_comp_secularPair {H : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hH : Measurable H) : ∃ G : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ z ∈ interlacingPairs n, G (secularPair z) = H z := by
  have := (measurableSet_interlacingPairs n).standardBorel
  have he : MeasurableEmbedding fun z : interlacingPairs n ↦ secularPair z.val :=
    (measurable_secularPair.comp measurable_subtypeVal).measurableEmbedding
      injOn_secularPair.injective
  obtain ⟨G, hGm, hG⟩ := he.exists_measurable_extend (hH.comp measurable_subtypeVal) fun _ ↦ ⟨0⟩
  exact ⟨G, hGm, fun z hz ↦ congrFun hG ⟨z, hz⟩⟩

private theorem mk_mem_image_secularPair_iff {x : Fin n → ℝ} {z : Fin (n + 1) → ℝ} :
    (x, z) ∈ secularPair '' interlacingPairs n ↔
      z ∈ secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} := by
  constructor
  · rintro ⟨⟨x', y⟩, hy, h⟩
    obtain rfl : x' = x := congrArg Prod.fst h
    exact ⟨y, hy, congrArg Prod.snd h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(x, y), hy, rfl⟩

private theorem measurableSet_image_secularCoeff (x : Fin n → ℝ) :
    MeasurableSet (secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}) := by
  have h : MeasurableSet (Prod.mk x ⁻¹' (secularPair '' interlacingPairs n)) :=
    measurable_prodMk_left ((measurableSet_interlacingPairs n).image_of_measurable_injOn
      measurable_secularPair injOn_secularPair)
  have heq : Prod.mk x ⁻¹' (secularPair '' interlacingPairs n) =
      secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} :=
    Set.ext fun z ↦ mk_mem_image_secularPair_iff
  exact heq ▸ h

/-- For fixed eigenvalues `x` of the smaller matrix, the change of variables from the secular
coefficients to the eigenvalues `y` of the larger matrix. -/
private theorem lintegral_indicator_secularPair {K : ℝ≥0∞} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : ∀ z : Fin (n + 1) → ℝ, (∀ i : Fin n, 0 < z i.succ) →
      g z = K * ENNReal.ofReal (Real.exp (-(r / 2) * z 0 ^ 2) *
        ∏ i : Fin n, (z i.succ ^ (β / 2 - 1) * Real.exp (-(r * z i.succ)))))
    {G H : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hG : ∀ z ∈ interlacingPairs n, G (secularPair z) = H z) (x : Fin n → ℝ) :
    {x | StrictAnti x}.indicator (fun x ↦ ENNReal.ofReal (eigenvalueWeight β r x) *
        ∫⁻ z, g z * (secularPair '' interlacingPairs n).indicator G (x, z)) x =
      K * ∫⁻ y, (interlacingPairs n).indicator
        (fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) (x, y) := by
  by_cases hx : StrictAnti x
  swap
  · rw [Set.indicator_of_notMem (by exact hx), lintegral_congr fun y ↦ Set.indicator_of_notMem
      (fun h ↦ hx (strictAnti_left_of_strictInterlacing h)) _, lintegral_zero, mul_zero]
  set Dx := {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}
  have hDx : MeasurableSet Dx := measurable_prodMk_left (measurableSet_interlacingPairs n)
  have hJ : Measurable fun y ↦ ENNReal.ofReal (pairWeight β r (x, y)) * H (x, y) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul hH).comp measurable_prodMk_left
  calc _ = ENNReal.ofReal (eigenvalueWeight β r x) *
        ∫⁻ z in secularCoeff x '' Dx, g z * G (x, z) := by
        rw [Set.indicator_of_mem (by exact hx),
          ← lintegral_indicator (measurableSet_image_secularCoeff x)]
        congr 1
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ secularCoeff x '' Dx
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mk_mem_image_secularPair_iff.2 hz)]
        · rw [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem (mt mk_mem_image_secularPair_iff.1 hz), mul_zero]
    _ = ∫⁻ y in Dx, K * (ENNReal.ofReal (pairWeight β r (x, y)) * H (x, y)) := by
        rw [lintegral_image_secularCoeff x fun z ↦ g z * G (x, z),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hDx fun y hy ↦ ?_
        have h := exp_mul_prod_rpow_secularCoeff hy r (β / 2)
        rw [mul_div_cancel₀ β two_ne_zero] at h
        have hG' : G (x, secularCoeff x y) = H (x, y) := hG (x, y) hy
        rw [← eigenvalueWeight] at h
        rw [hG', hg _ (secularCoeff_succ_pos hy), pairWeight, ← h,
          ENNReal.ofReal_mul (eigenvalueWeight_nonneg _ _ _),
          ENNReal.ofReal_mul (p := |(vandermonde y).det| / |(vandermonde x).det|) (by positivity)]
        ring
    _ = _ := by
        rw [lintegral_const_mul _ hJ, ← lintegral_indicator hDx]
        rfl

/-- **Conditioning on the first row.** If the joint law of the eigenvalues `x` and the weights `w`
of the matrix of size `n + 1` is known up to a constant, then so is the joint law of `x` and the
secular coefficients `(a, b² w)`, for the first entries `(a, b)` of the matrix of size `n + 2`. -/
private theorem lintegral_eigenvalues_corner (hβ : 0 < β) (hr : 0 < r) {C : ℝ≥0∞}
    (hC : ∀ F : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
          ∂tridiagonalEntryLaw β r (n + 1) =
        C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
          ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2)
    {g : (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ),
        Fin.cons (p 0).1 fun i ↦ (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i)
          ∂tridiagonalEntryLaw β r (n + 2) =
      C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
        ∫⁻ z, (gaussianPDF 0 r⁻¹.toNNReal (z 0) *
          ∏ i : Fin (n + 1), gammaPDF (β / 2) r (z i.succ)) * g (x, z) := by
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  have := isProbabilityMeasure_tridiagonalEntryLaw hβ.le hr (n + 1)
  have := isProbabilityMeasure_chiMeasure (by positivity : 0 ≤ β * (n + 1 : ℕ))
    (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr)))
  set ν := (gaussianReal 0 r⁻¹.toNNReal).prod (chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹)
  have hF : Measurable fun z : ((ℝ × ℝ) × (Fin (n + 1) → ℝ)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      g (z.1.2, Fin.cons z.1.1.1 fun i ↦ z.1.1.2 ^ 2 * z.2 i) :=
    hg.comp (Measurable.prodMk (by fun_prop)
      ((MeasureTheory.measurableEmbedding_finCons (α := fun _ ↦ ℝ)).measurable.comp
        (f := fun z : ((ℝ × ℝ) × (Fin (n + 1) → ℝ)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          (z.1.1.1, fun i ↦ z.1.1.2 ^ 2 * z.2 i)) (by fun_prop)))
  have hinner : Measurable fun z : (ℝ × ℝ) × (Fin (n + 1) → ℝ) ↦
      ENNReal.ofReal (eigenvalueWeight β r z.2) * ∫⁻ w, g
        (z.2, Fin.cons z.1.1 fun i ↦ z.1.2 ^ 2 * w i)
          ∂(dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2) :=
    ((measurable_eigenvalueWeight β r).ennreal_ofReal.comp measurable_snd).mul
      hF.lintegral_prod_right'
  have hae : AEMeasurable (fun z : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) ↦
      ((z.1, orderedEigenvalues (tridiagonalModel z.2)), WithLp.toLp 2 (tridiagonalWeight z.2)))
        (ν.prod (tridiagonalEntryLaw β r (n + 1))) :=
    (measurable_fst.prodMk (measurable_orderedEigenvalues_tridiagonalModel.comp
      measurable_snd)).aemeasurable.prodMk ((aemeasurable_tridiagonalWeight hβ r
        n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hF' (a : ℝ × ℝ) : Measurable fun z : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      g (z.1, Fin.cons a.1 fun i ↦ a.2 ^ 2 * z.2 i) :=
    hF.comp (f := fun z : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦ ((a, z.1), z.2))
      (by fun_prop)
  calc _ = ∫⁻ a, ∫⁻ q, g (orderedEigenvalues (tridiagonalModel q),
          Fin.cons a.1 fun i ↦ a.2 ^ 2 * tridiagonalWeight q i)
            ∂tridiagonalEntryLaw β r (n + 1) ∂ν := by
        rw [lintegral_tridiagonalEntryLaw_succ hβ.le hr]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact lintegral_prod _ (hF.comp_aemeasurable hae)
    _ = _ := by
        rw [lintegral_congr fun a ↦ hC _ (hF' a), lintegral_const_mul _
          hinner.lintegral_prod_right', lintegral_lintegral_swap hinner.aemeasurable]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        dsimp only
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_corner hβ hr
          (g := fun z ↦ g (x, z)) (hg.comp measurable_prodMk_left)]

/-- **Changing variables from the first row to the eigenvalues.** If the joint law of the
eigenvalues and the weights of the matrix of size `n + 1` is known up to a constant, then the
eigenvalues of the matrix of size `n + 2` and of its lower right block have a joint density
proportional to `pairWeight` on the interlacing pairs. -/
private theorem exists_lintegral_pair (hβ : 0 < β) (hr : 0 < r) (n : ℕ) {C : ℝ≥0∞}
    (hC : ∀ F : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
          ∂tridiagonalEntryLaw β r (n + 1) =
        C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
          ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2) :
    ∃ K : ℝ≥0∞, ∀ H : (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ) → ℝ≥0∞, Measurable H →
      ∫⁻ p, H (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ),
          orderedEigenvalues (tridiagonalModel p)) ∂tridiagonalEntryLaw β r (n + 2) =
        K * ∫⁻ x, ∫⁻ y, (interlacingPairs (n + 1)).indicator
          (fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) (x, y) := by
  obtain ⟨K, hK⟩ := gaussianPDF_mul_prod_gammaPDF (n := n + 1) hr β
  refine ⟨C * K, fun H hH ↦ ?_⟩
  -- On the interlacing pairs, `H` factors through the secular coordinates.
  obtain ⟨G, hGm, hG⟩ := exists_measurable_comp_secularPair hH
  have hD := measurableSet_interlacingPairs (n + 1)
  have hG₀ : Measurable ((secularPair '' interlacingPairs (n + 1)).indicator G) :=
    hGm.indicator (hD.image_of_measurable_injOn measurable_secularPair injOn_secularPair)
  have hJ : Measurable ((interlacingPairs (n + 1)).indicator
      fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul hH).indicator hD
  rw [mul_assoc, ← lintegral_const_mul _ hJ.lintegral_prod_right',
    ← lintegral_congr (lintegral_indicator_secularPair hK hH hG),
    lintegral_indicator isOpen_setOf_strictAnti.measurableSet,
    ← lintegral_eigenvalues_corner hβ hr hC hG₀]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_snd_castSucc_pos_tridiagonalEntryLaw hβ r (n + 1)] with p hp
  have hp' (i : Fin (n + 1)) : (p i.castSucc).2 ≠ 0 := (hp i).ne'
  have hmem : (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ),
      orderedEigenvalues (tridiagonalModel p)) ∈ interlacingPairs (n + 1) :=
    strictInterlacing_orderedEigenvalues_tridiagonalModel hp'
  have hsec : secularPair (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ),
      orderedEigenvalues (tridiagonalModel p)) =
        (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ), Fin.cons (p 0).1 fun i ↦
          (p 0).2 ^ 2 * tridiagonalWeight (fun i ↦ p i.succ) i) :=
    Prod.ext rfl (secularCoeff_orderedEigenvalues_tridiagonalModel fun i ↦ hp' i.succ)
  rw [← hG _ hmem, ← Set.indicator_of_mem (Set.mem_image_of_mem secularPair hmem) G, hsec]

/-- The one-dimensional case: the eigenvalue is the Gaussian entry and the weight is `1`. -/
private theorem exists_lintegral_eigenvalues_weights_one (hβ : 0 < β) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, ∀ F : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
          ∂tridiagonalEntryLaw β r 1 =
        C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
          ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2 := by
  obtain ⟨K, hK⟩ := gaussianPDF_mul_prod_gammaPDF (n := 0) hr β
  refine ⟨K, fun F hF ↦ ?_⟩
  have (k : Fin 1) := isProbabilityMeasure_entry (n := 1) hβ.le hr k
  have hv : r⁻¹.toNNReal ≠ 0 := by simpa using hr
  set e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  have hval (p : Fin 1 → ℝ × ℝ) : (orderedEigenvalues (tridiagonalModel p),
      WithLp.toLp 2 (tridiagonalWeight p)) = (fun _ ↦ (p 0).1, e) := by
    refine Prod.ext (funext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [fst_zero_eq_sum_orderedEigenvalues_sub p]
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simpa [e] using sum_tridiagonalWeight p
  have hFe : Measurable fun a : ℝ ↦ F (fun _ ↦ a, e) := hF.comp (by fun_prop)
  have hSA : {x : Fin 1 → ℝ | StrictAnti x} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.strictAnti x
  have hdens (x : Fin 1 → ℝ) : gaussianPDF 0 r⁻¹.toNNReal (x 0) =
      K * ENNReal.ofReal (eigenvalueWeight β r x) := by
    simpa [eigenvalueWeight, det_vandermonde] using hK x fun i ↦ i.elim0
  have hmeas : Measurable fun x : Fin 1 → ℝ ↦ ENNReal.ofReal (eigenvalueWeight β r x) *
      ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2 :=
    (measurable_eigenvalueWeight β r).ennreal_ofReal.mul hF.lintegral_prod_right'
  have := isProbabilityMeasure_chiMeasure (k := β * (((1 : ℕ) : ℝ) - 1 - ((0 : Fin 1) : ℕ)))
    (by simp) (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr)))
  simp only [hval]
  calc ∫⁻ p, F (fun _ ↦ (p 0).1, e) ∂tridiagonalEntryLaw β r 1
      = ∫⁻ a, F (fun _ ↦ a, e) ∂gaussianReal 0 r⁻¹.toNNReal :=
        (measurePreserving_fst.comp (measurePreserving_eval (fun k : Fin 1 ↦ (gaussianReal 0
          r⁻¹.toNNReal).prod (chiMeasure (β * (((1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹))
            0)).lintegral_comp hFe
    _ = ∫⁻ x : Fin 1 → ℝ, gaussianPDF 0 r⁻¹.toNNReal (x 0) * F (fun _ ↦ x 0, e) := by
        rw [gaussianReal_of_var_ne_zero _ hv,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hFe]
        exact ((volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _) _).symm
    _ = _ := by
        rw [hSA, Measure.restrict_univ, ← lintegral_const_mul _ hmeas]
        refine lintegral_congr fun x ↦ ?_
        rw [dirichletMeasure_eq_dirac_of_card_eq_one (fun _ ↦ half_pos hβ) (Fintype.card_fin 1),
          lintegral_dirac' _ (f := fun w ↦ F (x, w)) (hF.comp measurable_prodMk_left), hdens,
          mul_assoc, show (fun _ ↦ x 0) = x from funext fun i ↦ congrArg x (Subsingleton.elim 0 i)]

/-- **The joint law of the eigenvalues and the weights up to normalization**, by induction on the
size. -/
private theorem exists_lintegral_eigenvalues_weights (hβ : 0 < β) (hr : 0 < r) (n : ℕ) :
    ∃ C : ℝ≥0∞, ∀ F : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
          ∂tridiagonalEntryLaw β r (n + 1) =
        C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
          ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2 := by
  induction n with
  | zero => exact exists_lintegral_eigenvalues_weights_one hβ hr
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨K, hK⟩ := exists_lintegral_pair hβ hr n hC
    refine ⟨K * ENNReal.ofReal (dirichletConst β (n + 1)), fun F hF ↦ ?_⟩
    rw [mul_assoc, ← lintegral_pairWeight hβ r hF, ← hK (fun z ↦ F (z.2, interlacingWeight z.1 z.2))
      (hF.comp (measurable_snd.prodMk measurable_interlacingWeight))]
    refine lintegral_congr_ae ?_
    filter_upwards [toLp_tridiagonalWeight_ae_eq hβ r (n + 1)] with p hp
    rw [hp]

/-- The weight `eigenvalueWeight` is that of the beta ensemble with a Gaussian one-particle
weight. -/
private theorem oneBodyBetaWeight_gaussian (β r : ℝ) (x : Fin n → ℝ) :
    oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n x = eigenvalueWeight β r x := by
  rw [oneBodyBetaWeight_def, eigenvalueWeight, ← Real.exp_sum, mul_sum]

private theorem isProbabilityMeasure_oneBodyBetaEnsemble_gaussian (hβ : 0 ≤ β) (hr : 0 < r)
    (n : ℕ) :
    IsProbabilityMeasure (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n) := by
  refine isProbabilityMeasure_oneBodyBetaEnsemble (fun t ↦ (Real.exp_pos _).le) ?_
  have h := integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst hβ hr n
  simp only [← abs_det_vandermonde_rpow_eq_prod] at h
  rw [oneBodyBetaPartition_def, integral_congr_ae (.of_forall (oneBodyBetaWeight_gaussian β r))]
  exact h.symm ▸ hermiteBetaSelbergConst_pos hβ hr n

/-- The ensemble with the one-particle weight `exp (-(r / 2) t²)` is zero for `r ≤ 0`: its weight
is not integrable, since the integrals with `c > 0` in place of `r` are unbounded as `c → 0`. -/
private theorem oneBodyBetaEnsemble_gaussian_of_nonpos (hβ : 0 ≤ β) (hr : r ≤ 0) (n : ℕ) :
    oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1) = 0 := by
  have hint : ¬Integrable (oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1)) := by
    intro h
    rw [funext (oneBodyBetaWeight_gaussian β r)] at h
    -- The Selberg constants are bounded by the integral of the weight.
    have hle (c : ℝ) (hc : 0 < c) : hermiteBetaSelbergConst β c (n + 1) ≤
        ∫ x : Fin (n + 1) → ℝ, eigenvalueWeight β r x := by
      rw [← integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst hβ hc]
      simp only [← abs_det_vandermonde_rpow_eq_prod]
      refine integral_mono_of_nonneg (.of_forall (eigenvalueWeight_nonneg β c)) h
        (.of_forall fun x ↦ ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ ↦ sq_nonneg _)
    have hexp : -(((n + 1 : ℕ) : ℝ) / 2 + β * (n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) - 1) / 4) < 0 := by
      push_cast
      rw [add_sub_cancel_right]
      have : 0 ≤ β * (n + 1) * n / 4 := by positivity
      have : (0 : ℝ) < (n + 1) / 2 := by positivity
      linarith
    have htop := (tendsto_rpow_neg_nhdsGT_zero hexp).atTop_mul_const
      (hermiteBetaSelbergConst_pos hβ one_pos (n + 1))
    obtain ⟨c, hc, hc₀⟩ := ((htop.eventually_gt_atTop
      (∫ x : Fin (n + 1) → ℝ, eigenvalueWeight β r x)).and self_mem_nhdsWithin).exists
    refine absurd (hle c hc₀) (not_le.2 (hc.trans_eq ?_))
    simp only [hermiteBetaSelbergConst_def, Real.one_rpow, one_mul, mul_assoc]
  rw [oneBodyBetaEnsemble_def, oneBodyBetaPartition_def, integral_undef hint]
  simp

/-- Integrals against the ordered ensemble with a Gaussian one-particle weight. -/
private theorem lintegral_smul_restrict_oneBodyBetaEnsemble_gaussian (β r : ℝ) (n : ℕ)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂((n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β
        (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n).restrict {x | StrictAnti x}) =
      n.factorial * ENNReal.ofReal
          (oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n)⁻¹ *
        ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) * f x := by
  have hd : Measurable fun x ↦ ENNReal.ofReal
      ((oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n)⁻¹ *
        oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n x) := by fun_prop
  rw [lintegral_smul_measure, smul_eq_mul, oneBodyBetaEnsemble_def,
    restrict_withDensity isOpen_setOf_strictAnti.measurableSet,
    lintegral_withDensity_eq_lintegral_mul _ hd hf, mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, oneBodyBetaWeight_gaussian, ENNReal.ofReal_mul' (eigenvalueWeight_nonneg _ _ _),
    mul_assoc]

/-- **The Dumitriu–Edelman theorem.** Let `T` be the random symmetric tridiagonal matrix of size
`n + 1` with independent entries, `N(0, 1/r)` on the diagonal and `χ_{β n}, χ_{β (n - 1)}, …, χ_β`,
divided by `√(2r)`, next to it. Then its decreasing eigenvalues and its spectral weights, the
squares of the first coordinates of its unit eigenvectors, are independent. The eigenvalues have the
law of the decreasing rearrangement of the beta ensemble with density proportional to
`exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β`, and the weights have the Dirichlet law with all
parameters `β / 2`.

For `β = 0` the weights are those of a diagonal matrix, and `dirichletMeasure` is zero. For `r ≤ 0`
both sides are zero. -/
theorem map_orderedEigenvalues_tridiagonalWeight (hβ : 0 < β) (r : ℝ) (n : ℕ) :
    (tridiagonalEntryLaw β r (n + 1)).map (fun p ↦
        (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))) =
      (((n + 1).factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2))
        (n + 1)).restrict {x | StrictAnti x}).prod (dirichletMeasure fun _ ↦ β / 2) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [tridiagonalEntryLaw_of_nonpos β hr, oneBodyBetaEnsemble_gaussian_of_nonpos hβ.le hr]
    simp
  have := isProbabilityMeasure_tridiagonalEntryLaw hβ.le hr (n + 1)
  have := isProbabilityMeasure_oneBodyBetaEnsemble_gaussian hβ.le hr (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  obtain ⟨C, hC⟩ := exists_lintegral_eigenvalues_weights hβ hr n
  -- Both measures have total mass one, which identifies the constants.
  have hCc : C = (n + 1).factorial * ENNReal.ofReal
      (oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1))⁻¹ := by
    have h₁ := hC (fun _ ↦ 1) measurable_const
    have h₂ := lintegral_smul_restrict_oneBodyBetaEnsemble_gaussian β r (n + 1)
      (f := fun _ ↦ 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one, one_mul, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      oneBodyBetaEnsemble_setOf_strictAnti] at h₁ h₂
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast (n + 1).factorial_ne_zero)
      (ENNReal.natCast_ne_top _)] at h₂
    exact (ENNReal.eq_inv_of_mul_eq_one_left h₁.symm).trans
      (ENNReal.eq_inv_of_mul_eq_one_left h₂.symm).symm
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map' hF.aemeasurable (measurable_orderedEigenvalues_tridiagonalModel.aemeasurable
    |>.prodMk (aemeasurable_tridiagonalWeight hβ r n)), hC F hF, hCc,
    lintegral_prod _ hF.aemeasurable,
    lintegral_smul_restrict_oneBodyBetaEnsemble_gaussian β r (n + 1) hF.lintegral_prod_right']

/-- For `β = 0` the off-diagonal entries vanish and the diagonal ones are independent Gaussian
variables, which form the beta ensemble without interaction. -/
private theorem tridiagonalEntryLaw_zero (hr : 0 < r) (n : ℕ) :
    tridiagonalEntryLaw 0 r n = (oneBodyBetaEnsemble 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2))
      n).map fun a i ↦ (a i, 0) := by
  have hv : r⁻¹.toNNReal ≠ 0 := by simpa using hr
  have := isProbabilityMeasure_oneBodyBetaEnsemble_gaussian le_rfl hr n
  -- Both measures are multiples of the same measure, with total mass one.
  obtain ⟨K, hK⟩ := gaussianPDF_mul_prod_gammaPDF (n := 0) hr 0
  have hpdf (t : ℝ) : gaussianPDF 0 r⁻¹.toNNReal t =
      K * ENNReal.ofReal (Real.exp (-(r / 2) * t ^ 2)) := by
    simpa using hK (fun _ ↦ t) fun i ↦ i.elim0
  set μ : Measure (Fin n → ℝ) := volume.withDensity fun x ↦ ENNReal.ofReal (eigenvalueWeight 0 r x)
  have hew := (measurable_eigenvalueWeight (n := n) 0 r).ennreal_ofReal
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 r⁻¹.toNNReal) = K ^ n • μ := by
    have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 r⁻¹.toNNReal)) := by
      rw [← gaussianReal_of_var_ne_zero _ hv]
      infer_instance
    have h : (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ).withDensity
        (gaussianPDF 0 r⁻¹.toNNReal)) =
          (volume : Measure (Fin n → ℝ)).withDensity
            fun x ↦ ∏ i, gaussianPDF 0 r⁻¹.toNNReal (x i) := by
      rw [volume_pi]
      exact pi_withDensity (fun _ ↦ (volume : Measure ℝ)) fun _ ↦ measurable_gaussianPDF _ _
    rw [gaussianReal_of_var_ne_zero _ hv, h, ← withDensity_smul _ hew]
    refine congrArg _ (funext fun x ↦ ?_)
    simp only [hpdf, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Pi.smul_apply,
      smul_eq_mul, eigenvalueWeight, Real.rpow_zero, mul_one, mul_sum, Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
  have hE : oneBodyBetaEnsemble 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n = ENNReal.ofReal
      (oneBodyBetaPartition 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n)⁻¹ • μ := by
    rw [oneBodyBetaEnsemble_def, ← withDensity_smul _ hew]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, oneBodyBetaWeight_gaussian,
      ENNReal.ofReal_mul' (eigenvalueWeight_nonneg _ _ _)]
  have h₁ := congrArg (· Set.univ) hpi
  have h₂ := congrArg (· Set.univ) hE
  simp only [measure_univ, _root_.smul_apply, smul_eq_mul] at h₁ h₂
  have heq : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 r⁻¹.toNNReal) =
      oneBodyBetaEnsemble 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n := by
    rw [hpi, hE, ENNReal.eq_inv_of_mul_eq_one_left h₁.symm,
      ENNReal.eq_inv_of_mul_eq_one_left h₂.symm]
  rw [← heq, Measure.pi_map_pi (f := fun _ a ↦ (a, (0 : ℝ))) fun _ ↦ by fun_prop,
    tridiagonalEntryLaw]
  simp only [zero_mul, chiMeasure_zero (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr))),
    Measure.prod_dirac]

/-- The ordered eigenvalues of a diagonal matrix do not depend on the order of its entries. -/
private theorem orderedEigenvalues_tridiagonalModel_diagonal_comp_perm (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    orderedEigenvalues (tridiagonalModel fun i ↦ ((a ∘ σ) i, 0)) =
      orderedEigenvalues (tridiagonalModel fun i ↦ (a i, 0)) := by
  have h (b : Fin n → ℝ) : (tridiagonalModel fun i ↦ (b i, 0) : Matrix (Fin n) (Fin n) ℝ) =
      diagonal b := by
    ext i j
    simp [tridiagonalModel_apply, diagonal_apply]
  have heig := (IsHermitian.eigenvalues₀_eq_eigenvalues₀_iff
    (isHermitian_coe (tridiagonalModel fun i ↦ ((a ∘ σ) i, 0)))
    (isHermitian_coe (tridiagonalModel fun i ↦ (a i, 0)))).2 (by
      rw [h, h, charpoly_diagonal, charpoly_diagonal]
      exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (a i))
  exact congrArg (· ∘ Fin.cast (Fintype.card_fin n).symm) heig

/-- **The eigenvalues of the tridiagonal model.** For `β ≥ 0`, the decreasing eigenvalues of the
random tridiagonal matrix with entry law `TauCeti.Probability.tridiagonalEntryLaw β r n` have the
law of the decreasing rearrangement of the beta ensemble with one-particle weight
`exp (-(r / 2) t²)`. For `β = 0` the matrix is diagonal. -/
theorem map_orderedEigenvalues_tridiagonalModel (hβ : 0 ≤ β) (r : ℝ) (n : ℕ) :
    (tridiagonalEntryLaw β r n).map (fun p ↦ orderedEigenvalues (tridiagonalModel p)) =
      (n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2))
        n).restrict {x | StrictAnti x} := by
  have hm := measurable_orderedEigenvalues_tridiagonalModel (n := n)
  rcases n with _ | n
  · -- Both sides are probability measures on a one-point space.
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain rfl : s = Set.univ := Subsingleton.eq_univ_of_nonempty hne
      have hSA : {x : Fin 0 → ℝ | StrictAnti x} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.strictAnti x
      have (k : Fin 0) : SigmaFinite ((gaussianReal 0 r⁻¹.toNNReal).prod
          (chiMeasure (β * (((0 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)) := k.elim0
      rw [Measure.map_apply hm hs, hSA, tridiagonalEntryLaw, Set.preimage_univ, Measure.pi_univ]
      simp [oneBodyBetaEnsemble_def, oneBodyBetaPartition_def, oneBodyBetaWeight_def, Measure.real,
        volume_pi]
  rcases le_or_gt r 0 with hr | hr
  · rw [tridiagonalEntryLaw_of_nonpos β hr, oneBodyBetaEnsemble_gaussian_of_nonpos hβ hr]
    simp
  rcases hβ.eq_or_lt with rfl | hβ
  · have hd : Measurable fun (a : Fin (n + 1) → ℝ) i ↦ (a i, (0 : ℝ)) := by fun_prop
    rw [tridiagonalEntryLaw_zero hr, Measure.map_map hm hd,
      ← map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble 0 _ (hm.comp hd)
        fun σ x ↦ orderedEigenvalues_tridiagonalModel_diagonal_comp_perm x σ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    refine Measure.ae_smul_measure
      ((ae_restrict_mem isOpen_setOf_strictAnti.measurableSet).mono fun x hx ↦ ?_) _
    have hx' : tridiagonalModel (fun i ↦ (x i, (0 : ℝ))) = selfAdjointDiagonal (𝕜 := ℝ) x := by
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      simp [tridiagonalModel_apply, diagonal_apply]
    rw [Function.comp_apply, hx', orderedEigenvalues_selfAdjointDiagonal hx.antitone, id]
  · have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
    have h := congrArg (Measure.map Prod.fst) (map_orderedEigenvalues_tridiagonalWeight hβ r n)
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    rw [← h, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hm.aemeasurable.prodMk (aemeasurable_tridiagonalWeight hβ r n))]
    rfl

/-- **The spectral weights of the tridiagonal model.** The squares of the first coordinates of the
unit eigenvectors have the Dirichlet law with all parameters `β / 2`, whatever the variance of the
entries. -/
theorem map_tridiagonalWeight (hβ : 0 < β) (hr : 0 < r) (n : ℕ) :
    (tridiagonalEntryLaw β r (n + 1)).map (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p)) =
      dirichletMeasure fun _ ↦ β / 2 := by
  have := isProbabilityMeasure_oneBodyBetaEnsemble_gaussian hβ.le hr (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  have h := congrArg (Measure.map Prod.snd) (map_orderedEigenvalues_tridiagonalWeight hβ r n)
  rw [Measure.map_snd_prod, _root_.smul_apply, Measure.restrict_apply_univ,
    oneBodyBetaEnsemble_setOf_strictAnti, smul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast (n + 1).factorial_ne_zero)
      (ENNReal.natCast_ne_top _), one_smul, AEMeasurable.map_map_of_aemeasurable
        measurable_snd.aemeasurable
          (measurable_orderedEigenvalues_tridiagonalModel.aemeasurable.prodMk
            (aemeasurable_tridiagonalWeight hβ r n))] at h
  exact h

/-- **Symmetric statistics of the eigenvalues of the tridiagonal model.** A statistic of the
eigenvalues that does not depend on their order has the law of the same statistic of the beta
ensemble. -/
theorem map_comp_orderedEigenvalues_tridiagonalModel (hβ : 0 ≤ β) (r : ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    (tridiagonalEntryLaw β r n).map (fun p ↦ F (orderedEigenvalues (tridiagonalModel p))) =
      (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n).map F := by
  rw [← map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β _ hF hFσ,
    ← map_orderedEigenvalues_tridiagonalModel hβ r n,
    Measure.map_map hF measurable_orderedEigenvalues_tridiagonalModel]
  rfl

end TauCeti.Probability
