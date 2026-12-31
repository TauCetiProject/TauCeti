/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Eigenvalues.Tridiagonal
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.MeasureTheory.Integral.Selberg.Secular
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Order.Interlacing
import TauCeti.Probability.Distributions.Dirichlet.Chi
import TauCeti.Probability.Distributions.Dirichlet.DixonAnderson
import TauCeti.Probability.Distributions.Gamma.Gaussian
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Normalization
import TauCeti.Topology.Constructions.Pi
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
* `TauCeti.Probability.measurePreserving_finCons_tridiagonalEntryLaw`: the entry law is the image
  of the product of the law of the first pair and the entry law of the next smaller size. For
  `β ≥ 0` and `r > 0`, the first pair of entries is independent of the others, which have that law.
* `TauCeti.Probability.lintegral_tridiagonalEntryLaw_succ`: integrals against the entry law as
  iterated integrals over the first pair of entries and the others.
* `TauCeti.Probability.tridiagonalEntryLaw_zero_left`: for `β = 0` the off-diagonal entries vanish,
  and the diagonal ones form the beta ensemble without interaction.
* `TauCeti.Probability.ae_snd_last_eq_zero_tridiagonalEntryLaw`: the last off-diagonal parameter,
  which the matrix does not use, is almost surely zero.
* `TauCeti.Probability.ae_injective_orderedEigenvalues_tridiagonalModel`: the eigenvalues are almost
  surely simple.
* `TauCeti.Probability.aemeasurable_tridiagonalWeight`: the weights are almost everywhere measurable
  with respect to `TauCeti.Probability.tridiagonalEntryLaw β r (n + 1)`, for all real `β` and `r`.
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
`n`, for `β ≥ 0` and `r > 0`: all coordinates are independent, `aₖ` is Gaussian with mean `0` and
variance `1 / r`, and `bₖ` is a chi variable with `β (n - 1 - k)` degrees of freedom divided by
`√(2r)`. The last coordinate `bₙ₋₁`, which `TauCeti.tridiagonalModel` does not use, is zero.

The definition accepts all real `β` and `r`. It gives the zero measure for `r ≤ 0` in positive size
(`TauCeti.Probability.tridiagonalEntryLaw_of_nonpos`), and for `β < 0` in size at least two
(`TauCeti.Probability.tridiagonalEntryLaw_of_neg`), where a chi law has negative degree. -/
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

/-- The law of the entries is a finite measure for all parameters. -/
instance isFiniteMeasure_tridiagonalEntryLaw (β r : ℝ) (n : ℕ) :
    IsFiniteMeasure (tridiagonalEntryLaw β r n) := by
  rw [tridiagonalEntryLaw]
  infer_instance

/-- In size zero, the law of the entries is the point mass at the empty sequence. -/
@[simp]
theorem tridiagonalEntryLaw_zero_size (β r : ℝ) : tridiagonalEntryLaw β r 0 = Measure.dirac 0 :=
  Measure.pi_of_empty _ 0

/-- For `r ≤ 0` the scale of the chi laws is zero, and so is the law of the entries in positive
size. -/
@[simp]
theorem tridiagonalEntryLaw_of_nonpos (β : ℝ) (hr : r ≤ 0) (n : ℕ) :
    tridiagonalEntryLaw β r (n + 1) = 0 := by
  have h (k : ℝ) : chiMeasure k (√(2 * r))⁻¹ = 0 :=
    chiMeasure_of_scale_nonpos (by rw [Real.sqrt_eq_zero_of_nonpos (by linarith), _root_.inv_zero])
  exact Measure.pi_eq_zero_of_eq_zero (k := 0) (by rw [h, Measure.prod_zero])

/-- For `β < 0` and size at least two, the first chi law has a negative degree and is zero, and so
is the law of the entries. -/
@[simp]
theorem tridiagonalEntryLaw_of_neg (hβ : β < 0) (r : ℝ) (n : ℕ) :
    tridiagonalEntryLaw β r (n + 2) = 0 := by
  have hk : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 - ((0 : Fin (n + 2)) : ℕ) := by
    rw [Fin.val_zero]
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]
  exact Measure.pi_eq_zero_of_eq_zero (k := 0)
    (by rw [chiMeasure_of_neg (mul_neg_of_neg_of_pos hβ hk), Measure.prod_zero])

/-- The off-diagonal entries are almost surely positive. -/
theorem ae_snd_castSucc_pos_tridiagonalEntryLaw (hβ : 0 < β) (r : ℝ) (n : ℕ) :
    ∀ᵐ p ∂tridiagonalEntryLaw β r (n + 1), ∀ i : Fin n, 0 < (p i.castSucc).2 := by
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
  exact (Measure.quasiMeasurePreserving_eval (fun k : Fin (n + 1) ↦
    (gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)) i.castSucc).ae h

/-- The last off-diagonal parameter, which the matrix does not use, is almost surely zero, for all
real `β` and `r`. -/
theorem ae_snd_last_eq_zero_tridiagonalEntryLaw (β r : ℝ) (n : ℕ) :
    ∀ᵐ p ∂tridiagonalEntryLaw β r (n + 1), (p (Fin.last n)).2 = 0 := by
  have hχ : ∀ᵐ b ∂chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (Fin.last n : ℕ))) (√(2 * r))⁻¹,
      b = 0 := by
    rw [Fin.val_last, Nat.cast_add_one, add_sub_cancel_right, sub_self, mul_zero]
    rcases (inv_nonneg.2 (Real.sqrt_nonneg (2 * r))).eq_or_lt with h | h
    · rw [chiMeasure_of_scale_nonpos h.ge, ae_zero]
      exact Filter.eventually_bot
    · rw [chiMeasure_zero h, ae_dirac_iff (measurableSet_singleton 0)]
  have h : ∀ᵐ z ∂(gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (Fin.last n : ℕ))) (√(2 * r))⁻¹), z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hχ
  rw [tridiagonalEntryLaw]
  exact (Measure.quasiMeasurePreserving_eval (fun k : Fin (n + 1) ↦
    (gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)) (Fin.last n)).ae h

/-- **Decomposition of the entry law along the first row.** For all real `β` and `r`, prepending the
first pair of entries maps the product of the Gaussian law of variance `max (1 / r) 0`, the law of a
chi variable with `β n` degrees of freedom divided by `√(2r)`, and the entry law of size `n` to the
entry law of size `n + 1`.

For `β ≥ 0` and `r > 0` these are probability measures
(`TauCeti.Probability.isProbabilityMeasure_tridiagonalEntryLaw`). Then the statement says that the
first pair of entries is independent of the others, and that the others have the entry law of the
next smaller size. For other parameters some of the measures can be zero, and the marginal of the
other entries need not be the entry law of size `n`. -/
theorem measurePreserving_finCons_tridiagonalEntryLaw (β r : ℝ) (n : ℕ) :
    MeasurePreserving
      (fun z : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦ (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ × ℝ))
      (((gaussianReal 0 r⁻¹.toNNReal).prod (chiMeasure (β * n) (√(2 * r))⁻¹)).prod
        (tridiagonalEntryLaw β r n)) (tridiagonalEntryLaw β r (n + 1)) := by
  have h := Measure.measurePreserving_finCons_succ fun k : Fin (n + 1) ↦
    (gaussianReal 0 r⁻¹.toNNReal).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)
  simpa only [tridiagonalEntryLaw, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, sub_zero, add_sub_cancel_right, sub_add_eq_sub_sub_swap] using h

/-- Integration against the entry law, with the first pair of entries integrated last, for all real
`β` and `r`. -/
theorem lintegral_tridiagonalEntryLaw_succ (β r : ℝ)
    {F : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂tridiagonalEntryLaw β r (n + 1) =
      ∫⁻ a, ∫⁻ b, ∫⁻ p, F (Fin.cons (a, b) p) ∂tridiagonalEntryLaw β r n
        ∂chiMeasure (β * n) (√(2 * r))⁻¹ ∂gaussianReal 0 r⁻¹.toNNReal := by
  rw [← (measurePreserving_finCons_tridiagonalEntryLaw β r n).lintegral_comp hF,
    lintegral_prod _ hF.comp_finCons.aemeasurable,
    lintegral_prod _ hF.comp_finCons.lintegral_prod_right'.aemeasurable]

/-- For `β = 0` the off-diagonal entries vanish and the diagonal ones form the beta ensemble without
interaction. For `r > 0` they are independent Gaussian variables
(`TauCeti.Probability.oneBodyBetaEnsemble_zero_gaussian`); for `r ≤ 0` and `n > 0` both sides are
zero. -/
theorem tridiagonalEntryLaw_zero_left (r : ℝ) (n : ℕ) :
    tridiagonalEntryLaw 0 r n = (oneBodyBetaEnsemble 0 (fun t ↦ Real.exp (-(r / 2) * t ^ 2))
      n).map fun a i ↦ (a i, 0) := by
  have hm : Measurable fun (a : Fin n → ℝ) i ↦ (a i, (0 : ℝ)) := by fun_prop
  rcases le_or_gt r 0 with hr | hr
  · cases n with
    | zero =>
      rw [tridiagonalEntryLaw_zero_size, oneBodyBetaEnsemble_zero_size, Measure.map_dirac' hm]
      exact congrArg _ (Subsingleton.elim _ _)
    | succ n =>
      simp only [neg_mul, tridiagonalEntryLaw_of_nonpos 0 hr,
        oneBodyBetaEnsemble_gaussian_of_nonpos 0 hr, Measure.map_zero]
  rw [oneBodyBetaEnsemble_zero_gaussian hr,
    Measure.pi_map_pi (f := fun _ a ↦ (a, (0 : ℝ))) fun _ ↦ by fun_prop, tridiagonalEntryLaw]
  simp only [zero_mul, chiMeasure_zero (inv_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos hr))),
    Measure.prod_dirac]

/-- **The eigenvalues are almost surely simple**, for all real `β` and `r`. For `β > 0` the
off-diagonal entries do not vanish. For `β = 0` the matrix is diagonal, with almost surely distinct
entries. For `β < 0` the matrix has size at most one, or the law of the entries is zero. -/
theorem ae_injective_orderedEigenvalues_tridiagonalModel (β r : ℝ) (n : ℕ) :
    ∀ᵐ p ∂tridiagonalEntryLaw β r n,
      Function.Injective (orderedEigenvalues (tridiagonalModel p)) := by
  rcases n with _ | n
  · exact .of_forall fun p ↦ Function.injective_of_subsingleton _
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · cases n with
    | zero => exact .of_forall fun p i j _ ↦ Subsingleton.elim (α := Fin 1) i j
    | succ n => simp [tridiagonalEntryLaw_of_neg hβ]
  · have hS : MeasurableSet {p : Fin (n + 1) → ℝ × ℝ |
        Function.Injective (orderedEigenvalues (tridiagonalModel p))} :=
      measurable_orderedEigenvalues_tridiagonalModel isOpen_setOf_injective.measurableSet
    have hd : Measurable fun (a : Fin (n + 1) → ℝ) i ↦ (a i, (0 : ℝ)) := by fun_prop
    rw [tridiagonalEntryLaw_zero_left, ae_map_iff hd.aemeasurable hS]
    filter_upwards [ae_injective_oneBodyBetaEnsemble 0 _ (n + 1)] with a ha
    rw [tridiagonalModel_prodMk_zero,
      ← orderedEigenvalues_selfAdjointDiagonal_comp_perm a (Tuple.sortDesc a),
      orderedEigenvalues_selfAdjointDiagonal (Tuple.antitone_sortDesc a)]
    exact ha.comp (Tuple.sortDesc a).injective
  · filter_upwards [ae_snd_castSucc_pos_tridiagonalEntryLaw hβ r n] with p hp
    exact (strictAnti_orderedEigenvalues_tridiagonalModel fun i ↦ (hp i).ne').injective

/-- The spectral weights are almost everywhere measurable functions of the random entries, for all
real `β` and `r`. -/
theorem aemeasurable_tridiagonalWeight (β r : ℝ) (n : ℕ) :
    AEMeasurable (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p))
      (tridiagonalEntryLaw β r (n + 1)) :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_tridiagonalWeight_of_ae_injective
    (ae_injective_orderedEigenvalues_tridiagonalModel β r (n + 1)))

/-- The square of the first off-diagonal entry times an independent Dirichlet vector is a vector of
independent Gamma variables. -/
private theorem map_sq_mul_prod_corner (hβ : 0 < β) (hr : 0 < r) (n : ℕ) :
    ((chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹).prod
      (dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2)).map (fun z i ↦ z.1 ^ 2 * z.2 i) =
        Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure (β / 2) r := by
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have h := map_sq_mul_prod_chiMeasure_dirichletMeasure (fun _ : Fin (n + 1) ↦ half_pos hβ)
    (inv_pos.2 (Real.sqrt_pos.2 h2r))
  have hdeg : 2 * ∑ _i : Fin (n + 1), β / 2 = β * (n + 1 : ℕ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rwa [hdeg, Real.one_div_mul_inv_sqrt_mul_sq two_ne_zero h2r.le] at h

/-- Integrals against the joint law of the secular coefficients `(a, b² w)`, where `a` is the first
diagonal entry, `b` the first off-diagonal entry and `w` an independent Dirichlet vector. -/
private theorem lintegral_corner (hβ : 0 < β) (hr : 0 < r) {g : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, ∫⁻ w, g (Fin.cons z.1 fun i ↦ z.2 ^ 2 * w i)
        ∂(dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2)
        ∂(gaussianReal 0 r⁻¹.toNNReal).prod (chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹) =
      ∫⁻ z, (gaussianPDF 0 r⁻¹.toNNReal (z 0) *
        ∏ i : Fin (n + 1), gammaPDF (β / 2) r (z i.succ)) * g z := by
  have hinner (a : ℝ) : ∫⁻ b, ∫⁻ w, g (Fin.cons a fun i ↦ b ^ 2 * w i)
      ∂(dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2) ∂chiMeasure (β * (n + 1 : ℕ)) (√(2 * r))⁻¹ =
        ∫⁻ c, g (Fin.cons a c) ∂Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure (β / 2) r := by
    have hga : Measurable fun c : Fin (n + 1) → ℝ ↦ g (Fin.cons a c) :=
      hg.comp_finCons.comp measurable_prodMk_left
    rw [← map_sq_mul_prod_corner hβ hr n, lintegral_map hga (by fun_prop),
      lintegral_prod (fun z : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        g (Fin.cons a fun i ↦ z.1 ^ 2 * z.2 i)) (hga.comp (by fun_prop)).aemeasurable]
  have hgw : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      g (Fin.cons z.1.1 fun i ↦ z.1.2 ^ 2 * z.2 i) :=
    hg.comp_finCons.comp (f := fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      (z.1.1, fun i ↦ z.1.2 ^ 2 * z.2 i)) (by fun_prop)
  rw [lintegral_prod _ hgw.lintegral_prod_right'.aemeasurable]
  simp only [hinner]
  exact lintegral_finCons_gaussianReal_pi_gammaMeasure 0 (by simpa using hr) _ _ hg

/-- The density of the corner coefficient and the squared border entries, at positive border
entries, up to a constant. -/
private theorem exists_gaussianPDF_mul_prod_gammaPDF (β r : ℝ) :
    ∃ K : ℝ≥0∞, ∀ z : Fin (n + 1) → ℝ, (∀ i : Fin n, 0 < z i.succ) →
      gaussianPDF 0 r⁻¹.toNNReal (z 0) * ∏ i : Fin n, gammaPDF (β / 2) r (z i.succ) =
        K * ENNReal.ofReal (Real.exp (-(r / 2) * z 0 ^ 2) *
          ∏ i : Fin n, (z i.succ ^ (β / 2 - 1) * Real.exp (-(r * z i.succ)))) :=
  ⟨_, fun z hz ↦ gaussianPDF_mul_prod_gammaPDF r (fun _ ↦ β / 2) (z 0) fun i ↦ (hz i).le⟩

/-- The unnormalized density `exp (-(r / 2) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` of the eigenvalues, see
`TauCeti.Probability.oneBodyBetaWeight_gaussian`. -/
private abbrev eigenvalueWeight (β r : ℝ) (x : Fin n → ℝ) : ℝ :=
  oneBodyBetaWeight β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n x

private theorem eigenvalueWeight_nonneg (β r : ℝ) (x : Fin n → ℝ) : 0 ≤ eigenvalueWeight β r x :=
  oneBodyBetaWeight_nonneg (fun _ ↦ (Real.exp_pos _).le) x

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
      ← abs_det_vandermonde_rpow_eq_prod, Real.rpow_sub_one hV.ne', eigenvalueWeight,
      oneBodyBetaWeight_gaussian]
    congr 1
    field_simp
  have hsplit (x : Fin n → ℝ) : ENNReal.ofReal (pairWeight β r (x, y)) =
      ENNReal.ofReal (Real.exp (-(r / 2) * ∑ j, y j ^ 2) * |(vandermonde y).det|) *
        ENNReal.ofReal (|(vandermonde x).det| * ∏ i, ∏ j, |x i - y j| ^ (β / 2 - 1)) := by
    rw [pairWeight, ENNReal.ofReal_mul (by positivity)]
  simp only [hsplit, mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_dixonAnderson_mul_of_strictAnti hy (fun _ ↦ hβ') f, ← dirichletConst, ← mul_assoc,
    hconst, mul_assoc]

/-- **Integrating out the eigenvalues of the smaller matrix.** The weights are independent of the
eigenvalues, with a Dirichlet law. -/
private theorem lintegral_pairWeight (hβ : 0 < β) (r : ℝ)
    {F : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, (strictInterlacingPairs ℝ n).indicator (fun z ↦ ENNReal.ofReal (pairWeight β r z) *
        F (z.2, interlacingWeight z.1 z.2)) (x, y) =
      ENNReal.ofReal (dirichletConst β n) *
        ∫⁻ y in {y | StrictAnti y}, ENNReal.ofReal (eigenvalueWeight β r y) *
          ∫⁻ w, F (y, w) ∂dirichletMeasure fun _ ↦ β / 2 := by
  have hJ : Measurable ((strictInterlacingPairs ℝ n).indicator fun z ↦
      ENNReal.ofReal (pairWeight β r z) * F (z.2, interlacingWeight z.1 z.2)) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul (hF.comp
      (measurable_snd.prodMk measurable_interlacingWeight))).indicator
        (measurableSet_strictInterlacingPairs n)
  rw [lintegral_lintegral_swap (f := fun x y ↦ (strictInterlacingPairs ℝ n).indicator (fun z ↦
      ENNReal.ofReal (pairWeight β r z) * F (z.2, interlacingWeight z.1 z.2)) (x, y))
        hJ.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator isOpen_setOf_strictAnti.measurableSet]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : StrictAnti y
  · have hsec : {x : Fin n → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} =
        (fun x ↦ (x, y)) ⁻¹' strictInterlacingPairs ℝ n :=
      Set.ext fun x ↦ by simp
    rw [Set.indicator_of_mem (by exact hy), ← lintegral_pairWeight_of_strictAnti hβ r hy
      fun w ↦ F (y, w), hsec, ← lintegral_indicator
        (measurable_prodMk_right (measurableSet_strictInterlacingPairs n))]
    simp only [← Set.indicator_comp_right fun x : Fin n → ℝ ↦ (x, y), Function.comp_def]
  · rw [Set.indicator_of_notMem (by exact hy)]
    refine (lintegral_congr fun x ↦ Set.indicator_of_notMem (fun h ↦ hy ?_) _).trans
      lintegral_zero
    exact strictAnti_right_of_strictInterlacing (mem_strictInterlacingPairs_iff.1 h)

/-- Almost surely, the spectral weights are the Lagrange weights of the eigenvalues of the matrix
without its first row and column at the eigenvalues of the matrix. -/
private theorem toLp_tridiagonalWeight_ae_eq (β r : ℝ) (n : ℕ) :
    (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p)) =ᵐ[tridiagonalEntryLaw β r (n + 1)]
      fun p ↦ interlacingWeight (orderedEigenvalues (tridiagonalModel fun i ↦ p i.succ))
        (orderedEigenvalues (tridiagonalModel p)) := by
  filter_upwards [ae_injective_orderedEigenvalues_tridiagonalModel β r (n + 1)] with p hp
  rw [interlacingWeight_def]
  exact congrArg _ (funext fun j ↦ tridiagonalWeight_eq fun k hk ↦ hp.ne hk)

/-- For fixed eigenvalues `x` of the smaller matrix, the change of variables from the secular
coefficients to the eigenvalues `y` of the larger matrix. -/
private theorem lintegral_secularCoeff {K : ℝ≥0∞} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : ∀ z : Fin (n + 1) → ℝ, (∀ i : Fin n, 0 < z i.succ) →
      g z = K * ENNReal.ofReal (Real.exp (-(r / 2) * z 0 ^ 2) *
        ∏ i : Fin n, (z i.succ ^ (β / 2 - 1) * Real.exp (-(r * z i.succ)))))
    {G H : (Fin n → ℝ) × (Fin (n + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hG : ∀ x y, (∀ i, y i.succ < x i ∧ x i < y i.castSucc) → G (x, secularCoeff x y) = H (x, y))
    (hG₀ : ∀ x, ∀ z ∉ secularCoeff x '' {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc},
      G (x, z) = 0) (x : Fin n → ℝ) :
    {x | StrictAnti x}.indicator (fun x ↦ ENNReal.ofReal (eigenvalueWeight β r x) *
        ∫⁻ z, g z * G (x, z)) x =
      K * ∫⁻ y, (strictInterlacingPairs ℝ n).indicator
        (fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) (x, y) := by
  by_cases hx : StrictAnti x
  swap
  · rw [Set.indicator_of_notMem (by exact hx), lintegral_congr fun y ↦ Set.indicator_of_notMem
      (fun h ↦ hx (strictAnti_left_of_strictInterlacing (mem_strictInterlacingPairs_iff.1 h))) _,
      lintegral_zero, mul_zero]
  set Dx := {y : Fin (n + 1) → ℝ | ∀ i, y i.succ < x i ∧ x i < y i.castSucc}
  have hsec : Dx = Prod.mk x ⁻¹' strictInterlacingPairs ℝ n :=
    Set.ext fun y ↦ by simp [Dx]
  have hDx : MeasurableSet Dx := measurableSet_setOf_strictInterlacing_right x
  have hJ : Measurable fun y ↦ ENNReal.ofReal (pairWeight β r (x, y)) * H (x, y) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul hH).comp measurable_prodMk_left
  calc _ = ENNReal.ofReal (eigenvalueWeight β r x) *
        ∫⁻ z in secularCoeff x '' Dx, g z * G (x, z) := by
        rw [Set.indicator_of_mem (by exact hx), setLIntegral_eq_of_support_subset fun z hz ↦
          by_contra fun h ↦ hz (by rw [hG₀ x z h, mul_zero])]
    _ = ∫⁻ y in Dx, K * (ENNReal.ofReal (pairWeight β r (x, y)) * H (x, y)) := by
        rw [lintegral_image_secularCoeff x fun z ↦ g z * G (x, z),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hDx fun y hy ↦ ?_
        have h := exp_mul_prod_rpow_secularCoeff hy r (β / 2)
        rw [mul_div_cancel₀ β two_ne_zero, ← oneBodyBetaWeight_gaussian] at h
        rw [hG x y hy, hg _ (secularCoeff_succ_pos hy), pairWeight, ← h,
          ENNReal.ofReal_mul (eigenvalueWeight_nonneg _ _ _),
          ENNReal.ofReal_mul (p := |(vandermonde y).det| / |(vandermonde x).det|) (by positivity)]
        ring
    _ = _ := by
        rw [lintegral_const_mul _ hJ, ← lintegral_indicator hDx, hsec]
        simp only [← Set.indicator_comp_right (Prod.mk x), Function.comp_def]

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
    ((measurable_oneBodyBetaWeight (by fun_prop)).ennreal_ofReal.comp measurable_snd).mul
      hF.lintegral_prod_right'
  have hae : AEMeasurable (fun z : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) ↦
      ((z.1, orderedEigenvalues (tridiagonalModel z.2)), WithLp.toLp 2 (tridiagonalWeight z.2)))
        (ν.prod (tridiagonalEntryLaw β r (n + 1))) :=
    (measurable_fst.prodMk (measurable_orderedEigenvalues_tridiagonalModel.comp
      measurable_snd)).aemeasurable.prodMk ((aemeasurable_tridiagonalWeight β r
        n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hF' (a : ℝ × ℝ) : Measurable fun z : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      g (z.1, Fin.cons a.1 fun i ↦ a.2 ^ 2 * z.2 i) :=
    hF.comp (f := fun z : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦ ((a, z.1), z.2))
      (by fun_prop)
  calc _ = ∫⁻ a, ∫⁻ q, g (orderedEigenvalues (tridiagonalModel q),
          Fin.cons a.1 fun i ↦ a.2 ^ 2 * tridiagonalWeight q i)
            ∂tridiagonalEntryLaw β r (n + 1) ∂ν := by
        rw [← (measurePreserving_finCons_tridiagonalEntryLaw β r (n + 1)).lintegral_comp_emb
          (MeasureTheory.measurableEmbedding_finCons (α := fun _ ↦ ℝ × ℝ))]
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
        K * ∫⁻ x, ∫⁻ y, (strictInterlacingPairs ℝ (n + 1)).indicator
          (fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) (x, y) := by
  obtain ⟨K, hK⟩ := exists_gaussianPDF_mul_prod_gammaPDF (n := n + 1) β r
  refine ⟨C * K, fun H hH ↦ ?_⟩
  -- On the interlacing pairs, `H` factors through the secular coordinates.
  obtain ⟨G, hGm, hG, hG₀⟩ := exists_measurable_secularCoeff_eq hH
  have hJ : Measurable ((strictInterlacingPairs ℝ (n + 1)).indicator
      fun z ↦ ENNReal.ofReal (pairWeight β r z) * H z) :=
    ((measurable_pairWeight β r).ennreal_ofReal.mul hH).indicator
      (measurableSet_strictInterlacingPairs (n + 1))
  rw [mul_assoc, ← lintegral_const_mul _ hJ.lintegral_prod_right',
    ← lintegral_congr (lintegral_secularCoeff hK hH hG hG₀),
    lintegral_indicator isOpen_setOf_strictAnti.measurableSet,
    ← lintegral_eigenvalues_corner hβ hr hC hGm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_snd_castSucc_pos_tridiagonalEntryLaw hβ r (n + 1)] with p hp
  have hp' (i : Fin (n + 1)) : (p i.castSucc).2 ≠ 0 := (hp i).ne'
  have hx := strictAnti_orderedEigenvalues_tridiagonalModel (p := fun i ↦ p i.succ)
    fun i ↦ hp' i.succ
  rw [← secularCoeff_orderedEigenvalues_tridiagonalModel hx.injective,
    hG _ _ (strictInterlacing_orderedEigenvalues_tridiagonalModel hp')]

/-- The one-dimensional case: the eigenvalue is the Gaussian entry and the weight is `1`. -/
private theorem exists_lintegral_eigenvalues_weights_one (hβ : 0 < β) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, ∀ F : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
          ∂tridiagonalEntryLaw β r 1 =
        C * ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (eigenvalueWeight β r x) *
          ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2 := by
  obtain ⟨K, hK⟩ := exists_gaussianPDF_mul_prod_gammaPDF (n := 0) β r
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
    simpa [oneBodyBetaWeight_def] using hK x fun i ↦ i.elim0
  have hmeas : Measurable fun x : Fin 1 → ℝ ↦ ENNReal.ofReal (eigenvalueWeight β r x) *
      ∫⁻ w, F (x, w) ∂dirichletMeasure fun _ ↦ β / 2 :=
    (measurable_oneBodyBetaWeight (by fun_prop)).ennreal_ofReal.mul hF.lintegral_prod_right'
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
    filter_upwards [toLp_tridiagonalWeight_ae_eq β r (n + 1)] with p hp
    rw [hp]

/-- **The Dumitriu–Edelman theorem.** For `β > 0` and `r > 0`, let `T` be the random symmetric
tridiagonal matrix of size `n + 1` whose diagonal and superdiagonal entries are independent, with
the law `N(0, 1/r)` on the diagonal and the laws of `χ_{β n}, χ_{β (n - 1)}, …, χ_β`, divided by
`√(2r)`, next to it. Then its decreasing eigenvalues and its spectral weights, the squares of the
first coordinates of its unit eigenvectors, are independent. The eigenvalues have the law of the
decreasing rearrangement of the beta ensemble with density proportional to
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
  · simp only [neg_mul, tridiagonalEntryLaw_of_nonpos β hr,
      oneBodyBetaEnsemble_gaussian_of_nonpos β hr, Measure.map_zero, Measure.restrict_zero,
      smul_zero, Measure.zero_prod]
  have := isProbabilityMeasure_tridiagonalEntryLaw hβ.le hr (n + 1)
  have := isProbabilityMeasure_oneBodyBetaEnsemble_gaussian hβ.le hr (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  have := isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β
    (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1)
  have hZ := oneBodyBetaPartition_nonneg β (w := fun t ↦ Real.exp (-(r / 2) * t ^ 2))
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (n + 1)
  obtain ⟨C, hC⟩ := exists_lintegral_eigenvalues_weights hβ hr n
  -- Both measures have total mass one, which identifies the constants.
  have hCc : C = (n + 1).factorial * ENNReal.ofReal
      (oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1))⁻¹ := by
    have h₁ := hC (fun _ ↦ 1) measurable_const
    have h₂ := lintegral_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble hZ fun _ ↦ 1
    simp only [lintegral_const, measure_univ, mul_one] at h₁ h₂
    exact (ENNReal.eq_inv_of_mul_eq_one_left h₁.symm).trans
      (ENNReal.eq_inv_of_mul_eq_one_left h₂.symm).symm
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  rw [lintegral_map' hF.aemeasurable (measurable_orderedEigenvalues_tridiagonalModel.aemeasurable
    |>.prodMk (aemeasurable_tridiagonalWeight β r n)), hC F hF, hCc,
    lintegral_prod _ hF.aemeasurable,
    lintegral_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble hZ]

/-- **The eigenvalues of the tridiagonal model.** For `β ≥ 0` and `r > 0`, the decreasing
eigenvalues of the random tridiagonal matrix with entry law
`TauCeti.Probability.tridiagonalEntryLaw β r n` have the law of the decreasing rearrangement of the
beta ensemble with one-particle weight `exp (-(r / 2) t²)`. For `β = 0` the matrix is diagonal. For
`r ≤ 0` and `n > 0` there is no random matrix, and both sides are the zero measure. -/
theorem map_orderedEigenvalues_tridiagonalModel (hβ : 0 ≤ β) (r : ℝ) (n : ℕ) :
    (tridiagonalEntryLaw β r n).map (fun p ↦ orderedEigenvalues (tridiagonalModel p)) =
      (n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β (fun t ↦ Real.exp (-(r / 2) * t ^ 2))
        n).restrict {x | StrictAnti x} := by
  have hm := measurable_orderedEigenvalues_tridiagonalModel (n := n)
  rcases n with _ | n
  · -- Both sides are the point mass at the empty tuple.
    have hSA : {x : Fin 0 → ℝ | StrictAnti x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.strictAnti x
    rw [tridiagonalEntryLaw_zero_size, Measure.map_dirac' hm, oneBodyBetaEnsemble_zero_size, hSA,
      Measure.restrict_univ, Nat.factorial_zero, Nat.cast_one, one_smul]
    exact congrArg _ (Subsingleton.elim _ _)
  rcases hβ.eq_or_lt with rfl | hβ
  · have hd : Measurable fun (a : Fin (n + 1) → ℝ) i ↦ (a i, (0 : ℝ)) := by fun_prop
    rw [tridiagonalEntryLaw_zero_left, Measure.map_map hm hd,
      ← map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble 0 _ (hm.comp hd)
        fun σ x ↦ by simpa only [Function.comp_apply, tridiagonalModel_prodMk_zero] using
          orderedEigenvalues_selfAdjointDiagonal_comp_perm x σ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    refine Measure.ae_smul_measure
      ((ae_restrict_mem isOpen_setOf_strictAnti.measurableSet).mono fun x hx ↦ ?_) _
    rw [Function.comp_apply, tridiagonalModel_prodMk_zero,
      orderedEigenvalues_selfAdjointDiagonal hx.antitone, id]
  · have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
    rw [← Measure.fst_map_prodMk₀ hm.aemeasurable (aemeasurable_tridiagonalWeight β r n),
      map_orderedEigenvalues_tridiagonalWeight hβ, Measure.fst_prod]

/-- **The spectral weights of the tridiagonal model.** The squares of the first coordinates of the
unit eigenvectors have the Dirichlet law with all parameters `β / 2`, whatever the variance of the
entries. -/
theorem map_tridiagonalWeight (hβ : 0 < β) (hr : 0 < r) (n : ℕ) :
    (tridiagonalEntryLaw β r (n + 1)).map (fun p ↦ WithLp.toLp 2 (tridiagonalWeight p)) =
      dirichletMeasure fun _ ↦ β / 2 := by
  have := isProbabilityMeasure_oneBodyBetaEnsemble_gaussian hβ.le hr (n + 1)
  have := isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β
    (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  rw [← Measure.snd_map_prodMk₀ measurable_orderedEigenvalues_tridiagonalModel.aemeasurable
      (aemeasurable_tridiagonalWeight β r n),
    map_orderedEigenvalues_tridiagonalWeight hβ, Measure.snd_prod]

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
