/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Determinantal.PointProcess
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Determinantal.ExponentialMoment

/-!
# Means and second moments of the counts of determinantal point processes

Let `N` be a determinantal point process with kernel `K` with respect to `μ`. Its two-point
correlation function is the kernel determinant `K x x K y y - K x y K y x`, so the second moments
of its counts are integrals of this determinant. For an almost everywhere positive semidefinite
kernel the determinant is `K x x K y y - ‖K x y‖²` at almost every pair, which gives the classical
formulas for bounded windows `B` and `B'` with integrable diagonal:

* `Var N(B) = ∫_B K x x dμ - ∫_B ∫_B ‖K x y‖² dμ dμ`;
* `Cov (N(B), N(B')) = -∫_B ∫_{B'} ‖K x y‖² dμ dμ` when `B` and `B'` are disjoint.

So the counts of a determinantal process are sub-Poissonian, `Var N(B) ≤ 𝔼 N(B)`, and the counts
of disjoint windows are negatively correlated. The mean of a linear statistic `∫ f dN` is
`∫ f(x) K x x dμ` (Campbell's formula with the intensity `K x x μ(dx)`).

## Main results

* `TauCeti.setLIntegral_ofReal_re_det_fin_two`: the integral of the two-point kernel determinant
  over a product of windows, as an iterated integral.
* `TauCeti.IsDeterminantal.lintegral_lintegral`: the mean of a linear statistic.
* `TauCeti.IsDeterminantal.lintegral_count_mul_count`: `𝔼 N(B) N(B')` for disjoint bounded
  windows, in `ℝ≥0∞`.
* `TauCeti.IsDeterminantal.lintegral_count_sq`: `𝔼 N(B)²` in `ℝ≥0∞`.
* `TauCeti.IsDeterminantal.integral_count`: the mean count in real form.
* `TauCeti.IsDeterminantal.memLp_count_two`: counts of bounded windows with integrable diagonal
  are square integrable.
* `TauCeti.IsDeterminantal.variance_count`, `TauCeti.IsDeterminantal.covariance_count`: the
  variance and covariance formulas above.
* `TauCeti.IsDeterminantal.variance_count_le_integral_count`,
  `TauCeti.IsDeterminantal.covariance_count_nonpos`: sub-Poissonian variance and negative
  correlation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §4.2.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2 and the proof of
  Lemma 4.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- The integral of the two-point kernel determinant over `s 0 × s 1` is the iterated integral of
`K x x K y y - K x y K y x`. -/
theorem setLIntegral_ofReal_re_det_fin_two {K : S → S → 𝕜} (hK : Measurable (uncurry K))
    (μ : Measure S) [SigmaFinite μ] (s : Fin 2 → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ x in s 0, ∫⁻ y in s 1,
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  have hs : (fun i ↦ μ.restrict (s i)) = ![μ.restrict (s 0), μ.restrict (s 1)] := by
    ext1 i
    fin_cases i <;> rfl
  have hf : Measurable fun x : Fin 2 → S ↦
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) :=
    (RCLike.continuous_re.measurable.comp (measurable_det_submatrix hK)).ennreal_ofReal
  rw [Measure.restrict_pi_pi, hs,
    ← (measurePreserving_finTwoArrow_vec _ _).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod _ ?_]
  · simp [Matrix.det_fin_two]
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable

/-- At `μ ⊗ μ`-almost every pair `(x, y)`, the two-point kernel matrix of an almost everywhere
positive semidefinite kernel is Hermitian with nonnegative determinant: the two-point
determinant has real part `K x x K y y - ‖K x y‖²` (through real parts on the diagonal), and
`‖K x y‖² ≤ K x x K y y`. -/
theorem IsAEPSDKernel.ae_re_det_two_point {K : S → S → 𝕜} {μ : Measure S} [SigmaFinite μ]
    (hK : IsAEPSDKernel K μ) :
    ∀ᵐ p ∂μ.prod μ,
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) =
          RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 ∧
        ‖K p.1 p.2‖ ^ 2 ≤ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) := by
  filter_upwards [(measurePreserving_finTwoArrow μ).symm.quasiMeasurePreserving.ae
    (isAEPSDKernel_iff.1 hK 2)] with p hp
  obtain ⟨x, y⟩ := p
  have hle := hp.normSq_le 0 1
  have hyx := hp.isHermitian.apply 1 0
  have hxx := hp.isHermitian.coe_re_apply_self 0
  have hyy := hp.isHermitian.coe_re_apply_self 1
  simp only [MeasurableEquiv.finTwoArrow_symm_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_one] at hle hyx hxx hyy
  dsimp only
  rw [RCLike.normSq_eq_def'] at hle
  refine ⟨?_, hle⟩
  rw [← hyx, ← hxx, ← hyy, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_mul,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
  simp only [RCLike.ofReal_re]

namespace IsDeterminantal

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {B B' : Set S}

/-- The diagonal of the kernel of a determinantal point process has nonnegative real part at
almost every point: this is the defining nonnegativity of the one-point kernel determinants. -/
theorem ae_re_apply_self_nonneg (h : IsDeterminantal P N K μ) :
    ∀ᵐ x ∂μ, 0 ≤ RCLike.re (K x x) := by
  filter_upwards [(measurePreserving_funUnique μ (Fin 1)).symm.quasiMeasurePreserving.ae
    (h.ae_det_nonneg 1)] with x hx
  simpa [Matrix.det_unique] using (RCLike.nonneg_iff.1 hx).1

/-- **The mean of a linear statistic** (Campbell's formula): for measurable `f ≥ 0`,
`𝔼 ∫ f dN = ∫ f(x) K x x dμ`, an identity in `ℝ≥0∞` with no integrability assumption. -/
theorem lintegral_lintegral [SigmaFinite μ] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] (h : IsDeterminantal P N K μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂(N ω : Measure S) ∂P =
      ∫⁻ x, f x * ENNReal.ofReal (RCLike.re (K x x)) ∂μ := by
  have hd : Measurable fun x ↦ ENNReal.ofReal (RCLike.re (K x x)) :=
    (RCLike.continuous_re.measurable.comp
      (h.measurable_kernel.comp (measurable_id.prodMk measurable_id))).ennreal_ofReal
  rw [← Measure.lintegral_intensity (N := fun ω ↦ (N ω : Measure S))
      (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable hf.aemeasurable,
    h.intensity_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hd hf]
  simp_rw [Pi.mul_apply, mul_comm]

/-- **The mixed second moment of the counts of two disjoint bounded windows**: `𝔼 N(B) N(B')` is
the integral over `B × B'` of the two-point kernel determinant `K x x K y y - K x y K y x`. -/
theorem lintegral_count_mul_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hB : MeasurableSet B) (hBc : IsCompact (closure B)) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hd : Disjoint B B') :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) * ((N ω).count B' : ℝ≥0∞) ∂P =
      ∫⁻ x in B, ∫⁻ y in B',
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  have hm : ∀ j, MeasurableSet (![B, B'] j) := Fin.forall_fin_two.2 ⟨hB, hB'⟩
  have hc : ∀ j, IsCompact (closure (![B, B'] j)) := Fin.forall_fin_two.2 ⟨hBc, hB'c⟩
  have hdis : Pairwise (Disjoint on ![B, B']) := by
    simpa [Pairwise, Fin.forall_fin_two, onFun] using ⟨hd, hd.symm⟩
  have hcount (ξ : PointMeasure S) :
      ξ.factorialCountMoment ![B, B'] id = (ξ.count B : ℝ≥0∞) * (ξ.count B' : ℝ≥0∞) := by
    simp [ξ.factorialCountMoment_of_injective _ injective_id, Fin.prod_univ_two,
      ξ.natCast_toNat_count hBc, ξ.natCast_toNat_count hB'c]
  simp_rw [← hcount]
  rw [h.lintegral_factorialCountMoment ![B, B'] id hm hc hdis,
    setLIntegral_ofReal_re_det_fin_two h.measurable_kernel]
  rfl

/-- The second moment of a count splits into its mean and its second factorial moment. -/
private theorem lintegral_count_sq_eq_add (h : IsDeterminantal P N K μ) (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ∂P +
        ∫⁻ ω, (((N ω).count B).toNat.descFactorial 2 : ℝ≥0∞) ∂P := by
  have key (n : ℕ) : n ^ 2 = n + n.descFactorial 2 := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]; ring
  have hsq (ω : Ω) : ((N ω).count B : ℝ≥0∞) ^ 2 =
      ((N ω).count B : ℝ≥0∞) + (((N ω).count B).toNat.descFactorial 2 : ℝ≥0∞) := by
    rw [← (N ω).natCast_toNat_count hBc]
    exact_mod_cast key _
  simp_rw [hsq]
  exact lintegral_add_left ((Measurable.of_discrete (f := fun a : ℕ∞ ↦ (a : ℝ≥0∞))).comp
    ((PointMeasure.measurable_count hB).comp h.measurable)) _

/-- **The second moment of the count of a bounded window**:
`𝔼 N(B)² = ∫_B K x x dμ + ∫_B ∫_B (K x x K y y - K x y K y x) dμ dμ`, in `ℝ≥0∞`. -/
theorem lintegral_count_sq [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ∂μ +
        ∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  rw [h.lintegral_count_sq_eq_add hB hBc, h.lintegral_count hB hBc,
    h.lintegral_descFactorial_count hB hBc 2,
    setLIntegral_ofReal_re_det_fin_two h.measurable_kernel]

/-- The real count of a measurable window is a measurable function on the sample space. -/
private theorem measurable_count_real (h : IsDeterminantal P N K μ) (hB : MeasurableSet B) :
    Measurable fun ω ↦ (((N ω).count B).toNat : ℝ) :=
  h.measurable_comp_toNat_count hB fun n ↦ (n : ℝ)

/-- An integrable diagonal has finite lower integral of its real part. -/
private theorem setLIntegral_ofReal_re_ne_top (h : IsDeterminantal P N K μ)
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞ :=
  ((hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae h.ae_re_apply_self_nonneg)).1
    hBi.hasFiniteIntegral).ne

/-- The square of a count of a bounded window, through `ENNReal.ofReal`. -/
private theorem ofReal_toNat_count_sq (ξ : PointMeasure S) (hBc : IsCompact (closure B)) :
    ENNReal.ofReal (((ξ.count B).toNat : ℝ) ^ 2) = (ξ.count B : ℝ≥0∞) ^ 2 := by
  rw [← ξ.natCast_toNat_count hBc, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]

/-- **The mean count of a bounded window**, in real form: `𝔼 N(B) = ∫_B K x x dμ` as Bochner
integrals. No integrability is assumed: when the mean is infinite, both sides are `0`. -/
theorem integral_count [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∫ ω, (((N ω).count B).toNat : ℝ) ∂P = ∫ x in B, RCLike.re (K x x) ∂μ := by
  have hd : Measurable fun x ↦ RCLike.re (K x x) :=
    RCLike.continuous_re.measurable.comp
      (h.measurable_kernel.comp (measurable_id.prodMk measurable_id))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (h.measurable_count_real hB).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h.ae_re_apply_self_nonneg)
      hd.aestronglyMeasurable, ← h.lintegral_count hB hBc]
  simp_rw [ENNReal.ofReal_natCast, (N _).natCast_toNat_count hBc]

/-- The iterated integral of the two-point kernel determinant over `B × B'` in real form, for an
almost everywhere positive semidefinite kernel with integrable diagonal on `B` and `B'`. -/
private theorem toReal_setLIntegral_two_point [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ)
    (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ) :
    (∫⁻ x in B, ∫⁻ y in B',
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ).toReal =
      (∫ x in B, RCLike.re (K x x) ∂μ) * (∫ y in B', RCLike.re (K y y) ∂μ) -
        ∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have hKm : Measurable fun p : S × S ↦ K p.1 p.2 := h.measurable_kernel
  have hdiag : Measurable fun x ↦ K x x := hKm.comp (measurable_id.prodMk measurable_id)
  have hF : Measurable fun p : S × S ↦
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) :=
    RCLike.continuous_re.measurable.comp (((hdiag.comp measurable_fst).mul
      (hdiag.comp measurable_snd)).sub (hKm.mul (hKm.comp measurable_swap)))
  have hn : Measurable fun p : S × S ↦ ‖K p.1 p.2‖ ^ 2 := hKm.norm.pow_const 2
  have hae : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict B'),
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) =
          RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 ∧
        ‖K p.1 p.2‖ ^ 2 ≤ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae hK.ae_re_det_two_point
  have hprod : Integrable (fun p : S × S ↦ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2))
      ((μ.restrict B).prod (μ.restrict B')) :=
    hBi.mul_prod hB'i
  have hnorm : Integrable (fun p : S × S ↦ ‖K p.1 p.2‖ ^ 2)
      ((μ.restrict B).prod (μ.restrict B')) :=
    hprod.mono' hn.aestronglyMeasurable
      (hae.mono fun p hp ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hp.2)
  have heq : (fun p : S × S ↦ RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1))
      =ᵐ[(μ.restrict B).prod (μ.restrict B')]
        fun p ↦ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 :=
    hae.mono fun p hp ↦ hp.1
  have hnonneg : 0 ≤ᵐ[(μ.restrict B).prod (μ.restrict B')] fun p : S × S ↦
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) :=
    hae.mono fun p hp ↦ (sub_nonneg.2 hp.2).trans_eq hp.1.symm
  rw [← lintegral_prod _ hF.ennreal_ofReal.aemeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hnonneg hF.aestronglyMeasurable,
    integral_congr_ae heq, integral_sub hprod hnorm,
    integral_prod_mul (fun x ↦ RCLike.re (K x x)) fun y ↦ RCLike.re (K y y),
    integral_prod _ hnorm]

/-- **Counts of bounded windows are square integrable** when the kernel is almost everywhere
positive semidefinite and its diagonal is integrable on the window: by Hadamard's inequality,
`𝔼 N(B)² ≤ ∫_B K x x dμ + (∫_B K x x dμ)²`. -/
theorem memLp_count_two [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hK : IsAEPSDKernel K μ)
    (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    MemLp (fun ω ↦ (((N ω).count B).toNat : ℝ)) 2 P := by
  have hm := h.measurable_count_real hB
  have ha := h.setLIntegral_ofReal_re_ne_top hBi
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).2 ?_⟩
  simp_rw [ofReal_toNat_count_sq _ hBc]
  rw [h.lintegral_count_sq_eq_add hB hBc, h.lintegral_count hB hBc]
  exact ENNReal.add_lt_top.2 ⟨ha.lt_top,
    (h.lintegral_descFactorial_count_le_pow hK hB hBc 2).trans_lt
      (ENNReal.pow_lt_top ha.lt_top)⟩

/-- **The mixed second moment of two disjoint counts**, in real form: for an almost everywhere
positive semidefinite kernel with integrable diagonal on the disjoint bounded windows `B` and
`B'`, `𝔼 N(B) N(B') = (∫_B K x x dμ) (∫_{B'} K y y dμ) - ∫_B ∫_{B'} ‖K x y‖² dμ dμ`. -/
theorem integral_count_mul_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    ∫ ω, (((N ω).count B).toNat : ℝ) * ((N ω).count B').toNat ∂P =
      (∫ x in B, RCLike.re (K x x) ∂μ) * (∫ y in B', RCLike.re (K y y) ∂μ) -
        ∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  rw [← h.toReal_setLIntegral_two_point hK hBi hB'i, ← h.lintegral_count_mul_count hB hBc hB'
      hB'c hd, integral_eq_lintegral_of_nonneg_ae
      (f := fun ω ↦ (((N ω).count B).toNat : ℝ) * ((N ω).count B').toNat)
      (ae_of_all _ fun _ ↦ by positivity)
      ((h.measurable_count_real hB).mul (h.measurable_count_real hB')).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [← Nat.cast_mul, ENNReal.ofReal_natCast, Nat.cast_mul, (N ω).natCast_toNat_count hBc,
    (N ω).natCast_toNat_count hB'c]

/-- **The covariance of the counts of two disjoint bounded windows**: for an almost
everywhere positive semidefinite kernel with integrable diagonal on the windows,
`Cov (N(B), N(B')) = -∫_B ∫_{B'} ‖K x y‖² dμ dμ`. -/
theorem covariance_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    cov[fun ω ↦ (((N ω).count B).toNat : ℝ), fun ω ↦ (((N ω).count B').toNat : ℝ); P] =
      -∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_count_two hK hB hBc hBi) (h.memLp_count_two hK hB' hB'c hB'i)]
  simp only [Pi.mul_apply]
  rw [h.integral_count_mul_count hK hB hBc hBi hB' hB'c hB'i hd, h.integral_count hB hBc,
    h.integral_count hB' hB'c]
  ring

/-- **The counts of disjoint bounded windows are negatively correlated.** -/
theorem covariance_count_nonpos [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    cov[fun ω ↦ (((N ω).count B).toNat : ℝ), fun ω ↦ (((N ω).count B').toNat : ℝ); P] ≤ 0 := by
  rw [h.covariance_count hK hB hBc hBi hB' hB'c hB'i hd, neg_nonpos]
  exact integral_nonneg fun x ↦ integral_nonneg fun y ↦ by positivity

/-- **The variance of the count of a bounded window**: for an almost
everywhere positive semidefinite kernel with integrable diagonal on `B`,
`Var N(B) = ∫_B K x x dμ - ∫_B ∫_B ‖K x y‖² dμ dμ`. -/
theorem variance_count [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hK : IsAEPSDKernel K μ)
    (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    variance (fun ω ↦ (((N ω).count B).toNat : ℝ)) P =
      ∫ x in B, RCLike.re (K x x) ∂μ - ∫ x in B, ∫ y in B, ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have := h.isProbabilityMeasure
  have ha := h.setLIntegral_ofReal_re_ne_top hBi
  have hd : Measurable fun x ↦ RCLike.re (K x x) :=
    RCLike.continuous_re.measurable.comp
      (h.measurable_kernel.comp (measurable_id.prodMk measurable_id))
  have hc : ∫⁻ ω, (((N ω).count B).toNat.descFactorial 2 : ℝ≥0∞) ∂P ≠ ∞ :=
    ((h.lintegral_descFactorial_count_le_pow hK hB hBc 2).trans_lt
      (ENNReal.pow_lt_top ha.lt_top)).ne
  have hsq : ∫ ω, (((N ω).count B).toNat : ℝ) ^ 2 ∂P =
      ∫ x in B, RCLike.re (K x x) ∂μ + ((∫ x in B, RCLike.re (K x x) ∂μ) *
        (∫ y in B, RCLike.re (K y y) ∂μ) - ∫ x in B, ∫ y in B, ‖K x y‖ ^ 2 ∂μ ∂μ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      ((h.measurable_count_real hB).pow_const 2).aestronglyMeasurable]
    simp_rw [ofReal_toNat_count_sq _ hBc]
    rw [h.lintegral_count_sq_eq_add hB hBc, ENNReal.toReal_add (h.lintegral_count hB hBc ▸ ha) hc,
      h.lintegral_count hB hBc, h.lintegral_descFactorial_count hB hBc 2,
      setLIntegral_ofReal_re_det_fin_two h.measurable_kernel,
      h.toReal_setLIntegral_two_point hK hBi hBi,
      ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h.ae_re_apply_self_nonneg)
        hd.aestronglyMeasurable]
  rw [variance_eq_sub (h.memLp_count_two hK hB hBc hBi)]
  simp only [Pi.pow_apply]
  rw [hsq, h.integral_count hB hBc]
  ring

/-- **Determinantal counts are sub-Poissonian**: the variance of the count of a bounded window is
at most its mean. -/
theorem variance_count_le_integral_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    variance (fun ω ↦ (((N ω).count B).toNat : ℝ)) P ≤
      ∫ ω, (((N ω).count B).toNat : ℝ) ∂P := by
  rw [h.variance_count hK hB hBc hBi, h.integral_count hB hBc, sub_le_self_iff]
  exact integral_nonneg fun x ↦ integral_nonneg fun y ↦ by positivity

end IsDeterminantal

end TauCeti
