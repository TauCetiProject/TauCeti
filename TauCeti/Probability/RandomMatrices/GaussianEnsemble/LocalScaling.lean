/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Correlation
public import TauCeti.Probability.Determinantal.Count.Basic
public import TauCeti.Probability.Determinantal.ExponentialMoment
public import TauCeti.Probability.Determinantal.Kernel.Fredholm
public import TauCeti.Probability.Determinantal.Map
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Probability.Determinantal.GeneratingFunction

/-!
# Rescaled GUE eigenvalues

The eigenvalues of the GUE, counted with multiplicity, form a determinantal point process on `ℝ`
with the Hermite kernel `Kₙ(x, y) = ∑_{k<n} φₖ(x) φₖ(y)` with respect to Lebesgue measure
(Anderson–Guionnet–Zeitouni, Lemma 3.2.2), where `φₖ` are the dilated Hermite functions
`TauCeti.Probability.hermiteEnsembleFunction n k`. Local limits look at the eigenvalues through an
affine rescaling `λ ↦ c (λ - a)`: for the bulk, `a = E` and `c = n ρ_sc(E)`; for the soft edge,
`a = 2` and `c = n ^ (2/3)` (Anderson–Guionnet–Zeitouni, Theorems 3.1.1 and 3.1.4). This file
gives the exact finite-`n` structure of the rescaled eigenvalues, the input of those limits.

The rescaled eigenvalues `c (λᵢ - a)`, `c ≠ 0`, form a determinantal point process with the
rescaled kernel `|c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)`, so their `k`-point correlation functions are
`|c|⁻ᵏ det [Kₙ(a + c⁻¹ xᵢ, a + c⁻¹ xⱼ)]`. Their joint count law on any family of windows is the
count law of the finite determinantal ensemble of the rescaled functions
`|c|^(-1/2) φₖ(a + c⁻¹ y)`, and the probability that a bounded window holds no rescaled
eigenvalue is the Fredholm series `∑ₖ (-1)ᵏ / k! ∫_{Bᵏ} det [K'ₙ(xᵢ, xⱼ)] dx` of the rescaled
kernel, the finite-`n` form of the gap probabilities whose limits are Fredholm determinants of the
sine and Airy kernels.

The same holds for every measurable set `B`, even of infinite measure such as a half-line
`(s, ∞)`: the probability that no rescaled eigenvalue lies in `B` is the Fredholm determinant
`det(I - K'ₙ)` on `L²(B)`. By Cauchy–Schwarz `|K'ₙ(y, z)| ≤ K'ₙ(y, y) ^ (1/2) K'ₙ(z, z) ^ (1/2)`,
and the diagonal is integrable, so the Fredholm determinants on the bounded windows `B ∩ (-R, R]`
converge to it as `R → ∞`, as do the gap probabilities. For `B = (s, ∞)` and `c > 0` this is the
distribution function of the rescaled largest eigenvalue `c (λ_max - a)`, which at the soft edge
`a = 2`, `c = n ^ (2/3)` is the finite-`n` counterpart of the Tracy–Widom distribution function
`TauCeti.tracyWidomTwo`.

## Main results

* `TauCeti.Probability.isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure`: the GUE eigenvalue
  point process is determinantal with the Hermite kernel.
* `TauCeti.Probability.isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure`: the
  rescaled eigenvalues form a determinantal point process with the rescaled Hermite kernel.
* `TauCeti.Probability.map_particleCount_mul_sub_orderedEigenvalues_gueMeasure`: the joint count
  law of the rescaled eigenvalues is the count law of the rescaled Hermite ensemble.
* `measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum`: the gap
  probability of the rescaled eigenvalues as a Fredholm series.
* `measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_fredholmDet`: the
  gap probability of any measurable set, also of infinite measure, as a Fredholm determinant.
* `TauCeti.Probability.measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet`:
  the distribution function of the rescaled largest eigenvalue for the GUE measure, and
  `ProbabilityTheory.HasLaw.measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_eq_fredholmDet`
  for GUE matrices in Gaussian coordinates.
* `TauCeti.Probability.measureReal_gueMeasure_forall_orderedEigenvalues_le_eq_det_one_sub_gram`:
  the distribution function of the largest eigenvalue as `det(I - G)`, for the Gram matrix `G` of
  the translates in `L²(0, ∞)` of the first `n` Hermite functions, dilated by any `c > 0`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Lemma 3.2.2, Theorems 3.1.1 and 3.1.4, and (3.1.6).
-/

public section

noncomputable section

open MeasureTheory Matrix Set Module selfAdjoint
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {n : ℕ}

/-- **The GUE eigenvalues form a determinantal point process** (Anderson–Guionnet–Zeitouni,
Lemma 3.2.2): the point measure `∑ᵢ δ_{λᵢ}` of the GUE eigenvalues, counted with multiplicity, is
a determinantal point process with the Hermite kernel `Kₙ` with respect to Lebesgue measure. -/
theorem isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure :
    IsDeterminantal (gueMeasure n) (fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H))
      (hermiteKernel n) volume := by
  have h := isDeterminantal_determinantalEnsemble (μ := volume)
    (φ := fun k : Fin n ↦ hermiteEnsembleFunction n k)
    (fun k ↦ (continuous_hermiteEnsembleFunction n k).measurable)
    (fun k ↦ memLp_two_hermiteEnsembleFunction n k)
    integral_hermiteEnsembleFunction_mul_star_hermiteEnsembleFunction
  rw [← hermiteBetaEnsemble_two_eq_determinantalEnsemble] at h
  have hlaw : (gueMeasure n).map (fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H)) =
      (hermiteBetaEnsemble 2 n).map PointMeasure.ofTuple :=
    map_comp_orderedEigenvalues_gueMeasure PointMeasure.measurable_ofTuple
      fun σ x ↦ PointMeasure.ofTuple_comp_equiv x σ
  refine (isDeterminantal_map_iff (N := fun H ↦ PointMeasure.ofTuple (orderedEigenvalues H))
    (PointMeasure.measurable_ofTuple.comp continuous_orderedEigenvalues.measurable)).1 ?_
  have hk : hermiteKernel n = finiteRankKernel fun k : Fin n ↦ hermiteEnsembleFunction n k :=
    funext₂ (hermiteKernel_def n)
  rw [hlaw, hk]
  exact h.map

/-- **Rescaled GUE eigenvalues form a determinantal point process.** For `c ≠ 0` and `a`, the
point measure of the rescaled eigenvalues `c (λᵢ - a)` is a determinantal point process with the
rescaled Hermite kernel `|c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)` with respect to Lebesgue measure. -/
theorem isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure {c : ℝ} (hc : c ≠ 0)
    (a : ℝ) :
    IsDeterminantal (gueMeasure n)
      (fun H ↦ PointMeasure.ofTuple fun i ↦ c * (orderedEigenvalues H i - a))
      (fun x y ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * x) (a + c⁻¹ * y)) volume := by
  simpa only [PointMeasure.map_ofTuple, Function.comp_def, Homeomorph.trans_apply,
    Homeomorph.coe_subRight, Homeomorph.smulOfNeZero_apply, finrank_self, pow_one,
    RCLike.ofReal_real_eq_id, id, smul_eq_mul] using
    (isDeterminantal_ofTuple_orderedEigenvalues_gueMeasure (n := n)).map_smul_sub hc a

/-- For all `c` and `a`, the kernel `|c|⁻¹ Kₙ(a + c⁻¹ y, a + c⁻¹ z)` has positive semidefinite
kernel matrices at every tuple of points, so it is almost everywhere positive semidefinite with
respect to every reference measure `μ`. For `c ≠ 0` it is the kernel of the rescaled GUE
eigenvalues `c (λᵢ - a)`
(`TauCeti.Probability.isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure`); for
`c = 0` it is the zero kernel. -/
theorem isAEPSDKernel_mul_hermiteKernel {μ : Measure ℝ} (c a : ℝ) :
    IsAEPSDKernel (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)) μ := by
  refine isAEPSDKernel_iff.2 fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_
  have hsub : (Matrix.of fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)).submatrix
      x x = |c|⁻¹ • Matrix.of fun i j ↦
        finiteRankKernel (fun k : Fin n ↦ hermiteEnsembleFunction n k)
          ((fun y ↦ a + c⁻¹ * y) (x i)) ((fun y ↦ a + c⁻¹ * y) (x j)) := by
    ext i j
    simp [hermiteKernel_def]
  rw [hsub]
  exact (posSemidef_finiteRankKernel _ _).smul (inv_nonneg.2 (abs_nonneg c))

/-- **Joint count laws of rescaled GUE eigenvalues.** For `c ≠ 0`, `a` and a family of measurable
windows `B j`, the joint law of the numbers of rescaled eigenvalues `c (λᵢ - a)` in the windows is
the count law of the finite determinantal ensemble of the rescaled dilated Hermite functions
`|c|^(-1/2) φₖ(a + c⁻¹ y)`, `k < n`. -/
theorem map_particleCount_mul_sub_orderedEigenvalues_gueMeasure {κ : Type*} {B : κ → Set ℝ}
    (hB : ∀ j, MeasurableSet (B j)) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (gueMeasure n).map (fun H j ↦ particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B j)) =
      determinantalCountLaw volume
        (fun (k : Fin n) y ↦ √|c|⁻¹ * hermiteEnsembleFunction n k (a + c⁻¹ * y)) B := by
  have hf : Measurable fun x : ℝ ↦ c * (x - a) := by fun_prop
  have hcount : Measurable fun (x : Fin n → ℝ) j ↦ particleCount x (B j) :=
    Measurable.of_eval fun j ↦ measurable_particleCount (hB j)
  have hens := map_smul_sub_determinantalEnsemble (𝕜 := ℝ) (μ := (volume : Measure ℝ)) hc a
    (fun k : Fin n ↦ hermiteEnsembleFunction n k)
  simp only [finrank_self, pow_one, smul_eq_mul, RCLike.ofReal_real_eq_id, id] at hens
  have h1 : (fun (H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) j ↦
      particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B j)) =
      fun H j ↦ particleCount (orderedEigenvalues H) ((fun x ↦ c * (x - a)) ⁻¹' B j) :=
    funext fun H ↦ funext fun j ↦
      particleCount_preimage (fun x ↦ c * (x - a)) (orderedEigenvalues H) (B j)
  rw [h1, map_particleCount_orderedEigenvalues_gueMeasure fun j ↦ hf (hB j),
    determinantalCountLaw_def, determinantalCountLaw_def, ← hens,
    Measure.map_map hcount (by fun_prop)]
  congr 1
  funext x j
  exact (particleCount_preimage (fun x ↦ c * (x - a)) x (B j)).symm

/-- **Gap probabilities of rescaled GUE eigenvalues** as Fredholm series. For `c ≠ 0`, `a` and a
measurable window `B` with compact closure, the probability that no rescaled eigenvalue
`c (λᵢ - a)` lies in `B` is `∑ₖ (-1)ᵏ / k! ∫_{Bᵏ} det [K'ₙ(xᵢ, xⱼ)] dx` for the rescaled Hermite
kernel `K'ₙ(x, y) = |c|⁻¹ Kₙ(a + c⁻¹ x, a + c⁻¹ y)` (Anderson–Guionnet–Zeitouni, (3.1.6)). -/
theorem measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum
    {B : Set ℝ} (hB : MeasurableSet B) (hBc : IsCompact (closure B)) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (gueMeasure n).real {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) B = 0} =
      ∑' k : ℕ, (-1 : ℝ) ^ k / k.factorial *
        ∫ x in univ.pi fun _ : Fin k ↦ B, ((Matrix.of fun y z ↦
          |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)).submatrix x x).det := by
  set K : ℝ → ℝ → ℝ := fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z) with hK
  have hcont : Continuous fun y ↦ K y y := by
    simp only [hK, hermiteKernel_eq_sum]
    fun_prop
  have hpsd : IsAEPSDKernel K volume := isAEPSDKernel_mul_hermiteKernel c a
  have hfin : ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ≠ ∞ :=
    ((hcont.continuousOn.integrableOn_compact hBc).mono_set subset_closure).lintegral_lt_top.ne
  have h := (isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure (n := n) hc a
    ).measureReal_count_eq_zero_eq_tsum hpsd hB hBc hfin
  simp only [RCLike.re_to_real, ← volume_pi] at h
  rw [hK, ← h]
  congr 1
  ext H
  simp only [mem_ofPred_eq, PointMeasure.count_ofTuple_eq_particleCount _ hB, Nat.cast_eq_zero]


/-- The gap probability of the bounded window `B ∩ (-R, R]` as the Fredholm determinant of the
rescaled Hermite kernel with respect to Lebesgue measure on `B`, restricted to `(-R, R]`. -/
private theorem measureReal_gueMeasure_particleCount_inter_Ioc_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) {c : ℝ} (hc : c ≠ 0) (a R : ℝ) :
    (gueMeasure n).real
      {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B ∩ Ioc (-R) R) = 0} =
      fredholmDet (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z))
        ((volume.restrict B).restrict (Ioc (-R) R)) := by
  rw [measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_tsum
      (hB.inter measurableSet_Ioc)
      ((Metric.isBounded_Ioc (-R) R).subset inter_subset_right).isCompact_closure hc a,
    Measure.restrict_restrict measurableSet_Ioc, inter_comm (Ioc (-R) R) B, fredholmDet_restrict]
  simp only [volume_pi]

/-- The gap probabilities of the windows `B ∩ (-R, R]` tend to that of `B` as `R → ∞`. -/
private theorem tendsto_measureReal_gueMeasure_particleCount_inter_Ioc (c a : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    Filter.Tendsto (fun R : ℕ ↦ (gueMeasure n).real
      {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) (B ∩ Ioc (-(R : ℝ)) R) = 0})
      Filter.atTop (nhds ((gueMeasure n).real
        {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) B = 0})) := by
  have hmeas (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet
      {H | particleCount (fun i ↦ c * (orderedEigenvalues (𝕜 := ℂ) (n := n) H i - a)) A = 0} := by
    have hF : Measurable fun x : Fin n → ℝ ↦ particleCount (fun i ↦ c * (x i - a)) A :=
      (measurable_particleCount hA).comp (by fun_prop)
    exact measurableSet_eq_fun (hF.comp continuous_orderedEigenvalues.measurable) measurable_const
  have hanti : Antitone fun R : ℕ ↦
      {H | particleCount (fun i ↦ c * (orderedEigenvalues (𝕜 := ℂ) (n := n) H i - a))
        (B ∩ Ioc (-(R : ℝ)) R) = 0} := fun R R' hRR' H hH ↦ by
    simp only [mem_ofPred_eq, particleCount_eq_zero_iff] at hH ⊢
    have h : (R : ℝ) ≤ R' := Nat.cast_le.2 hRR'
    exact fun i hi ↦ hH i (inter_subset_inter_right B (Ioc_subset_Ioc (neg_le_neg h) h) hi)
  have h := tendsto_measure_iInter_atTop (μ := gueMeasure n)
    (fun R ↦ (hmeas _ (hB.inter measurableSet_Ioc)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  -- Every point lies in `(-R, R]` for `R` large, so the windows exhaust `B`.
  have hI : (⋂ R : ℕ, {H | particleCount
      (fun i ↦ c * (orderedEigenvalues (𝕜 := ℂ) (n := n) H i - a)) (B ∩ Ioc (-(R : ℝ)) R) = 0}) =
      {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) B = 0} := by
    ext H
    simp only [mem_iInter, mem_ofPred_eq, particleCount_eq_zero_iff]
    refine ⟨fun hH i hi ↦ ?_, fun hH R i hi ↦ hH i hi.1⟩
    obtain ⟨R, hR⟩ := exists_nat_gt |c * (orderedEigenvalues H i - a)|
    exact hH R i ⟨hi, (abs_lt.1 hR).1, (abs_lt.1 hR).2.le⟩
  rw [hI] at h
  simpa only [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- The Fredholm determinants of the rescaled Hermite kernel on the windows `B ∩ (-R, R]` tend to
that on `B`, by domination with the weight `√(K'(y, y))`, whose square is integrable. -/
private theorem tendsto_fredholmDet_restrict_Ioc_hermiteKernel {c : ℝ} (hc : c ≠ 0) (a : ℝ)
    (B : Set ℝ) :
    Filter.Tendsto (fun R : ℕ ↦ fredholmDet
      (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z))
        ((volume.restrict B).restrict (Ioc (-(R : ℝ)) R))) Filter.atTop
      (nhds (fredholmDet (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z))
        (volume.restrict B))) := by
  set K : ℝ → ℝ → ℝ := fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z) with hK
  have hc0 : 0 ≤ |c|⁻¹ := inv_nonneg.2 (abs_nonneg c)
  have hK0 (y : ℝ) : 0 ≤ K y y := mul_nonneg hc0 (hermiteKernel_self_nonneg n _)
  have hKm : Measurable (Function.uncurry K) :=
    (isDeterminantal_ofTuple_mul_sub_orderedEigenvalues_gueMeasure (n := n) hc a).measurable_kernel
  let w : ℝ → ℝ≥0 := fun y ↦ (√(K y y)).toNNReal
  have hwc (y : ℝ) : (w y : ℝ) = √(K y y) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hw : Measurable w := (hKm.comp measurable_diag).sqrt.real_toNNReal
  have hw2 : ∫⁻ y, (w y : ℝ≥0∞) ^ 2 ∂volume.restrict B ≠ ∞ := by
    have h (y : ℝ) : (w y : ℝ≥0∞) ^ 2 = ENNReal.ofReal (K y y) := by
      rw [← ENNReal.ofReal_coe_nnreal, hwc, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (hK0 y)]
    simp_rw [h]
    exact (((integrable_hermiteKernel_self n).comp_add_left a).comp_mul_left'
      (inv_ne_zero hc)).const_mul |c|⁻¹ |>.restrict.lintegral_lt_top.ne
  -- Cauchy–Schwarz: `|K'(y, z)| ≤ √(K'(y, y)) √(K'(z, z))`.
  have hb (y z : ℝ) : ‖K y z‖ ≤ 1 * w y * w z := by
    rw [one_mul, hwc, hwc, Real.norm_eq_abs]
    simp only [hK, abs_mul, abs_inv, abs_abs, Real.sqrt_mul hc0]
    have h := Real.mul_self_sqrt hc0
    calc |c|⁻¹ * |hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z)| ≤
          |c|⁻¹ * (√(hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * y)) *
            √(hermiteKernel n (a + c⁻¹ * z) (a + c⁻¹ * z))) :=
          mul_le_mul_of_nonneg_left (abs_hermiteKernel_le n _ _) hc0
      _ = _ := by
          linear_combination (-(√(hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * y)) *
            √(hermiteKernel n (a + c⁻¹ * z) (a + c⁻¹ * z)))) * h
  -- Every point lies in `(-R, R]` for `R` large, so the windows exhaust `ℝ`.
  have hlim : ∀ᵐ y ∂volume.restrict B, ∀ᶠ R : ℕ in Filter.atTop,
      y ∈ Ioc (-(R : ℝ)) R ↔ y ∈ univ :=
    ae_of_all _ fun y ↦ (tendsto_natCast_atTop_atTop.eventually_gt_atTop |y|).mono fun R hR ↦
      iff_of_true ⟨(abs_lt.1 hR).1, (abs_lt.1 hR).2.le⟩ (mem_univ y)
  simpa only [Measure.restrict_univ] using tendsto_fredholmDet_restrict_of_norm_le_mul (s := univ)
    (.of_forall fun R : ℕ ↦ measurableSet_Ioc) MeasurableSet.univ hKm hw.aemeasurable hw2
    (ae_of_all _ mem_univ) (fun y _ z _ ↦ hb y z) hlim

/-- **Gap probabilities of rescaled GUE eigenvalues as Fredholm determinants.** For `c ≠ 0`, `a`
and every measurable set `B`, also of infinite measure such as a half-line `(s, ∞)`, the
probability that no eigenvalue of the GUE of size `n`, rescaled by `λ ↦ c (λ - a)`, lies in `B`
is the Fredholm determinant `det(I - K')` on `L²(B)` of the rescaled Hermite kernel
`K'(y, z) = |c|⁻¹ Kₙ(a + c⁻¹ y, a + c⁻¹ z)` (Anderson–Guionnet–Zeitouni, (3.1.6) and §3.4). -/
theorem measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_fredholmDet
    {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (gueMeasure n).real {H | particleCount (fun i ↦ c * (orderedEigenvalues H i - a)) B = 0} =
      fredholmDet (fun y z ↦ |c|⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z))
        (volume.restrict B) :=
  tendsto_nhds_unique (tendsto_measureReal_gueMeasure_particleCount_inter_Ioc c a hB)
    ((tendsto_fredholmDet_restrict_Ioc_hermiteKernel hc a B).congr fun R ↦
      (measureReal_gueMeasure_particleCount_inter_Ioc_eq_zero hB hc a R).symm)

/-- **The distribution function of the rescaled largest GUE eigenvalue** at finite `n`: for
`c > 0`, the probability that `c (λᵢ - a) ≤ s` for every eigenvalue `λᵢ` of the GUE of size `n`
is the Fredholm determinant `det(I - K')` on `L²(s, ∞)` of the rescaled Hermite kernel
`K'(y, z) = c⁻¹ Kₙ(a + c⁻¹ y, a + c⁻¹ z)`. At the soft edge, `a = 2` and `c = n ^ (2/3)`. -/
theorem measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet {c : ℝ}
    (hc : 0 < c) (a s : ℝ) :
    (gueMeasure n).real {H | ∀ i, c * (orderedEigenvalues H i - a) ≤ s} =
      fredholmDet (fun y z ↦ c⁻¹ * hermiteKernel n (a + c⁻¹ * y) (a + c⁻¹ * z))
        (volume.restrict (Ioi s)) := by
  have h := measureReal_gueMeasure_particleCount_mul_sub_orderedEigenvalues_eq_zero_eq_fredholmDet
    (n := n) (B := Ioi s) measurableSet_Ioi hc.ne' a
  rw [abs_of_pos hc] at h
  rw [← h]
  congr 1
  ext H
  simp only [mem_ofPred_eq, particleCount_eq_zero_iff, mem_Ioi, not_lt]

/-- **The distribution function of the largest GUE eigenvalue as a Gram determinant.** For the GUE
of size `n`, `c > 0` and `√(n / 2) t = c τ`, the probability that all eigenvalues are at most `t` is
`det(I - G)`, where `G = [∫_τ^∞ φᵢ φⱼ]` is the Gram matrix in `L²(0, ∞)` of the translates by `τ` of
the first `n` Hermite functions `φₖ`, dilated by `c`. -/
theorem measureReal_gueMeasure_forall_orderedEigenvalues_le_eq_det_one_sub_gram {c t τ : ℝ}
    (hc : 0 < c) (h : √(n / 2) * t = c * τ) :
    (gueMeasure n).real {H | ∀ i, orderedEigenvalues H i ≤ t} =
      (1 - gram ℝ fun i : Fin n ↦ tailTranslate (dilatedHermiteFunction c i) τ).det := by
  have hle (x : Fin n → ℝ) : (∀ i, x i ≤ t) ↔ particleCount x (Ioi t) = 0 := by
    simp only [particleCount_eq_zero_iff, mem_Ioi, not_lt]
  rw [← measureReal_hermiteBetaEnsemble_two_forall_le n hc h]
  simp only [hle]
  rw [measureReal_gueMeasure_particleCount_orderedEigenvalues_eq_zero measurableSet_Ioi,
    measureReal_hermiteBetaEnsemble_two_particleCount_eq_zero n measurableSet_Ioi.nullMeasurableSet]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

variable {n : ℕ}

/-- **The distribution function of the rescaled largest GUE eigenvalue, in Gaussian
coordinates.** Let `G` have independent standard Gaussian coordinates, so that
`gaussianEnsemble 2 (n + 1) G` is a GUE matrix of size `N = n + 1`. For `c > 0`, the probability
that its largest eigenvalue `λ_max` satisfies `c (λ_max - a) ≤ s` is the Fredholm determinant
`det(I - K')` on `L²(s, ∞)` of the rescaled Hermite kernel
`K'(y, z) = c⁻¹ K_N(a + c⁻¹ y, a + c⁻¹ z)`. At the soft edge, `a = 2` and `c = N ^ (2/3)`. -/
theorem measureReal_mul_iSup_eigenvalues_gaussianEnsemble_sub_le_eq_fredholmDet {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {c : ℝ} (hc : 0 < c) (a s : ℝ) :
    P.real {ω | c * ((⨆ i, (isHermitian_gaussianEnsemble 2 (n + 1) (G ω)).eigenvalues i) - a) ≤ s} =
      fredholmDet (fun y z ↦ c⁻¹ * hermiteKernel (n + 1) (a + c⁻¹ * y) (a + c⁻¹ * z))
        (volume.restrict (Ioi s)) := by
  rw [← measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet hc a s]
  have hF : Measurable fun x : Fin (n + 1) → ℝ ↦ particleCount (fun i ↦ c * (x i - a)) (Ioi s) :=
    (measurable_particleCount measurableSet_Ioi).comp (by fun_prop)
  have h := hG.measureReal_comp_eigenvalues_gaussianEnsemble_mem hF
    (fun σ x ↦ particleCount_comp_equiv σ (fun i ↦ c * (x i - a)) (Ioi s))
    (measurableSet_singleton 0)
  simp only [mem_singleton_iff, particleCount_eq_zero_iff, mem_Ioi, not_lt] at h
  rw [← h]
  congr 1
  ext ω
  -- `c (λ_max - a) ≤ s` exactly when `c (λᵢ - a) ≤ s` for every eigenvalue.
  simp only [mem_ofPred_eq, ← le_div_iff₀' hc, sub_le_iff_le_add]
  exact ciSup_le_iff (Finite.bddAbove_range _)

end ProbabilityTheory.HasLaw
