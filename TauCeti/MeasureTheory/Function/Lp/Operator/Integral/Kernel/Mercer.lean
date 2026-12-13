/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.InfiniteSum.Enumeration

/-!
# Mercer's theorem

Let `D` be a compact space with a finite Borel measure `μ` of full support, and let
`k : D → D → ℂ` be continuous and positive semidefinite (`Matrix.PosSemidef k`: every finite
Gram matrix `(k (x i) (x j))` is positive semidefinite). Mercer's theorem states that the
integral operator of `k` on `L²(μ)` is trace class, that its positive eigenvalues `a n` have
continuous orthonormal eigenfunctions `e n`, and that `k x y = ∑ a n * e n x * conj (e n y)` with
uniformly absolutely convergent tails, and `∑ a n = ∫ k x x ∂μ`. Finitely many or no positive
eigenvalues are allowed (`a n = 0` from some index on), which covers finite-rank and zero
kernels.

## Main definitions

* `TauCeti.featureToContinuousMap`: for a continuous family `Φ : C(D, H)` of vectors in a
  Hilbert space, the operator `h ↦ (x ↦ ⟪Φ x, h⟫)` into `C(D, ℂ)`.
* `TauCeti.featureToLp`: the same operator into `L²(μ)`.

## Main results

* `TauCeti.isCompactOperator_adjoint_featureToLp_comp_featureToLp`: the covariance `J† J` of
  the feature operator `J` is compact.
* `TauCeti.nuclearENorm_featureToLp_comp_adjoint_ne_top`: `J J†` is trace class.
* `TauCeti.integral_inner_mul_eq_inner_adjoint_featureToLp`: `J J†` is the integral operator of
  the kernel `⟪Φ x, Φ y⟫`.
* `TauCeti.exists_sum_norm_mul_conj_lt_of_hasSum_norm_sq`: uniform absolute tails from a
  continuous diagonal.
* `TauCeti.mercer_expansion`: Mercer's theorem.

## Implementation notes

The Kolmogorov feature map `Φ` of `k` (`Matrix.PosSemidef.kolmogorovFeature`) represents the
kernel by inner products, `k x y = ⟪Φ x, Φ y⟫`. With `J = featureToLp μ Φ`, the integral operator
of `k` is `J J†`, and the covariance `J† J` is a compact positive operator, the integral of the
rank-one operators of the feature vectors. A covariance eigenbasis, enumerated in decreasing order
of its eigenvalues (`TauCeti.exists_antitone_enumeration`), gives Parseval expansions of the
kernel and its diagonal. Dini's theorem makes the diagonal convergence uniform, and the
Cauchy–Schwarz inequality bounds the absolute tails off the diagonal.

The uniform absolute tail condition is the uniform Cauchy condition for the absolute series
`∑ |a n| |e n x| |e n y|`; it is weaker than summability of the supremum norms of the summands,
which Mercer's theorem does not give.

## References

* J. Mercer, *Functions of positive and negative type, and their connection with the theory of
  integral equations*, Philos. Trans. Roy. Soc. London Ser. A 209 (1909), 415–446.
* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, § 98.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Lemma 4.2.13.
* Ported from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
  `CKMA/Analysis/IntegralEquation/Mercer.lean`, `CKMA.mercer_expansion`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal

namespace TauCeti

/-- The eigenvalue of `J† J` at a unit eigenvector `v` is `‖J v‖ ^ 2`. -/
theorem _root_.ContinuousLinearMap.eq_norm_sq_of_adjoint_comp_apply_eq_smul {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (J : E →L[𝕜] F) {v : E}
    (hv : ‖v‖ = 1) {z : 𝕜} (hz : J.adjoint (J v) = z • v) : z = (‖J v‖ ^ 2 : ℝ) := by
  have h := congrArg (inner 𝕜 v) hz
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow (K := 𝕜) ‖J v‖ 2,
    ← RCLike.ofReal_pow (K := 𝕜) ‖v‖ 2, hv, one_pow, RCLike.ofReal_one, mul_one] at h
  exact h.symm


section FeatureOperator

variable {D H : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Taking inner products with a continuous family of feature vectors is a bounded operator
into the continuous functions on the compact domain. -/
@[expose] def featureToContinuousMap (Φ : C(D, H)) : H →L[ℂ] C(D, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun x ↦ ⟪Φ x, h⟫_ℂ, Φ.continuous.inner continuous_const⟩
      map_add' := fun h g ↦ ContinuousMap.ext fun x ↦ inner_add_right (Φ x) h g
      map_smul' := fun c h ↦ ContinuousMap.ext fun x ↦ inner_smul_right (Φ x) h c }
    ‖Φ‖ fun h ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      fun x ↦ (norm_inner_le_norm (Φ x) h).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Φ x) (norm_nonneg _))

omit [CompleteSpace H] in
/-- Defining equation of `featureToContinuousMap`. -/
theorem featureToContinuousMap_apply (Φ : C(D, H)) (h : H) (x : D) :
    featureToContinuousMap Φ h x = ⟪Φ x, h⟫_ℂ := rfl

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

omit [CompleteSpace H] in
/-- The same feature operator followed by the inclusion of continuous functions in `L²`. -/
abbrev featureToLp (Φ : C(D, H)) : H →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp (featureToContinuousMap Φ)

omit [CompleteSpace H] in
/-- `featureToLp μ Φ h` is almost everywhere `x ↦ ⟪Φ x, h⟫`. -/
theorem coeFn_featureToLp (Φ : C(D, H)) (h : H) :
    featureToLp μ Φ h =ᵐ[μ] fun x ↦ ⟪Φ x, h⟫_ℂ :=
  ContinuousMap.coeFn_toLp μ (featureToContinuousMap Φ h)

omit [CompleteSpace H] in
/-- An `L²` function times a continuous feature family is Bochner integrable. -/
theorem integrable_smul_feature (Φ : C(D, H)) (f : Lp ℂ 2 μ) :
    Integrable (fun x ↦ f x • Φ x) μ := by
  have hf : Integrable (fun x ↦ f x) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  refine (hf.norm.mul_const ‖Φ‖).mono'
    (hf.aestronglyMeasurable.smul (Φ.integrable μ).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm Φ x) (norm_nonneg _)

/-- The adjoint integrates a function against the feature vectors. -/
theorem adjoint_featureToLp_apply (Φ : C(D, H)) (f : Lp ℂ 2 μ) :
    (featureToLp μ Φ).adjoint f = ∫ x, f x • Φ x ∂μ := by
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hInt := (innerSL ℂ h).integral_comp_comm (integrable_smul_feature μ Φ f)
  change (∫ x, ⟪featureToLp μ Φ h x, f x⟫_ℂ ∂μ) =
    (innerSL ℂ h) (∫ x, f x • Φ x ∂μ)
  rw [← hInt]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx, RCLike.inner_apply', innerSL_apply_apply, inner_smul_right, inner_conj_symm]
  exact mul_comm _ _

/-- The covariance of the feature family is the integral of the rank-one positive operators
formed from its vectors. -/
theorem adjoint_featureToLp_comp_featureToLp (Φ : C(D, H)) :
    (featureToLp μ Φ).adjoint.comp (featureToLp μ Φ) =
      ∫ x, rankOne ℂ (Φ x) (Φ x) ∂μ := by
  have hc : Continuous (fun x ↦ rankOne ℂ (Φ x) (Φ x)) := by simp only [rankOne_def]; fun_prop
  have hi : Integrable (fun x ↦ rankOne ℂ (Φ x) (Φ x)) μ :=
    ContinuousMap.integrable ⟨_, hc⟩ μ
  ext h : 1
  let ev := ContinuousLinearMap.apply ℂ H h
  change (featureToLp μ Φ).adjoint (featureToLp μ Φ h) =
    ev (∫ x, rankOne ℂ (Φ x) (Φ x) ∂μ)
  rw [adjoint_featureToLp_apply, ← ev.integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx]
  rfl

/-- The covariance `J† J` of the feature operator `J = featureToLp μ Φ` is compact, as an
integral of rank-one operators. -/
theorem isCompactOperator_adjoint_featureToLp_comp_featureToLp (Φ : C(D, H)) :
    IsCompactOperator ((featureToLp μ Φ).adjoint.comp (featureToLp μ Φ)) := by
  rw [adjoint_featureToLp_comp_featureToLp]
  let P := (compactOperator (RingHom.id ℂ) H H).restrictScalars ℝ
  have hclosed : IsClosed (P : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  let f (x : D) := rankOne ℂ (Φ x) (Φ x)
  have hq (x : D) : f x ∈ P := by
    change IsCompactOperator (rankOne ℂ (Φ x) (Φ x))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (Φ x))).comp_clm (innerSL ℂ (Φ x))
  have hc : Continuous f := by simp only [f, rankOne_def]; fun_prop
  have hi : Integrable f μ := ContinuousMap.integrable ⟨f, hc⟩ μ
  change (∫ x, f x ∂μ) ∈ P
  by_cases hμ : μ = 0
  · rw [hμ, integral_zero_measure]
    exact P.zero_mem
  · let _ : NeZero μ := ⟨hμ⟩
    rw [← measure_smul_average]
    exact P.smul_mem _ (P.convex.average_mem hclosed (.of_forall hq) hi)

omit [CompleteSpace H] in
/-- Full support and denseness of the feature vectors give injectivity of their `L²` operator. -/
theorem injective_featureToLp [μ.IsOpenPosMeasure] (Φ : C(D, H))
    (hΦ : (Submodule.span ℂ (range Φ)).topologicalClosure = ⊤) :
    Function.Injective (featureToLp μ Φ) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro h hh
  have hz : featureToLp μ Φ h = 0 := hh
  have hzero : featureToContinuousMap Φ h = 0 :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      (hz.trans ((ContinuousMap.toLp 2 μ ℂ).map_zero).symm)
  have hspan : Submodule.span ℂ (range Φ) ≤ (innerSL ℂ h).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change ⟪h, Φ x⟫_ℂ = 0
    rw [← inner_conj_symm, ← featureToContinuousMap_apply, hzero, zero_apply, map_zero]
  have hclosure := (Submodule.span ℂ (range Φ)).topologicalClosure_minimal hspan
    (innerSL ℂ h).isClosed_ker
  rw [hΦ] at hclosure
  exact inner_self_eq_zero.mp (hclosure Submodule.mem_top)

omit [CompleteSpace H] in
/-- The squared `L²` norm of `featureToLp μ Φ h` is `∫ ‖⟪Φ x, h⟫‖²`. -/
theorem norm_featureToLp_sq (Φ : C(D, H)) (h : H) :
    ‖featureToLp μ Φ h‖ ^ 2 = ∫ x, ‖⟪Φ x, h⟫_ℂ‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_featureToLp μ Φ h] with x hx
  rw [hx]

omit [CompleteSpace H] in
/-- The squared feature coefficients evaluated on any Hilbert basis have a summable
sequence of `L²` norms, by integrating Bessel's inequality. -/
theorem summable_norm_featureToLp_sq (Φ : C(D, H)) {ι : Type*}
    (b : HilbertBasis ι ℂ H) : Summable (fun i ↦ ‖featureToLp μ Φ (b i)‖ ^ 2) := by
  let q (i : ι) (x : D) := ‖⟪Φ x, b i⟫_ℂ‖ ^ 2
  have hq (i : ι) : Integrable (q i) μ :=
    ContinuousMap.integrable ⟨_, (Φ.continuous.inner continuous_const).norm.pow 2⟩ μ
  have hΦi : Integrable (fun x ↦ ‖Φ x‖ ^ 2) μ :=
    ContinuousMap.integrable ⟨_, Φ.continuous.norm.pow 2⟩ μ
  have he (i : ι) : ‖featureToLp μ Φ (b i)‖ ^ 2 = ∫ x, q i x ∂μ :=
    norm_featureToLp_sq μ Φ (b i)
  apply summable_of_sum_le (c := ∫ x, ‖Φ x‖ ^ 2 ∂μ) (fun _ ↦ sq_nonneg _)
  intro s
  simp_rw [he, ← integral_finsetSum s (fun i _ ↦ hq i)]
  apply integral_mono (integrable_finsetSum s fun i _ ↦ hq i) hΦi
  intro x
  change (∑ i ∈ s, ‖⟪Φ x, b i⟫_ℂ‖ ^ 2) ≤ ‖Φ x‖ ^ 2
  simp_rw [norm_inner_symm (𝕜 := ℂ) (Φ x)]
  exact b.orthonormal.sum_inner_products_le (Φ x)

/-- The product `J J†` of the feature operator `J = featureToLp μ Φ` and its adjoint is trace
class: its rank-one expansion in a Hilbert basis of the feature space has summable nuclear
gauges. -/
theorem nuclearENorm_featureToLp_comp_adjoint_ne_top (Φ : C(D, H)) :
    ((featureToLp μ Φ).comp (featureToLp μ Φ).adjoint).nuclearENorm ≠ ∞ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  let J := featureToLp μ Φ
  let r (i : ι) := rankOne ℂ (J (b i)) (J (b i))
  have hn (i : ι) : ‖r i‖ = ‖J (b i)‖ ^ 2 := by
    dsimp only [r]
    rw [norm_rankOne, pow_two]
  have hs := summable_norm_featureToLp_sq μ Φ b
  have hr : Summable r := Summable.of_norm (hs.congr fun i ↦ (hn i).symm)
  have hre : (∑' i, r i) = J.comp J.adjoint := by
    ext f : 1
    have h₁ := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f).hasSum hr.hasSum
    have h₂ : HasSum (fun i ↦ r i f) ((J.comp J.adjoint) f) := by
      refine (J.hasSum (b.hasSum_repr (J.adjoint f))).congr_fun fun i ↦ ?_
      dsimp only [r]
      rw [rankOne_apply, map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    exact h₁.unique h₂
  have hg (i : ι) : (r i).nuclearENorm = (‖J (b i)‖₊ ^ 2 : ℝ≥0∞) := by
    dsimp only [r]
    rw [rankOne_def, nuclearENorm_smulRight]
    have hn' : ‖innerSL ℂ (J (b i))‖₊ = ‖J (b i)‖₊ :=
      NNReal.eq (innerSL_apply_norm ℂ _)
    simp only [eNorm_eq_nnNorm, hn', pow_two]
  have hfin : (∑' i, (‖J (b i)‖₊ ^ 2 : ℝ≥0∞)) ≠ ∞ := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr ?_
    simpa only [NNReal.coe_pow, coe_nnNorm] using hs
  have hSeries : HasSum r (J.comp J.adjoint) := hre ▸ hr.hasSum
  have hle := nuclearENorm_le_tsum_of_hasSum hSeries
  simp only [hg] at hle
  exact ne_top_of_le_ne_top hfin hle


/-- The integral of `x ↦ ⟪Φ x, Φ y⟫ * f y` is `⟪Φ x, J† f⟫`, so `J J†` is the integral operator of
the kernel `⟪Φ x, Φ y⟫`. -/
theorem integral_inner_mul_eq_inner_adjoint_featureToLp (Φ : C(D, H)) (f : Lp ℂ 2 μ) (x : D) :
    ∫ y, ⟪Φ x, Φ y⟫_ℂ * f y ∂μ = ⟪Φ x, (featureToLp μ Φ).adjoint f⟫_ℂ := by
  change _ = (innerSL ℂ (Φ x)) ((featureToLp μ Φ).adjoint f)
  rw [adjoint_featureToLp_apply, ← (innerSL ℂ (Φ x)).integral_comp_comm
    (integrable_smul_feature μ Φ f)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change ⟪Φ x, Φ y⟫_ℂ * f y = (innerSL ℂ (Φ x)) (f y • Φ y)
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, mul_comm]

/-- A Hilbert basis of eigenvectors of the covariance `J† J`, with the eigenvalue of `b i` equal to
`‖J (b i)‖ ^ 2 > 0`. -/
private theorem exists_hilbertBasis_eigen [μ.IsOpenPosMeasure] (Φ : C(D, H))
    (hΦ : (Submodule.span ℂ (range Φ)).topologicalClosure = ⊤) :
    ∃ (ι : Set H) (b : HilbertBasis ι ℂ H), (∀ i, 0 < ‖featureToLp μ Φ (b i)‖ ^ 2) ∧
      ∀ i, (featureToLp μ Φ).adjoint (featureToLp μ Φ (b i)) =
        ((‖featureToLp μ Φ (b i)‖ ^ 2 : ℝ) : ℂ) • b i := by
  let J := featureToLp μ Φ
  have hJ : Function.Injective J := injective_featureToLp μ Φ hΦ
  have hAs : (J.adjoint.comp J).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪J.adjoint (J x), y⟫_ℂ = ⟪x, J.adjoint (J y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨ι, b, ν, hb, hν⟩ := (J.adjoint.comp J).exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_adjoint_featureToLp_comp_featureToLp μ Φ) hAs
  refine ⟨ι, b, fun i ↦ pow_pos (norm_pos_iff.mpr fun hz ↦ ?_) _, fun i ↦ ?_⟩
  · have h1 := b.orthonormal.1 i
    rw [hJ (hz.trans J.map_zero.symm), norm_zero] at h1
    exact zero_ne_one h1
  · have hEig : J.adjoint (J (b i)) = ν i • b i := by
      change (J.adjoint.comp J).toLinearMap (b i) = _
      simpa only [hb] using (hν i).apply_eq_smul
    have h := J.eq_norm_sq_of_adjoint_comp_apply_eq_smul (b.orthonormal.1 i) hEig
    rw [h] at hEig
    exact hEig

/-- The eigen-data of Mercer's theorem in the feature space: eigenvalues `a n = ‖J (u n)‖ ^ 2` of
the covariance `J† J` in decreasing order, eigenvectors `u n`, orthonormal where `a n > 0`, and the
Parseval expansions of `⟪Φ x, Φ y⟫` and `‖Φ x‖ ^ 2`. -/
private theorem exists_mercer_data [μ.IsOpenPosMeasure] (Φ : C(D, H))
    (hΦ : (Submodule.span ℂ (range Φ)).topologicalClosure = ⊤) :
    ∃ (a : ℕ → ℝ) (u : ℕ → H), (∀ n, a n = ‖featureToLp μ Φ (u n)‖ ^ 2) ∧ Antitone a ∧
      Summable a ∧ (∀ n, (featureToLp μ Φ).adjoint (featureToLp μ Φ (u n)) = (a n : ℂ) • u n) ∧
      (∀ n m, 0 < a n → 0 < a m → ⟪u n, u m⟫_ℂ = if n = m then 1 else 0) ∧
      (∀ x y, HasSum (fun n ↦ ⟪Φ x, u n⟫_ℂ * ⟪u n, Φ y⟫_ℂ) ⟪Φ x, Φ y⟫_ℂ) ∧
      ∀ x, HasSum (fun n ↦ ‖⟪Φ x, u n⟫_ℂ‖ ^ 2) (‖Φ x‖ ^ 2) := by
  classical
  obtain ⟨ι, b, hpos, hbEig⟩ := exists_hilbertBasis_eigen μ Φ hΦ
  let a₀ (i : ι) := ‖featureToLp μ Φ (b i)‖ ^ 2
  have hs : Summable a₀ := summable_norm_featureToLp_sq μ Φ b
  obtain ⟨j, hj, ha⟩ := exists_antitone_enumeration a₀ hpos hs
  let a : ℕ → ℝ := Sum.elim a₀ (fun _ ↦ 0) ∘ j
  let u : ℕ → H := Sum.elim b (fun _ ↦ 0) ∘ j
  have hleft {n : ℕ} (hn : 0 < a n) : ∃ i, j n = Sum.inl i := by
    cases h : j n with
    | inl i => exact ⟨i, rfl⟩
    | inr i => simp [a, Function.comp_def, h] at hn
  refine ⟨a, u, fun n ↦ ?_, ha,
    (hasSum_sumElim_zero_comp_of_forall_inl_mem_range hj hs.hasSum).summable, fun n ↦ ?_,
    fun n m hn hm ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases h : j n <;> simp [a, u, Function.comp_def, h, a₀]
  · cases h : j n with
    | inl i => simpa only [u, a, Function.comp_def, h, Sum.elim_inl] using hbEig i
    | inr i => simp [u, a, Function.comp_def, h]
  · obtain ⟨i, hi⟩ := hleft hn
    obtain ⟨i', hi'⟩ := hleft hm
    have he : i = i' ↔ n = m :=
      ⟨fun h ↦ j.injective (by rw [hi, hi', h]),
        fun h ↦ Sum.inl.inj (hi.symm.trans ((congrArg j h).trans hi'))⟩
    simp only [u, Function.comp_def, hi, hi', Sum.elim_inl, orthonormal_iff_ite.mp b.orthonormal,
      he]
  · refine (hasSum_sumElim_zero_comp_of_forall_inl_mem_range hj
      (b.hasSum_inner_mul_inner (Φ x) (Φ y))).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [u, Function.comp_def, h]
  · refine (hasSum_sumElim_zero_comp_of_forall_inl_mem_range hj
      (b.hasSum_norm_inner_sq (Φ x))).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [u, Function.comp_def, h, norm_inner_symm (𝕜 := ℂ) (Φ x)]

end FeatureOperator

/-- **Uniform absolute tails from a continuous diagonal.** Let `c n` be continuous functions on a
compact space with `∑ n, ‖c n x‖ ^ 2 = d x` for a continuous `d`. Then the absolute tails of
`∑ n, c n x * conj (c n y)` are uniformly small: by Dini's theorem the diagonal series converges
uniformly, and the Cauchy–Schwarz inequality bounds the off-diagonal tails. -/
theorem exists_sum_norm_mul_conj_lt_of_hasSum_norm_sq {D : Type*} [TopologicalSpace D]
    [CompactSpace D] (c : ℕ → D → ℂ) (hc : ∀ n, Continuous (c n)) (d : D → ℝ) (hd : Continuous d)
    (hDiag : ∀ x, HasSum (fun n ↦ ‖c n x‖ ^ 2) (d x)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
      ∀ x y, (∑ n ∈ s, ‖c n x * conj (c n y)‖) < ε := by
  let p (n : ℕ) (x : D) := ∑ i ∈ Finset.range n, ‖c i x‖ ^ 2
  have hpc (n : ℕ) : Continuous (p n) := by
    unfold p
    fun_prop
  have hpm : Monotone p := fun n m hnm x ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ ↦ sq_nonneg _
  have ht := Monotone.tendstoUniformly_of_forall_tendsto hpc hpm hd
    (fun x ↦ (hDiag x).tendsto_sum_nat)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp ht) ε hε)
  refine ⟨N, fun s hs x y ↦ ?_⟩
  have hdj : Disjoint s (Finset.range N) := Finset.disjoint_left.mpr fun i hi hi' ↦
    (not_lt_of_ge (hs i hi)) (Finset.mem_range.mp hi')
  have htail (z : D) : (∑ n ∈ s, ‖c n z‖ ^ 2) < ε := by
    have hb := (hDiag z).summable.sum_le_tsum (s ∪ Finset.range N) (fun _ _ ↦ sq_nonneg _)
    rw [(hDiag z).tsum_eq, Finset.sum_union hdj] at hb
    have hdiff : (∑ n ∈ s, ‖c n z‖ ^ 2) ≤ d z - p N z := le_sub_iff_add_le.mpr hb
    have hz := hN N le_rfl z
    rw [Real.dist_eq] at hz
    exact hdiff.trans_lt ((le_abs_self _).trans_lt hz)
  have hx := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (htail x)
  have hy := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (htail y)
  simp only [norm_mul, Complex.norm_conj]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun n ↦ ‖c n x‖) (fun n ↦ ‖c n y‖)).trans_lt ?_
  calc
    _ ≤ √(∑ n ∈ s, ‖c n x‖ ^ 2) * √ε := mul_le_mul_of_nonneg_left hy.le (Real.sqrt_nonneg _)
    _ < √ε * √ε := mul_lt_mul_of_pos_right hx (Real.sqrt_pos.2 hε)
    _ = ε := Real.mul_self_sqrt hε.le


section Mercer

variable {D H : Type*} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `n`-th Mercer eigenfunction `x ↦ (√(a n))⁻¹ ⟪Φ x, u n⟫`. -/
private def mercerFunction (Φ : C(D, H)) (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) : C(D, ℂ) :=
  (((√(a n))⁻¹ : ℝ) : ℂ) • featureToContinuousMap Φ (u n)

private theorem mercerFunction_apply (Φ : C(D, H)) (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) (x : D) :
    mercerFunction Φ a u n x = (((√(a n))⁻¹ : ℝ) : ℂ) * ⟪Φ x, u n⟫_ℂ := rfl

private theorem ofReal_mul_inv_sqrt_mul_inv_sqrt {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (((√r)⁻¹ : ℝ) : ℂ) * (((√r)⁻¹ : ℝ) : ℂ) = 1 := by
  have h : r * (√r)⁻¹ * (√r)⁻¹ = 1 := by
    field_simp [(Real.sqrt_pos.mpr hr).ne']
    nlinarith only [Real.sq_sqrt hr.le]
  exact_mod_cast h

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

private theorem toLp_mercerFunction (Φ : C(D, H)) (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) :
    ContinuousMap.toLp 2 μ ℂ (mercerFunction Φ a u n) =
      (((√(a n))⁻¹ : ℝ) : ℂ) • featureToLp μ Φ (u n) :=
  (ContinuousMap.toLp 2 μ ℂ).map_smul _ _

/-- The `n`-th Mercer term is `⟪Φ x, u n⟫ * conj ⟪Φ y, u n⟫`. -/
private theorem mercerTerm_eq (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H}
    (hJ : Function.Injective (featureToLp μ Φ)) (hau : ∀ n, a n = ‖featureToLp μ Φ (u n)‖ ^ 2)
    (n : ℕ) (x y : D) :
    (a n : ℂ) * mercerFunction Φ a u n x * conj (mercerFunction Φ a u n y) =
      ⟪Φ x, u n⟫_ℂ * conj ⟪Φ y, u n⟫_ℂ := by
  rw [mercerFunction_apply, mercerFunction_apply, map_mul, Complex.conj_ofReal]
  rcases (hau n ▸ sq_nonneg _ : 0 ≤ a n).lt_or_eq with hn | hn
  · calc _ = ((a n : ℂ) * (((√(a n))⁻¹ : ℝ) : ℂ) * (((√(a n))⁻¹ : ℝ) : ℂ)) *
          (⟪Φ x, u n⟫_ℂ * conj ⟪Φ y, u n⟫_ℂ) := by ring
      _ = _ := by rw [ofReal_mul_inv_sqrt_mul_inv_sqrt hn, one_mul]
  · have hu : u n = 0 := hJ (by
      rw [map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((hau n).symm.trans hn.symm)))
    simp [← hn, hu]

variable [CompleteSpace H]

/-- The Mercer eigenfunctions are eigenfunctions of the integral operator of `⟪Φ x, Φ y⟫`. -/
private theorem integral_inner_mul_mercerFunction (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H} {n : ℕ}
    (huEig : (featureToLp μ Φ).adjoint (featureToLp μ Φ (u n)) = (a n : ℂ) • u n) (x : D) :
    ∫ y, ⟪Φ x, Φ y⟫_ℂ * mercerFunction Φ a u n y ∂μ = a n * mercerFunction Φ a u n x := by
  let f := ContinuousMap.toLp 2 μ ℂ (mercerFunction Φ a u n)
  calc ∫ y, ⟪Φ x, Φ y⟫_ℂ * mercerFunction Φ a u n y ∂μ = ∫ y, ⟪Φ x, Φ y⟫_ℂ * f y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(mercerFunction Φ a u n).coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with y hy
        rw [← hy]
    _ = ⟪Φ x, (featureToLp μ Φ).adjoint f⟫_ℂ :=
        integral_inner_mul_eq_inner_adjoint_featureToLp μ Φ f x
    _ = a n * mercerFunction Φ a u n x := by
        rw [show f = _ from toLp_mercerFunction μ Φ a u n, map_smul, huEig, inner_smul_right,
          inner_smul_right, mercerFunction_apply]
        exact mul_left_comm _ _ _

/-- The Mercer eigenfunctions of positive eigenvalue are orthonormal in `L²(μ)`. -/
private theorem integral_conj_mercerFunction_mul (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H}
    (huEig : ∀ n, (featureToLp μ Φ).adjoint (featureToLp μ Φ (u n)) = (a n : ℂ) • u n)
    (huOrth : ∀ n m, 0 < a n → 0 < a m → ⟪u n, u m⟫_ℂ = if n = m then 1 else 0)
    {n m : ℕ} (hn : 0 < a n) (hm : 0 < a m) :
    ∫ x, conj (mercerFunction Φ a u n x) * mercerFunction Φ a u m x ∂μ =
      if n = m then 1 else 0 := by
  have hConj (r : ℝ) : conj (r : ℂ) = r := Complex.conj_ofReal r
  calc ∫ x, conj (mercerFunction Φ a u n x) * mercerFunction Φ a u m x ∂μ =
        ⟪ContinuousMap.toLp 2 μ ℂ (mercerFunction Φ a u n),
          ContinuousMap.toLp 2 μ ℂ (mercerFunction Φ a u m)⟫_ℂ := by
        rw [ContinuousMap.inner_toLp]
        congr 1
        funext x
        exact mul_comm _ _
    _ = if n = m then 1 else 0 := by
        rw [toLp_mercerFunction, toLp_mercerFunction, inner_smul_left, inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_right, huEig, inner_smul_right, huOrth n m hn hm,
          hConj]
        split_ifs with he
        · subst m
          rw [mul_one]
          calc _ = (a n : ℂ) * (((√(a n))⁻¹ : ℝ) : ℂ) * (((√(a n))⁻¹ : ℝ) : ℂ) := by ring
            _ = 1 := ofReal_mul_inv_sqrt_mul_inv_sqrt hn
        · rw [mul_zero, mul_zero, mul_zero]

/-- **Mercer's theorem.** For a continuous positive-semidefinite kernel `k` on a compact
space with a finite Borel measure of full support, the integral operator `T` of `k` on
`L²(μ)` is trace class; there are eigenvalues `a n ≥ 0`, antitone and summable, and continuous
functions `e n`, orthonormal and eigenfunctions of the kernel at each positive `a n`, such that
`k x y = ∑ n, a n * e n x * conj (e n y)` with uniformly small absolute tails, and
`∑' n, a n = ∫ x, re (k x x) ∂μ`. -/
theorem mercer_expansion [μ.IsOpenPosMeasure] (k : D → D → ℂ)
    (hc : Continuous (fun p : D × D ↦ k p.1 p.2)) (hk : Matrix.PosSemidef k) :
    ∃ (a : ℕ → ℝ) (e : ℕ → C(D, ℂ)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      (∀ n, 0 ≤ a n) ∧ Antitone a ∧ Summable a ∧ T.nuclearENorm ≠ ∞ ∧
      (∀ f : Lp ℂ 2 μ, T f =ᵐ[μ] fun x ↦ ∫ y, k x y * f y ∂μ) ∧
      (∀ n, 0 < a n → ∀ x, ∫ y, k x y * e n y ∂μ = a n * e n x) ∧
      (∀ n m, 0 < a n → 0 < a m →
        ∫ x, conj (e n x) * e m x ∂μ = if n = m then 1 else 0) ∧
      (∀ x y, HasSum (fun n ↦ (a n : ℂ) * e n x * conj (e n y)) (k x y)) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
        ∀ x y, ∑ n ∈ s, ‖(a n : ℂ) * e n x * conj (e n y)‖ < ε) ∧
      ∑' n, a n = ∫ x, (k x x).re ∂μ := by
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_ℂ := (hk.inner_kolmogorovFeature x y).symm
  simp only [hkΦ]
  have hJ := injective_featureToLp μ Φ hk.kolmogorovFeature_dense
  obtain ⟨a, u, hau, ha, hsum, huEig, huOrth, hPars, hDiag⟩ :=
    exists_mercer_data μ Φ hk.kolmogorovFeature_dense
  have hTerm := mercerTerm_eq μ Φ hJ hau
  have hc' (n : ℕ) : Continuous fun x ↦ ⟪Φ x, u n⟫_ℂ := Φ.continuous.inner continuous_const
  refine ⟨a, mercerFunction Φ a u, (featureToLp μ Φ).comp (featureToLp μ Φ).adjoint,
    fun n ↦ hau n ▸ sq_nonneg _, ha, hsum, nuclearENorm_featureToLp_comp_adjoint_ne_top μ Φ,
    fun f ↦ (coeFn_featureToLp μ Φ _).trans (.of_forall fun x ↦
      (integral_inner_mul_eq_inner_adjoint_featureToLp μ Φ f x).symm),
    fun n _ ↦ integral_inner_mul_mercerFunction μ Φ (huEig n),
    fun n m ↦ integral_conj_mercerFunction_mul μ Φ huEig huOrth, fun x y ↦ ?_, fun ε hε ↦ ?_, ?_⟩
  · simp only [hTerm, inner_conj_symm]
    exact hPars x y
  · obtain ⟨N, hN⟩ := exists_sum_norm_mul_conj_lt_of_hasSum_norm_sq (fun n x ↦ ⟪Φ x, u n⟫_ℂ) hc'
      (fun x ↦ ‖Φ x‖ ^ 2) (Φ.continuous.norm.pow 2) hDiag ε hε
    exact ⟨N, fun s hs x y ↦ by simpa only [hTerm] using hN s hs x y⟩
  · have hA (n : ℕ) : a n = ∫ x, ‖⟪Φ x, u n⟫_ℂ‖ ^ 2 ∂μ :=
      (hau n).trans (norm_featureToLp_sq μ Φ (u n))
    have hi (n : ℕ) : Integrable (fun x ↦ ‖⟪Φ x, u n⟫_ℂ‖ ^ 2) μ :=
      ContinuousMap.integrable ⟨_, (hc' n).norm.pow 2⟩ μ
    have hs : Summable fun n ↦ ∫ x, ‖‖⟪Φ x, u n⟫_ℂ‖ ^ 2‖ ∂μ := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), ← hA] using hsum
    calc ∑' n, a n = ∫ x, (∑' n, ‖⟪Φ x, u n⟫_ℂ‖ ^ 2) ∂μ := by
          simpa only [← hA] using integral_tsum_of_summable_integral_norm hi hs
      _ = _ := integral_congr_ae (.of_forall fun x ↦
          (hDiag x).tsum_eq.trans (inner_self_eq_norm_sq (𝕜 := ℂ) (Φ x)).symm)

end Mercer

end TauCeti
