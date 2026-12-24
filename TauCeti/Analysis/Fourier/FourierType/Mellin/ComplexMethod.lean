/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
public import TauCeti.Analysis.Fourier.FourierType.Mellin.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Comparison
import TauCeti.Analysis.Fourier.FourierType.ComplexMethod
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.SemicontinuousMajorant
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Fourier type and the complex method: Peetre's embedding of the real method

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces and `0 < θ < 1`. Suppose that `Xⱼ`
has the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on the line (`TauCeti.FourierBound`) with
`pⱼ` finite; for `qⱼ = pⱼ'` and `pⱼ ≤ 2` this says that `Xⱼ` has Fourier type `pⱼ` with constant
at most `Aⱼ`. Then every element `x` of the Lions–Peetre second mean space `S(θ; p₀, p₁)` lies in
the complex interpolation space `[X₀, X₁]_θ`, with

`‖x‖_θ ≤ (c(θ, q₀, A₀) + c(1 - θ, q₁, A₁)) S(x)`,

where `c(θ, q, A) = ‖P(θ, ·)‖_{q'} (2π) ^ (1 / q) A` (`TauCeti.peetreConst`) and `P` is the Poisson
kernel of the strip `0 < re z < 1` (`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`).
The identity of the sum space is therefore a continuous linear map `S(θ; p₀, p₁) → [X₀, X₁]_θ`
(`TauCeti.CompatibleCouple.MeanSpace.toComplexMethodSpace`). By Lions and Peetre the second mean is
an equivalent norm on the real interpolation space `(X₀, X₁)_{θ,p}`,
`1 / p = (1 - θ) / p₀ + θ / p₁`, so this is **Peetre's embedding** `(X₀, X₁)_{θ,p} ⊆ [X₀, X₁]_θ`
(`TauCeti.CompatibleCouple.KMethodSpace.toComplexMethodSpaceOfFourierBound`). The reverse
embedding `[X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,p'}` is
`TauCeti.CompatibleCouple.ComplexMethodSpace.toKMethodSpace`. Complex Hilbert spaces have Fourier
type `2` (`TauCeti.fourierBound_two_two`), so for a couple of complex Hilbert spaces the two
embeddings identify `(H₀, H₁)_{θ,2}` with `[H₀, H₁]_θ`
(`TauCeti.CompatibleCouple.KMethodSpace.equivComplexMethodSpace`).

## The argument

Let `u` be a mean representation of `x`, `x = ∫ u(t) dt / t`, vanishing outside an interval
`[a, b]` with `0 < a`. Its Mellin strip function `F z = ∫ t ^ (z - θ) u(t) dt / t` has `F θ = x`,
and the Fourier bounds put its two boundary traces in `L^{q₀}` and `L^{q₁}`, with norms at most
`(2π) ^ (1 / qⱼ) Aⱼ` times the weighted norms of `u`
(`TauCeti.CompatibleCouple.IsMeanRepresentation.exists_isBoundedStripFunction_eLpNorm_le`). The
estimate of Calderón evaluation by the `L^q` norms of the boundary traces
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_stripPoisson_lp`) then bounds `‖x‖_θ` by
the weighted norms of `u`. A general mean representation `u` is the limit of its truncations to
`[1 / (n + 1), n + 1]`; the bound applied to differences of truncations shows that their values
form a Cauchy sequence in `[X₀, X₁]_θ`, whose limit lies over `x`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_toSum_eq_and_norm_le_of_isMeanRepresentation`).

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969), 15–26, Théorème 3.1.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Appendix C.
-/

public noncomputable section

open MeasureTheory Set Filter Topology Complex
open TauCeti.Complex.HadamardThreeLines
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace TauCeti

/-- The constant `‖P(θ, ·)‖_{q'} (2π) ^ (1 / q) A` of Peetre's embedding of the real method into
the complex method, for an endpoint with Fourier bound `A` at a target exponent `q`. Here `P` is the
Poisson kernel of the strip (`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`) and `q'` is
the conjugate exponent of `q`. The endpoint `X₁` enters with `1 - θ` in place of `θ`. -/
def peetreConst (θ : ℝ) (q : ℝ≥0∞) (A : ℝ≥0) : ℝ :=
  lpNorm (stripPoissonKernel θ) q.conjExponent volume * ((2 * π) ^ (1 / q.toReal) * A)

/-- The defining formula `c(θ, q, A) = ‖P(θ, ·)‖_{q'} (2π) ^ (1 / q) A` of the constant of
Peetre's embedding. -/
theorem peetreConst_def (θ : ℝ) (q : ℝ≥0∞) (A : ℝ≥0) :
    peetreConst θ q A =
      lpNorm (stripPoissonKernel θ) q.conjExponent volume * ((2 * π) ^ (1 / q.toReal) * A) := by
  rw [peetreConst]

/-- The constant of Peetre's embedding is nonnegative. -/
theorem peetreConst_nonneg (θ : ℝ) (q : ℝ≥0∞) (A : ℝ≥0) : 0 ≤ peetreConst θ q A :=
  mul_nonneg lpNorm_nonneg (by positivity)

/-- A bounded continuous function whose `L^q` norm is at most `ofReal c * A * m`, with `m` finite,
is in `L^q` with real `L^q` norm at most `c * A * m.toReal`. -/
private theorem memLp_and_lpNorm_le_of_eLpNorm_le {X : Type*} [NormedAddCommGroup X] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {c : ℝ} (hc : 0 ≤ c) {A : ℝ≥0} {m : ℝ≥0∞} (hm : m ≠ ⊤) (g : ℝ →ᵇ X)
    (hg : eLpNorm g q volume ≤ ENNReal.ofReal c * A * m) :
    MemLp g q ∧ lpNorm g q volume ≤ c * A * m.toReal := by
  have hfin : ENNReal.ofReal c * A * m ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hm
  refine ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 (hg.trans_lt hfin.lt_top),
    ?_⟩
  rw [← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hfin hg).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.coe_toReal]

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ}
  {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {A₀ A₁ : ℝ≥0}

namespace ComplexMethodSpace

/-- The complex interpolation norm of an element represented by a mean representation vanishing
outside `[a, b]`, `0 < a`, is at most `c(θ, q₀, A₀)` times its first plus `c(1 - θ, q₁, A₁)` times
its second weighted norm. -/
private theorem norm_le_of_isMeanRepresentation_of_support_subset_Icc (hθ : θ ∈ Ioo 0 1)
    (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)
    {y : C.ComplexMethodSpace θ} {u : ℝ → C.inter} {a b : ℝ}
    (hu : C.IsMeanRepresentation u (toSum y)) (ha : 0 < a) (hsupp : Function.support u ⊆ Icc a b)
    (h₀ : C.meanENormFst θ p₀ u ≠ ⊤) (h₁ : C.meanENormSnd θ p₁ u ≠ ⊤) :
    ‖y‖ ≤ peetreConst θ q₀ A₀ * (C.meanENormFst θ p₀ u).toReal +
      peetreConst (1 - θ) q₁ A₁ * (C.meanENormSnd θ p₁ u).toReal := by
  obtain ⟨F, g, hF, hFθ, hg₀, hg₁⟩ :=
    hu.exists_isBoundedStripFunction_eLpNorm_le ha hsupp h₀ h₁ hA₀ hA₁
  have := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ q₀)
  have := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ q₁)
  -- The `L^q` norms of the traces are bounded by the weighted norms of `u`.
  obtain ⟨hm₀, hl₀⟩ := memLp_and_lpNorm_le_of_eLpNorm_le
    (Real.rpow_nonneg (by positivity) _) h₀ g.1 hg₀
  obtain ⟨hm₁, hl₁⟩ := memLp_and_lpNorm_le_of_eLpNorm_le
    (Real.rpow_nonneg (by positivity) _) h₁ g.2 hg₁
  calc ‖y‖ ≤ lpNorm (stripPoissonKernel θ) q₀.conjExponent volume * lpNorm g.1 q₀ volume +
        lpNorm (stripPoissonKernel (1 - θ)) q₁.conjExponent volume * lpNorm g.2 q₁ volume :=
        norm_le_stripPoisson_lp hθ hF hFθ.symm hm₀ hm₁
    _ ≤ lpNorm (stripPoissonKernel θ) q₀.conjExponent volume *
          ((2 * π) ^ (1 / q₀.toReal) * A₀ * (C.meanENormFst θ p₀ u).toReal) +
        lpNorm (stripPoissonKernel (1 - θ)) q₁.conjExponent volume *
          ((2 * π) ^ (1 / q₁.toReal) * A₁ * (C.meanENormSnd θ p₁ u).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hl₀ lpNorm_nonneg)
          (mul_le_mul_of_nonneg_left hl₁ lpNorm_nonneg)
    _ = _ := by
        simp only [peetreConst]
        ring

/-- Comparison of truncations: if the restriction of `u` to a measurable subset `s` of
`[1 / (n + 1), n + 1]` represents an element `z` of `[X₀, X₁]_θ`, then `‖z‖_θ` is at most
`c(θ, q₀, A₀)` times the first plus `c(1 - θ, q₁, A₁)` times the second weighted norm of the
restriction of `u` to any measurable `t ⊇ s`. -/
private theorem norm_le_of_isMeanRepresentation_indicator (hθ : θ ∈ Ioo 0 1)
    (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) {u : ℝ → C.inter}
    (h₀ : C.meanENormFst θ p₀ u ≠ ⊤) (h₁ : C.meanENormSnd θ p₁ u ≠ ⊤) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) {n : ℕ}
    (hsn : s ⊆ Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)) {z : C.ComplexMethodSpace θ}
    (hz : C.IsMeanRepresentation (s.indicator u) (toSum z)) :
    ‖z‖ ≤ peetreConst θ q₀ A₀ * (C.meanENormFst θ p₀ (t.indicator u)).toReal +
      peetreConst (1 - θ) q₁ A₁ * (C.meanENormSnd θ p₁ (t.indicator u)).toReal := by
  refine (norm_le_of_isMeanRepresentation_of_support_subset_Icc hθ hA₀ hA₁ hz (by positivity)
    (support_indicator_subset.trans hsn) ((meanENormFst_indicator_le hs u).trans_lt h₀.lt_top).ne
    ((meanENormSnd_indicator_le hs u).trans_lt h₁.lt_top).ne).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      ((meanENormFst_indicator_le ht u).trans_lt h₀.lt_top).ne
      (meanENormFst_indicator_mono hs hst u)) (peetreConst_nonneg _ _ _)
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      ((meanENormSnd_indicator_le ht u).trans_lt h₁.lt_top).ne
      (meanENormSnd_indicator_mono hs hst u)) (peetreConst_nonneg _ _ _)

/-- **The complex interpolation norm is bounded by weighted norms of mean representations.** Let
`0 < θ < 1`, and let `Xⱼ` have the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on the line,
with `p₀` and `p₁` finite. If `u` is a mean representation of `x ∈ X₀ + X₁` with finite weighted
norms `‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}`, then `x`
lies in `[X₀, X₁]_θ`, and its complex interpolation norm is at most `c(θ, q₀, A₀)` times the first
plus `c(1 - θ, q₁, A₁)` times the second weighted norm, `c` being `TauCeti.peetreConst`. -/
theorem exists_toSum_eq_and_norm_le_of_isMeanRepresentation (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ ⊤) (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)
    {u : ℝ → C.inter} {x : C.SumSpace} (hu : C.IsMeanRepresentation u x)
    (h₀ : C.meanENormFst θ p₀ u ≠ ⊤) (h₁ : C.meanENormSnd θ p₁ u ≠ ⊤) :
    ∃ y : C.ComplexMethodSpace θ, toSum y = x ∧
      ‖y‖ ≤ peetreConst θ q₀ A₀ * (C.meanENormFst θ p₀ u).toReal +
        peetreConst (1 - θ) q₁ A₁ * (C.meanENormSnd θ p₁ u).toReal := by
  -- Truncate `u` to `S n = [1 / (n + 1), n + 1]`; each truncation represents an element `y n` of
  -- `[X₀, X₁]_θ`, by its Mellin strip function.
  set S : ℕ → Set ℝ := fun n ↦ Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
  have hS : Monotone S := fun n m hnm ↦ by
    have : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    exact Icc_subset_Icc (by gcongr) (by gcongr)
  have hex (n : ℕ) : ∃ y : C.ComplexMethodSpace θ,
      toSum y = ∫ t in S n, C.fstToSum (C.interFst (u t)) ∂multHaar := by
    obtain ⟨F, g, hF, hFθ, -, -⟩ :=
      (hu.indicator measurableSet_Icc).exists_isBoundedStripFunction_eLpNorm_le
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) support_indicator_subset
        ((meanENormFst_indicator_le measurableSet_Icc u).trans_lt h₀.lt_top).ne
        ((meanENormSnd_indicator_le measurableSet_Icc u).trans_lt h₁.lt_top).ne hA₀ hA₁
    exact (exists_toSum_eq_iff_isBoundedStripFunction (Ioo_subset_Icc_self hθ)).2
      ⟨F, g, hF, hFθ⟩
  choose y hy using hex
  -- The `y n` form a Cauchy sequence: `y m - y n` is represented by `u` on `S m \ S n`, which is
  -- controlled by the tails of `u` outside `S n`.
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0' (fun n ↦
      peetreConst θ q₀ A₀ * (C.meanENormFst θ p₀ ((S n)ᶜ.indicator u)).toReal +
        peetreConst (1 - θ) q₁ A₁ * (C.meanENormSnd θ p₁ ((S n)ᶜ.indicator u)).toReal)
      (fun n m hnm ↦ ?_) ?_
    · rw [dist_eq_norm, norm_sub_rev]
      refine norm_le_of_isMeanRepresentation_indicator (s := S m \ S n) (n := m) hθ hA₀ hA₁ h₀ h₁
        (measurableSet_Icc.diff measurableSet_Icc) measurableSet_Icc.compl
        (sdiff_subset_compl _ _) sdiff_subset ?_
      rw [indicator_sdiff (hS hnm), map_sub, hy, hy, sub_eq_add_neg, sub_eq_add_neg]
      exact (hu.indicator measurableSet_Icc).add (hu.indicator measurableSet_Icc).neg
    · have ht₀ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_meanENormFst_indicator_compl_Icc hp₀ h₀.lt_top)
      have ht₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_meanENormSnd_indicator_compl_Icc hp₁ h₁.lt_top)
      simpa using (ht₀.const_mul (peetreConst θ q₀ A₀)).add
        (ht₁.const_mul (peetreConst (1 - θ) q₁ A₁))
  obtain ⟨y', hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y', tendsto_nhds_unique ((toSum.continuous.tendsto y').comp hlim) ?_, ?_⟩
  · -- The truncated integrals converge to `x` in the sum space, since `⋃ n, S n` has full
    -- measure for `dt / t`.
    have h := tendsto_setIntegral_of_monotone (fun n ↦ measurableSet_Icc) hS
      hu.integrable.integrableOn
    rw [Measure.restrict_eq_self_of_ae_mem (ae_eventually_mem_Icc_inv_natCast_add_one_multHaar.mono
      fun t ht ↦ mem_iUnion.2 ht.exists), hu.integral_eq] at h
    simpa only [Function.comp_def, hy] using h
  · -- The bound for the truncations passes to the limit.
    refine le_of_tendsto' ((continuous_norm.tendsto y').comp hlim) fun n ↦ ?_
    simpa using norm_le_of_isMeanRepresentation_indicator hθ hA₀ hA₁ h₀ h₁ measurableSet_Icc
      MeasurableSet.univ (subset_univ _) le_rfl (by rw [hy]; exact hu.indicator measurableSet_Icc)

/-- **The complex interpolation norm is bounded by the second mean.** Let `0 < θ < 1`, and let
`Xⱼ` have the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on the line, with `p₀` and `p₁`
finite. Every `x ∈ X₀ + X₁` of finite second mean `S(x)` with exponents `p₀`, `p₁` lies in
`[X₀, X₁]_θ`, with `‖x‖_θ ≤ (c(θ, q₀, A₀) + c(1 - θ, q₁, A₁)) S(x)`, `c` being
`TauCeti.peetreConst`. -/
theorem exists_toSum_eq_and_norm_le_secondMean (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ ⊤) (hp₁ : p₁ ≠ ⊤)
    (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) {x : C.SumSpace}
    (hx : C.secondMean θ p₀ p₁ x ≠ ⊤) :
    ∃ y : C.ComplexMethodSpace θ, toSum y = x ∧
      ‖y‖ ≤ (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁) *
        (C.secondMean θ p₀ p₁ x).toReal := by
  obtain ⟨u, hu, hmax⟩ := exists_isMeanRepresentation_max_lt hx.lt_top
  obtain ⟨y, hy, -⟩ := exists_toSum_eq_and_norm_le_of_isMeanRepresentation hθ hp₀ hp₁ hA₀ hA₁ hu
    ((le_max_left _ _).trans_lt hmax).ne ((le_max_right _ _).trans_lt hmax).ne
  refine ⟨y, hy, ?_⟩
  set K := peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁
  -- Compare with nearly optimal representations of `x`.
  have key (r : ℝ) (hr : (C.secondMean θ p₀ p₁ x).toReal < r) : ‖y‖ ≤ K * r := by
    have hr₀ : 0 ≤ r := ENNReal.toReal_nonneg.trans hr.le
    have hlt : C.secondMean θ p₀ p₁ x < ENNReal.ofReal r := by
      rwa [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    obtain ⟨v, hv, hvmax⟩ := exists_isMeanRepresentation_max_lt hlt
    have hv₀ := (le_max_left _ _).trans_lt hvmax
    have hv₁ := (le_max_right _ _).trans_lt hvmax
    obtain ⟨z, hz, hzn⟩ := exists_toSum_eq_and_norm_le_of_isMeanRepresentation hθ hp₀ hp₁ hA₀ hA₁
      hv hv₀.ne_top hv₁.ne_top
    obtain rfl : z = y := toSum_injective (hz.trans hy.symm)
    refine hzn.trans ?_
    rw [add_mul]
    gcongr
    exacts [peetreConst_nonneg _ _ _, ENNReal.toReal_le_of_le_ofReal hr₀ hv₀.le,
      peetreConst_nonneg _ _ _, ENNReal.toReal_le_of_le_ofReal hr₀ hv₁.le]
  -- Let `r` decrease to the second mean.
  have hlim : Tendsto (fun r ↦ K * r) (𝓝[>] (C.secondMean θ p₀ p₁ x).toReal)
      (𝓝 (K * (C.secondMean θ p₀ p₁ x).toReal)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end ComplexMethodSpace

/-! ### The embeddings as continuous linear maps -/

variable [hθ : Fact (θ ∈ Ioo 0 1)]

namespace MeanSpace

variable (hp₀ : p₀ ≠ ⊤) (hp₁ : p₁ ≠ ⊤) (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
  (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)

include hp₀ hp₁ hA₀ hA₁ in
private theorem exists_toSum_eq_and_norm_le (x : C.MeanSpace θ p₀ p₁) :
    ∃ y : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum y = toSumₗ x ∧
      ‖y‖ ≤ (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁) * ‖x‖ :=
  ComplexMethodSpace.exists_toSum_eq_and_norm_le_secondMean hθ.out hp₀ hp₁ hA₀ hA₁
    (mem_secondMeanDomain_iff.1 (toSumₗ_mem x)).ne

/-- The element of `[X₀, X₁]_θ` with the same value in the sum space as `x ∈ S(θ; p₀, p₁)`. -/
private def toComplexMethodSpaceFun (x : C.MeanSpace θ p₀ p₁) : C.ComplexMethodSpace θ :=
  (exists_toSum_eq_and_norm_le hp₀ hp₁ hA₀ hA₁ x).choose

private theorem toSum_toComplexMethodSpaceFun (x : C.MeanSpace θ p₀ p₁) :
    ComplexMethodSpace.toSum (toComplexMethodSpaceFun hp₀ hp₁ hA₀ hA₁ x) = toSumₗ x :=
  (exists_toSum_eq_and_norm_le hp₀ hp₁ hA₀ hA₁ x).choose_spec.1

/-- **Peetre's embedding of the second mean space into the complex method.** If `X₀` and `X₁`
have the Fourier bounds `A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line, with `p₀` and `p₁`
finite, the identity of the sum space is a continuous linear map `S(θ; p₀, p₁) → [X₀, X₁]_θ` of
norm at most `c(θ, q₀, A₀) + c(1 - θ, q₁, A₁)`, `c` being `TauCeti.peetreConst`
(`MeanSpace.norm_toComplexMethodSpace_le`). -/
def toComplexMethodSpace : C.MeanSpace θ p₀ p₁ →L[ℂ] C.ComplexMethodSpace θ :=
  LinearMap.mkContinuous
    { toFun := toComplexMethodSpaceFun hp₀ hp₁ hA₀ hA₁
      map_add' x y := ComplexMethodSpace.ext <| by
        rw [map_add, toSum_toComplexMethodSpaceFun, toSum_toComplexMethodSpaceFun,
          toSum_toComplexMethodSpaceFun, map_add]
      map_smul' c x := ComplexMethodSpace.ext <| by
        rw [map_smul, toSum_toComplexMethodSpaceFun, toSum_toComplexMethodSpaceFun,
          RingHom.id_apply, map_smul] }
    (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁)
    fun x ↦ (exists_toSum_eq_and_norm_le hp₀ hp₁ hA₀ hA₁ x).choose_spec.2

/-- `MeanSpace.toComplexMethodSpace` lies over the identity of the sum space. -/
@[simp]
theorem toSum_toComplexMethodSpace (x : C.MeanSpace θ p₀ p₁) :
    ComplexMethodSpace.toSum (toComplexMethodSpace hp₀ hp₁ hA₀ hA₁ x) = toSumₗ x :=
  toSum_toComplexMethodSpaceFun hp₀ hp₁ hA₀ hA₁ x

/-- The complex interpolation norm is at most `c(θ, q₀, A₀) + c(1 - θ, q₁, A₁)` times the second
mean. -/
theorem norm_toComplexMethodSpace_le (x : C.MeanSpace θ p₀ p₁) :
    ‖toComplexMethodSpace hp₀ hp₁ hA₀ hA₁ x‖ ≤
      (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁) * ‖x‖ :=
  (exists_toSum_eq_and_norm_le hp₀ hp₁ hA₀ hA₁ x).choose_spec.2

/-- `MeanSpace.toComplexMethodSpace` has norm at most `c(θ, q₀, A₀) + c(1 - θ, q₁, A₁)`. -/
theorem opNorm_toComplexMethodSpace_le :
    ‖toComplexMethodSpace (C := C) (θ := θ) hp₀ hp₁ hA₀ hA₁‖ ≤
      peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁ :=
  ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (peetreConst_nonneg _ _ _) (peetreConst_nonneg _ _ _))
    (norm_toComplexMethodSpace_le hp₀ hp₁ hA₀ hA₁)

/-- `MeanSpace.toComplexMethodSpace` is injective, since it lies over the identity of the sum
space. -/
theorem toComplexMethodSpace_injective :
    Function.Injective (toComplexMethodSpace (C := C) (θ := θ) hp₀ hp₁ hA₀ hA₁) :=
  fun x y h ↦ ext <| by
    rw [← toSum_toComplexMethodSpace hp₀ hp₁ hA₀ hA₁, h, toSum_toComplexMethodSpace]

/-- `MeanSpace.toComplexMethodSpace` is compatible with the inclusions of the intersection. -/
@[simp]
theorem toComplexMethodSpace_ofInter (x : C.inter) :
    toComplexMethodSpace hp₀ hp₁ hA₀ hA₁ (ofInter θ p₀ p₁ x) =
      ComplexMethodSpace.ofInter θ x :=
  ComplexMethodSpace.ext <| by
    rw [toSum_toComplexMethodSpace, toSumₗ_ofInter,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ.out)]

end MeanSpace

namespace KMethodSpace

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₀ : p₀ ≠ ⊤) (hp₁ : p₁ ≠ ⊤)
  (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀) (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

/-- **Peetre's embedding `(X₀, X₁)_{θ,p} ⊆ [X₀, X₁]_θ`.** If `X₀` and `X₁` have the Fourier bounds
`A₀` at `(p₀, q₀)` and `A₁` at `(p₁, q₁)` on the line, with `p₀` and `p₁` finite, and
`1 / p = (1 - θ) / p₀ + θ / p₁`, the identity of the sum space is a continuous linear map from the
real interpolation space `(X₀, X₁)_{θ,p}` to `[X₀, X₁]_θ` of norm at most
`12 (c(θ, q₀, A₀) + c(1 - θ, q₁, A₁))` (`KMethodSpace.norm_toComplexMethodSpaceOfFourierBound_le`).
It is the identification `MeanSpace.equivKMethodSpace` of `(X₀, X₁)_{θ,p}` with the second mean
space, followed by `MeanSpace.toComplexMethodSpace`. For Fourier type, `qⱼ = pⱼ'`, the reverse
embedding is `[X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,p'}` (`ComplexMethodSpace.toKMethodSpace`). -/
def toComplexMethodSpaceOfFourierBound : C.KMethodSpace θ p →L[ℂ] C.ComplexMethodSpace θ :=
  (MeanSpace.toComplexMethodSpace hp₀ hp₁ hA₀ hA₁).comp
    ((MeanSpace.equivKMethodSpace C θ hp).symm : C.KMethodSpace θ p →L[ℂ] C.MeanSpace θ p₀ p₁)

/-- `KMethodSpace.toComplexMethodSpaceOfFourierBound` lies over the identity of the sum space. -/
@[simp]
theorem toSum_toComplexMethodSpaceOfFourierBound (u : C.KMethodSpace θ p) :
    ComplexMethodSpace.toSum (toComplexMethodSpaceOfFourierBound hp₀ hp₁ hA₀ hA₁ hp u) =
      toSumₗ u := by
  simp [toComplexMethodSpaceOfFourierBound]

/-- The complex interpolation norm is at most `12 (c(θ, q₀, A₀) + c(1 - θ, q₁, A₁))` times the
norm of `(X₀, X₁)_{θ,p}`. -/
theorem norm_toComplexMethodSpaceOfFourierBound_le (u : C.KMethodSpace θ p) :
    ‖toComplexMethodSpaceOfFourierBound hp₀ hp₁ hA₀ hA₁ hp u‖ ≤
      12 * (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁) * ‖u‖ := by
  have hc := add_nonneg (peetreConst_nonneg θ q₀ A₀) (peetreConst_nonneg (1 - θ) q₁ A₁)
  rw [toComplexMethodSpaceOfFourierBound, ContinuousLinearMap.comp_apply, mul_comm 12, mul_assoc]
  exact (MeanSpace.norm_toComplexMethodSpace_le hp₀ hp₁ hA₀ hA₁ _).trans
    (mul_le_mul_of_nonneg_left (MeanSpace.norm_equivKMethodSpace_symm_le hp u) hc)

/-- `KMethodSpace.toComplexMethodSpaceOfFourierBound` has norm at most
`12 (c(θ, q₀, A₀) + c(1 - θ, q₁, A₁))`. -/
theorem opNorm_toComplexMethodSpaceOfFourierBound_le :
    ‖toComplexMethodSpaceOfFourierBound (C := C) hp₀ hp₁ hA₀ hA₁ hp‖ ≤
      12 * (peetreConst θ q₀ A₀ + peetreConst (1 - θ) q₁ A₁) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (add_nonneg (peetreConst_nonneg _ _ _) (peetreConst_nonneg _ _ _)))
    (norm_toComplexMethodSpaceOfFourierBound_le hp₀ hp₁ hA₀ hA₁ hp)

/-- `KMethodSpace.toComplexMethodSpaceOfFourierBound` is injective, since it lies over the identity
of the sum space. -/
theorem toComplexMethodSpaceOfFourierBound_injective :
    Function.Injective (toComplexMethodSpaceOfFourierBound (C := C) hp₀ hp₁ hA₀ hA₁ hp) :=
  fun u v h ↦ ext <| by
    rw [← toSum_toComplexMethodSpaceOfFourierBound hp₀ hp₁ hA₀ hA₁ hp, h,
      toSum_toComplexMethodSpaceOfFourierBound]

/-- `KMethodSpace.toComplexMethodSpaceOfFourierBound` is compatible with the inclusions of the
intersection. -/
@[simp]
theorem toComplexMethodSpaceOfFourierBound_ofInter (x : C.inter) :
    toComplexMethodSpaceOfFourierBound hp₀ hp₁ hA₀ hA₁ hp (ofInter θ p hθ.out x) =
      ComplexMethodSpace.ofInter θ x :=
  ComplexMethodSpace.ext <| by
    rw [toSum_toComplexMethodSpaceOfFourierBound, toSumₗ_ofInter,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ.out)]

end KMethodSpace

/-! ### Couples of Hilbert spaces -/

section Hilbert

variable {H₀ H₁ W : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {D : CompatibleCouple ℂ H₀ H₁ W}

namespace KMethodSpace

variable (D) in
/-- **The real and complex methods agree on Hilbert couples.** For a compatible couple of complex
Hilbert spaces and `0 < θ < 1`, the real interpolation space `(H₀, H₁)_{θ,2}` and the complex
interpolation space `[H₀, H₁]_θ` are the same subspace of the sum space, with equivalent norms. Both
endpoints have Fourier type `2` (`TauCeti.fourierBound_two_two`), and the equivalence is Peetre's
embedding `KMethodSpace.toComplexMethodSpaceOfFourierBound`, with inverse
`ComplexMethodSpace.toKMethodSpace`. -/
def equivComplexMethodSpace : D.KMethodSpace θ 2 ≃L[ℂ] D.ComplexMethodSpace θ :=
  .ofContinuousLinearMap
    (toComplexMethodSpaceOfFourierBound ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
      fourierBound_two_two fourierBound_two_two
      (ofReal_one_sub_mul_add_ofReal_mul (Ioo_subset_Icc_self hθ.out) _).symm)
    (ComplexMethodSpace.toKMethodSpace fourierBound_two_two fourierBound_two_two
      (ofReal_one_sub_mul_add_ofReal_mul (Ioo_subset_Icc_self hθ.out) _).symm)
    (ContinuousLinearMap.ext fun v ↦ ComplexMethodSpace.ext (by simp))
    (ContinuousLinearMap.ext fun u ↦ ext (by simp))

/-- `KMethodSpace.equivComplexMethodSpace` lies over the identity of the sum space. -/
@[simp]
theorem toSum_equivComplexMethodSpace (u : D.KMethodSpace θ 2) :
    ComplexMethodSpace.toSum (equivComplexMethodSpace D u) = toSumₗ u := by
  simp [equivComplexMethodSpace]

/-- The inverse of `KMethodSpace.equivComplexMethodSpace` lies over the identity of the sum
space. -/
@[simp]
theorem toSumₗ_equivComplexMethodSpace_symm (v : D.ComplexMethodSpace θ) :
    toSumₗ ((equivComplexMethodSpace D).symm v) = ComplexMethodSpace.toSum v := by
  simp [equivComplexMethodSpace]

/-- `KMethodSpace.equivComplexMethodSpace` is compatible with the inclusions of the
intersection. -/
@[simp]
theorem equivComplexMethodSpace_ofInter (x : D.inter) :
    equivComplexMethodSpace D (ofInter θ 2 hθ.out x) = ComplexMethodSpace.ofInter θ x :=
  ComplexMethodSpace.ext <| by
    rw [toSum_equivComplexMethodSpace, toSumₗ_ofInter,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ.out)]

/-- The inverse of `KMethodSpace.equivComplexMethodSpace` is compatible with the inclusions of
the intersection. -/
@[simp]
theorem equivComplexMethodSpace_symm_ofInter (x : D.inter) :
    (equivComplexMethodSpace D).symm (ComplexMethodSpace.ofInter θ x) = ofInter θ 2 hθ.out x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, equivComplexMethodSpace_ofInter]

/-- The complex interpolation norm on a Hilbert couple is at most `12 (c(θ, 2, 1) + c(1 - θ, 2, 1))`
times the norm of `(H₀, H₁)_{θ,2}`, `c` being `TauCeti.peetreConst`. -/
theorem norm_equivComplexMethodSpace_le (u : D.KMethodSpace θ 2) :
    ‖equivComplexMethodSpace D u‖ ≤ 12 * (peetreConst θ 2 1 + peetreConst (1 - θ) 2 1) * ‖u‖ :=
  norm_toComplexMethodSpaceOfFourierBound_le _ _ _ _ _ u

/-- The norm of `(H₀, H₁)_{θ,2}` on a Hilbert couple is at most `4 max(θ⁻¹, (1 - θ)⁻¹) e` times
the complex interpolation norm. -/
theorem norm_equivComplexMethodSpace_symm_le (v : D.ComplexMethodSpace θ) :
    ‖(equivComplexMethodSpace D).symm v‖ ≤ 4 * max θ⁻¹ (1 - θ)⁻¹ * Real.exp 1 * ‖v‖ := by
  have hp := (ofReal_one_sub_mul_add_ofReal_mul (Ioo_subset_Icc_self hθ.out) (2⁻¹ : ℝ≥0∞)).symm
  have h := ComplexMethodSpace.norm_toKMethodSpace_le (C := D) fourierBound_two_two
    fourierBound_two_two hp v
  rwa [show ComplexMethodSpace.toKMethodSpace fourierBound_two_two fourierBound_two_two hp v =
    (equivComplexMethodSpace D).symm v from ext (by simp), max_self, NNReal.coe_one,
    mul_one] at h

end KMethodSpace

end Hilbert

end CompatibleCouple

end TauCeti
