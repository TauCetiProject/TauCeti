/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal

/-!
# Bounded difference quotients and the Radon–Nikodým property

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, let `X` be a
real Banach space with the Radon–Nikodým property, and let `1 < p ≤ ∞`. If the difference
quotients of a locally integrable `f : E → X` in a direction `v` satisfy

`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ C`

for arbitrarily small `t ≠ 0`, then `f` has a weak derivative `g` in the direction `v` on the whole
space, with `‖g‖_p ≤ C`. This is the converse of
`TauCeti.HasWeakLineDerivOn.eLpNorm_inv_smul_comp_add_smul_sub_le`, which bounds difference
quotients by the weak derivative in every Banach space. The converse fails at `p = 1`, already for
scalar functions: the indicator of an interval has bounded `L¹` difference quotients, but its
distributional derivative is a difference of two point masses.

## Proof

The distributional derivative `T φ = -∫ ∂_v φ • f` of `f` is the limit of the pairings of the test
function `φ` with the difference quotients of `f`
(`TauCeti.integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul`). Their norms are
bounded by `∫ |φ| ‖δ_t f‖`, where `δ_t f` is the difference quotient with step `t`. The scalar
functions `‖δ_t f‖` lie in the ball of radius `C` of `Lᵖ`, so, viewed as functionals on `L^q` for
the conjugate exponent `q < ∞`, they have a weak-* limit point along an ultrafilter by the
Banach–Alaoglu theorem. The integral representation of `(L^q)⋆` turns this limit point into a
function `h ∈ Lᵖ` with `‖h‖_p ≤ C`, and then `‖T φ‖ ≤ ∫ |h| |φ|` for every test function `φ`.

The second step needs no exponent. If the distributional derivative of `f` is dominated by a
nonnegative locally integrable `h` in this sense, then `T` extends from the test functions, which
are dense in `L¹(h μ)`, to a contraction `L¹(h μ) → X`. The Radon–Nikodým property represents this
operator by a density `k` with `‖k‖ ≤ 1`, and `g = h • k` is a weak derivative of `f` with
`‖g‖ ≤ h` almost everywhere (`TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_norm_integral_le`).

## Main declarations

* `TauCeti.integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul`: paired with a
  compactly supported `C¹` function, the difference quotients of a locally integrable function
  converge to its distributional derivative.
* `TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_norm_integral_le`: a distributional derivative
  dominated by a locally integrable majorant is a weak derivative bounded by the majorant.
* `TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le`: bounded `Lᵖ`
  difference quotients give an `Lᵖ` weak derivative, for `1 < p ≤ ∞`.

## References

* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), Theorem 2.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped Distributions ENNReal NNReal LineDeriv

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [FiniteDimensional ℝ E] in
/-- Translation invariance moves the step of a difference quotient onto the test function:
`∫ φ • t⁻¹ • (f (· + t • v) - f) = ∫ t⁻¹ (φ (· - t • v) - φ) • f`. -/
private theorem integral_smul_inv_smul_sub_eq [μ.IsAddRightInvariant] {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {f : E → X} (hf : LocallyIntegrable f μ)
    (v : E) (t : ℝ) :
    ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ =
      ∫ y, (t⁻¹ * (φ (y - t • v) - φ y)) • f y ∂μ := by
  have h₀ : Integrable (fun y => φ y • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport hφ hφc
  have h₁ : Integrable (fun y => φ (y - t • v) • f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport (hφ.comp (continuous_sub_right _))
      (hφc.comp_homeomorph (Homeomorph.subRight (t • v)))
  have h₂ : Integrable (fun x => φ x • f (x + t • v)) μ := by
    simpa using h₁.comp_add_right (t • v)
  have h₃ : ∫ x, φ x • f (x + t • v) ∂μ = ∫ y, φ (y - t • v) • f y ∂μ := by
    rw [← integral_add_right_eq_self (fun y => φ (y - t • v) • f y) (t • v)]
    simp
  calc ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ
      = t⁻¹ • (∫ x, φ x • f (x + t • v) ∂μ - ∫ x, φ x • f x ∂μ) := by
        rw [← integral_sub h₂ h₀, ← integral_smul]
        simp_rw [smul_comm (φ _) t⁻¹, smul_sub]
    _ = ∫ y, (t⁻¹ * (φ (y - t • v) - φ y)) • f y ∂μ := by
        rw [h₃, ← integral_sub h₁ h₀, ← integral_smul]
        simp_rw [mul_smul, sub_smul]

/-- **Difference quotients converge to the distributional derivative.** If `f` is locally
integrable and `φ` is a compactly supported `C¹` function, then as `t → 0` with `t ≠ 0`,

`∫ φ • t⁻¹ • (f (· + t • v) - f) → -∫ ∂_v φ • f`.

No differentiability of `f` is assumed. -/
theorem integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul [μ.IsAddRightInvariant]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {f : E → X}
    (hf : LocallyIntegrable f μ) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, φ x • (t⁻¹ • (f (x + t • v) - f x)) ∂μ) (𝓝[≠] 0)
      (𝓝 (-∫ x, lineDeriv ℝ φ x v • f x ∂μ)) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  set K := cthickening ‖v‖ (tsupport φ)
  have hK : IsCompact K := hφc.isCompact.cthickening
  simp_rw [integral_smul_inv_smul_sub_eq hφ.continuous hφc hf, ← integral_neg, ← neg_smul]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun y => L * ‖v‖ * ‖f y‖)
    (Eventually.of_forall fun t => ?_) ?_ ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_const.mul ((hφ.continuous.comp (continuous_sub_right _)).sub
      hφ.continuous)).aestronglyMeasurable).smul hf.aestronglyMeasurable
  · -- For `0 < |t| ≤ 1` the integrand is bounded by `L ‖v‖ ‖f‖` and vanishes off `K`.
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) one_pos),
      self_mem_nhdsWithin] with t ht ht0
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hlip := hL.dist_le_mul (y - t • v) y
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs] at hlip
      have ht0' : |t| ≠ 0 := abs_ne_zero.2 ht0
      calc |t|⁻¹ * |φ (y - t • v) - φ y| * ‖f y‖
          ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) * ‖f y‖ := by gcongr
        _ = L * ‖v‖ * ‖f y‖ := by field_simp
    · have hy₀ : y ∉ tsupport φ := fun h => hy (self_subset_cthickening _ h)
      have hy₁ : y - t • v ∉ tsupport φ := fun h => hy <|
        mem_cthickening_of_dist_le y _ _ _ h (by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) (abs_le.2 ht))
      simp [image_eq_zero_of_notMem_tsupport hy₀, image_eq_zero_of_notMem_tsupport hy₁,
        indicator_of_notMem hy]
  · exact IntegrableOn.integrable_indicator ((hf.integrableOn_isCompact hK).norm.const_mul _)
      hK.isClosed.measurableSet
  · -- The scalar difference quotients of `φ` converge to `-∂_v φ`.
    have hd : HasDerivAt (fun s : ℝ => φ (y + s • -v)) (lineDeriv ℝ φ y (-v)) 0 :=
      ((hφ.differentiable one_ne_zero y).lineDifferentiableAt).hasLineDerivAt
    have := (hd.tendsto_slope_zero).smul_const (f y)
    simp only [zero_add, zero_smul, sub_zero, smul_neg, ← sub_eq_add_neg, smul_eq_mul,
      lineDeriv_neg] at this
    exact this

/-- A distributional derivative dominated by `∫ w |φ|` extends from the test functions to a
contraction on `L¹(w μ)`. -/
private theorem exists_opNorm_le_one_apply_ambientToLp_eq [CompleteSpace X] {f : E → X}
    (hf : LocallyIntegrable f μ) (v : E) {w : E → ℝ≥0} (hwm : Measurable w)
    [IsFiniteMeasureOnCompacts (μ.withDensity fun x => (w x : ℝ≥0∞))]
    (hbound : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x ∂μ‖ ≤ ∫ x, (w x : ℝ) * |φ x| ∂μ) :
    ∃ S : Lp ℝ 1 ((μ.withDensity fun x => (w x : ℝ≥0∞)).restrict ((⊤ : Opens E) : Set E)) →L[ℝ] X,
      ‖S‖ ≤ 1 ∧ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        S (TestFunction.ambientToLp ℝ 1 _ φ) = -∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x ∂μ := by
  set ν := μ.withDensity fun x => (w x : ℝ≥0∞)
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  -- Test functions are dense in `L¹(ν)`, with norm `∫ w |φ|`.
  set ι : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] Lp ℝ 1 (ν.restrict ((⊤ : Opens E) : Set E)) :=
    TestFunction.ambientToLp ℝ 1 _
  have hι : DenseRange ι :=
    TestFunction.denseRange_ambientToLp_restrict (μ := ν) ENNReal.one_ne_top
  have hnorm (φ : 𝓓((⊤ : Opens E), ℝ)) : ‖ι φ‖ = ∫ x, (w x : ℝ) * |φ x| ∂μ := by
    rw [L1.norm_eq_integral_norm,
      integral_congr_ae ((TestFunction.coeFn_ambientToLp φ).mono fun x hx => by rw [hx]),
      Opens.coe_top, Measure.restrict_univ, integral_withDensity_eq_integral_smul hwm]
    simp_rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs]
  -- The distributional derivative as a linear map on test functions.
  have hint (φ : 𝓓((⊤ : Opens E), ℝ)) : Integrable (fun x => (∂_{v} φ) x • f x) μ := by
    simpa only [TestFunction.lineDerivOp_apply] using
      integrable_lineDeriv_smul_of_locallyIntegrableOn (hf.locallyIntegrableOn _) φ v
  let T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] X :=
    { toFun := fun φ => -∫ x, (∂_{v} φ) x • f x ∂μ
      map_add' := fun φ ψ => by
        simp only [LineDeriv.lineDerivOp_add, FunLike.coe_add, Pi.add_apply, add_smul]
        rw [integral_add (hint φ) (hint ψ), neg_add]
      map_smul' := fun c φ => by
        simp only [LineDeriv.lineDerivOp_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          mul_smul, integral_smul, RingHom.id_apply, smul_neg] }
  have hT (φ : 𝓓((⊤ : Opens E), ℝ)) : T φ = -∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x ∂μ := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, TestFunction.lineDerivOp_apply]
  have hTι (φ : 𝓓((⊤ : Opens E), ℝ)) : ‖T φ‖ ≤ 1 * ‖ι.toLinearMap φ‖ := by
    rw [one_mul, hT, norm_neg, ContinuousLinearMap.coe_coe, hnorm]
    exact hbound φ
  exact ⟨T.extendOfNorm ι.toLinearMap, LinearMap.opNorm_extendOfNorm_le hι zero_le_one hTι,
    fun φ => (LinearMap.extendOfNorm_eq hι ⟨1, hTι⟩ φ).trans (hT φ)⟩

/-- **Dominated distributional derivatives under the Radon–Nikodým property.** Let `X` have the
Radon–Nikodým property and let `f : E → X` be locally integrable. If the distributional
derivative of `f` in the direction `v` is dominated by a locally integrable `h ≥ 0`,

`‖∫ ∂_v φ • f‖ ≤ ∫ h |φ|` for every test function `φ`,

then `f` has a weak derivative `g` in the direction `v` with `‖g‖ ≤ h` almost everywhere. -/
theorem HasRNP.exists_hasWeakLineDerivOn_of_norm_integral_le (hX : HasRNP X) {f : E → X}
    (hf : LocallyIntegrable f μ) (v : E) {h : E → ℝ≥0}
    (hh : LocallyIntegrable (fun x => (h x : ℝ)) μ)
    (hbound : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x ∂μ‖ ≤ ∫ x, (h x : ℝ) * |φ x| ∂μ) :
    ∃ g : E → X, AEStronglyMeasurable g μ ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ h x) ∧
      HasWeakLineDerivOn μ ⊤ f g v := by
  have hXc := hX.completeSpace
  -- A measurable version `w` of `h`, and the weighted measure `ν = w μ`.
  obtain ⟨w, hwm, hhw⟩ := aemeasurable_coe_nnreal_real_iff.1 hh.aestronglyMeasurable.aemeasurable
  have hwh : ∀ᵐ x ∂μ, (w x : ℝ) = h x := hhw.mono fun x hx => by rw [hx]
  set ν := μ.withDensity fun x => (w x : ℝ≥0∞)
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [withDensity_apply _ hK.measurableSet]
    refine lt_of_eq_of_lt (lintegral_congr_ae (ae_restrict_of_ae ?_))
      (hh.integrableOn_isCompact hK).2
    filter_upwards [hwh] with x hx
    simp [← hx]⟩
  obtain ⟨S, hS, hST⟩ := exists_opNorm_le_one_apply_ambientToLp_eq hf v hwm fun φ =>
    (hbound φ).trans_eq (integral_congr_ae (hwh.mono fun x hx => by simp only [hx]))
  -- The Radon–Nikodým property represents `S` by a density `k` with `‖k‖ ≤ 1`.
  obtain ⟨k, ⟨k', hk'm, hkk'⟩, hk, hSk⟩ :=
    (hX.hasRNPWith (ν.restrict ((⊤ : Opens E) : Set E))).exists_apply_eq_integral_smul (𝕜 := ℝ) S
  set g : E → X := fun x => (w x : ℝ) • k' x
  have hgm : AEStronglyMeasurable g μ :=
    (hwm.coe_nnreal_real.stronglyMeasurable.smul hk'm).aestronglyMeasurable
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ h x := by
    have hk' : ∀ᵐ x ∂ν.restrict ((⊤ : Opens E) : Set E), ‖k' x‖ ≤ 1 := by
      filter_upwards [hk, hkk'] with x hx hx'
      exact hx' ▸ hx.trans hS
    rw [Opens.coe_top, Measure.restrict_univ] at hk'
    filter_upwards [(ae_withDensity_iff hwm.coe_nnreal_ennreal).1 hk', hwh] with x hx hxh
    rw [norm_smul, NNReal.norm_eq, ← hxh]
    by_cases hw : w x = 0
    · simp [hw]
    · exact mul_le_of_le_one_right (w x).coe_nonneg (hx (by simpa using hw))
  have hgloc : LocallyIntegrable g μ := hh.mono hgm <| by
    filter_upwards [hgb] with x hx
    rwa [NNReal.norm_eq]
  refine ⟨g, hgm, hgb, hasWeakLineDerivOn_iff_testFunction.2
    ⟨hXc, hf.locallyIntegrableOn _, hgloc.locallyIntegrableOn _, fun φ => ?_⟩⟩
  -- Testing `g` against `φ` is applying `S` to the class of `φ`.
  have key : ∫ x, (φ : E → ℝ) x • g x ∂μ = ∫ x, (φ : E → ℝ) x • k' x ∂ν := by
    rw [integral_withDensity_eq_integral_smul hwm]
    simp only [g, NNReal.smul_def, smul_comm ((φ : E → ℝ) _)]
  rw [key, ← Measure.restrict_univ (μ := ν), ← Opens.coe_top, ← neg_neg (∫ x, _ ∂μ), ← hST φ,
    hSk]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 1) φ, hkk'] with x h₁ h₂
  rw [h₁, h₂]

/-- Bounded families in `Lᵖ`, `1 < p ≤ ∞`, have weak-* limits along ultrafilters: if
`‖u i‖_p ≤ C` eventually along an ultrafilter `U`, there is `H ∈ Lᵖ` with `‖H‖_p ≤ C` and
`∫ u i ψ → ∫ H ψ` along `U` for every `ψ` in the conjugate space `L^q`, `q < ∞`. This is the
Banach–Alaoglu theorem for `(L^q)⋆ = Lᵖ`. -/
private theorem exists_tendsto_integral_mul_of_eventually_eLpNorm_le {α ι : Type*}
    [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] (hq : q ≠ ∞) (U : Ultrafilter ι) {u : ι → α → ℝ}
    (C : ℝ≥0) (hu : ∀ᶠ i in (U : Filter ι), eLpNorm (u i) p ν ≤ C) :
    ∃ H : Lp ℝ p ν, eLpNorm H p ν ≤ C ∧ ∀ ψ : Lp ℝ q ν,
      Tendsto (fun i => ∫ x, u i x * ψ x ∂ν) U (𝓝 (∫ x, H x * ψ x ∂ν)) := by
  -- The functionals `ψ ↦ ∫ u i ψ` lie in the ball of radius `C` of `(L^q)⋆`.
  let Λ : ι → StrongDual ℝ (Lp ℝ q ν) := fun i =>
    if hi : eLpNorm (u i) p ν ≤ C then
      Lp.dualEquiv ℝ ν p q hq (MemLp.toLp (u i) (memLp_iff.2 (hi.trans_lt ENNReal.coe_lt_top)))
    else 0
  have hΛnorm (i : ι) : ‖Λ i‖ ≤ C := by
    by_cases hi : eLpNorm (u i) p ν ≤ C
    · simp only [Λ, hi, ↓reduceDIte, LinearIsometryEquiv.norm_map]
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
    · simp [Λ, hi]
  have hΛ : ∀ᶠ i in (U : Filter ι), ∀ ψ : Lp ℝ q ν, Λ i ψ = ∫ x, u i x * ψ x ∂ν := by
    filter_upwards [hu] with i hi ψ
    simp only [Λ, hi, ↓reduceDIte, Lp.dualEquiv_apply]
    exact integral_congr_ae ((memLp_iff.2 (hi.trans_lt ENNReal.coe_lt_top)).coeFn_toLp.mono
      fun x hx => by simp only [hx])
  -- A weak-* limit, by Banach–Alaoglu, is integration against some `H ∈ Lᵖ`.
  obtain ⟨Λ₀, hΛ₀, hUΛ₀⟩ := U.exists_tendsto_toWeakDual Λ (Eventually.of_forall hΛnorm)
  set H : Lp ℝ p ν := (Lp.dualEquiv ℝ ν p q hq).symm Λ₀
  refine ⟨H, ?_, fun ψ => ?_⟩
  · have h₁ : ‖H‖ ≤ C := by simpa [H] using hΛ₀
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top H), ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h₁
  · rw [Lp.integral_dualEquiv_symm_mul hq]
    exact (((WeakDual.continuous_eval continuous_id ψ).tendsto _).comp hUΛ₀).congr'
      (hΛ.mono fun i hi => hi ψ)

/-- **Bounded difference quotients give weak derivatives.** Let `X` have the Radon–Nikodým property,
let `1 < p ≤ ∞` and let `f : E → X` be locally integrable. If, for arbitrarily small `t ≠ 0`, the
difference quotients of `f` in the direction `v` satisfy

`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ C`,

then `f` has a weak derivative `g` in the direction `v` on the whole space with `‖g‖_p ≤ C`.

The hypothesis is only asked frequently as `t → 0`; a bound for every `t ≠ 0` implies it. The
exponent `p = 1` is excluded because the conclusion fails there even for scalar functions. -/
theorem HasRNP.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le
    [μ.IsAddHaarMeasure] (hX : HasRNP X) {p : ℝ≥0∞} (hp : 1 < p) {f : E → X}
    (hf : LocallyIntegrable f μ) (v : E) (C : ℝ≥0)
    (hC : ∃ᶠ t in 𝓝[≠] (0 : ℝ), eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p μ ≤ C) :
    ∃ g : E → X, MemLp g p μ ∧ eLpNorm g p μ ≤ C ∧ HasWeakLineDerivOn μ ⊤ f g v := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.le
  have hqp : p.conjExponent.HolderConjugate p := hpq.symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hq : p.conjExponent ≠ ∞ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one p.conjExponent p).2 hp.ne'
  -- A weak-* limit `H` of the norms of the difference quotients along an ultrafilter of good steps.
  set δ : ℝ → E → X := fun t x => t⁻¹ • (f (x + t • v) - f x)
  have hδm (t : ℝ) : AEStronglyMeasurable (δ t) μ :=
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add_right μ (t • v))).sub hf.aestronglyMeasurable).const_smul _
  have : (𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t | eLpNorm (δ t) p μ ≤ C}).NeBot := frequently_iff_neBot.1 hC
  set U := Ultrafilter.of (𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t | eLpNorm (δ t) p μ ≤ C})
  have hU : ↑U ≤ 𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t | eLpNorm (δ t) p μ ≤ C} := Ultrafilter.of_le _
  obtain ⟨H, hH, hHlim⟩ := exists_tendsto_integral_mul_of_eventually_eLpNorm_le hq U
    (u := fun t x => ‖δ t x‖) C <| by
      filter_upwards [(hU.trans inf_le_right) (mem_principal_self _)] with t ht
      rwa [eLpNorm_norm _ (hδm t)]
  -- The distributional derivative of `f` is dominated by `‖H‖`.
  obtain ⟨g, hgm, hgb, hfg⟩ := hX.exists_hasWeakLineDerivOn_of_norm_integral_le hf v
    (h := fun x => ‖H x‖₊) ((Lp.memLp H).norm.locallyIntegrable hp.le) fun φ => by
      have hφq : MemLp (fun x => |(φ : E → ℝ) x|) p.conjExponent μ :=
        φ.continuous.abs.memLp_of_hasCompactSupport
          (φ.hasCompactSupport.comp_left (g := fun r : ℝ => |r|) abs_zero)
      have hconv := (integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul
        (φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) φ.hasCompactSupport hf v).norm
      rw [norm_neg] at hconv
      have hle : ∀ t, ‖∫ x, (φ : E → ℝ) x • δ t x ∂μ‖ ≤ ∫ x, ‖δ t x‖ * hφq.toLp _ x ∂μ := by
        refine fun t => (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards [hφq.coeFn_toLp] with x hx
        rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]
      calc ‖∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x ∂μ‖ ≤ ∫ x, H x * hφq.toLp _ x ∂μ :=
            le_of_tendsto_of_tendsto (hconv.mono_left (hU.trans inf_le_left)) (hHlim _)
              (Eventually.of_forall hle)
        _ ≤ ∫ x, (‖H x‖₊ : ℝ) * |(φ : E → ℝ) x| ∂μ := by
            refine integral_mono_ae ((Lp.memLp H).integrable_mul (Lp.memLp _))
              ((Lp.memLp H).norm.integrable_mul hφq) ?_
            filter_upwards [hφq.coeFn_toLp] with x hx
            rw [hx]
            exact mul_le_mul_of_nonneg_right (Real.le_norm_self _) (abs_nonneg _)
  have hg : eLpNorm g p μ ≤ C := (eLpNorm_mono_ae hgm hgb).trans hH
  exact ⟨g, hg.trans_lt ENNReal.coe_lt_top, hg, hfg⟩

end TauCeti
