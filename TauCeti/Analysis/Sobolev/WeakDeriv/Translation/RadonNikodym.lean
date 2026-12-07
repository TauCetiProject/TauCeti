/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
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
function `h ∈ Lᵖ` with `‖h‖_p ≤ C`
(`MeasureTheory.Lp.exists_tendsto_integral_mul_of_eventually_eLpNorm_le`), and then
`‖T φ‖ ≤ ∫ |h| |φ|` for every test function `φ`.

The second step needs no exponent. If the distributional derivative of `f` is dominated by a
nonnegative locally integrable `h` in this sense, then `T` extends from the test functions, which
are dense in `L¹(h μ)`, to a contraction `L¹(h μ) → X`. The Radon–Nikodým property represents this
operator by a density `k` with `‖k‖ ≤ 1`, and `g = h • k` is a weak derivative of `f` with
`‖g‖ ≤ h` almost everywhere (`TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_norm_integral_le`).

## Main declarations

* `TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_norm_integral_le`: a distributional derivative
  dominated by a locally integrable majorant is a weak derivative bounded by the majorant.
* `TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le`: bounded `Lᵖ`
  difference quotients give an `Lᵖ` weak derivative, for `1 < p ≤ ∞`.
* `TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le`: the same for
  `f ∈ Lᵖ`, in terms of the translates `MeasureTheory.Measure.translateLp` and the steps
  `1 / (n + 1)`.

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
  obtain ⟨H, hH, hHlim⟩ := Lp.exists_tendsto_integral_mul_of_eventually_eLpNorm_le hq U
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
  exact ⟨g, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    (hg.trans_lt ENNReal.coe_lt_top), hg, hfg⟩

/-- **Bounded difference quotients along `1 / (n + 1)` are weak derivatives.** Let `X` have the
Radon–Nikodým property, let `1 < p ≤ ∞`, `f ∈ Lᵖ(μ; X)` and `v ∈ E`. If
`(n + 1) ‖f (· + v / (n + 1)) - f‖_p ≤ M` for infinitely many `n`, then `f` has a weak derivative
`g` along `v` on the whole space, with `‖g‖_p ≤ M`. -/
theorem HasRNP.exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le
    [μ.IsAddHaarMeasure] (hX : HasRNP X) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (f : Lp X p μ)
    (v : E) {M : ℝ}
    (hM : ∃ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) * ‖μ.translateLp p ((1 / ((n : ℝ) + 1)) • v) f - f‖ ≤ M) :
    ∃ g : E → X, MemLp g p μ ∧ eLpNorm g p μ ≤ ENNReal.ofReal M ∧
      HasWeakLineDerivOn μ ⊤ f g v := by
  have hs : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ mem_compl_singleton_iff.2 (by positivity)⟩
  refine hX.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le hp
    ((Lp.memLp f).locallyIntegrable hp.le) v M.toNNReal (hs.frequently (hM.mono fun n hn ↦ ?_))
  have hfun : (fun x ↦ (1 / ((n : ℝ) + 1))⁻¹ • (f (x + (1 / ((n : ℝ) + 1)) • v) - f x)) =
      ((n : ℝ) + 1) • fun x ↦ f (x + (1 / ((n : ℝ) + 1)) • v) - f x := by
    ext x
    rw [one_div, inv_inv, Pi.smul_apply]
  rw [hfun, eLpNorm_const_smul, ← Measure.enorm_translateLp_sub, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hn

end TauCeti
