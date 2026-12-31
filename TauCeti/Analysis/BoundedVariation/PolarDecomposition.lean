/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.BoundedVariation.VariationMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.BoundedVariation.DerivativeMeasure
import TauCeti.Analysis.Distribution.AELeOfIntegral.Basic
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.CommonDensity

/-!
# The polar decomposition of the derivative of a function of locally bounded variation

Let `Ω` be an open set of a finite-dimensional real inner product space `E` and let `u : E → ℝ` be
locally integrable on `Ω`, with locally finite variation: every compact `K ⊆ Ω` has an open
neighbourhood `U` with `|Du|(U) < ∞`. The distributional derivative `Du` is then a vector-valued
Radon measure on `Ω`, absolutely continuous with respect to its variation measure `|Du|`
(`TauCeti.variationMeasure`) with a density of norm one:

`Du = σ_u |Du|`, that is, `∫ u div φ dμ = -∫ ⟪φ, σ_u⟫ d|Du|` for every `φ ∈ 𝓓(Ω, E)`,

with `‖σ_u‖ = 1` at `|Du|`-almost every point. This is the structure theorem for functions of
locally bounded variation. The **polar density** `σ_u` is `TauCeti.polarDensity`. It is unique
`|Du|`-almost everywhere (`TauCeti.ae_eq_polarDensity`). For the indicator `χ_E` of a set of
locally finite perimeter, the sign convention `Dχ_E = -ν_E |Dχ_E|` makes `-σ_{χ_E}` the
measure-theoretic outer unit normal `ν_E`.

The proof assembles the directional derivatives `∂_{bᵢ} u` along an orthonormal basis, each a
difference of two regular measures (`TauCeti.exists_regular_lineDeriv_ofFun_apply_eq`). With
respect to a common reference measure `ρ`, which also dominates `|Du|`
(`MeasureTheory.Measure.exists_common_density_sub`), their densities form a vector field `g` with
`∫ u div φ dμ = -∫ ⟪φ, g⟫ dρ`. A pairing with a test vector field of norm at most one supported in
`U` is bounded by `|Du|(U)`, so `‖g‖` is at most the density of `|Du|` with respect to `ρ`
(`TauCeti.ae_enorm_le_of_forall_enorm_integral_inner_le`), and `σ_u = g / (d|Du|/dρ)` has norm at
most one. Testing the definition of `|Du|(U)` as a supremum against this representation gives
`|Du|(U) ≤ ∫_U ‖σ_u‖ d|Du|`, hence `‖σ_u‖ = 1` (`TauCeti.ae_eq_one_of_measure_le_setLIntegral`).

## Main declarations

* `TauCeti.polarDensity μ Ω u`: the polar density `σ_u : Ω → E` of `Du` with respect to `|Du|`.
* `TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity`: the representation
  `∫ u div φ dμ = -∫ ⟪φ, σ_u⟫ d|Du|`.
* `TauCeti.integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity`: its directional form
  `∫ ∂_v φ · u dμ = -∫ φ ⟪v, σ_u⟫ d|Du|` for scalar test functions.
* `TauCeti.ae_norm_polarDensity_eq_one`: `‖σ_u‖ = 1` at `|Du|`-almost every point.
* `TauCeti.withDensity_enorm_polarDensity`: hence `|Du|` with density `‖σ_u‖ₑ` is `|Du|`.
* `TauCeti.ae_norm_polarDensity_le_one`: `‖σ_u‖ ≤ 1` at `|Du|`-almost every point, without
  hypotheses on `u`.
* `TauCeti.locallyIntegrable_polarDensity`: `σ_u` is locally integrable with respect to `|Du|`,
  and `TauCeti.integrable_polarDensity`: integrable when `|Du|(Ω) < ∞`.
* `TauCeti.ae_eq_polarDensity`: a locally integrable vector field representing `Du` against `|Du|`
  is `σ_u` almost everywhere.
* `TauCeti.enorm_integral_divergenceCLM_mul_le_lintegral_enorm`: the pairing is bounded by
  `∫ ‖φ‖ d|Du|`.
* `TauCeti.integrable_inner_polarDensity` and `TauCeti.dist_integral_inner_polarDensity_le`:
  continuous compactly supported fields pair integrably with `Du`, with uniform error controlled
  by the variation measure of a common compact support.
* `TauCeti.integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity`: the representation
  extends to every `C¹` vector field `φ` with compact support in `Ω`, with `div φ = tr (Dφ)`.
  Mollification gives test fields converging to `φ` uniformly together with their derivatives
  (`ContDiff.exists_testFunction_dist_le_and_dist_fderiv_le`), and both sides are continuous for
  this convergence (`TauCeti.dist_integral_trace_fderiv_mul_le` and
  `TauCeti.dist_integral_inner_polarDensity_le`).
* `TauCeti.tendsto_setAverage_polarDensity_of_ae_eq`: where `σ_u` agrees `|Du|`-almost everywhere
  with a field `N` continuous at `x` and `|Du|` charges every small closed ball around `x`, its
  averages over `closedBall x r` against `|Du|` tend to `N x`.
* `TauCeti.polarDensity_congr_ae` and `TauCeti.polarDensity_const_sub`: `σ_u` only depends on `u`
  almost everywhere on `Ω`, and `σ_{c - u} = -σ_u` against an additive Haar measure.
* `TauCeti.polarDensity_comp_inclusion_ae_eq` and `TauCeti.setAverage_polarDensity_of_le`: on an
  open `Ω' ⊆ Ω`, the polar density on `Ω'` is the restriction of the one on `Ω`, so averages over
  sets inside `Ω'` do not depend on which of the two domains is used.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §5.1, Theorem 5.1 (the structure theorem for functions of locally bounded variation).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §1.4 (polar decomposition) and §3.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace TestFunction Set Filter LineDeriv
open scoped ENNReal Distributions RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u : E → ℝ}

variable (hu : LocallyIntegrableOn u Ω μ)
  (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
include hu hfin

/-- Existence of a density of norm at most one representing `Du` against `|Du|`. -/
private theorem exists_le_one :
    ∃ σ : Ω → E, Measurable σ ∧ (∀ᵐ x ∂variationMeasure μ Ω u, ‖σ x‖ ≤ 1) ∧
      ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
        -∫ x, ⟪φ x, σ x⟫ ∂variationMeasure μ Ω u := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω u
  let b := stdOrthonormalBasis ℝ E
  choose ν₁ ν₂ h₁ h₂ hν using fun i => exists_regular_lineDeriv_ofFun_apply_eq (μ := μ) hfin (b i)
  -- Densities `f i` of the directional derivatives against a reference measure `ρ` dominating
  -- `|Du|`.
  have (i : _) : IsFiniteMeasureOnCompacts (ν₁ i) := ⟨fun _ hK => (h₁ i).lt_top_of_isCompact hK⟩
  have (i : _) : IsFiniteMeasureOnCompacts (ν₂ i) := ⟨fun _ hK => (h₂ i).lt_top_of_isCompact hK⟩
  obtain ⟨ρ, hρ, hlam, f, hfm, hfK, hf⟩ := lam.exists_common_density_sub ν₁ ν₂
  have hψ (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] (ψ : 𝓓(Ω, ℝ)) :
      Integrable (fun x : Ω => ψ x) ν :=
    ψ.toCompactlySupportedContinuousMap.integrable.congr
      (ae_of_all _ (toCompactlySupportedContinuousMap_apply ψ))
  have hf' (i) (ψ : 𝓓(Ω, ℝ)) := hf i _ (hψ (ν₁ i) ψ) (hψ (ν₂ i) ψ)
  -- The vector field `g` of densities of the directional derivatives.
  set g : Ω → E := fun x => ∑ i, f i x • b i with hg
  have hgm : Measurable g := Finset.measurable_sum _ fun i _ => (hfm i).smul_const _
  have hrep (φ : 𝓓(Ω, E)) : ∫ x, divergenceCLM φ x * u x ∂μ = -∫ x, ⟪φ x, g x⟫ ∂ρ := by
    -- The components of `φ` in the basis `b`.
    set ψ : _ → 𝓓(Ω, ℝ) := fun i => postcompCLM (innerSL ℝ (b i)) φ
    have hφ : φ = ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (ψ i) := by
      ext x
      simp [ψ, b.sum_repr']
    calc ∫ x, divergenceCLM φ x * u x ∂μ
        = Distribution.ofFun Ω u μ ⊤ (divergenceCLM φ) := by
          simp [Distribution.ofFun_apply hu]
      _ = -∑ i, ∂_{b i} (Distribution.ofFun Ω u μ ⊤) (ψ i) := by
          conv_lhs => rw [hφ]
          simp [divergenceCLM_postcompCLM_toSpanSingleton]
      _ = -∑ i, ∫ x, f i x * ψ i x ∂ρ := by simp only [hν, (hf' _ _).2]
      _ = -∫ x, ⟪φ x, g x⟫ ∂ρ := by
          rw [← integral_finsetSum _ fun i _ => (hf' i (ψ i)).1]
          congr 2 with x
          simp [hg, ψ, inner_sum, inner_smul_right, real_inner_comm]
  -- `‖g‖` is bounded by the density `k` of `|Du|` with respect to `ρ`.
  set k := lam.rnDeriv ρ
  have hbound : ∀ᵐ x ∂ρ, ‖g x‖ₑ ≤ k x := by
    refine ae_enorm_le_of_forall_enorm_integral_inner_le
      (locallyIntegrable_iff.2 fun K hK => integrable_finsetSum _ fun i _ =>
        (hfK i K hK).smul_const (b i))
      (Measure.measurable_rnDeriv _ _)
      (fun K hK => ne_top_of_le_ne_top hK.measure_lt_top.ne (Measure.setLIntegral_rnDeriv_le K))
      fun U _ φ hφU hφ => ?_
    rw [Measure.setLIntegral_rnDeriv hlam, ← eNorm_neg, ← hrep]
    exact enorm_integral_divergenceCLM_mul_le_variationMeasure hu hfin φ hφU hφ
  -- Normalize `g` by `k`.
  obtain ⟨σ, hσm, hσ1, hσg⟩ := Measure.exists_norm_le_one_toReal_rnDeriv_smul_eq hgm hbound
  refine ⟨σ, hσm, Filter.Eventually.of_forall hσ1, fun φ => ?_⟩
  rw [hrep, ← integral_toReal_rnDeriv_mul hlam]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hσg] with x hx
  rw [← hx, inner_smul_right, mul_comm]

/-- A density of norm at most one representing `Du` against `|Du|` has norm one almost
everywhere. -/
private theorem ae_norm_eq_one_of_le_one {σ : Ω → E}
    (hσ1 : ∀ᵐ x ∂variationMeasure μ Ω u, ‖σ x‖ ≤ 1)
    (hσ : ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
      -∫ x, ⟪φ x, σ x⟫ ∂variationMeasure μ Ω u) :
    ∀ᵐ x ∂variationMeasure μ Ω u, ‖σ x‖ = 1 := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω u
  -- Testing the supremum defining `|Du|(V)` gives `|Du|(V) ≤ ∫_V ‖σ‖ d|Du|` on open sets.
  have hopen (V : Set Ω) (hV : IsOpen V) : lam V ≤ ∫⁻ x in V, ‖σ x‖ₑ ∂lam := by
    set U : Opens E := ⟨(↑) '' V, Ω.isOpen.isOpenMap_subtypeVal V hV⟩
    have hU : U ≤ Ω := Subtype.coe_image_subset _ _
    have hUV : ((↑) : Ω → E) ⁻¹' (U : Set E) = V := preimage_image_eq V Subtype.val_injective
    rw [← hUV, variationMeasure_preimage_coe hu hfin hU, totalVariationOn_le_iff]
    intro φ hφ
    let φΩ : 𝓓(Ω, E) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
    have hdiv (x : E) : divergenceCLM φ x = divergenceCLM φΩ x := by simp [φΩ]
    simp_rw [hdiv, hσ φΩ]
    refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
    rw [← Real.eNorm_eq_ofReal_abs, ← lintegral_indicator (hUV ▸ hV.measurableSet)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
    by_cases hx : x ∈ ((↑) : Ω → E) ⁻¹' (U : Set E)
    · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hφ x)))
    · have : φΩ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
      simp [this]
  filter_upwards [ae_eq_one_of_measure_le_setLIntegral
    (hσ1.mono fun x hx => by rwa [← ofReal_norm, ENNReal.ofReal_le_one]) hopen] with x hx
  rwa [← ofReal_norm, ENNReal.ofReal_eq_one] at hx

private theorem exists_polarDensity :
    ∃ σ : Ω → E, Measurable σ ∧ (∀ᵐ x ∂variationMeasure μ Ω u, ‖σ x‖ = 1) ∧
      ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
        -∫ x, ⟪φ x, σ x⟫ ∂variationMeasure μ Ω u :=
  let ⟨σ, hσm, hσ1, hσ⟩ := exists_le_one hu hfin
  ⟨σ, hσm, ae_norm_eq_one_of_le_one hu hfin hσ1 hσ, hσ⟩

omit hu hfin

open scoped Classical in
/-- The **polar density** `σ_u` of the derivative of `u` on `Ω` with respect to its variation
measure `|Du|`: if `u` is locally integrable on `Ω` with locally finite variation there, it is a
measurable vector field `σ_u : Ω → E` with `‖σ_u‖ = 1` at `|Du|`-almost every point
(`TauCeti.ae_norm_polarDensity_eq_one`) such that `Du = σ_u |Du|`, that is,
`∫ u div φ dμ = -∫ ⟪φ, σ_u⟫ d|Du|` for every test vector field `φ` on `Ω`
(`TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity`). It is determined
`|Du|`-almost everywhere (`TauCeti.ae_eq_polarDensity`). If no such field exists it is `0` by
convention. -/
def polarDensity (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Ω → E :=
  if h : ∃ σ : Ω → E, Measurable σ ∧ (∀ᵐ x ∂variationMeasure μ Ω u, ‖σ x‖ = 1) ∧
      ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
        -∫ x, ⟪φ x, σ x⟫ ∂variationMeasure μ Ω u then h.choose
  else 0

/-- The polar density is measurable. -/
@[fun_prop]
theorem measurable_polarDensity : Measurable (polarDensity μ Ω u) := by
  unfold polarDensity
  split_ifs with h
  exacts [h.choose_spec.1, measurable_const]

include hu hfin

private theorem polarDensity_spec :
    (∀ᵐ x ∂variationMeasure μ Ω u, ‖polarDensity μ Ω u x‖ = 1) ∧
      ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
        -∫ x, ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  rw [polarDensity, dite_eq_left (exists_polarDensity hu hfin)]
  exact (exists_polarDensity hu hfin).choose_spec.2

/-- **The polar decomposition `Du = σ_u |Du|`.** For `u` locally integrable on `Ω` with locally
finite variation, `∫ u div φ dμ = -∫ ⟪φ, σ_u⟫ d|Du|` for every test vector field `φ` on `Ω`. -/
theorem integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity (φ : 𝓓(Ω, E)) :
    ∫ x, divergenceCLM φ x * u x ∂μ =
      -∫ x, ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u :=
  (polarDensity_spec hu hfin).2 φ

/-- **The directional derivative `⟪v, Du⟫ = ⟪v, σ_u⟫ |Du|`.** For `u` locally integrable on `Ω`
with locally finite variation, `∫ ∂_v φ · u dμ = -∫ φ ⟪v, σ_u⟫ d|Du|` for every scalar test
function `φ` on `Ω` and every vector `v`. -/
theorem integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ =
      -∫ x, φ x * ⟪v, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  -- Test the polar decomposition against the vector field `φ v`, whose divergence is `∂_v φ`.
  have h := integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin
    (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)
  rw [divergenceCLM_postcompCLM_toSpanSingleton] at h
  simpa [lineDerivOp_apply, real_inner_smul_left] using h

/-- The polar density of a function of locally finite variation has norm one at `|Du|`-almost
every point. -/
theorem ae_norm_polarDensity_eq_one :
    ∀ᵐ x ∂variationMeasure μ Ω u, ‖polarDensity μ Ω u x‖ = 1 :=
  (polarDensity_spec hu hfin).1

/-- Against `|Du|`, the density `‖σ_u‖ₑ` of a function of locally finite variation gives back
`|Du|`. -/
theorem withDensity_enorm_polarDensity :
    (variationMeasure μ Ω u).withDensity (fun x => ‖polarDensity μ Ω u x‖ₑ) =
      variationMeasure μ Ω u := by
  conv_rhs => rw [← withDensity_one (μ := variationMeasure μ Ω u)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_norm_polarDensity_eq_one hu hfin] with x hx
  rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]

omit hu hfin in
/-- The polar density has norm at most one at `|Du|`-almost every point. (If `u` is not locally
integrable with locally finite variation, `|Du| = 0`.) -/
theorem ae_norm_polarDensity_le_one :
    ∀ᵐ x ∂variationMeasure μ Ω u, ‖polarDensity μ Ω u x‖ ≤ 1 := by
  by_cases h : LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · exact (ae_norm_polarDensity_eq_one h.1 h.2).mono fun _ hx => hx.le
  · rw [variationMeasure_eq_zero_of_not h]
    simp

omit hu hfin in
/-- The polar density is locally integrable with respect to `|Du|`. (If `u` is not locally
integrable with locally finite variation, `|Du| = 0`.) -/
theorem locallyIntegrable_polarDensity :
    LocallyIntegrable (polarDensity μ Ω u) (variationMeasure μ Ω u) := by
  have := Ω.isOpen.locallyCompactSpace
  exact (memLp_top_of_bound measurable_polarDensity.aestronglyMeasurable 1
    ae_norm_polarDensity_le_one).locallyIntegrable le_top

omit hu hfin in
/-- The polar density of a function of finite total variation on `Ω` is integrable with respect
to `|Du|`. -/
theorem integrable_polarDensity (hfin : totalVariationOn μ Ω u ≠ ∞) :
    Integrable (polarDensity μ Ω u) (variationMeasure μ Ω u) :=
  have := isFiniteMeasure_variationMeasure hfin
  .of_bound measurable_polarDensity.aestronglyMeasurable 1 ae_norm_polarDensity_le_one

/-- **Uniqueness of the polar density.** A locally integrable vector field `σ` on `Ω` with
`∫ u div φ dμ = -∫ ⟪φ, σ⟫ d|Du|` for every test vector field `φ` agrees with `σ_u` at
`|Du|`-almost every point. -/
theorem ae_eq_polarDensity {σ : Ω → E} (hσ : LocallyIntegrable σ (variationMeasure μ Ω u))
    (h : ∀ φ : 𝓓(Ω, E), ∫ x, divergenceCLM φ x * u x ∂μ =
      -∫ x, ⟪φ x, σ x⟫ ∂variationMeasure μ Ω u) :
    σ =ᵐ[variationMeasure μ Ω u] polarDensity μ Ω u := by
  have := Ω.isOpen.locallyCompactSpace
  have hσ' := locallyIntegrable_polarDensity (μ := μ) (Ω := Ω) (u := u)
  have hint {τ : Ω → E} (hτ : LocallyIntegrable τ (variationMeasure μ Ω u)) (φ : 𝓓(Ω, E)) :
      Integrable (fun x : Ω => ⟪φ x, τ x⟫) (variationMeasure μ Ω u) := by
    exact (φ.integrable_bilin_subtype (innerSL ℝ) hτ).congr
      (ae_of_all _ fun x => innerSL_apply_apply ℝ _ _)
  have h0 := ae_enorm_le_of_forall_enorm_integral_inner_le (k := 0) (hσ.sub hσ') measurable_const
    (by simp) fun U _ φ _ _ => by
      simp only [Pi.sub_apply, inner_sub_right]
      rw [integral_sub (hint hσ φ) (hint hσ' φ),
        ← neg_inj.1 ((h φ).symm.trans
          (integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φ))]
      simp
  filter_upwards [h0] with x hx
  simpa [sub_eq_zero] using hx

/-- The pairing of `u` with a test vector field `φ` on `Ω` is bounded by `∫ ‖φ‖ d|Du|`. -/
theorem enorm_integral_divergenceCLM_mul_le_lintegral_enorm (φ : 𝓓(Ω, E)) :
    ‖∫ x, divergenceCLM φ x * u x ∂μ‖ₑ ≤ ∫⁻ x, ‖φ x‖ₑ ∂variationMeasure μ Ω u := by
  rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_norm_polarDensity_eq_one hu hfin] with x hx
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans_eq (by rw [hx, mul_one]))

omit hu hfin

/-- **Locality of the polar density.** If `u = v` almost everywhere on `Ω`, then `σ_u = σ_v` at
`|Du|`-almost every point. -/
theorem polarDensity_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    polarDensity μ Ω u =ᵐ[variationMeasure μ Ω u] polarDensity μ Ω v := by
  by_cases hu : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · by_cases hv : LocallyIntegrableOn v Ω μ ∧
        ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U v ≠ ∞
    · have hσ := locallyIntegrable_polarDensity (μ := μ) (Ω := Ω) (u := v)
      rw [← variationMeasure_congr_ae h] at hσ
      refine (ae_eq_polarDensity hu.1 hu.2 hσ fun φ => ?_).symm
      rw [integral_divergenceCLM_mul_congr_ae h,
        integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hv.1 hv.2,
        variationMeasure_congr_ae h]
    · rw [variationMeasure_congr_ae h, variationMeasure_eq_zero_of_not hv]
      simp [EventuallyEq]
  · rw [variationMeasure_eq_zero_of_not hu]
    simp [EventuallyEq]

include hu hfin in
/-- **Restriction of the polar density to an open subset.** For `u` locally integrable on `Ω`
with locally finite variation and an open `Ω' ⊆ Ω`, the polar density of `Du` on `Ω'` is the
restriction of the polar density on `Ω`: `σ_u^Ω ∘ ι = σ_u^{Ω'}` at `|Du|`-almost every point of
`Ω'`, where `ι : Ω' → Ω` is the inclusion. -/
theorem polarDensity_comp_inclusion_ae_eq {Ω' : Opens E} (h : Ω' ≤ Ω) :
    polarDensity μ Ω u ∘ inclusion (SetLike.coe_subset_coe.2 h) =ᵐ[variationMeasure μ Ω' u]
      polarDensity μ Ω' u := by
  have hemb := (Opens.isOpenEmbedding_of_le h).measurableEmbedding
  have hmap := map_inclusion_variationMeasure hu hfin h
  refine ae_eq_polarDensity (hu.mono_set (SetLike.coe_subset_coe.2 h))
    (fun K hK hKΩ' => hfin K hK (hKΩ'.trans h)) ?_ fun φ => ?_
  · -- The restricted field is measurable and bounded by one almost everywhere.
    have := Ω'.isOpen.locallyCompactSpace
    refine (memLp_top_of_bound (μ := variationMeasure μ Ω' u)
      (measurable_polarDensity.comp hemb.measurable).aestronglyMeasurable 1 ?_).locallyIntegrable
      le_top
    have hbound : ∀ᵐ y ∂(variationMeasure μ Ω' u).map (inclusion (SetLike.coe_subset_coe.2 h)),
        ‖polarDensity μ Ω u y‖ ≤ 1 := by
      rw [hmap]
      exact ae_restrict_of_ae ae_norm_polarDensity_le_one
    exact hemb.ae_map_iff.1 hbound
  · -- Extend `φ` by zero to a test field on `Ω`; the pairing only sees the trace of `Ω'`.
    rw [← divergenceCLM_monoCLM h φ,
      integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin, neg_inj,
      coe_monoCLM_of_le le_rfl h]
    have hint := hemb.integral_map (μ := variationMeasure μ Ω' u)
      fun y : Ω => ⟪φ y, polarDensity μ Ω u y⟫
    rw [hmap, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_] at hint
    · exact hint
    · rw [φ.zero_on_compl hy, Pi.zero_apply, inner_zero_left]

include hu hfin in
/-- **Averages of the polar density on an open subset.** For `u` locally integrable on `Ω` with
locally finite variation, an open `Ω' ⊆ Ω` and a set `t ⊆ Ω'`, the average of the polar density
of `Du` over `t` against `|Du|` is the same whether `Du` is taken on `Ω'` or on `Ω`. -/
theorem setAverage_polarDensity_of_le {Ω' : Opens E} (h : Ω' ≤ Ω) {t : Set E} (htΩ' : t ⊆ Ω') :
    ⨍ y in ((↑) : Ω' → E) ⁻¹' t, polarDensity μ Ω' u y ∂variationMeasure μ Ω' u =
      ⨍ y in ((↑) : Ω → E) ⁻¹' t, polarDensity μ Ω u y ∂variationMeasure μ Ω u := by
  have hemb := (Opens.isOpenEmbedding_of_le h).measurableEmbedding
  -- On the trace of `Ω'`, the variation measure on `Ω` is the image of the one on `Ω'`.
  rw [← average_congr (ae_restrict_of_ae (polarDensity_comp_inclusion_ae_eq hu hfin h)),
    ← Measure.restrict_restrict_of_subset (μ := variationMeasure μ Ω u)
      (preimage_mono htΩ' : ((↑) : Ω → E) ⁻¹' t ⊆ (↑) ⁻¹' (Ω' : Set E)),
    ← map_inclusion_variationMeasure hu hfin h, hemb.restrict_map, average_eq, average_eq]
  congr 1
  · -- The two coercions `Ω' → E` differ only through the inclusion, so the remaining preimages
    -- of `t` agree definitionally; `rw [val_comp_inclusion]` fails on the dependent motive.
    rw [measureReal_def, measureReal_def, hemb.map_apply, preimage_univ]
    rfl
  · exact (hemb.integral_map _).symm

/-- Against an additive Haar measure, the polar density of `c - u` is `-σ_u` at `|Du|`-almost
every point. In particular the polar densities of the indicators of a set and of its complement
are opposite. -/
theorem polarDensity_const_sub [μ.IsAddHaarMeasure] (c : ℝ) :
    polarDensity μ Ω (fun x => c - u x) =ᵐ[variationMeasure μ Ω u] -polarDensity μ Ω u := by
  by_cases hu : LocallyIntegrableOn u Ω μ ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · have hc : LocallyIntegrableOn (fun _ : E => c) Ω μ :=
      (locallyIntegrable_const c).locallyIntegrableOn _
    have hv : LocallyIntegrableOn (fun x => c - u x) Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
        ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x => c - u x) ≠ ∞ :=
      ⟨hc.sub hu.1, fun K hK hKΩ => by simpa only [totalVariationOn_const_sub] using hu.2 K hK hKΩ⟩
    have hσ := (locallyIntegrable_polarDensity (μ := μ) (Ω := Ω) (u := u)).neg
    rw [← variationMeasure_const_sub (u := u) c] at hσ ⊢
    refine (ae_eq_polarDensity hv.1 hv.2 hσ fun φ => ?_).symm
    have hiu : Integrable (fun x => divergenceCLM φ x * u x) μ := by
      simpa using TestFunction.integrable_smul (divergenceCLM φ) hu.1
    have hic : Integrable (fun x => divergenceCLM φ x * c) μ :=
      ((divergenceCLM φ).integrable ((locallyIntegrable_const 1).locallyIntegrableOn _)).mul_const c
    simp_rw [mul_sub]
    rw [integral_sub hic hiu, integral_mul_const, integral_divergenceCLM_eq_zero, zero_mul,
      zero_sub, integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu.1 hu.2,
      variationMeasure_const_sub]
    simp [inner_neg_right, integral_neg]
  · rw [variationMeasure_eq_zero_of_not hu]
    simp [EventuallyEq]

/-- A continuous field compactly supported in the domain pairs integrably with the derivative
of a locally BV function, represented by its polar density against its variation measure. -/
theorem integrable_inner_polarDensity
    {f : E → E} (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    Integrable (fun x : Ω => ⟪f x, polarDensity μ Ω u x⟫) (variationMeasure μ Ω u) := by
  by_cases h : LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  swap
  · rw [variationMeasure_eq_zero_of_not h]
    exact integrable_zero_measure
  obtain ⟨hu, hfin⟩ := h
  let K := ((↑) : Ω → E) ⁻¹' tsupport f
  have hK : IsCompact K :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hc (by simpa using hs)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1 ?_
  · intro x hx
    by_contra hxK
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  · refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      ((hf.comp continuous_subtypeVal).aestronglyMeasurable.inner
        measurable_polarDensity.aestronglyMeasurable) (M := C) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (ae_norm_polarDensity_eq_one hu hfin)] with x hx hσ
    exact (norm_inner_le_norm _ _).trans (by simpa [hσ] using hC x hx)

/-- Uniformly close continuous fields supported in a fixed compact set have close derivative
pairings, with constant the variation measure of that compact set. -/
theorem dist_integral_inner_polarDensity_le
    {f g : E → E} (hf : Continuous f) (hg : Continuous g)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K) {ε : ℝ}
    (hε : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (∫ x : Ω, ⟪f x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u)
      (∫ x : Ω, ⟪g x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u) ≤
      ε * (variationMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K) := by
  by_cases h : LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  swap
  · simp [variationMeasure_eq_zero_of_not h]
  obtain ⟨hu, hfin⟩ := h
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hfK
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport _) hgK
  rw [dist_eq_norm, ← integral_sub
    (integrable_inner_polarDensity hf hfc (hfK.trans hKΩ))
    (integrable_inner_polarDensity hg hgc (hgK.trans hKΩ))]
  simp_rw [← inner_sub_left]
  have hK' : IsCompact (((↑) : Ω → E) ⁻¹' K) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKΩ)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ((↑) : Ω → E) ⁻¹' K) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx (hgK h))])]
  refine norm_setIntegral_le_of_norm_le_const_ae hK'.measure_lt_top ?_
  filter_upwards [ae_restrict_of_ae (ae_norm_polarDensity_eq_one hu hfin)] with x hx
  exact (norm_inner_le_norm (f x - g x) (polarDensity μ Ω u x)).trans
    (by simpa [hx, dist_eq_norm] using hε x)

open Metric in
/-- **Averages of a polar density with a continuous representative.** If the polar density
`σ_u` agrees `|Du|`-almost everywhere with a field `N` continuous at `x ∈ Ω`, and `|Du|` charges
every small closed ball around `x`, then the averages of `σ_u` over `closedBall x r` against `|Du|`
tend to `N x` as `r → 0⁺`. -/
theorem tendsto_setAverage_polarDensity_of_ae_eq {x : E} (hx : x ∈ Ω) {N : E → E}
    (hpol : ∀ᵐ y ∂variationMeasure μ Ω u, polarDensity μ Ω u y = N y)
    (hN : ContinuousAt N x)
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      variationMeasure μ Ω u (((↑) : Ω → E) ⁻¹' closedBall x r) ≠ 0) :
    Tendsto (fun r : ℝ => ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
      polarDensity μ Ω u y ∂variationMeasure μ Ω u) (𝓝[>] 0) (𝓝 (N x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδN⟩ := Metric.continuousAt_iff.1 hN (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hηΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  obtain ⟨ρ₀, hρ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpos
  refine ⟨min δ (min η ρ₀), lt_min hδ (lt_min hη hρ₀), fun ρ hρ hρd => ?_⟩
  rw [mem_Ioi] at hρ
  rw [dist_zero_right, Real.norm_of_nonneg hρ.le, lt_min_iff, lt_min_iff] at hρd
  have hSm : MeasurableSet (((↑) : Ω → E) ⁻¹' closedBall x ρ) :=
    continuous_subtypeVal.measurable measurableSet_closedBall
  -- On `closedBall x ρ`, the polar density lies within `ε / 2` of `N x`.
  have hball : ∀ᵐ y ∂(variationMeasure μ Ω u).restrict (((↑) : Ω → E) ⁻¹' closedBall x ρ),
      polarDensity μ Ω u y ∈ closedBall (N x) (ε / 2) :=
    (ae_restrict_iff' hSm).2 (hpol.mono fun y hy hyS => by
      rw [hy, mem_closedBall]
      exact (hδN ((mem_closedBall.1 (mem_preimage.1 hyS)).trans_lt hρd.1)).le)
  -- The closed ball is compact and lies in `Ω`, so it has finite variation measure. Naming the
  -- regularity instance lets instance search find `IsFiniteMeasureOnCompacts` through it.
  have : (variationMeasure μ Ω u).Regular := inferInstance
  have hfin : variationMeasure μ Ω u (((↑) : Ω → E) ⁻¹' closedBall x ρ) ≠ ∞ :=
    (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' (isCompact_closedBall x ρ)
      (by simpa using (closedBall_subset_closedBall hρd.2.1.le).trans hηΩ)).measure_lt_top.ne
  have hmem := Convex.set_average_mem (convex_closedBall (N x) (ε / 2)) isClosed_closedBall
    (hsub ⟨hρ, hρd.2.2⟩) hfin hball
    (Measure.integrableOn_of_bounded (M := ‖N x‖ + ε / 2) hfin
      measurable_polarDensity.aestronglyMeasurable
      (hball.mono fun y hy => norm_le_of_mem_closedBall hy))
  exact (mem_closedBall.1 hmem).trans_lt (half_lt_self hε)

open Metric in
/-- **Integration by parts against `C¹` vector fields.** For `u` locally integrable on `Ω` with
locally finite variation, the polar decomposition `Du = σ_u |Du|` represents the distributional
derivative against every `C¹` vector field `φ` with compact support in `Ω`:
`∫ u div φ dμ = -∫ ⟪φ, σ_u⟫ d|Du|`, where `div φ = tr (Dφ)`. -/
theorem integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    {φ : E → E} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ =
      -∫ x, ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u := by
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open Ω.isOpen hs
  set K := cthickening δ (tsupport φ)
  have hK : IsCompact K := hc.isCompact.cthickening
  have hφK : tsupport φ ⊆ K := self_subset_cthickening _
  have huK : IntegrableOn u K μ := hu.integrableOn_compact_subset hδΩ hK
  set C := ‖traceCLM ℝ E‖ * ∫ x in K, ‖u x‖ ∂μ +
    (variationMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K)
  -- Compare both sides with those of a test field `ψ` that is `C¹`-close to `φ`.
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  set η := ε / (C + 1)
  have hη : 0 < η := by positivity
  obtain ⟨ψ, hψK, hψ⟩ :=
    hφ.exists_testFunction_dist_le_and_dist_fderiv_le hc.isCompact subset_rfl hδ hδΩ hη
  have hψ1 : ContDiff ℝ 1 (ψ : E → E) := ψ.contDiff.of_le (by simp)
  have hL := dist_integral_trace_fderiv_mul_le huK hφ hψ1 hφK hψK fun x => by
    rw [dist_comm]
    exact (hψ x).2
  have hR := dist_integral_inner_polarDensity_le (μ := μ) (u := u) hψ1.continuous hφ.continuous hK
    hδΩ hψK hφK fun x => (hψ x).1
  have hEq := integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin ψ
  simp only [divergenceCLM_apply] at hEq
  calc _ ≤ dist (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ)
          (∫ x, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) * u x ∂μ) +
        dist (∫ x, ⟪ψ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u)
          (∫ x, ⟪φ x, polarDensity μ Ω u x⟫ ∂variationMeasure μ Ω u) := by
        refine (dist_triangle _
          (∫ x, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) * u x ∂μ) _).trans_eq ?_
        rw [hEq, dist_neg_neg]
    _ ≤ η * C := by
        rw [mul_add, ← mul_assoc, mul_comm η]
        exact add_le_add hL hR
    _ ≤ 0 + ε := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith


end TauCeti
