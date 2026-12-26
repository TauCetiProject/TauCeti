/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.VectorMeasure
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# The derivative of a function of bounded variation as a vector measure

Let `Ω` be an open set of a finite-dimensional real inner product space `E` and let `u : E → ℝ`
be locally integrable on `Ω` with finite total variation `|Du|(Ω)`. The distributional
derivative of `u` is then an `E`-valued measure `Du` on (the subspace) `Ω`, the **derivative
measure** `TauCeti.derivativeMeasure μ Ω u`. It is the vector measure

`Du (B) = ∫_B σ_u d|Du|`

with density the polar density `σ_u` (`TauCeti.polarDensity`) against the variation measure
`|Du|` (`TauCeti.variationMeasure`), that is, Mathlib's `MeasureTheory.Measure.withDensityᵥ`.

* Its variation in the sense of vector measures, `MeasureTheory.VectorMeasure.variation`, is the
  variation measure: `|Du| = TauCeti.variationMeasure μ Ω u`
  (`TauCeti.variation_derivativeMeasure`), because `‖σ_u‖ = 1` at `|Du|`-almost every point.
* It represents the distributional derivative: `∫ u div φ dμ = -∫ ⟪φ, dDu⟫` for every test
  vector field `φ` on `Ω` (`TauCeti.integral_divergenceCLM_mul_eq_neg_integral_derivativeMeasure`),
  and componentwise `∫ u ∂_w ψ dμ = -∫ ψ d⟪w, Du⟫` for every test function `ψ` and every vector
  `w`, where the component `⟪w, Du⟫` is the signed measure `B ↦ ⟪w, Du (B)⟫`
  (`TauCeti.integral_lineDeriv_mul_eq_neg_integral_mapRangeL_derivativeMeasure`).
* Conversely, if the distributional derivative of a locally integrable `u` is represented in this
  way by some `E`-valued measure `ν` on `Ω`, then `|Du|(Ω)` is finite
  (`TauCeti.totalVariationOn_ne_top_of_forall_integral_lineDeriv_mul_eq`), and `ν = Du`
  (`TauCeti.eq_derivativeMeasure`): a scalar measure on `Ω` is determined by its integrals of test
  functions (`MeasureTheory.VectorMeasure.ext_of_integral_testFunction_eq`), and a vector measure
  by its components.
* For `u` of locally finite variation on `Ω`, every open `U` contained in a compact subset of `Ω`
  has `|Du|(U) < ∞`, so `Du` on `U` is a finite vector measure. These derivative measures are
  compatible with restriction: transported to `Ω` along the inclusion, `Du` on an open `U ⊆ Ω` is
  `σ_u |Du|` restricted to `U`, with `σ_u` and `|Du|` taken on `Ω`
  (`TauCeti.map_inclusion_derivativeMeasure_eq_withDensityᵥ`), which is the restriction of `Du` on
  `Ω` when `|Du|(Ω) < ∞` (`TauCeti.map_inclusion_derivativeMeasure`).

The sign convention is that of the polar decomposition: for the indicator of `(0, ∞)` on the
line, `∫ χ ψ' = -ψ(0)` makes `Dχ` the Dirac mass at `0`. When `|Du|(Ω) = ∞` the derivative is
not a finite vector measure, and `TauCeti.derivativeMeasure μ Ω u` is `0` by convention
(`TauCeti.derivativeMeasure_eq_zero_of_totalVariationOn_eq_top`).

## Main declarations

* `TauCeti.derivativeMeasure μ Ω u`: the derivative `Du` as an `E`-valued vector measure on `Ω`,
  with `TauCeti.derivativeMeasure_apply`.
* `TauCeti.variation_derivativeMeasure`: the variation of `Du` is `|Du|`.
* `TauCeti.integral_derivativeMeasure`: integration against `Du` through a bilinear pairing `B`
  is `∫ B (f x) (σ_u x) d|Du|`.
* `TauCeti.integral_divergenceCLM_mul_eq_neg_integral_derivativeMeasure` and
  `TauCeti.integral_lineDeriv_mul_eq_neg_integral_mapRangeL_derivativeMeasure`: `Du` represents
  the distributional derivative of `u`.
* `TauCeti.totalVariationOn_ne_top_of_forall_integral_lineDeriv_mul_eq` and
  `TauCeti.eq_derivativeMeasure`: a vector measure representing the derivative forces finite
  variation, and is `Du`.
* `TauCeti.map_inclusion_derivativeMeasure` and
  `TauCeti.derivativeMeasure_apply_eq_image_inclusion`: for an open `U ⊆ Ω` and `|Du|(Ω) < ∞`,
  `Du` on `U` is the restriction of `Du` on `Ω`.
* `TauCeti.map_inclusion_derivativeMeasure_eq_withDensityᵥ`: for `u` of locally finite variation
  on `Ω` and an open `U ⊆ Ω`, `Du` on `U` is `σ_u |Du|` restricted to `U`, with `σ_u` and `|Du|`
  taken on `Ω`.
* `TauCeti.derivativeMeasure_congr_ae` and `TauCeti.derivativeMeasure_const_sub`: `Du` only
  depends on `u` almost everywhere on `Ω`, and, against an additive Haar measure, `D(c - u) = -Du`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §6.1 (the representation of the derivative
  of a BV function by a Radon measure and a density of norm one).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.1, Definition 3.1 (`Du` as a finite vector measure) and Proposition 3.6 (finite
  variation is equivalent to it).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace TestFunction Set Filter ContinuousLinearMap LineDeriv
open scoped ENNReal Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

/-- The **derivative measure** `Du` of `u` on the open set `Ω`: the `E`-valued vector measure
`B ↦ ∫_B σ_u d|Du|` on `Ω`, with density the polar density `σ_u` against the variation measure
`|Du|`. For `u` locally integrable on `Ω` with `|Du|(Ω) < ∞` it represents the distributional
derivative of `u` (`TauCeti.integral_divergenceCLM_mul_eq_neg_integral_derivativeMeasure`), and its
variation is `|Du|` (`TauCeti.variation_derivativeMeasure`). If `|Du|(Ω) = ∞` it is `0` by
convention. -/
def derivativeMeasure (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : VectorMeasure Ω E :=
  (variationMeasure μ Ω u).withDensityᵥ (polarDensity μ Ω u)

/-- The derivative measure is the vector measure with density `σ_u` against `|Du|`. -/
theorem derivativeMeasure_def :
    derivativeMeasure μ Ω u = (variationMeasure μ Ω u).withDensityᵥ (polarDensity μ Ω u) :=
  (rfl)

/-- **Locality of the derivative measure.** If `u = v` almost everywhere on `Ω`, then
`Du = Dv` on `Ω`. -/
theorem derivativeMeasure_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    derivativeMeasure μ Ω u = derivativeMeasure μ Ω v := by
  rw [derivativeMeasure_def, derivativeMeasure_def, ← variationMeasure_congr_ae h]
  exact WithDensityᵥEq.congr_ae (polarDensity_congr_ae h)

/-- Against an additive Haar measure, `D(c - u) = -Du`. -/
@[simp]
theorem derivativeMeasure_const_sub [μ.IsAddHaarMeasure] (c : ℝ) :
    derivativeMeasure μ Ω (fun x => c - u x) = -derivativeMeasure μ Ω u := by
  rw [derivativeMeasure_def, derivativeMeasure_def, variationMeasure_const_sub (μ := μ),
    ← withDensityᵥ_neg]
  exact WithDensityᵥEq.congr_ae (polarDensity_const_sub c)

section Finite

variable (hu : LocallyIntegrableOn u Ω μ) (hfin : totalVariationOn μ Ω u ≠ ∞)
include hfin

/-- The value of the derivative measure on a measurable set `B ⊆ Ω` is `∫_B σ_u d|Du|`. -/
theorem derivativeMeasure_apply {s : Set Ω} (hs : MeasurableSet s) :
    derivativeMeasure μ Ω u s = ∫ x in s, polarDensity μ Ω u x ∂variationMeasure μ Ω u :=
  withDensityᵥ_apply (integrable_polarDensity hfin) hs

/-- **The variation of `Du` is `|Du|`.** For `u` of finite total variation on `Ω`, the variation
of the vector measure `Du` is the variation measure `|Du|`. -/
theorem variation_derivativeMeasure :
    (derivativeMeasure μ Ω u).variation = variationMeasure μ Ω u := by
  rw [derivativeMeasure_def, Measure.variation_withDensityᵥ (integrable_polarDensity hfin)]
  by_cases hu : LocallyIntegrableOn u Ω μ
  · exact withDensity_enorm_polarDensity hu (forall_isCompact_exists_totalVariationOn_ne_top hfin)
  · rw [variationMeasure_eq_zero_of_not fun h => hu h.1, withDensity_zero_left]

/-- **Integration against `Du`.** For `u` of finite total variation on `Ω`, a function `f` on `Ω`
integrable against `|Du|` and a continuous bilinear pairing `B`,
`∫ f dDu = ∫ B (f x) (σ_u x) d|Du|`. -/
theorem integral_derivativeMeasure {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G) {f : Ω → F}
    (hf : Integrable f (variationMeasure μ Ω u)) :
    ∫ᵛ x, f x ∂[B; derivativeMeasure μ Ω u] =
      ∫ x, B (f x) (polarDensity μ Ω u x) ∂variationMeasure μ Ω u := by
  refine VectorMeasure.integral_withDensityᵥ B (integrable_polarDensity hfin) ?_
  rwa [VectorMeasure.Integrable, ← derivativeMeasure_def, variation_derivativeMeasure hfin]

include hu

/-- **`Du` represents the derivative of `u`.** For `u` locally integrable on `Ω` with finite
total variation, `∫ u div φ dμ = -∫ ⟪φ, dDu⟫` for every test vector field `φ` on `Ω`. -/
theorem integral_divergenceCLM_mul_eq_neg_integral_derivativeMeasure (φ : 𝓓(Ω, E)) :
    ∫ x, divergenceCLM φ x * u x ∂μ = -∫ᵛ x, φ x ∂[innerSL ℝ; derivativeMeasure μ Ω u] := by
  have := isFiniteMeasure_variationMeasure hfin
  rw [integral_derivativeMeasure hfin _ φ.integrable_subtype,
    integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu
      (forall_isCompact_exists_totalVariationOn_ne_top hfin)]
  exact congrArg Neg.neg
    (integral_congr_ae (ae_of_all _ fun x => (innerSL_apply_apply ℝ _ _).symm))

/-- **The components of `Du`.** For `u` locally integrable on `Ω` with finite total variation,
every test function `ψ` on `Ω` and every vector `w`, `∫ u ∂_w ψ dμ = -∫ ψ d⟪w, Du⟫`, where the
component `⟪w, Du⟫` is the signed measure `B ↦ ⟪w, Du (B)⟫`. -/
theorem integral_lineDeriv_mul_eq_neg_integral_mapRangeL_derivativeMeasure (ψ : 𝓓(Ω, ℝ))
    (w : E) :
    ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w * u x ∂μ =
      -∫ᵛ x, ψ x ∂[mul ℝ ℝ; VectorMeasure.mapRangeL (innerSL ℝ w) (derivativeMeasure μ Ω u)] := by
  have := isFiniteMeasure_variationMeasure hfin
  have hψ : Integrable (fun x : Ω => ψ x) (variationMeasure μ Ω u) := ψ.integrable_subtype
  have hψ' : (derivativeMeasure μ Ω u).Integrable fun x : Ω => ψ x := by
    rwa [VectorMeasure.Integrable, variation_derivativeMeasure hfin]
  have hψσ : Integrable (fun x : Ω => ψ x • polarDensity μ Ω u x) (variationMeasure μ Ω u) :=
    hψ.smul_of_top_left <|
      memLp_top_of_bound measurable_polarDensity.aestronglyMeasurable 1 ae_norm_polarDensity_le_one
  -- The integral against the component `⟪w, Du⟫` is the component of the `E`-valued integral.
  rw [← VectorMeasure.map_integral_comp_eq_integral_mapRangeL _ hψ' (.id ℝ ℝ) (innerSL ℝ w)
      (innerSL ℝ w) (B := lsmul ℝ ℝ) fun a y => by simp]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  rw [integral_derivativeMeasure hfin _ hψ,
    integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu
      (forall_isCompact_exists_totalVariationOn_ne_top hfin),
    innerSL_apply_apply]
  simp only [lsmul_apply]
  rw [← integral_inner hψσ]
  simp [inner_smul_right]

end Finite

/-- **A derivative represented by a vector measure has finite variation.** If `u` is locally
integrable on `Ω` and the components of an `E`-valued measure `ν` on `Ω` satisfy
`∫ u ∂_w ψ dμ = -∫ ψ d⟪w, ν⟫` for every test function `ψ` on `Ω` and every vector `w`, then
`|Du|(Ω) < ∞`. -/
theorem totalVariationOn_ne_top_of_forall_integral_lineDeriv_mul_eq
    (hu : LocallyIntegrableOn u Ω μ) {ν : VectorMeasure Ω E}
    (h : ∀ (ψ : 𝓓(Ω, ℝ)) (w : E), ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w * u x ∂μ =
      -∫ᵛ x, ψ x ∂[mul ℝ ℝ; VectorMeasure.mapRangeL (innerSL ℝ w) ν]) :
    totalVariationOn μ Ω u ≠ ∞ := by
  let b := stdOrthonormalBasis ℝ E
  set C : ℝ := ∑ i, (VectorMeasure.mapRangeL (innerSL ℝ (b i)) ν).variation.real univ
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    (totalVariationOn_le_iff.2 fun φ hφ => ENNReal.ofReal_le_ofReal ?_)
  -- Along an orthonormal basis `(bᵢ)`, `|Du|(Ω) ≤ ∑ᵢ |⟪bᵢ, ν⟫|(Ω)`. The components
  -- `ψᵢ = ⟪bᵢ, φ⟫` of an admissible field `φ` are test functions bounded by `1`.
  set ψ : _ → 𝓓(Ω, ℝ) := fun i => postcompCLM (innerSL ℝ (b i)) φ
  have hψ (i) (x : E) : ‖ψ i x‖ ≤ 1 := by
    simp only [ψ, postcompCLM_apply]
    exact (norm_inner_le_norm _ _).trans (by simpa [b.orthonormal.1 i] using hφ x)
  have hdiv (x : E) : divergenceCLM φ x = ∑ i, lineDeriv ℝ (ψ i : E → ℝ) x (b i) := by
    simp [divergenceCLM_apply_eq_sum b.toBasis, ψ, postcompCLM_apply, b.repr_apply_apply,
      Function.comp_def]
  simp_rw [hdiv, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => ((∂_{b i} (ψ i)).integrable_smul hu).congr
    (ae_of_all _ fun x => by simp only [TestFunction.lineDerivOp_apply, smul_eq_mul])]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun x : Ω => hψ i x)).trans ?_
  rw [one_mul]
  exact mul_le_of_le_one_left measureReal_nonneg (opNorm_mul_le ℝ ℝ)

/-- **Uniqueness of the derivative measure.** For `u` locally integrable on `Ω`, `Du` is the only
`E`-valued measure `ν` on `Ω` whose components satisfy
`∫ u ∂_w ψ dμ = -∫ ψ d⟪w, ν⟫` for every test function `ψ` on `Ω` and every vector `w`. -/
theorem eq_derivativeMeasure (hu : LocallyIntegrableOn u Ω μ) {ν : VectorMeasure Ω E}
    (h : ∀ (ψ : 𝓓(Ω, ℝ)) (w : E), ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w * u x ∂μ =
      -∫ᵛ x, ψ x ∂[mul ℝ ℝ; VectorMeasure.mapRangeL (innerSL ℝ w) ν]) :
    ν = derivativeMeasure μ Ω u := by
  have hfin := totalVariationOn_ne_top_of_forall_integral_lineDeriv_mul_eq hu h
  -- The components of `ν` and `Du` are scalar measures with the same integrals of test functions.
  have hw (w : E) : VectorMeasure.mapRangeL (innerSL ℝ w) ν =
      VectorMeasure.mapRangeL (innerSL ℝ w) (derivativeMeasure μ Ω u) :=
    VectorMeasure.ext_of_integral_testFunction_eq (𝕜 := ℝ) fun ψ => by
      simpa using (h ψ w).symm.trans
        (integral_lineDeriv_mul_eq_neg_integral_mapRangeL_derivativeMeasure hu hfin ψ w)
  ext s -
  refine ext_inner_left ℝ (E := E) fun w => ?_
  simpa [VectorMeasure.mapRangeL_apply] using congr($(hw w) s)

/-- When `|Du|(Ω) = ∞` the derivative measure is `0` by convention. -/
theorem derivativeMeasure_eq_zero_of_totalVariationOn_eq_top (h : totalVariationOn μ Ω u = ∞) :
    derivativeMeasure μ Ω u = 0 := by
  rw [derivativeMeasure_def]
  by_cases hloc : LocallyIntegrableOn u Ω μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞
  · -- The density has norm one almost everywhere against a measure of infinite mass.
    refine withDensityᵥ_of_not_integrable fun hσ => ?_
    have hmass : ∫⁻ x, ‖polarDensity μ Ω u x‖ₑ ∂variationMeasure μ Ω u =
        variationMeasure μ Ω u univ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
        withDensity_enorm_polarDensity hloc.1 hloc.2]
    have := hσ.2
    rw [HasFiniteIntegral, hmass, variationMeasure_univ hloc.1 hloc.2, h] at this
    exact lt_irrefl _ this
  · rw [variationMeasure_eq_zero_of_not hloc]
    ext s hs
    simp [withDensityᵥ_apply (integrable_zero_measure) hs]

/-! ### Restriction to an open subset -/

section Restriction

variable {U : Opens E} (hu : LocallyIntegrableOn u Ω μ)
include hu

/-- **The derivative measure on an open subset, for locally finite variation.** Let `u` be locally
integrable on `Ω` with locally finite variation there, and let `U ⊆ Ω` be open. The image of `Du`
on `U` under the inclusion `U → Ω` is the vector measure with density `σ_u`, the polar density on
`Ω`, against the restriction of `|Du|` on `Ω` to `U`. When `U` is contained in a compact subset of
`Ω`, `|Du|(U)` is finite (`TauCeti.totalVariationOn_ne_top_of_subset_of_isCompact`), so that `Du`
on `U` represents the derivative of `u` on `U`. -/
theorem map_inclusion_derivativeMeasure_eq_withDensityᵥ
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (hU : U ≤ Ω) :
    (derivativeMeasure μ U u).map (inclusion (SetLike.coe_subset_coe.2 hU)) =
      ((variationMeasure μ Ω u).restrict ((↑) ⁻¹' (U : Set E))).withDensityᵥ
        (polarDensity μ Ω u) := by
  rw [derivativeMeasure_def,
    ← WithDensityᵥEq.congr_ae (polarDensity_comp_inclusion_ae_eq hu hfin hU),
    (Opens.isOpenEmbedding_of_le hU).measurableEmbedding.map_withDensityᵥ_comp,
    map_inclusion_variationMeasure hu hfin hU]

variable (hfin : totalVariationOn μ Ω u ≠ ∞)
include hfin

/-- **Restriction of the derivative measure.** For `u` locally integrable on `Ω` with
`|Du|(Ω) < ∞` and an open `U ⊆ Ω`, the derivative measure `Du` on `U`, transported to `Ω` along
the inclusion `U → Ω`, is the restriction to `U` of the derivative measure on `Ω`. -/
theorem map_inclusion_derivativeMeasure (hU : U ≤ Ω) :
    (derivativeMeasure μ U u).map (inclusion (SetLike.coe_subset_coe.2 hU)) =
      (derivativeMeasure μ Ω u).restrict ((↑) ⁻¹' (U : Set E)) := by
  have hU' : MeasurableSet (((↑) : Ω → E) ⁻¹' (U : Set E)) :=
    measurable_subtypeVal U.isOpen.measurableSet
  rw [map_inclusion_derivativeMeasure_eq_withDensityᵥ hu
      (forall_isCompact_exists_totalVariationOn_ne_top hfin) hU,
    derivativeMeasure_def, restrict_withDensityᵥ (integrable_polarDensity hfin) hU']

/-- For `u` locally integrable on `Ω` with `|Du|(Ω) < ∞` and an open `U ⊆ Ω`, the derivative
measure of `u` on `U` gives every set `s ⊆ U` the value that the derivative measure on `Ω` gives
`s`. -/
theorem derivativeMeasure_apply_eq_image_inclusion (hU : U ≤ Ω) (s : Set U) :
    derivativeMeasure μ U u s =
      derivativeMeasure μ Ω u (inclusion (SetLike.coe_subset_coe.2 hU) '' s) := by
  have hemb := (Opens.isOpenEmbedding_of_le hU).measurableEmbedding
  -- Both sides vanish on a non-measurable set, whose image is not measurable either.
  by_cases hs : MeasurableSet s
  swap
  · rw [VectorMeasure.not_measurable _ hs,
      VectorMeasure.not_measurable _ (mt hemb.measurableSet_image.1 hs)]
  have hs' := hemb.measurableSet_image.2 hs
  have hU' : MeasurableSet (((↑) : Ω → E) ⁻¹' (U : Set E)) :=
    measurable_subtypeVal U.isOpen.measurableSet
  have h := congr($(map_inclusion_derivativeMeasure hu hfin hU)
    (inclusion (SetLike.coe_subset_coe.2 hU) '' s))
  rwa [VectorMeasure.map_apply _ hemb.measurable hs', hemb.injective.preimage_image,
    VectorMeasure.restrict_apply _ hU' hs', inter_eq_left.2 ?_] at h
  rintro - ⟨x, -, rfl⟩
  exact x.property

end Restriction

end TauCeti
