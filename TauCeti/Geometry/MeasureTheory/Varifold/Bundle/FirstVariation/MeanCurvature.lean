/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Measure
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.LpSection.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The generalized mean curvature and boundary measure on a Riemannian manifold

Let `M` be a Hausdorff, second-countable Riemannian manifold without boundary and `V` a `k`-varifold
on `M` with locally bounded first variation, with weight `‖V‖`
(`TauCeti.grassmannBundle.weight`). Let `‖δV‖` and `η` be the total variation measure and the polar
vector field of its first variation (`TauCeti.grassmannBundle.firstVariationMeasure`,
`TauCeti.grassmannBundle.firstVariationVector`). The Lebesgue decomposition of `‖δV‖` with respect
to `‖V‖` gives

* the **generalized boundary measure** `σ_V`
  (`TauCeti.grassmannBundle.generalizedBoundaryMeasure`), the part of `‖δV‖` singular to `‖V‖`, on
  which `|η| = 1` almost everywhere;
* the **generalized mean curvature** `H_V = -(D_{‖V‖}‖δV‖) η`
  (`TauCeti.grassmannBundle.generalizedMeanCurvature`), a measurable vector field, `‖V‖`-integrable
  on compact sets;

and the **Riesz decomposition of the first variation**

`δV(X) = -∫ ⟪H_V, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dσ_V`

for compactly supported `C¹` fields `X`
(`TauCeti.grassmannBundle.firstVariation_eq_neg_integral_add_integral`). Moreover
`‖δV‖ = |H_V| ‖V‖ + σ_V` (`TauCeti.grassmannBundle.firstVariationMeasure_eq_withDensity_add`). The
triple `(H_V, σ_V, η)` is determined by the decomposition
(`TauCeti.grassmannBundle.eq_generalizedBoundaryMeasure`,
`TauCeti.grassmannBundle.ae_eq_generalizedMeanCurvature`,
`TauCeti.grassmannBundle.ae_eq_firstVariationVector_of_eq_neg_integral_add_integral`), and `V` is
stationary exactly when `H_V = 0` almost everywhere and `σ_V = 0`
(`TauCeti.grassmannBundle.isStationary_iff_generalizedMeanCurvature_ae_eq_zero`). The mean curvature
is that of the trace convention, `k` times the averaged one.

The Euclidean case, for varifolds on open sets of a Euclidean space, is
`Euclidean.generalizedMeanCurvature` and `Euclidean.generalizedBoundaryMeasure`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 4.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] {k : ℕ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

/-- A smooth manifold is a `C²` manifold. -/
local instance : IsManifold I 2 M := .of_le (n := ∞) (by simp)

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

/-! ### The generalized boundary measure and mean curvature -/

/-- The **generalized boundary measure** `σ_V` of a varifold `V` on a Riemannian manifold: the
singular part of the total variation measure `‖δV‖` with respect to the weight `‖V‖`. The polar
vector field of `δV` has norm one at `σ_V`-almost every point, where it is the generalized outward
co-normal (Simon, *Lectures on Geometric Measure Theory*, 39.4). -/
def generalizedBoundaryMeasure (V : Measure (G k)) : Measure M :=
  (firstVariationMeasure I V).singularPart (weight V)

/-- Unfolding lemma for `TauCeti.grassmannBundle.generalizedBoundaryMeasure`. -/
theorem generalizedBoundaryMeasure_def (V : Measure (G k)) :
    generalizedBoundaryMeasure I V = (firstVariationMeasure I V).singularPart (weight V) :=
  (rfl)

/-- The **generalized mean curvature** `H_V` of a varifold `V` on a Riemannian manifold: the vector
field `-(D_{‖V‖}‖δV‖) η`, where `D_{‖V‖}‖δV‖` is the Radon–Nikodym derivative of the total variation
measure with respect to the weight and `η` is the polar vector field of `δV`. If `V` has locally
bounded first variation, then `δV(X) = -∫ ⟪H_V, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dσ_V`
(`TauCeti.grassmannBundle.firstVariation_eq_neg_integral_add_integral`; Simon, *Lectures on
Geometric Measure Theory*, 39.4). -/
def generalizedMeanCurvature (V : Measure (G k)) : (x : M) → TangentSpace I x := fun x ↦
  -((firstVariationMeasure I V).rnDeriv (weight V) x).toReal • firstVariationVector I V x

/-- Unfolding lemma for `TauCeti.grassmannBundle.generalizedMeanCurvature`. -/
theorem generalizedMeanCurvature_apply (V : Measure (G k)) (x : M) :
    generalizedMeanCurvature I V x =
      -((firstVariationMeasure I V).rnDeriv (weight V) x).toReal • firstVariationVector I V x :=
  (rfl)

/-- The generalized boundary measure is singular to the weight. -/
theorem mutuallySingular_generalizedBoundaryMeasure (V : Measure (G k)) :
    generalizedBoundaryMeasure I V ⟂ₘ weight V :=
  Measure.mutuallySingular_singularPart _ _

/-- The generalized boundary measure is at most the total variation measure: `σ_V ≤ ‖δV‖`. -/
theorem generalizedBoundaryMeasure_le (V : Measure (G k)) :
    generalizedBoundaryMeasure I V ≤ firstVariationMeasure I V :=
  Measure.singularPart_le _ _

/-- The generalized boundary measure is finite on compact sets. -/
instance (V : Measure (G k)) : IsFiniteMeasureOnCompacts (generalizedBoundaryMeasure I V) :=
  isFiniteMeasureOnCompacts_of_le _ (generalizedBoundaryMeasure_le I V)

variable {I}

/-- The polar vector field of `δV` has norm one at `σ_V`-almost every point. -/
theorem ae_norm_firstVariationVector_eq_one_generalizedBoundaryMeasure {V : Measure (G k)} :
    ∀ᵐ x ∂generalizedBoundaryMeasure I V, ‖firstVariationVector I V x‖ = 1 :=
  Measure.absolutelyContinuous_of_le (generalizedBoundaryMeasure_le I V)
    ae_norm_firstVariationVector_eq_one

/-- The polar vector field of `δV` is a measurable section for `σ_V`. -/
theorem aestronglyMeasurableSection_firstVariationVector_generalizedBoundaryMeasure
    {V : Measure (G k)} :
    AEStronglyMeasurableSection ℝ E (generalizedBoundaryMeasure I V) (firstVariationVector I V) :=
  aestronglyMeasurableSection_firstVariationVector.mono_measure (generalizedBoundaryMeasure_le I V)

variable [T2Space M] [SecondCountableTopology M] [BorelSpace M]

include I in
omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [T2Space M] [BorelSpace M] in
/-- A measure finite on compact sets of `M` is `σ`-finite. -/
private theorem sigmaFinite_of_isFiniteMeasureOnCompacts (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  infer_instance

omit [T2Space M] [BorelSpace M] in
/-- **The norm of the generalized mean curvature is the density of `‖δV‖`.** At `‖V‖`-almost every
point, `|H_V| = D_{‖V‖}‖δV‖`. -/
theorem ae_enorm_generalizedMeanCurvature_eq_rnDeriv {V : Measure (G k)} :
    ∀ᵐ x ∂weight V, ‖generalizedMeanCurvature I V x‖ₑ =
      (firstVariationMeasure I V).rnDeriv (weight V) x := by
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (firstVariationMeasure I V)
  filter_upwards [Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv (ν := weight V)
    (η := fun x ↦ ‖firstVariationVector I V x‖)
    (ae_norm_firstVariationVector_eq_one.mono fun x hx ↦ by rw [norm_norm, hx])] with x hx
  rw [← hx, generalizedMeanCurvature_apply, neg_smul, eNorm_neg, eNorm_smul, eNorm_smul,
    eNorm_norm]

/-- **The total variation measure splits as `‖δV‖ = |H_V| ‖V‖ + σ_V`.** -/
theorem firstVariationMeasure_eq_withDensity_add {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] :
    firstVariationMeasure I V = (weight V).withDensity (fun x ↦ ‖generalizedMeanCurvature I V x‖ₑ) +
      generalizedBoundaryMeasure I V := by
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (firstVariationMeasure I V)
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (weight V)
  rw [withDensity_congr_ae ae_enorm_generalizedMeanCurvature_eq_rnDeriv]
  exact (Measure.rnDeriv_add_singularPart _ _).symm

omit [T2Space M] in
/-- The generalized mean curvature is a measurable section of the tangent bundle. -/
theorem aestronglyMeasurableSection_generalizedMeanCurvature {V : Measure (G k)} :
    AEStronglyMeasurableSection ℝ E (weight V) (generalizedMeanCurvature I V) := by
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (firstVariationMeasure I V)
  refine (((aestronglyMeasurableSection_firstVariationVector (V := V)).mono_measure
    (Measure.withDensity_rnDeriv_le _ (weight V))).toReal_smul_of_withDensity
      (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)).neg.congr
      (.of_forall fun x ↦ ?_)
  exact (neg_smul _ _).symm

/-- The generalized mean curvature is integrable for the weight on compact sets. -/
theorem setLIntegral_enorm_generalizedMeanCurvature_lt_top {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] {K : Set M} (hK : IsCompact K) :
    ∫⁻ x in K, ‖generalizedMeanCurvature I V x‖ₑ ∂weight V < ⊤ := by
  rw [← withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt ?_ (hK.measure_lt_top (μ := firstVariationMeasure I V))
  conv_rhs => rw [firstVariationMeasure_eq_withDensity_add]
  exact Measure.le_add_right le_rfl K

/-! ### The Riesz decomposition -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The inner product of a unit field with a compactly supported `C¹` field is integrable. -/
private theorem integrable_inner {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {η X : (x : M) → TangentSpace I x} (hηm : AEStronglyMeasurableSection ℝ E μ η)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) : Integrable (fun x ↦ ⟪η x, X x⟫) μ :=
  integrable_inner_compactlySupportedSections hηm (hη.mono fun _ h ↦ h.le)
    ⟨X, mem_compactlySupportedSections_iff.2 ⟨hX.continuous,
      (congrArg IsCompact (tsupport_eq_tsupport_norm X)).mp hXc⟩⟩

variable [I.Boundaryless]

/-- **The total first variation on open sets.** If `V` has locally bounded first variation, then
`sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1} = ∫_U |H_V| d‖V‖ + σ_V(U)` for every open `U`. -/
theorem firstVariationMass_eq_setLIntegral_add {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) {U : Set M} (hU : IsOpen U) :
    firstVariationMass I V U = ∫⁻ x in U, ‖generalizedMeanCurvature I V x‖ₑ ∂weight V +
      generalizedBoundaryMeasure I V U := by
  rw [← firstVariationMeasure_apply hV hU, firstVariationMeasure_eq_withDensity_add,
    add_apply, withDensity_apply _ hU.measurableSet]

/-- **The Riesz decomposition of the first variation.** If `V` has locally bounded first variation,
then `δV(X) = -∫ ⟪H_V, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dσ_V` for every compactly supported `C¹` vector field `X`
(Simon, *Lectures on Geometric Measure Theory*, 39.4). -/
theorem firstVariation_eq_neg_integral_add_integral {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation I V)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    firstVariation I V X = -∫ x, ⟪generalizedMeanCurvature I V x, X x⟫ ∂weight V +
      ∫ x, ⟪firstVariationVector I V x, X x⟫ ∂generalizedBoundaryMeasure I V := by
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (firstVariationMeasure I V)
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (weight V)
  have hi := integrable_inner aestronglyMeasurableSection_firstVariationVector
    (ae_norm_firstVariationVector_eq_one (I := I) (V := V)) hX hXc
  rw [firstVariation_eq_integral_inner hV hX hXc]
  set μ := weight V
  set ν := firstVariationMeasure I V
  have hdec : ν = μ.withDensity (ν.rnDeriv μ) + generalizedBoundaryMeasure I V :=
    (Measure.rnDeriv_add_singularPart _ _).symm
  rw [hdec] at hi
  rw [hdec, TauCeti.MeasureTheory.integral_withDensity_add
    (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top ν μ) hi, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ν, μ, generalizedMeanCurvature_apply, inner_smul_left]

/-! ### Stationary varifolds -/

/-- A stationary varifold has generalized boundary measure `0`. -/
theorem IsStationary.generalizedBoundaryMeasure_eq_zero {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (h : IsStationary I V) : generalizedBoundaryMeasure I V = 0 := by
  rw [generalizedBoundaryMeasure_def, h.firstVariationMeasure_eq_zero, Measure.singularPart_zero]

/-- A stationary varifold has generalized mean curvature `0` at `‖V‖`-almost every point. -/
theorem IsStationary.generalizedMeanCurvature_ae_eq_zero {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (h : IsStationary I V) :
    ∀ᵐ x ∂weight V, generalizedMeanCurvature I V x = 0 := by
  filter_upwards [Measure.rnDeriv_zero (weight V)] with x hx
  simp [generalizedMeanCurvature_apply, h.firstVariationMeasure_eq_zero, hx]

/-- **Stationarity through the Riesz decomposition.** A varifold with locally bounded first
variation is stationary if and only if `H_V = 0` at `‖V‖`-almost every point and `σ_V = 0`. -/
theorem isStationary_iff_generalizedMeanCurvature_ae_eq_zero {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation I V) :
    IsStationary I V ↔ (∀ᵐ x ∂weight V, generalizedMeanCurvature I V x = 0) ∧
      generalizedBoundaryMeasure I V = 0 := by
  refine ⟨fun h ↦ ⟨h.generalizedMeanCurvature_ae_eq_zero, h.generalizedBoundaryMeasure_eq_zero⟩,
    fun ⟨hH, hσ⟩ ↦ (isStationary_iff I V).2 fun X hX hXc ↦ ?_⟩
  rw [firstVariation_eq_neg_integral_add_integral hV hX hXc, hσ, integral_zero_measure, add_zero,
    integral_eq_zero_of_ae (hH.mono fun x hx ↦ by simp [hx]), neg_zero]

/-! ### Uniqueness of the decomposition -/

section Uniqueness

variable {h' : (x : M) → TangentSpace I x} {σ : Measure M} {η' : (x : M) → TangentSpace I x}

/-- A decomposition `δV(X) = -∫ ⟪h', X⟫ d‖V‖ + ∫ ⟪η', X⟫ dσ` with `σ` concentrated on a `‖V‖`-null
set `Zᶜ` represents `δV` against `|h'| ‖V‖ + σ` by the unit field that is `-h'/|h'|` on `Z` and `η'`
off `Z`. Uniqueness of the Riesz representation identifies the measure with `‖δV‖` and the field
with the polar vector field. -/
private theorem firstVariationMeasure_eq_and_ae_eq_of_eq {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] [IsFiniteMeasureOnCompacts σ]
    {Z : Set M} [DecidablePred (· ∈ Z)] (hσZ : σ Z = 0) (hμZ : weight V Zᶜ = 0)
    (hm : AEStronglyMeasurableSection ℝ E (weight V) h')
    (hi : ∀ K, IsCompact K → ∫⁻ x in K, ‖h' x‖ₑ ∂weight V < ⊤)
    (hηm : AEStronglyMeasurableSection ℝ E σ η') (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          firstVariation I V X = -∫ x, ⟪h' x, X x⟫ ∂weight V + ∫ x, ⟪η' x, X x⟫ ∂σ) :
    firstVariationMeasure I V = (weight V).withDensity (fun x ↦ ‖h' x‖ₑ) + σ ∧
      ∀ᵐ x ∂firstVariationMeasure I V, firstVariationVector I V x =
        Z.piecewise (fun x ↦ -(‖h' x‖⁻¹ • h' x)) η' x := by
  set μ := weight V
  set ζ := Z.piecewise (fun x ↦ -(‖h' x‖⁻¹ • h' x)) η'
  have hζσ : ∀ᵐ x ∂σ, ζ x = η' x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσZ] with x hx
    exact piecewise_eq_of_notMem _ _ _ hx
  have hζμ : ∀ᵐ x ∂μ, ζ x = -(‖h' x‖⁻¹ • h' x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμZ] with x hx
    exact piecewise_eq_of_mem _ _ _ (not_not.1 hx)
  have hf : AEMeasurable (fun x ↦ ‖h' x‖ₑ) μ := by
    simpa using hm.aestronglyMeasurable_norm.eNorm
  have : IsFiniteMeasureOnCompacts (μ.withDensity fun x ↦ ‖h' x‖ₑ) := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    exact hi K hK⟩
  have hζm : AEStronglyMeasurableSection ℝ E (μ.withDensity (fun x ↦ ‖h' x‖ₑ) + σ) ζ :=
    (((hm.smul hm.aestronglyMeasurable_norm.aemeasurable.inv.aestronglyMeasurable).neg.congr
      (hζμ.mono fun x hx ↦ hx.symm)).mono_ac (withDensity_absolutelyContinuous _ _)).add_measure
      (hηm.congr (hζσ.mono fun x hx ↦ hx.symm))
  have hζ1 : ∀ᵐ x ∂(μ.withDensity (fun x ↦ ‖h' x‖ₑ) + σ), ‖ζ x‖ = 1 := by
    rw [ae_add_measure_iff]
    refine ⟨(ae_withDensity_iff' hf).2 ?_, ?_⟩
    · filter_upwards [hζμ] with x hx hx0
      rw [hx, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hx0)]
    · filter_upwards [hζσ, hη1] with x hx hx1
      rw [hx, hx1]
  refine firstVariationMeasure_eq_and_ae_eq_firstVariationVector hζm hζ1 fun X hX hXc ↦ ?_
  rw [h X hX hXc, TauCeti.MeasureTheory.integral_withDensity_add hf
    (ae_of_all _ fun _ ↦ eNorm_lt_top) (integrable_inner hζm hζ1 hX hXc), ← integral_neg]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hζμ] with x hx
    rcases eq_or_ne (h' x) 0 with h0 | h0
    · simp [hx, h0]
    · simp [hx, inner_smul_left, h0]
  · exact integral_congr_ae (hζσ.mono fun x hx ↦ by simp only [hx])

/-- **Uniqueness of the generalized boundary measure.** If
`δV(X) = -∫ ⟪h', X⟫ d‖V‖ + ∫ ⟪η', X⟫ dσ` for every compactly supported `C¹` field `X`, with `h'`
measurable and `‖V‖`-integrable on compact sets, `σ` finite on compact sets and singular to `‖V‖`,
and `η'` measurable of norm one `σ`-almost everywhere, then `σ = σ_V`. -/
theorem eq_generalizedBoundaryMeasure {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    [IsFiniteMeasureOnCompacts σ] (hσ : σ ⟂ₘ weight V)
    (hm : AEStronglyMeasurableSection ℝ E (weight V) h')
    (hi : ∀ K, IsCompact K → ∫⁻ x in K, ‖h' x‖ₑ ∂weight V < ⊤)
    (hηm : AEStronglyMeasurableSection ℝ E σ η') (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          firstVariation I V X = -∫ x, ⟪h' x, X x⟫ ∂weight V + ∫ x, ⟪η' x, X x⟫ ∂σ) :
    σ = generalizedBoundaryMeasure I V := by
  classical
  have hf : AEMeasurable (fun x ↦ ‖h' x‖ₑ) (weight V) := by
    simpa using hm.aestronglyMeasurable_norm.eNorm
  refine Measure.eq_singularPart hf.measurable_mk hσ ?_
  rw [← withDensity_congr_ae hf.ae_eq_mk, add_comm]
  exact (firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet hσ.measure_compl_nullSet hm hi
    hηm hη1 h).1

/-- **Uniqueness of the generalized mean curvature.** Under the hypotheses of
`TauCeti.grassmannBundle.eq_generalizedBoundaryMeasure`, `h' = H_V` at `‖V‖`-almost every point. -/
theorem ae_eq_generalizedMeanCurvature {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    [IsFiniteMeasureOnCompacts σ] (hσ : σ ⟂ₘ weight V)
    (hm : AEStronglyMeasurableSection ℝ E (weight V) h')
    (hi : ∀ K, IsCompact K → ∫⁻ x in K, ‖h' x‖ₑ ∂weight V < ⊤)
    (hηm : AEStronglyMeasurableSection ℝ E σ η') (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          firstVariation I V X = -∫ x, ⟪h' x, X x⟫ ∂weight V + ∫ x, ⟪η' x, X x⟫ ∂σ) :
    ∀ᵐ x ∂weight V, h' x = generalizedMeanCurvature I V x := by
  classical
  obtain ⟨hν, hζ⟩ := firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet
    hσ.measure_compl_nullSet hm hi hηm hη1 h
  have hf : AEMeasurable (fun x ↦ ‖h' x‖ₑ) (weight V) := by
    simpa using hm.aestronglyMeasurable_norm.eNorm
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (firstVariationMeasure I V)
  have := sigmaFinite_of_isFiniteMeasureOnCompacts (I := I) (weight V)
  -- `|h'|` is the density of `‖δV‖`, and the unit field `-h'/|h'|` is `η` where `h' ≠ 0`.
  have : SigmaFinite ((weight V).withDensity fun x ↦ ‖h' x‖ₑ) :=
    Measure.sigmaFinite_of_le _ ((Measure.le_add_right le_rfl).trans_eq hν.symm)
  have hr := (withDensity_eq_iff_of_sigmaFinite_withDensity hf
    (Measure.measurable_rnDeriv _ _).aemeasurable).1
      (Measure.eq_withDensity_rnDeriv₀ hf hσ (hν.trans (add_comm _ _)))
  have hζ' := (ae_withDensity_iff' hf).1
    (Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_right le_rfl) hζ)
  filter_upwards [hr, hζ', measure_eq_zero_iff_ae_notMem.1 hσ.measure_compl_nullSet]
    with x hr hζ hZ
  rw [generalizedMeanCurvature_apply, ← hr, toReal_eNorm]
  rcases eq_or_ne (h' x) 0 with h0 | h0
  · simp [h0]
  · rw [hζ (by simpa using h0), piecewise_eq_of_mem _ _ _ (not_not.1 hZ)]
    simp [smul_smul, h0]

/-- **Uniqueness of the generalized co-normal.** Under the hypotheses of
`TauCeti.grassmannBundle.eq_generalizedBoundaryMeasure`, `η'` is the polar vector field of `δV` at
`σ`-almost every point. -/
theorem ae_eq_firstVariationVector_of_eq_neg_integral_add_integral {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] [IsFiniteMeasureOnCompacts σ] (hσ : σ ⟂ₘ weight V)
    (hm : AEStronglyMeasurableSection ℝ E (weight V) h')
    (hi : ∀ K, IsCompact K → ∫⁻ x in K, ‖h' x‖ₑ ∂weight V < ⊤)
    (hηm : AEStronglyMeasurableSection ℝ E σ η') (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          firstVariation I V X = -∫ x, ⟪h' x, X x⟫ ∂weight V + ∫ x, ⟪η' x, X x⟫ ∂σ) :
    ∀ᵐ x ∂σ, η' x = firstVariationVector I V x := by
  classical
  obtain ⟨hν, hζ⟩ := firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet
    hσ.measure_compl_nullSet hm hi hηm hη1 h
  filter_upwards [Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_left le_rfl) hζ,
    measure_eq_zero_iff_ae_notMem.1 hσ.measure_nullSet] with x hζ hZ
  rw [hζ, piecewise_eq_of_notMem _ _ _ hZ]

end Uniqueness

end TauCeti.grassmannBundle
