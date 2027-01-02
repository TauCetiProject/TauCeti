/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Measure
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.MeasureTheory.Function.LpSection.Measurable.TotalSpace
import TauCeti.MeasureTheory.Function.LpSection.Measurable.WithDensity
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.MeasureTheory.Integral.LebesgueDecomposition
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Topology.FiberBundle.LocallyCompact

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
  which `|η| = 1` almost everywhere; it is the restriction of `‖δV‖` to a set of zero weight
  (`TauCeti.grassmannBundle.exists_generalizedBoundaryMeasure_eq_restrict`);
* the **generalized mean curvature** `H_V = -(D_{‖V‖}‖δV‖) η`
  (`TauCeti.grassmannBundle.generalizedMeanCurvature`), a measurable vector field, `‖V‖`-integrable
  on compact sets;

and the **Riesz decomposition of the first variation**

`δV(X) = -∫ ⟪H_V, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dσ_V`

for compactly supported `C¹` fields `X`
(`TauCeti.grassmannBundle.firstVariation_eq_neg_integral_add_integral`); the existence statement,
without reference to the definitions, is
`TauCeti.grassmannBundle.exists_firstVariation_eq_neg_integral_add_integral`.
Moreover `‖δV‖ = |H_V| ‖V‖ + σ_V`
(`TauCeti.grassmannBundle.firstVariationMeasure_eq_withDensity_add`). The decomposition
determines the measure `σ_V` (`TauCeti.grassmannBundle.eq_generalizedBoundaryMeasure`), the field
`H_V` up to equality `‖V‖`-almost everywhere
(`TauCeti.grassmannBundle.ae_eq_generalizedMeanCurvature`), and `η` up to equality `σ_V`-almost
everywhere (`TauCeti.grassmannBundle.ae_eq_firstVariationVector_of_eq_neg_integral_add_integral`).
Moreover `V` is stationary exactly when `H_V = 0` almost everywhere and `σ_V = 0`
(in the namespace `TauCeti.grassmannBundle`,
`isStationary_iff_generalizedMeanCurvature_ae_eq_zero_and_generalizedBoundaryMeasure_eq_zero`).
Also `|H_V| ≤ Λ` almost everywhere with `σ_V = 0` exactly when `|δV(X)| ≤ Λ ∫ |X| d‖V‖` for every
`X` (`TauCeti.grassmannBundle.forall_eNorm_firstVariation_le_iff`), and if `|H_V| ≤ Λ` almost
everywhere on an open set `U` with `σ_V(U) = 0`, then `‖δV‖(U) ≤ Λ ‖V‖(U)`
(`TauCeti.grassmannBundle.firstVariationMass_le_mul_weight`).
The mean curvature is that of the trace convention, `k` times the averaged one.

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
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] {k : ℕ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

private local instance [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

/-! ### The generalized boundary measure and mean curvature -/

section Definitions

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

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
measure with respect to the weight and `η` is the polar vector field of `δV`. Under the hypotheses
of `TauCeti.grassmannBundle.firstVariation_eq_neg_integral_add_integral` (`M` smooth, Hausdorff,
second countable and without boundary, with its Borel σ-algebra, and `V` finite on compact sets with
locally bounded first variation), `δV(X) = -∫ ⟪H_V, X⟫ d‖V‖ + ∫ ⟪η, X⟫ dσ_V` for every compactly
supported `C¹` field `X` (Simon, *Lectures on Geometric Measure Theory*, 39.4). -/
def generalizedMeanCurvature (V : Measure (G k)) : (x : M) → TangentSpace I x := fun x ↦
  -((firstVariationMeasure I V).rnDeriv (weight V) x).toReal • firstVariationVector I V x

/-- Unfolding lemma for `TauCeti.grassmannBundle.generalizedMeanCurvature`. -/
theorem generalizedMeanCurvature_apply (V : Measure (G k)) (x : M) :
    generalizedMeanCurvature I V x =
      -((firstVariationMeasure I V).rnDeriv (weight V) x).toReal • firstVariationVector I V x :=
  (rfl)

/-- The generalized boundary measure is singular to the weight. -/
theorem mutuallySingular_generalizedBoundaryMeasure (V : Measure (G k)) :
    generalizedBoundaryMeasure I V ⟂ₘ weight V := by
  rw [generalizedBoundaryMeasure_def]
  exact Measure.mutuallySingular_singularPart _ _

/-- **The generalized boundary.** The generalized boundary measure is the restriction of the total
variation measure to a measurable set `Z` of zero weight: `σ_V = ‖δV‖⌞Z`. -/
theorem exists_generalizedBoundaryMeasure_eq_restrict (V : Measure (G k)) :
    ∃ Z : Set M, MeasurableSet Z ∧ weight V Z = 0 ∧
      generalizedBoundaryMeasure I V = (firstVariationMeasure I V).restrict Z := by
  rw [generalizedBoundaryMeasure_def]
  exact Measure.exists_singularPart_eq_restrict _ _

/-- The generalized boundary measure is at most the total variation measure: `σ_V ≤ ‖δV‖`. -/
theorem generalizedBoundaryMeasure_le (V : Measure (G k)) :
    generalizedBoundaryMeasure I V ≤ firstVariationMeasure I V := by
  rw [generalizedBoundaryMeasure_def]
  exact Measure.singularPart_le _ _

/-- The generalized boundary measure is finite on compact sets. -/
instance (V : Measure (G k)) : IsFiniteMeasureOnCompacts (generalizedBoundaryMeasure I V) :=
  isFiniteMeasureOnCompacts_of_le _ (generalizedBoundaryMeasure_le I V)

variable {I}

/-- Without locally bounded first variation, the generalized boundary measure is `0` by
convention. -/
@[simp]
theorem generalizedBoundaryMeasure_of_not_hasLocallyBoundedFirstVariation {V : Measure (G k)}
    (hV : ¬HasLocallyBoundedFirstVariation I V) : generalizedBoundaryMeasure I V = 0 := by
  rw [generalizedBoundaryMeasure_def,
    firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation hV, Measure.singularPart_zero]

/-- Without locally bounded first variation, the generalized mean curvature is `0` by
convention. -/
@[simp]
theorem generalizedMeanCurvature_of_not_hasLocallyBoundedFirstVariation {V : Measure (G k)}
    (hV : ¬HasLocallyBoundedFirstVariation I V) : generalizedMeanCurvature I V = 0 := by
  ext x
  simp [generalizedMeanCurvature_apply, hV]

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

/-- A stationary varifold has generalized boundary measure `0`. -/
theorem IsStationary.generalizedBoundaryMeasure_eq_zero {V : Measure (G k)}
    (h : IsStationary I V) : generalizedBoundaryMeasure I V = 0 := by
  rw [generalizedBoundaryMeasure_def, h.firstVariationMeasure_eq_zero, Measure.singularPart_zero]

/-- A stationary varifold has generalized mean curvature `0` at `‖V‖`-almost every point. -/
theorem IsStationary.generalizedMeanCurvature_ae_eq_zero {V : Measure (G k)}
    (h : IsStationary I V) :
    ∀ᵐ x ∂weight V, generalizedMeanCurvature I V x = 0 := by
  filter_upwards [Measure.rnDeriv_zero (weight V)] with x hx
  simp [generalizedMeanCurvature_apply, h.firstVariationMeasure_eq_zero, hx]

/-- The generalized mean curvature is a measurable section of the tangent bundle. -/
theorem aestronglyMeasurableSection_generalizedMeanCurvature [OpensMeasurableSpace M]
    {V : Measure (G k)} :
    AEStronglyMeasurableSection ℝ E (weight V) (generalizedMeanCurvature I V) := by
  refine (((aestronglyMeasurableSection_firstVariationVector (V := V)).mono_measure
    (Measure.withDensity_rnDeriv_le _ (weight V))).toReal_smul_of_withDensity
      (Measure.measurable_rnDeriv _ _)).neg.congr (.of_forall fun x ↦ ?_)
  rw [generalizedMeanCurvature_apply, neg_smul]

variable [SecondCountableTopology M]

/-- **The norm of the generalized mean curvature is the density of `‖δV‖`.** At `‖V‖`-almost every
point, `|H_V| = D_{‖V‖}‖δV‖`. -/
theorem ae_eNorm_generalizedMeanCurvature_eq_rnDeriv {V : Measure (G k)} :
    ∀ᵐ x ∂weight V, ‖generalizedMeanCurvature I V x‖ₑ =
      (firstVariationMeasure I V).rnDeriv (weight V) x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  filter_upwards [Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv (ν := weight V)
    (η := fun x ↦ ‖firstVariationVector I V x‖)
    (ae_norm_firstVariationVector_eq_one.mono fun x hx ↦ by rw [norm_norm, hx])] with x hx
  rw [← hx, generalizedMeanCurvature_apply, neg_smul, eNorm_neg, eNorm_smul, eNorm_smul,
    eNorm_norm]

/-- **The total variation measure splits as `‖δV‖ = |H_V| ‖V‖ + σ_V`.** -/
theorem firstVariationMeasure_eq_withDensity_add [T2Space M] [BorelSpace M]
    {V : Measure (G k)} [IsFiniteMeasureOnCompacts V] :
    firstVariationMeasure I V = (weight V).withDensity (fun x ↦ ‖generalizedMeanCurvature I V x‖ₑ) +
      generalizedBoundaryMeasure I V := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rw [withDensity_congr_ae ae_eNorm_generalizedMeanCurvature_eq_rnDeriv,
    generalizedBoundaryMeasure_def, Measure.rnDeriv_add_singularPart]

/-- The generalized mean curvature is integrable for the weight on compact sets. -/
theorem setLIntegral_eNorm_generalizedMeanCurvature_lt_top {V : Measure (G k)} {K : Set M}
    (hK : IsCompact K) : ∫⁻ x in K, ‖generalizedMeanCurvature I V x‖ₑ ∂weight V < ⊤ := by
  rw [lintegral_congr_ae (ae_restrict_of_ae ae_eNorm_generalizedMeanCurvature_eq_rnDeriv)]
  exact Measure.lintegral_rnDeriv_lt_top_of_measure_ne_top _ hK.measure_lt_top.ne

end Definitions

/-! ### The Riesz decomposition -/

variable {I} [IsManifold I ∞ M]

/-- A smooth manifold is a `C²` manifold. -/
private local instance : IsManifold I 2 M := .of_le (n := ∞) (by simp)

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
  [T2Space M] [SecondCountableTopology M] [BorelSpace M]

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
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rw [firstVariation_eq_integral_inner hV hX hXc,
    (aestronglyMeasurableSection_firstVariationVector.integrable_inner
      (ae_norm_firstVariationVector_eq_one.mono fun _ h ↦ h.le) hX.continuous
      (hasCompactSupport_def.1 hXc)).integral_inner_eq_neg_integral_add_integral_singularPart
        (μ := weight V)]
  simp only [generalizedMeanCurvature_apply, generalizedBoundaryMeasure_def]

/-- **Existence of the Riesz decomposition of the first variation.** If `V` has locally bounded
first variation, there are a vector field `H'`, `‖V‖`-integrable on compact sets, a measure `σ`,
finite on compact sets and singular to `‖V‖`, and a vector field `η'` with `|η'| = 1` `σ`-almost
everywhere, such that `δV(X) = -∫ ⟪H', X⟫ d‖V‖ + ∫ ⟪η', X⟫ dσ` for every compactly supported `C¹`
vector field `X`, and `‖δV‖(U) = ∫_U |H'| d‖V‖ + σ(U)` for every open `U`. The fields are measurable
as maps `x ↦ ⟨x, H' x⟩` and `x ↦ ⟨x, η' x⟩` into the tangent bundle.

Any such triple agrees with `TauCeti.grassmannBundle.generalizedMeanCurvature` `‖V‖`-almost
everywhere, with `TauCeti.grassmannBundle.generalizedBoundaryMeasure`, and with
`TauCeti.grassmannBundle.firstVariationVector` `σ`-almost everywhere, by
`TauCeti.grassmannBundle.ae_eq_generalizedMeanCurvature`,
`TauCeti.grassmannBundle.eq_generalizedBoundaryMeasure` and
`TauCeti.grassmannBundle.ae_eq_firstVariationVector_of_eq_neg_integral_add_integral`. -/
theorem exists_firstVariation_eq_neg_integral_add_integral {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation I V) :
    ∃ (H' : (x : M) → TangentSpace I x) (σ : Measure M) (η' : (x : M) → TangentSpace I x),
      IsFiniteMeasureOnCompacts σ ∧ σ ⟂ₘ weight V ∧
      AEStronglyMeasurable (fun x ↦ (⟨x, H' x⟩ : TangentBundle I M)) (weight V) ∧
      AEStronglyMeasurable (fun x ↦ (⟨x, η' x⟩ : TangentBundle I M)) σ ∧
      (∀ᵐ x ∂σ, ‖η' x‖ = 1) ∧
      (∀ K, IsCompact K → ∫⁻ x in K, ‖H' x‖ₑ ∂weight V < ⊤) ∧
      (∀ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
          HasCompactSupport (β := E) X →
            firstVariation I V X = -∫ x, ⟪H' x, X x⟫ ∂weight V + ∫ x, ⟪η' x, X x⟫ ∂σ) ∧
      ∀ U : Set M, IsOpen U → firstVariationMass I V U =
        ∫⁻ x in U, ‖H' x‖ₑ ∂weight V + σ U := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : TopologicalSpace.MetrizableSpace (TotalSpace E (TangentSpace I : M → Type _)) :=
    Manifold.metrizableSpace (I.prod 𝓘(ℝ, E)) _
  exact ⟨generalizedMeanCurvature I V, generalizedBoundaryMeasure I V, firstVariationVector I V,
    inferInstance, mutuallySingular_generalizedBoundaryMeasure I V,
    (aestronglyMeasurableSection_iff_aestronglyMeasurable_totalSpaceMk (𝕜 := ℝ)).1
      aestronglyMeasurableSection_generalizedMeanCurvature,
    (aestronglyMeasurableSection_iff_aestronglyMeasurable_totalSpaceMk (𝕜 := ℝ)).1
      aestronglyMeasurableSection_firstVariationVector_generalizedBoundaryMeasure,
    ae_norm_firstVariationVector_eq_one_generalizedBoundaryMeasure,
    fun _ hK ↦ setLIntegral_eNorm_generalizedMeanCurvature_lt_top hK,
    fun _ hX hXc ↦ firstVariation_eq_neg_integral_add_integral hV hX hXc,
    fun _ hU ↦ firstVariationMass_eq_setLIntegral_add hV hU⟩

/-! ### Stationary varifolds -/

/-- **Stationarity through the Riesz decomposition.** A varifold with locally bounded first
variation is stationary if and only if `H_V = 0` at `‖V‖`-almost every point and `σ_V = 0`. -/
theorem isStationary_iff_generalizedMeanCurvature_ae_eq_zero_and_generalizedBoundaryMeasure_eq_zero
    {V : Measure (G k)} [IsFiniteMeasureOnCompacts V] (hV : HasLocallyBoundedFirstVariation I V) :
    IsStationary I V ↔ (∀ᵐ x ∂weight V, generalizedMeanCurvature I V x = 0) ∧
      generalizedBoundaryMeasure I V = 0 := by
  refine ⟨fun h ↦ ⟨h.generalizedMeanCurvature_ae_eq_zero, h.generalizedBoundaryMeasure_eq_zero⟩,
    fun ⟨hH, hσ⟩ ↦ (isStationary_iff I V).2 fun X hX hXc ↦ ?_⟩
  rw [firstVariation_eq_neg_integral_add_integral hV hX hXc, hσ, integral_zero_measure, add_zero,
    integral_eq_zero_of_ae (hH.mono fun x hx ↦ by simp [hx]), neg_zero]

/-! ### Bounded generalized mean curvature -/

/-- **Bounded mean curvature and no boundary control the first variation on open sets.** Let `V`
have locally bounded first variation and `U` be open. If `|H_V| ≤ Λ` at `‖V‖`-almost every point of
`U` and `σ_V(U) = 0`, then `‖δV‖(U) ≤ Λ ‖V‖(U)`. -/
theorem firstVariationMass_le_mul_weight {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) {U : Set M} (hU : IsOpen U) {Λ : ℝ≥0}
    (hH : ∀ᵐ x ∂weight V, x ∈ U → ‖generalizedMeanCurvature I V x‖ ≤ Λ)
    (hσ : generalizedBoundaryMeasure I V U = 0) :
    firstVariationMass I V U ≤ Λ * weight V U := by
  rw [firstVariationMass_eq_setLIntegral_add hV hU, hσ, add_zero, ← setLIntegral_const]
  exact setLIntegral_mono_ae' hU.measurableSet
    (hH.mono fun x hx hxU ↦ eNorm_le_coe.2 (by exact_mod_cast hx hxU))

/-- **Bounded generalized mean curvature.** Let `V` have locally bounded first variation and
`Λ ≥ 0`. Then `|δV(X)| ≤ Λ ∫ |X| d‖V‖` for every compactly supported `C¹` vector field `X` if and
only if `|H_V| ≤ Λ` at `‖V‖`-almost every point and `σ_V = 0`. -/
theorem forall_eNorm_firstVariation_le_iff {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) (Λ : ℝ≥0) :
    (∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          ‖firstVariation I V X‖ₑ ≤ Λ * ∫⁻ x, ‖X x‖ₑ ∂weight V) ↔
      (∀ᵐ x ∂weight V, ‖generalizedMeanCurvature I V x‖ ≤ Λ) ∧
        generalizedBoundaryMeasure I V = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hH, hσ⟩ X hX hXc ↦ ?_⟩
  · have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    have := Manifold.metrizableSpace I M
    have hle := firstVariationMeasure_le_smul h
    simp only [generalizedMeanCurvature_apply, generalizedBoundaryMeasure_def]
    exact ⟨MeasureTheory.ae_norm_neg_toReal_rnDeriv_smul_le_of_le_smul hle
        (ae_norm_firstVariationVector_eq_one.mono fun _ hx ↦ hx.le),
      Measure.singularPart_eq_zero_of_ac (Measure.absolutelyContinuous_of_le_smul hle)⟩
  · rw [firstVariation_eq_neg_integral_add_integral hV hX hXc, hσ, integral_zero_measure, add_zero,
      eNorm_neg]
    exact eNorm_integral_inner_le_mul_lintegral_eNorm hH X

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
  have hf : AEMeasurable (fun x ↦ ‖h' x‖ₑ) μ := by
    simpa using hm.aestronglyMeasurable_norm.eNorm
  have : IsFiniteMeasureOnCompacts (μ.withDensity fun x ↦ ‖h' x‖ₑ) := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    exact hi K hK⟩
  have hζm : AEStronglyMeasurableSection ℝ E (μ.withDensity (fun x ↦ ‖h' x‖ₑ) + σ) ζ :=
    .add_measure (.mk fun e _ ↦
      ((hm.smul hm.aestronglyMeasurable_norm.aemeasurable.inv.aestronglyMeasurable).neg.congr
        ((ae_piecewise_eq_of_measure_compl_eq_zero hμZ).mono fun x hx ↦ hx.symm)
        |>.aestronglyMeasurable_continuousLinearMapAt e).mono_ac
          ((withDensity_absolutelyContinuous _ _).restrict _))
      (hηm.congr ((ae_piecewise_eq_of_measure_eq_zero hσZ).mono fun x hx ↦ hx.symm))
  have hζ1 := MeasureTheory.ae_norm_piecewise_withDensity_add_eq_one hσZ hμZ hf hη1
  refine firstVariationMeasure_eq_and_ae_eq_firstVariationVector hζm hζ1 fun X hX hXc ↦ ?_
  rw [h X hX hXc, MeasureTheory.integral_inner_piecewise_withDensity_add hσZ hμZ hf
    (hζm.integrable_inner (hζ1.mono fun _ h ↦ h.le) hX.continuous (hasCompactSupport_def.1 hXc))]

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
  rw [generalizedBoundaryMeasure_def]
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
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaFinite ((weight V).withDensity fun x ↦ ‖h' x‖ₑ) :=
    Measure.sigmaFinite_of_le _ ((Measure.le_add_right le_rfl).trans_eq hν.symm)
  simp only [generalizedMeanCurvature_apply]
  exact hσ.ae_eq_neg_toReal_rnDeriv_smul_of_eq_withDensity_add hσ.measure_compl_nullSet
    (by simpa using hm.aestronglyMeasurable_norm.eNorm) hν hζ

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
  exact (Measure.absolutelyContinuous_of_le
    (hν ▸ Measure.le_add_left le_rfl)).ae_eq_of_ae_eq_piecewise hσ.measure_nullSet hζ

end Uniqueness

end TauCeti.grassmannBundle
