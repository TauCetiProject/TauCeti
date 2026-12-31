/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Mass
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.ContMDiffSection
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The total variation measure of the first variation on a Riemannian manifold

Let `M` be a Hausdorff, second-countable Riemannian manifold without boundary and `V` a `k`-varifold
on `M`, a measure finite on compact sets on the Grassmann bundle of `TM`, with locally bounded first
variation (`TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation`) and total first variation
`‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` (`TauCeti.grassmannBundle.firstVariationMass`).

For such a `V` the first variation is integration against a Radon measure `‖δV‖`
(`TauCeti.grassmannBundle.firstVariationMeasure`) with a measurable vector field `η` of norm one
(`TauCeti.grassmannBundle.firstVariationVector`),

`δV(X) = ∫ ⟪η, X⟫ d‖δV‖`

for every compactly supported `C¹` field `X`
(`TauCeti.grassmannBundle.firstVariation_eq_integral_inner`), and `‖δV‖(U)` is the total first
variation of `U` for `U` open (`TauCeti.grassmannBundle.firstVariationMeasure_apply`). The pair
`(‖δV‖, η)` is unique, `η` up to equality `‖δV‖`-almost everywhere
(`TauCeti.grassmannBundle.firstVariationMeasure_eq_and_ae_eq_firstVariationVector`), and `V` is
stationary exactly when `‖δV‖ = 0` (`TauCeti.grassmannBundle.firstVariationMeasure_eq_zero_iff`).

For every varifold `V`, and `M` only `C²`, `‖δV‖(U)` is at most the total first variation of `U` for
`U` open (`TauCeti.grassmannBundle.firstVariationMeasure_le_firstVariationMass`),
`spt ‖δV‖ ⊆ spt ‖V‖` (`TauCeti.grassmannBundle.support_firstVariationMeasure_subset`), and
`‖δV‖ ≤ μ` when `μ` is outer regular and `|δV(X)| ≤ ∫ |X| dμ` for every `X`
(`TauCeti.grassmannBundle.firstVariationMeasure_le`); for `μ = Λ ‖V‖` this is
`TauCeti.grassmannBundle.firstVariationMeasure_le_smul`.

For `M` as in the first paragraph and varifolds finite on compact sets, `‖δ(cV)‖ = c ‖δV‖` for
`c ≥ 0` (`TauCeti.grassmannBundle.firstVariationMeasure_smul`), and
`‖δ(V₁ + V₂)‖ ≤ ‖δV₁‖ + ‖δV₂‖` if at least one of `V₁` and `V₂` has locally bounded first variation
(`TauCeti.grassmannBundle.firstVariationMeasure_add_le`).

Measurability of vector fields is that of sections of the tangent bundle,
`TauCeti.AEStronglyMeasurableSection`: the coordinates in each bundle chart are measurable. By
`TauCeti.aestronglyMeasurableSection_iff_aestronglyMeasurable_totalSpaceMk` this is measurability of
the map `x ↦ ⟨x, X x⟩` into the tangent bundle.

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

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] {k : ℕ}

/-! ### The total variation measure and the polar vector field -/

section Definitions

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The measure `μ`, finite on compact sets, and the unit field `η` represent the first variation of
`V`, and `μ` is the total first variation on open sets. -/
private def Represents (V : Measure (G k)) (μ : Measure M) (η : (x : M) → TangentSpace I x) :
    Prop :=
  IsFiniteMeasureOnCompacts μ ∧ AEStronglyMeasurableSection ℝ E μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
    (∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → firstVariation I V X = ∫ x, ⟪η x, X x⟫ ∂μ) ∧
    ∀ U : Set M, IsOpen U → μ U = firstVariationMass I V U

open scoped Classical in
/-- The **total variation measure** `‖δV‖` of the first variation of a varifold `V`. If `M` is
smooth, Hausdorff, second countable and without boundary, with its Borel σ-algebra, and `V` is
finite on compact sets and has locally bounded first variation, it is the Radon measure with
`‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` for `U` open
(`TauCeti.grassmannBundle.firstVariationMeasure_apply`). In general it is `0` by convention when
`δV` is not represented by such a measure and a unit field, in particular when `V` does not have
locally bounded first variation, and only the inequality `≤` holds for `U` open
(`TauCeti.grassmannBundle.firstVariationMeasure_le_firstVariationMass`). -/
def firstVariationMeasure (V : Measure (G k)) : Measure M :=
  if h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  then h.choose.1 else 0

open scoped Classical in
/-- The **polar vector field** `η` of the first variation of a varifold `V`. Under the hypotheses of
`TauCeti.grassmannBundle.firstVariation_eq_integral_inner` (`M` smooth, Hausdorff, second countable
and without boundary, with its Borel σ-algebra, and `V` finite on compact sets with locally bounded
first variation), it is the measurable field of norm one `‖δV‖`-almost everywhere with
`δV(X) = ∫ ⟪η, X⟫ d‖δV‖`, and is determined `‖δV‖`-almost everywhere. In general it is `0` by
convention when `δV` has no such representation, in particular when `V` does not have locally
bounded first variation. -/
def firstVariationVector (V : Measure (G k)) : (x : M) → TangentSpace I x :=
  if h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  then h.choose.2 else 0

variable {I}

private theorem represents_of_exists {V : Measure (G k)}
    (h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2) :
    Represents I V (firstVariationMeasure I V) (firstVariationVector I V) := by
  rw [firstVariationMeasure, firstVariationVector, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec

/-- The total variation measure is finite on compact sets. -/
instance (V : Measure (G k)) : IsFiniteMeasureOnCompacts (firstVariationMeasure I V) := by
  by_cases h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  · exact (represents_of_exists h).1
  · rw [firstVariationMeasure, dite_eq_right h]
    infer_instance

/-- The polar vector field is a measurable section of the tangent bundle. -/
theorem aestronglyMeasurableSection_firstVariationVector {V : Measure (G k)} :
    AEStronglyMeasurableSection ℝ E (firstVariationMeasure I V) (firstVariationVector I V) := by
  by_cases h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  · exact (represents_of_exists h).2.1
  · rw [firstVariationVector, dite_eq_right h]
    exact .zero ℝ E (TangentSpace I : M → Type _) _

/-- The polar vector field has norm one at `‖δV‖`-almost every point. -/
theorem ae_norm_firstVariationVector_eq_one {V : Measure (G k)} :
    ∀ᵐ x ∂firstVariationMeasure I V, ‖firstVariationVector I V x‖ = 1 := by
  by_cases h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  · exact (represents_of_exists h).2.2.1
  · rw [firstVariationMeasure, dite_eq_right h]
    exact ae_zero.le trivial

/-- Without locally bounded first variation, the total variation measure is `0` by convention. -/
@[simp]
theorem firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation
    {V : Measure (G k)} (hV : ¬HasLocallyBoundedFirstVariation I V) :
    firstVariationMeasure I V = 0 := by
  rw [firstVariationMeasure, dite_eq_right]
  rintro ⟨p, hp, -, hη, h, -⟩
  exact hV (hasLocallyBoundedFirstVariation_of_eq_integral_inner (hη.mono fun _ h ↦ h.le) h)

/-- Without locally bounded first variation, the polar vector field is `0` by convention. -/
@[simp]
theorem firstVariationVector_of_not_hasLocallyBoundedFirstVariation
    {V : Measure (G k)} (hV : ¬HasLocallyBoundedFirstVariation I V) :
    firstVariationVector I V = 0 := by
  rw [firstVariationVector, dite_eq_right]
  rintro ⟨p, hp, -, hη, h, -⟩
  exact hV (hasLocallyBoundedFirstVariation_of_eq_integral_inner (hη.mono fun _ h ↦ h.le) h)

/-- **The total variation measure is at most the total first variation.** `‖δV‖(U)` is at most
`sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` for every open `U` and every varifold `V`. The two agree
under the hypotheses of `TauCeti.grassmannBundle.firstVariationMeasure_apply`: `M` is smooth,
Hausdorff, second countable and without boundary, with its Borel σ-algebra, and `V` is finite on
compact sets and has locally bounded first variation. -/
theorem firstVariationMeasure_le_firstVariationMass (V : Measure (G k)) {U : Set M}
    (hU : IsOpen U) : firstVariationMeasure I V U ≤ firstVariationMass I V U := by
  by_cases h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  · exact ((represents_of_exists h).2.2.2.2 U hU).le
  · simp [firstVariationMeasure, dite_eq_right h]

/-- A stationary varifold has total variation measure `0`. -/
theorem IsStationary.firstVariationMeasure_eq_zero {V : Measure (G k)} (h : IsStationary I V) :
    firstVariationMeasure I V = 0 :=
  Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1
    ((firstVariationMeasure_le_firstVariationMass V isOpen_univ).trans_eq
      (h.firstVariationMass_eq_zero univ)))

/-- The zero varifold has total variation measure `0`. -/
@[simp]
theorem firstVariationMeasure_zero : firstVariationMeasure I (0 : Measure (G k)) = 0 :=
  (isStationary_zero I).firstVariationMeasure_eq_zero

/-- **The support of `‖δV‖` lies in the support of the weight**: `spt ‖δV‖ ⊆ spt ‖V‖`. -/
theorem support_firstVariationMeasure_subset [BorelSpace M] {V : Measure (G k)} :
    (firstVariationMeasure I V).support ⊆ (weight V).support :=
  Measure.support_subset_of_isClosed Measure.isClosed_support (mem_ae_iff.2
    (nonpos_iff_eq_zero.1 ((firstVariationMeasure_le_firstVariationMass V
      Measure.isClosed_support.isOpen_compl).trans_eq (firstVariationMass_compl_support_weight V))))

/-- **Domination of the total variation measure.** If `|δV(X)| ≤ ∫ |X| dμ` for every compactly
supported `C¹` vector field `X`, for an outer regular measure `μ`, then `‖δV‖ ≤ μ`. -/
theorem firstVariationMeasure_le {V : Measure (G k)} {μ : Measure M} [μ.OuterRegular]
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → ‖firstVariation I V X‖ₑ ≤ ∫⁻ x, ‖X x‖ₑ ∂μ) :
    firstVariationMeasure I V ≤ μ :=
  Measure.OuterRegular.le_of_isOpen fun _ hU ↦
    (firstVariationMeasure_le_firstVariationMass V hU).trans
      (firstVariationMass_le_measure fun X hX hXc _ ↦ h X hX hXc)

/-- **Domination of `‖δV‖` by the weight.** If the weight is outer regular and
`|δV(X)| ≤ Λ ∫ |X| d‖V‖` for every compactly supported `C¹` vector field `X`, then
`‖δV‖ ≤ Λ ‖V‖`. -/
theorem firstVariationMeasure_le_smul {V : Measure (G k)} [(weight V).OuterRegular] {Λ : ℝ≥0}
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
          ‖firstVariation I V X‖ₑ ≤ Λ * ∫⁻ x, ‖X x‖ₑ ∂weight V) :
    firstVariationMeasure I V ≤ Λ • weight V :=
  firstVariationMeasure_le fun X hX hXc ↦ by
    simpa only [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] using h X hX hXc

end Definitions

/-! ### The Riesz representation of the first variation -/

variable {I} [IsManifold I ∞ M]

/-- A smooth manifold is a `C²` manifold. -/
private local instance : IsManifold I 2 M := .of_le (n := ∞) (by simp)

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

variable [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [BorelSpace M]

private theorem represents {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) :
    Represents I V (firstVariationMeasure I V) (firstVariationVector I V) := by
  -- The Riesz theorem takes the order of differentiability in `ℕ∞`, so read `1` as a cast from it.
  obtain ⟨T, hT⟩ : ∃ T : ContMDiffSection.compactlySupported I E (1 : ℕ∞)
      (fun x : M ↦ TangentSpace I x) →ₗ[ℝ] ℝ, ∀ X, T X = firstVariation I V X :=
    ⟨firstVariationₗ I V, firstVariationₗ_apply I V⟩
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hsup⟩ := exists_apply_eq_integral_inner_contMDiffSection
    (F := E) (E := fun x : M ↦ TangentSpace I x) (n := 1) (T := T)
    fun K hK ↦ ((hasLocallyBoundedFirstVariation_def I V).1 hV K hK).imp fun C hC X hXK hX ↦
      (hT X).trans_le <| (le_abs_self _).trans
      (hC X X.val.contMDiff ((ContMDiffSection.tsupport_coe_tangentSpace _).trans_subset hXK) hX)
  simp only [hT] at hrep hsup
  refine represents_of_exists ⟨(μ, η), hμ, hηm, hη, fun X hX hXc ↦
    hrep ⟨⟨X, hX⟩, (ContMDiffSection.mk_mem_compactlySupported_tangentSpace_iff hX).2 hXc⟩,
    fun U hU ↦ (hsup U hU).trans (le_antisymm (iSup_le fun X ↦ iSup₂_le fun hXU hX ↦ ?_)
      (firstVariationMass_le_iff.2 fun X hX hXc hXU hX1 ↦ ?_))⟩
  · exact ofReal_firstVariation_le_firstVariationMass X.val.contMDiff
      (ContMDiffSection.hasCompactSupport_coe_tangentSpace X.property)
      ((ContMDiffSection.tsupport_coe_tangentSpace _).trans_subset hXU) hX
  · exact le_iSup_of_le
      ⟨⟨X, hX⟩, (ContMDiffSection.mk_mem_compactlySupported_tangentSpace_iff hX).2 hXc⟩
      (le_iSup₂_of_le
        ((ContMDiffSection.tsupport_coe_tangentSpace ⟨X, hX⟩).symm.trans_subset hXU) hX1 le_rfl)

/-- **The Riesz representation of the first variation.** If `V` has locally bounded first variation,
then `δV(X) = ∫ ⟪η, X⟫ d‖δV‖` for every compactly supported `C¹` vector field `X`. -/
theorem firstVariation_eq_integral_inner {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    firstVariation I V X = ∫ x, ⟪firstVariationVector I V x, X x⟫ ∂firstVariationMeasure I V :=
  (represents hV).2.2.2.1 X hX hXc

/-- **The total variation measure on open sets.** If `V` has locally bounded first variation, then
`‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` for every open `U`. -/
theorem firstVariationMeasure_apply {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) {U : Set M} (hU : IsOpen U) :
    firstVariationMeasure I V U = firstVariationMass I V U :=
  (represents hV).2.2.2.2 U hU

/-- **Uniqueness of the Riesz representation of the first variation.** If `μ` is finite on compact
sets, `η` is measurable of norm one `μ`-almost everywhere, and `δV(X) = ∫ ⟪η, X⟫ dμ` for every
compactly supported `C¹` field `X`, then `μ = ‖δV‖` and `η` is the polar vector field of the first
variation almost everywhere. -/
theorem firstVariationMeasure_eq_and_ae_eq_firstVariationVector
    {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {η : (x : M) → TangentSpace I x}
    (hηm : AEStronglyMeasurableSection ℝ E μ η) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → firstVariation I V X = ∫ x, ⟪η x, X x⟫ ∂μ) :
    firstVariationMeasure I V = μ ∧
      ∀ᵐ x ∂firstVariationMeasure I V, firstVariationVector I V x = η x :=
  measure_eq_and_ae_eq_of_apply_eq_integral_inner_contMDiffSection
    (T := firstVariationₗ I V) aestronglyMeasurableSection_firstVariationVector hηm
    ae_norm_firstVariationVector_eq_one hη
    (fun X ↦ (firstVariationₗ_apply I V X).trans <| firstVariation_eq_integral_inner
      (hasLocallyBoundedFirstVariation_of_eq_integral_inner (hη.mono fun _ h ↦ h.le) h)
      X.val.contMDiff (ContMDiffSection.hasCompactSupport_coe_tangentSpace X.property))
    fun X ↦ (firstVariationₗ_apply I V X).trans <|
      h X X.val.contMDiff (ContMDiffSection.hasCompactSupport_coe_tangentSpace X.property)

/-! ### Stationary varifolds -/

/-- **Stationarity is the vanishing of the total variation measure.** A varifold with locally
bounded first variation is stationary if and only if `‖δV‖ = 0`. -/
theorem firstVariationMeasure_eq_zero_iff {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) :
    firstVariationMeasure I V = 0 ↔ IsStationary I V := by
  refine ⟨fun h ↦ (isStationary_iff I V).2 fun X hX hXc ↦ ?_,
    fun h ↦ h.firstVariationMeasure_eq_zero⟩
  simp [firstVariation_eq_integral_inner hV hX hXc, h]

/-! ### Sums and multiples -/

/-- **Subadditivity in the varifold.** `‖δ(V₁ + V₂)‖ ≤ ‖δV₁‖ + ‖δV₂‖` if at least one of `V₁` and
`V₂` has locally bounded first variation. -/
theorem firstVariationMeasure_add_le {V₁ V₂ : Measure (G k)} [IsFiniteMeasureOnCompacts V₁]
    [IsFiniteMeasureOnCompacts V₂]
    (h : HasLocallyBoundedFirstVariation I V₁ ∨ HasLocallyBoundedFirstVariation I V₂) :
    firstVariationMeasure I (V₁ + V₂) ≤
      firstVariationMeasure I V₁ + firstVariationMeasure I V₂ := by
  by_cases hs : HasLocallyBoundedFirstVariation I (V₁ + V₂)
  swap
  · rw [firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation hs]
    exact Measure.zero_le _
  have ⟨h₁, h₂⟩ : HasLocallyBoundedFirstVariation I V₁ ∧ HasLocallyBoundedFirstVariation I V₂ :=
    h.elim (fun h₁ ↦ ⟨h₁, h₁.hasLocallyBoundedFirstVariation_add_iff.1 hs⟩)
      fun h₂ ↦ ⟨h₂.hasLocallyBoundedFirstVariation_add_iff.1 (add_comm V₁ V₂ ▸ hs), h₂⟩
  have : IsFiniteMeasureOnCompacts (firstVariationMeasure I V₁ + firstVariationMeasure I V₂) :=
    isFiniteMeasureOnCompacts_add_iff.2 ⟨inferInstance, inferInstance⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have := Manifold.metrizableSpace I M
  refine Measure.OuterRegular.le_of_isOpen fun U hU ↦ ?_
  rw [add_apply, firstVariationMeasure_apply hs hU, firstVariationMeasure_apply h₁ hU,
    firstVariationMeasure_apply h₂ hU]
  exact firstVariationMass_add_le U

/-- **Homogeneity in the varifold.** `‖δ(cV)‖ = c ‖δV‖` for `c ≥ 0`. -/
@[simp]
theorem firstVariationMeasure_smul (c : ℝ≥0) (V : Measure (G k)) [IsFiniteMeasureOnCompacts V] :
    firstVariationMeasure I (c • V) = c • firstVariationMeasure I V := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hV : HasLocallyBoundedFirstVariation I V
  · have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    have := Manifold.metrizableSpace I M
    refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
    rw [firstVariationMeasure_apply (hV.smul c) hU, smul_apply, firstVariationMeasure_apply hV hU,
      firstVariationMass_smul, ENNReal.smul_def, smul_eq_mul]
  · rw [firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation hV, smul_zero,
      firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation
        ((hasLocallyBoundedFirstVariation_smul_iff hc).not.2 hV)]

end TauCeti.grassmannBundle
