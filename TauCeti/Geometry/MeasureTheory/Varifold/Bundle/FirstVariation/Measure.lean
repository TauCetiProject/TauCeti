/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.CompactlySupportedSection
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.Topology.Algebra.Support

/-!
# The total variation measure of the first variation on a Riemannian manifold

Let `M` be a Hausdorff, second-countable Riemannian manifold without boundary and `V` a `k`-varifold
on `M`, a measure finite on compact sets on the Grassmann bundle of `TM`. It has **locally bounded
first variation** (`TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation`) when for each compact
`K` there is `C` with `|δV(X)| ≤ C` for every `C¹` field `X` supported in `K` with `|X| ≤ 1`. The
**total first variation** of a set `U` is `sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}`
(`TauCeti.grassmannBundle.firstVariationMass`).

For such a `V` the first variation is integration against a Radon measure `‖δV‖`
(`TauCeti.grassmannBundle.firstVariationMeasure`) with a measurable vector field `η` of norm one
(`TauCeti.grassmannBundle.firstVariationVector`),

`δV(X) = ∫ ⟪η, X⟫ d‖δV‖`

for every compactly supported `C¹` field `X`
(`TauCeti.grassmannBundle.firstVariation_eq_integral_inner`), and `‖δV‖(U)` is the total first
variation of `U` for `U` open (`TauCeti.grassmannBundle.firstVariationMeasure_apply`). The pair
`(‖δV‖, η)` is unique
(`TauCeti.grassmannBundle.firstVariationMeasure_eq_and_ae_eq_firstVariationVector`), and `V` is
stationary exactly when `‖δV‖ = 0` (`TauCeti.grassmannBundle.firstVariationMeasure_eq_zero_iff`).

Measurability of vector fields is that of sections of the tangent bundle,
`TauCeti.AEStronglyMeasurableSection`: the coordinates in each bundle chart are measurable.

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

/-! ### Locally bounded first variation and the total first variation -/

section Bounded

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- A varifold `V` on a Riemannian manifold has **locally bounded first variation** when for each
compact `K` there is `C` with `|δV(X)| ≤ C` for every `C¹` vector field `X` supported in `K` with
`|X| ≤ 1` (Simon, *Lectures on Geometric Measure Theory*, 39.3). -/
def HasLocallyBoundedFirstVariation (V : Measure (G k)) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
      tsupport (α := E) X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation I V X| ≤ C

/-- Unfolding lemma for `TauCeti.grassmannBundle.HasLocallyBoundedFirstVariation`. -/
theorem hasLocallyBoundedFirstVariation_def (V : Measure (G k)) :
    HasLocallyBoundedFirstVariation I V ↔
      ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
          tsupport (α := E) X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation I V X| ≤ C :=
  (Iff.rfl)

/-- The **total first variation** `sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` of a set `U`, in `[0, ∞]`. On
open sets it is the total variation measure of the first variation when `V` has locally bounded
first variation (`TauCeti.grassmannBundle.firstVariationMeasure_apply`). -/
def firstVariationMass (V : Measure (G k)) (U : Set M) : ℝ≥0∞ :=
  ⨆ (X : (x : M) → TangentSpace I x)
    (_ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (_ : HasCompactSupport (β := E) X) (_ : tsupport (α := E) X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
      ENNReal.ofReal (firstVariation I V X)

/-- Unfolding lemma for `TauCeti.grassmannBundle.firstVariationMass`. -/
theorem firstVariationMass_def (V : Measure (G k)) (U : Set M) :
    firstVariationMass I V U = ⨆ (X : (x : M) → TangentSpace I x)
      (_ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
      (_ : HasCompactSupport (β := E) X) (_ : tsupport (α := E) X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal (firstVariation I V X) :=
  (rfl)

variable {I} in
/-- The total first variation is monotone in the set. -/
theorem firstVariationMass_mono {V : Measure (G k)} {U U' : Set M} (h : U ⊆ U') :
    firstVariationMass I V U ≤ firstVariationMass I V U' :=
  iSup_mono fun _ ↦ iSup₂_mono fun _ _ ↦ iSup_mono' fun hX ↦ ⟨hX.trans h, le_rfl⟩

variable {I} in
/-- A stationary varifold has locally bounded first variation. -/
theorem IsStationary.hasLocallyBoundedFirstVariation {V : Measure (G k)}
    (h : IsStationary I V) : HasLocallyBoundedFirstVariation I V := fun K hK ↦
  ⟨0, fun X hX hXK _ ↦ by
    rw [(isStationary_iff I V).1 h X hX (hK.of_isClosed_subset (isClosed_tsupport _) hXK),
      abs_zero]⟩

end Bounded

/-! ### The total variation measure and the polar vector field -/

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth manifold is a `C²` manifold. -/
private local instance : IsManifold I 2 M := .of_le (n := ∞) (by simp)

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

private local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

variable [MeasurableSpace M]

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
/-- The **total variation measure** `‖δV‖` of the first variation of a varifold `V` with locally
bounded first variation: the Radon measure with `‖δV‖(U) = sup {δV(X) | X ∈ C¹_c(U), |X| ≤ 1}` for
`U` open (`TauCeti.grassmannBundle.firstVariationMeasure_apply`). It is `0` by convention when `V`
does not have locally bounded first variation. -/
def firstVariationMeasure (V : Measure (G k)) : Measure M :=
  if h : ∃ p : Measure M × ((x : M) → TangentSpace I x), Represents I V p.1 p.2
  then h.choose.1 else 0

open scoped Classical in
/-- The **polar vector field** `η` of the first variation of a varifold `V` with locally bounded
first variation: the measurable field of norm one `‖δV‖`-almost everywhere with
`δV(X) = ∫ ⟪η, X⟫ d‖δV‖` (`TauCeti.grassmannBundle.firstVariation_eq_integral_inner`). It is
determined `‖δV‖`-almost everywhere, and is `0` by convention when `V` does not have locally bounded
first variation. -/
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

/-! ### The Riesz representation of the first variation -/

/-- The `C¹` fields of compact support, as a submodule. -/
local notation "𝒳" =>
  ContMDiffSection.compactlySupported I E (1 : ℕ∞) (fun x : M ↦ TangentSpace I x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] in
/-- The support of a tangent field `X`, read as a map `M → E` as in `HasCompactSupport (β := E) X`,
is the support of its fibre norm. The statements of this file read `X` through the definitional
equality `TangentSpace I x = E`, under which `tsupport (α := E) X` unfolds to the closure of
`{x | X x ≠ 0}`; this is the right-hand side of `tsupport_norm_eq_closure_setOf_ne_zero`. -/
private theorem tsupport_eq_tsupport_norm (X : (x : M) → TangentSpace I x) :
    tsupport (α := E) X = tsupport fun x ↦ ‖X x‖ :=
  (tsupport_norm_eq_closure_setOf_ne_zero X).symm

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] in
/-- The closed support of a `C¹` section of the tangent bundle, read as a map `M → E`, is its
closed support as a section. -/
private theorem tsupport_coe (s : Cₛ^(1 : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport (α := E) s = s.tsupport :=
  (tsupport_eq_tsupport_norm s).trans
    ((tsupport_norm_eq_closure_setOf_ne_zero s).trans s.tsupport_def.symm)

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] in
/-- A compactly supported `C¹` section of the tangent bundle is a `C¹` field of compact support,
read as a map `M → E`. -/
private theorem contMDiff_and_hasCompactSupport (X : 𝒳) :
    ContMDiff I I.tangent 1
        (fun x ↦ (⟨x, (X : (x : M) → TangentSpace I x) x⟩ : TangentBundle I M)) ∧
      HasCompactSupport (β := E) (X : (x : M) → TangentSpace I x) :=
  ⟨(X : Cₛ^(1 : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯).contMDiff, (congrArg IsCompact
    (tsupport_coe _)).mpr (ContMDiffSection.mem_compactlySupported.1 X.property)⟩

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] in
/-- A `C¹` field of compact support, read as a map `M → E`, is a compactly supported `C¹` section
of the tangent bundle. -/
private theorem mk_mem {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    (⟨X, hX⟩ : Cₛ^(1 : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) ∈ 𝒳 :=
  ContMDiffSection.mem_compactlySupported.2 ((congrArg IsCompact (tsupport_coe ⟨X, hX⟩)).mp hXc)

/-- The first variation as a linear functional on the `C¹` fields of compact support. -/
private def firstVariationₗ (V : Measure (G k)) [IsFiniteMeasureOnCompacts V] : 𝒳 →ₗ[ℝ] ℝ where
  toFun X := firstVariation I V X
  map_add' X Y := firstVariation_add I V (contMDiff_and_hasCompactSupport X).1
    (contMDiff_and_hasCompactSupport Y).1 (contMDiff_and_hasCompactSupport X).2
    (contMDiff_and_hasCompactSupport Y).2
  map_smul' c X := firstVariation_const_smul I V c
    ((contMDiff_and_hasCompactSupport X).1.mdifferentiable one_ne_zero)

variable [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [BorelSpace M]

private theorem represents {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) :
    Represents I V (firstVariationMeasure I V) (firstVariationVector I V) := by
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hsup⟩ := exists_apply_eq_integral_inner_contMDiffSection
    (F := E) (E := fun x : M ↦ TangentSpace I x) (n := 1) (T := firstVariationₗ V)
    fun K hK ↦ (hV K hK).imp fun C hC X hXK hX ↦ (le_abs_self _).trans
      (hC X (contMDiff_and_hasCompactSupport X).1 ((tsupport_coe _).trans_subset hXK) hX)
  refine represents_of_exists ⟨(μ, η), hμ, hηm, hη, fun X hX hXc ↦ hrep ⟨⟨X, hX⟩, mk_mem hX hXc⟩,
    fun U hU ↦ (hsup U hU).trans (le_antisymm (iSup_le fun X ↦ iSup₂_le fun hXU hX ↦ ?_)
      (iSup_le fun X ↦ iSup₂_le fun hX hXc ↦ iSup₂_le fun hXU hX1 ↦ ?_))⟩
  · exact le_iSup_of_le (X : (x : M) → TangentSpace I x)
      (le_iSup₂_of_le (contMDiff_and_hasCompactSupport X).1 (contMDiff_and_hasCompactSupport X).2
        (le_iSup₂_of_le ((tsupport_coe _).trans_subset hXU) hX le_rfl))
  · exact le_iSup_of_le ⟨⟨X, hX⟩, mk_mem hX hXc⟩
      (le_iSup₂_of_le ((tsupport_coe ⟨X, hX⟩).symm.trans_subset hXU) hX1 le_rfl)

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

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The first variation of a field of norm at most one supported in `K`, represented by a measure
`μ` with a unit field, is at most `μ K`. -/
private theorem hasLocallyBoundedFirstVariation_of_eq {V : Measure (G k)} {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    {η : (x : M) → TangentSpace I x} (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (h : ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X → firstVariation I V X = ∫ x, ⟪η x, X x⟫ ∂μ) :
    HasLocallyBoundedFirstVariation I V := by
  refine fun K hK ↦ ⟨(μ K).toReal, fun X hX hXK hX1 ↦ ?_⟩
  have := eNorm_integral_inner_le_measure (hη.mono fun _ h ↦ h.le) hX1
    ((tsupport_eq_tsupport_norm X).symm.trans_subset hXK)
  rwa [← h X hX (hK.of_isClosed_subset (isClosed_tsupport _) hXK), Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_le_iff_le_toReal hK.measure_lt_top.ne] at this

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- Without locally bounded first variation, the total variation measure is `0` by convention. -/
@[simp]
theorem firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation
    {V : Measure (G k)} (hV : ¬HasLocallyBoundedFirstVariation I V) :
    firstVariationMeasure I V = 0 := by
  rw [firstVariationMeasure, dite_eq_right]
  rintro ⟨p, hp, -, hη, h, -⟩
  exact hV (hasLocallyBoundedFirstVariation_of_eq hη h)

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- Without locally bounded first variation, the polar vector field is `0` by convention. -/
@[simp]
theorem firstVariationVector_of_not_hasLocallyBoundedFirstVariation
    {V : Measure (G k)} (hV : ¬HasLocallyBoundedFirstVariation I V) :
    firstVariationVector I V = 0 := by
  rw [firstVariationVector, dite_eq_right]
  rintro ⟨p, hp, -, hη, h, -⟩
  exact hV (hasLocallyBoundedFirstVariation_of_eq hη h)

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
    (T := firstVariationₗ V) aestronglyMeasurableSection_firstVariationVector hηm
    ae_norm_firstVariationVector_eq_one hη
    (fun X ↦ firstVariation_eq_integral_inner (hasLocallyBoundedFirstVariation_of_eq hη h)
      (contMDiff_and_hasCompactSupport X).1 (contMDiff_and_hasCompactSupport X).2)
    fun X ↦ h X (contMDiff_and_hasCompactSupport X).1 (contMDiff_and_hasCompactSupport X).2

/-! ### Stationary varifolds -/

/-- **Stationarity is the vanishing of the total variation measure.** A varifold with locally
bounded first variation is stationary if and only if `‖δV‖ = 0`. -/
theorem firstVariationMeasure_eq_zero_iff {V : Measure (G k)} [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation I V) :
    firstVariationMeasure I V = 0 ↔ IsStationary I V := by
  rw [isStationary_iff]
  refine ⟨fun h X hX hXc ↦ by simp [firstVariation_eq_integral_inner hV hX hXc, h], fun h ↦ ?_⟩
  exact (firstVariationMeasure_eq_and_ae_eq_firstVariationVector (μ := 0) (η := 0)
    (.zero ℝ E (TangentSpace I : M → Type _) _) (ae_zero.le trivial)
    fun X hX hXc ↦ by simp [h X hX hXc]).1

/-- A stationary varifold has total variation measure `0`. -/
theorem IsStationary.firstVariationMeasure_eq_zero {V : Measure (G k)}
    [IsFiniteMeasureOnCompacts V] (h : IsStationary I V) : firstVariationMeasure I V = 0 :=
  (firstVariationMeasure_eq_zero_iff h.hasLocallyBoundedFirstVariation).2 h

end TauCeti.grassmannBundle
