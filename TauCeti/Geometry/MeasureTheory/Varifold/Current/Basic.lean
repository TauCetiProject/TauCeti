/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Mass.Support
public import TauCeti.Analysis.Distribution.Rectifiable.Integral
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The mass and tangent-plane measure of a Euclidean current

The mass of a rectifiable current is carried by the nonzero multiplicity of any of its
oriented frame representations. Mapping that mass to pairs of positions and unoriented
frame spans gives a measure on the native Grassmann product over the open domain.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §§27, 38.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal

namespace Distribution

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ}

local notation "G" => Euclidean.grassmannian ℝ E k
local notation "C" => 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- The position and orthogonal projection onto the span of a frame at that position. -/
def frameLift (τ : E → Fin k → E) (x : Ω) : Ω × (E →L[ℝ] E) :=
  (x, (Submodule.span ℝ (range (τ x))).starProjection)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lift pairs the position with the orthogonal projection onto its frame span. -/
@[simp]
theorem frameLift_apply (τ : E → Fin k → E) (x : Ω) :
    frameLift τ x = (x, (Submodule.span ℝ (range (τ x))).starProjection) := by
  unfold frameLift
  rfl

/-- The graph map of the frame span is measurable when the frame field is measurable. -/
theorem measurable_frameLift {τ : E → Fin k → E} (hτ : Measurable τ) :
    Measurable (frameLift (Ω := Ω) τ) :=
  measurable_id.prodMk <|
    (measurable_starProjection_span (fun i ↦ (measurable_pi_apply i).comp hτ)
      (fun _ ↦ rfl)).comp measurable_subtypeVal

/-- The frame measure in the unoriented Grassmannian. It is the graph measure when the frame
spans a `k`-plane almost everywhere (in particular, for an almost everywhere orthonormal frame);
positions with a degenerate span contribute no mass. The pushforward is first taken in the
ambient space of projections,
then pulled back to the Grassmannian. This also defines the zero measure when the Grassmannian
is empty. -/
def frameVarifold (μ : Measure Ω) (τ : E → Fin k → E) : Measure (Ω × G) :=
  (μ.map (frameLift τ)).comap (Prod.map id Subtype.val)

omit [BorelSpace E] in
/-- The frame varifold pulls back the ambient graph measure to the Grassmannian. -/
theorem frameVarifold_def (μ : Measure Ω) (τ : E → Fin k → E) :
    frameVarifold μ τ = (μ.map (frameLift τ)).comap (Prod.map id Subtype.val) := by
  unfold frameVarifold
  rfl

/-- The frame varifold recovers the measure of the graph in the ambient projection space
when the frame is linearly independent almost everywhere. -/
theorem map_prodMap_subtypeVal_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x)) :
    (frameVarifold μ τ).map (Prod.map id Subtype.val) = μ.map (frameLift τ) := by
  rw [frameVarifold, Euclidean.measurableEmbedding_prodMap_id_subtypeVal.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact (mem_ae_map_iff (measurable_frameLift hτ).aemeasurable
    Euclidean.measurableEmbedding_prodMap_id_subtypeVal.measurableSet_range).2 <|
    hτi.mono fun x hx ↦ by
      refine ⟨(x, ⟨(Submodule.span ℝ (range (τ x))).starProjection, ?_⟩), rfl⟩
      exact Euclidean.grassmannian.starProjection_mem (by
        simpa using finrank_span_eq_card hx)

/-- The projection of the frame varifold to positions in the open domain is its given
position measure. -/
theorem map_fst_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x)) :
    (frameVarifold μ τ).map Prod.fst = μ := by
  let e : Ω × G → Ω × (E →L[ℝ] E) := Prod.map id Subtype.val
  -- The inclusion changes only the plane coordinate, so its first projection is unchanged.
  change (frameVarifold μ τ).map (Prod.fst ∘ e) = μ
  rw [← Measure.map_map measurable_fst
      Euclidean.measurableEmbedding_prodMap_id_subtypeVal.measurable,
    map_prodMap_subtypeVal_frameVarifold μ hτ hτi,
    Measure.map_map measurable_fst (measurable_frameLift hτ)]
  -- The frame lift keeps its position coordinate.
  simp only [Function.comp_def, frameLift_apply, Measure.map_id']

/-- The weight on the ambient Euclidean space is the position measure carried by the open
domain. -/
theorem weight_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x)) :
    Euclidean.weight (frameVarifold μ τ) = μ.map ((↑) : Ω → E) := by
  rw [Euclidean.weight_eq_map_map_fst, map_fst_frameVarifold μ hτ hτi]

/-- Local finiteness of the position measure gives local finiteness of the frame varifold
on the Grassmann product. -/
theorem isFiniteMeasureOnCompacts_frameVarifold (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
    {τ : E → Fin k → E} (hτ : Measurable τ) (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x)) :
    IsFiniteMeasureOnCompacts (frameVarifold μ τ) := by
  have : IsFiniteMeasureOnCompacts ((frameVarifold μ τ).map Prod.fst) := by
    rw [map_fst_frameVarifold μ hτ hτi]
    infer_instance
  exact Measure.isFiniteMeasureOnCompacts_of_map _ continuous_fst measurable_fst

/-- The tangent-plane measure of an integer-rectifiable current is independent of the
frame representation under the rectifiability and approximate-tangent hypotheses. -/
theorem frameVarifold_eq_of_frameCurrent_eq {T : C}
    {θ₁ θ₂ : E → ℤ} {τ₁ τ₂ : E → Fin k → E}
    (hθ₁m : Measurable θ₁) (hτ₁ : Measurable τ₁)
    (hS₁ : CountablyRectifiable k {x | θ₁ x ≠ 0})
    (hθ₁ : LocallyIntegrableOn (fun x ↦ (θ₁ x : ℝ)) Ω μHE[k])
    (hτo₁ : ∀ x, θ₁ x ≠ 0 → Orthonormal ℝ (τ₁ x))
    (hc₁ : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ₁ x ≠ 0 →
      DensityZeroOutsideCones k {y | θ₁ y ≠ 0} x (Submodule.span ℝ (range (τ₁ x))))
    (hT₁ : T = frameCurrent (fun x ↦ (θ₁ x : ℝ)) τ₁)
    (hθ₂m : Measurable θ₂) (hτ₂ : Measurable τ₂)
    (hS₂ : CountablyRectifiable k {x | θ₂ x ≠ 0})
    (hθ₂ : LocallyIntegrableOn (fun x ↦ (θ₂ x : ℝ)) Ω μHE[k])
    (hτo₂ : ∀ x, θ₂ x ≠ 0 → Orthonormal ℝ (τ₂ x))
    (hc₂ : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ₂ x ≠ 0 →
      DensityZeroOutsideCones k {y | θ₂ y ≠ 0} x (Submodule.span ℝ (range (τ₂ x))))
    (hT₂ : T = frameCurrent (fun x ↦ (θ₂ x : ℝ)) τ₂) :
    frameVarifold (massMeasure T) τ₁ = frameVarifold (massMeasure T) τ₂ := by
  have hS₁m : MeasurableSet {x | θ₁ x ≠ 0} := hθ₁m (measurableSet_singleton 0).compl
  have hS₂m : MeasurableSet {x | θ₂ x ≠ 0} := hθ₂m (measurableSet_singleton 0).compl
  have hU := hS₁.ae_densityZeroOutsideCones_union Ω.isOpen hS₁m.nullMeasurableSet
    (fun _ ↦ hθ₁.measure_setOf_intCast_ne_zero_inter_ne_top) hS₂ hS₂m.nullMeasurableSet
    (fun _ ↦ hθ₂.measure_setOf_intCast_ne_zero_inter_ne_top)
    (P₁ := fun x ↦ Submodule.span ℝ (range (τ₁ x)))
    (P₂ := fun x ↦ Submodule.span ℝ (range (τ₂ x)))
    (fun x hx ↦ by simpa using finrank_span_eq_card (hτo₁ x hx).linearIndependent)
    (fun x hx ↦ by simpa using finrank_span_eq_card (hτo₂ x hx).linearIndependent) hc₁ hc₂
  have hq : QuasiMeasurePreserving ((↑) : Ω → E) (massMeasure T) μHE[k] := by
    rw [hT₁]
    exact quasiMeasurePreserving_massMeasure_frameCurrent hθ₁ hτ₁
      (fun x hx ↦ hτo₁ x (by exact_mod_cast hx))
  have h₁ : ∀ᵐ x : Ω ∂massMeasure T, θ₁ x ≠ 0 := by
    rw [hT₁]
    simpa only [Int.cast_ne_zero] using
      ae_ne_zero_massMeasure_frameCurrent (θ := fun x ↦ (θ₁ x : ℝ))
        (measurable_from_top.comp hθ₁m) hθ₁ hτ₁
        (fun x hx ↦ hτo₁ x (by exact_mod_cast hx))
  have h₂ : ∀ᵐ x : Ω ∂massMeasure T, θ₂ x ≠ 0 := by
    rw [hT₂]
    simpa only [Int.cast_ne_zero] using
      ae_ne_zero_massMeasure_frameCurrent (θ := fun x ↦ (θ₂ x : ℝ))
        (measurable_from_top.comp hθ₂m) hθ₂ hτ₂
        (fun x hx ↦ hτo₂ x (by exact_mod_cast hx))
  have hlift : frameLift (Ω := Ω) τ₁ =ᵐ[massMeasure T] frameLift τ₂ := by
    filter_upwards [hq.ae hU, h₁, h₂] with x hx hx₁ hx₂
    simp only [frameLift_apply]
    rw [(hx x.property).2.2 hx₁ hx₂]
  rw [frameVarifold, frameVarifold, Measure.map_congr hlift]

/-- The unoriented varifold of an integer-rectifiable current on an open Euclidean domain.
Its position measure is the mass of the current, with the plane supplied by an oriented
frame representation. -/
noncomputable def IsIntegerRectifiable.toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    Measure (Ω × G) :=
  frameVarifold (massMeasure T) ((isIntegerRectifiable_iff.mp hT).choose_spec.choose)

/-- The varifold of a locally integral current, obtained by forgetting its orientation. -/
noncomputable def IsLocallyIntegral.toVarifold {T : C} (hT : IsLocallyIntegral T) :
    Measure (Ω × G) :=
  hT.isIntegerRectifiable.toVarifold

/-- Forgetting local integrality gives the same associated varifold. -/
theorem IsLocallyIntegral.toVarifold_def {T : C} (hT : IsLocallyIntegral T) :
    hT.toVarifold = hT.isIntegerRectifiable.toVarifold :=
  (rfl)

/-- Equal integer-rectifiable currents have equal associated varifolds. -/
theorem IsIntegerRectifiable.toVarifold_congr {T S : C}
    (hT : IsIntegerRectifiable T) (hS : IsIntegerRectifiable S) (h : T = S) :
    hT.toVarifold = hS.toVarifold := by
  subst S
  rfl

/-- The associated varifold is given by the graph of the tangent planes in any
integer-rectifiable frame representation of the current. -/
theorem IsIntegerRectifiable.toVarifold_eq_frameVarifold {T : C} (hT : IsIntegerRectifiable T)
    {θ : E → ℤ} {τ : E → Fin k → E} (hθm : Measurable θ) (hτ : Measurable τ)
    (hS : CountablyRectifiable k {x | θ x ≠ 0})
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (hc : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ x ≠ 0 →
      DensityZeroOutsideCones k {y | θ y ≠ 0} x (Submodule.span ℝ (range (τ x))))
    (hTf : T = frameCurrent (fun x ↦ (θ x : ℝ)) τ) :
    hT.toVarifold = frameVarifold (massMeasure T) τ := by
  have hchoice := (isIntegerRectifiable_iff.mp hT).choose_spec.choose_spec
  obtain ⟨hθ'm, hτ', hS', hθ', hτo', hc', hTf'⟩ := hchoice
  exact frameVarifold_eq_of_frameCurrent_eq hθ'm hτ' hS' hθ' hτo' hc' hTf'
    hθm hτ hS hθ hτo hc hTf

/-- The associated varifold is given by the graph of the tangent planes in any
integer-rectifiable frame representation of the current. -/
theorem IsLocallyIntegral.toVarifold_eq_frameVarifold {T : C} (hT : IsLocallyIntegral T)
    {θ : E → ℤ} {τ : E → Fin k → E} (hθm : Measurable θ) (hτ : Measurable τ)
    (hS : CountablyRectifiable k {x | θ x ≠ 0})
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (hc : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ x ≠ 0 →
      DensityZeroOutsideCones k {y | θ y ≠ 0} x (Submodule.span ℝ (range (τ x))))
    (hTf : T = frameCurrent (fun x ↦ (θ x : ℝ)) τ) :
    hT.toVarifold = frameVarifold (massMeasure T) τ := by
  rw [hT.toVarifold_def]
  exact hT.isIntegerRectifiable.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf

/-- The first marginal of the varifold is the current's mass measure on the open domain. -/
theorem IsIntegerRectifiable.map_fst_toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    hT.toVarifold.map Prod.fst = massMeasure T := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf]
  apply map_fst_frameVarifold _ hτ
  rw [hTf]
  exact (ae_orthonormal_massMeasure_frameCurrent (θ := fun x ↦ (θ x : ℝ))
    (measurable_from_top.comp hθm) hθ hτ
    (fun x hx ↦ hτo x (by exact_mod_cast hx))).mono fun _ hx ↦ hx.linearIndependent

/-- The first marginal of a locally integral current's varifold is its mass measure. -/
theorem IsLocallyIntegral.map_fst_toVarifold {T : C} (hT : IsLocallyIntegral T) :
    hT.toVarifold.map Prod.fst = massMeasure T := by
  rw [hT.toVarifold_def, hT.isIntegerRectifiable.map_fst_toVarifold]

/-- The weight of the associated varifold is the ambient mass measure of the current. -/
theorem IsIntegerRectifiable.weight_toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    Euclidean.weight hT.toVarifold = (massMeasure T).map ((↑) : Ω → E) := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf]
  apply weight_frameVarifold _ hτ
  rw [hTf]
  exact (ae_orthonormal_massMeasure_frameCurrent (θ := fun x ↦ (θ x : ℝ))
    (measurable_from_top.comp hθm) hθ hτ
    (fun x hx ↦ hτo x (by exact_mod_cast hx))).mono fun _ hx ↦ hx.linearIndependent

/-- In an integer frame representation the weight is Hausdorff measure with the absolute
multiplicity as its density, restricted to the open domain. -/
theorem IsIntegerRectifiable.weight_toVarifold_eq_withDensity {T : C}
    (hT : IsIntegerRectifiable T) {θ : E → ℤ} {τ : E → Fin k → E}
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (hTf : T = frameCurrent (fun x ↦ (θ x : ℝ)) τ) :
    Euclidean.weight hT.toVarifold =
      (μHE[k].withDensity fun x ↦ ((θ x).natAbs : ℝ≥0∞)).restrict Ω := by
  rw [hT.weight_toVarifold, hTf, massMeasure_frameCurrent_intCast hθ hτ hτo]
  exact map_comap_subtypeVal Ω.isOpen.measurableSet _

/-- The weight of the varifold of a locally integral current is its ambient mass measure. -/
theorem IsLocallyIntegral.weight_toVarifold {T : C} (hT : IsLocallyIntegral T) :
    Euclidean.weight hT.toVarifold = (massMeasure T).map ((↑) : Ω → E) :=
  hT.isIntegerRectifiable.weight_toVarifold

/-- On open sets the varifold's weight equals the local mass of the current. -/
theorem IsIntegerRectifiable.weight_toVarifold_apply {T : C} (hT : IsIntegerRectifiable T)
    {U : Set E} (hU : IsOpen U) :
    Euclidean.weight hT.toVarifold U = localMass T U := by
  rw [hT.weight_toVarifold, Measure.map_apply measurable_subtypeVal hU.measurableSet,
    massMeasure_preimage_coe hT.hasLocallyFiniteMass hU]

/-- The support of the weight is the distributional support of the integer-rectifiable current. -/
theorem IsIntegerRectifiable.support_weight_toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    (Euclidean.weight hT.toVarifold).support = dsupport T := by
  ext x
  refine not_iff_not.mp ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨U, ⟨hxU, hU⟩, hzero⟩ := (nhds_basis_opens x).notMem_measureSupport.1 hx
    exact (notMem_dsupport_iff x).2
      ⟨U, (localMass_eq_zero_iff_isVanishingOn T U).1
        ((hT.weight_toVarifold_apply hU).symm.trans hzero), hU, hxU⟩
  · obtain ⟨U, hvan, hU, hxU⟩ := (notMem_dsupport_iff x).1 hx
    exact Measure.notMem_support_iff_exists.2 ⟨U, hU.mem_nhds hxU,
      (hT.weight_toVarifold_apply hU).trans ((localMass_eq_zero_iff_isVanishingOn T U).2 hvan)⟩

/-- The total weight equals the total mass, including the case of infinite mass. -/
theorem IsIntegerRectifiable.toVarifold_univ {T : C} (hT : IsIntegerRectifiable T) :
    hT.toVarifold univ = mass T := by
  rw [← Euclidean.weight_univ, hT.weight_toVarifold, Measure.map_apply measurable_subtypeVal
      MeasurableSet.univ, preimage_univ,
    massMeasure_univ hT.hasLocallyFiniteMass]

/-- In an integer frame representation the weight has density the absolute multiplicity. -/
theorem IsLocallyIntegral.weight_toVarifold_eq_withDensity {T : C}
    (hT : IsLocallyIntegral T) {θ : E → ℤ} {τ : E → Fin k → E}
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (hTf : T = frameCurrent (fun x ↦ (θ x : ℝ)) τ) :
    Euclidean.weight hT.toVarifold =
      (μHE[k].withDensity fun x ↦ ((θ x).natAbs : ℝ≥0∞)).restrict Ω :=
  hT.isIntegerRectifiable.weight_toVarifold_eq_withDensity hθ hτ hτo hTf

/-- On open sets the varifold's weight equals the local mass of the current. -/
theorem IsLocallyIntegral.weight_toVarifold_apply {T : C} (hT : IsLocallyIntegral T)
    {U : Set E} (hU : IsOpen U) :
    Euclidean.weight hT.toVarifold U = localMass T U :=
  hT.isIntegerRectifiable.weight_toVarifold_apply hU

/-- The support of the weight is the distributional support of the locally integral current. -/
theorem IsLocallyIntegral.support_weight_toVarifold {T : C} (hT : IsLocallyIntegral T) :
    (Euclidean.weight hT.toVarifold).support = dsupport T :=
  hT.isIntegerRectifiable.support_weight_toVarifold

/-- The total weight equals the total mass, including the case of infinite mass. -/
theorem IsLocallyIntegral.toVarifold_univ {T : C} (hT : IsLocallyIntegral T) :
    hT.toVarifold univ = mass T :=
  hT.isIntegerRectifiable.toVarifold_univ

/-- The varifold of an integer-rectifiable current is finite on compact subsets
of the Grassmann product over the open domain. -/
instance IsIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold {T : C}
    (hT : IsIntegerRectifiable T) : IsFiniteMeasureOnCompacts hT.toVarifold := by
  have : IsFiniteMeasureOnCompacts (hT.toVarifold.map Prod.fst) := by
    rw [hT.map_fst_toVarifold]
    infer_instance
  exact Measure.isFiniteMeasureOnCompacts_of_map _ continuous_fst measurable_fst

/-- The varifold of a locally integral current is finite on compact sets in its open domain. -/
instance IsLocallyIntegral.isFiniteMeasureOnCompacts_toVarifold {T : C}
    (hT : IsLocallyIntegral T) : IsFiniteMeasureOnCompacts hT.toVarifold :=
  hT.isIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold

end Distribution
