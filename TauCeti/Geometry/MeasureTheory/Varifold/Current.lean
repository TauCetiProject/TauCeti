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

/-- The graph measure of a frame field over a position measure, with planes read in the
unoriented Grassmannian. The pushforward is first taken in the ambient space of projections,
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

omit [BorelSpace E] in
/-- The position-plane carrier embeds measurably into the product with the space of
orthogonal projection operators. -/
theorem measurableEmbedding_grassmann_inclusion :
    MeasurableEmbedding (Prod.map id Subtype.val : Ω × G → Ω × (E →L[ℝ] E)) :=
  MeasurableEmbedding.id.prodMap
    (.subtypeVal Euclidean.isCompact_grassmannian.isClosed.measurableSet)

/-- The frame varifold recovers the measure of the graph in the ambient projection space
when the frame is orthonormal almost everywhere. -/
theorem map_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτo : ∀ᵐ x : Ω ∂μ, Orthonormal ℝ (τ x)) :
    (frameVarifold μ τ).map (Prod.map id Subtype.val) = μ.map (frameLift τ) := by
  rw [frameVarifold, measurableEmbedding_grassmann_inclusion.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact (mem_ae_map_iff (measurable_frameLift hτ).aemeasurable
    measurableEmbedding_grassmann_inclusion.measurableSet_range).2 <| hτo.mono fun x hx ↦ by
      refine ⟨(x, ⟨(Submodule.span ℝ (range (τ x))).starProjection, ?_⟩), rfl⟩
      exact Euclidean.grassmannian.starProjection_mem (by
        simpa using finrank_span_eq_card hx.linearIndependent)

/-- The projection of the frame varifold to positions in the open domain is its given
position measure. -/
theorem map_fst_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτo : ∀ᵐ x : Ω ∂μ, Orthonormal ℝ (τ x)) :
    (frameVarifold μ τ).map Prod.fst = μ := by
  let e : Ω × G → Ω × (E →L[ℝ] E) := Prod.map id Subtype.val
  change (frameVarifold μ τ).map (Prod.fst ∘ e) = μ
  rw [← Measure.map_map measurable_fst measurableEmbedding_grassmann_inclusion.measurable,
    map_frameVarifold μ hτ hτo, Measure.map_map measurable_fst (measurable_frameLift hτ)]
  exact Measure.map_id

/-- The weight on the ambient Euclidean space is the position measure carried by the open
domain. -/
theorem weight_frameVarifold (μ : Measure Ω) {τ : E → Fin k → E} (hτ : Measurable τ)
    (hτo : ∀ᵐ x : Ω ∂μ, Orthonormal ℝ (τ x)) :
    Euclidean.weight (frameVarifold μ τ) = μ.map ((↑) : Ω → E) := by
  rw [Euclidean.weight_def]
  change (frameVarifold μ τ).map (((↑) : Ω → E) ∘ Prod.fst) = μ.map ((↑) : Ω → E)
  rw [← Measure.map_map measurable_subtypeVal measurable_fst,
    map_fst_frameVarifold μ hτ hτo]

/-- Local finiteness of the position measure gives local finiteness of the frame varifold
on the Grassmann product. -/
theorem isFiniteMeasureOnCompacts_frameVarifold (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
    {τ : E → Fin k → E} (hτ : Measurable τ) (hτo : ∀ᵐ x : Ω ∂μ, Orthonormal ℝ (τ x)) :
    IsFiniteMeasureOnCompacts (frameVarifold μ τ) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hproj := hK.image continuous_fst
  calc
    frameVarifold μ τ K ≤ frameVarifold μ τ (Prod.fst ⁻¹' (Prod.fst '' K)) :=
      measure_mono (subset_preimage_image _ _)
    _ = μ (Prod.fst '' K) := by
      rw [← Measure.map_apply measurable_fst hproj.measurableSet, map_fst_frameVarifold μ hτ hτo]
    _ < ∞ := hproj.measure_lt_top

/-- The mass measure of an integer-multiplicity frame current has density the natural
absolute multiplicity, pulled back to the open domain. -/
theorem massMeasure_frameCurrent_intCast {θ : E → ℤ} {τ : E → Fin k → E}
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C) =
      (μHE[k].withDensity fun x ↦ ((θ x).natAbs : ℝ≥0∞)).comap ((↑) : Ω → E) := by
  rw [massMeasure_frameCurrent hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx))]
  simp only [Real.eNorm_eq_ofReal_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ENNReal.ofReal_natCast]

/-- The mass of a frame current is concentrated on its nonzero multiplicity. -/
theorem ae_ne_zero_massMeasure_frameCurrent_intCast {θ : E → ℤ} {τ : E → Fin k → E}
    (hθm : Measurable θ) (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    ∀ᵐ x : Ω ∂massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C), θ x ≠ 0 := by
  rw [massMeasure_frameCurrent_intCast hθ hτ hτo, ae_iff]
  have hf : Measurable fun x ↦ ((θ x).natAbs : ℝ≥0∞) :=
    (measurable_of_countable (fun z : ℤ ↦ (z.natAbs : ℝ≥0∞))).comp hθm
  simp only [not_ne_iff]
  change ((μHE[k].withDensity _).comap ((↑) : Ω → E)) ((↑) ⁻¹' {x | θ x = 0}) = 0
  refine le_antisymm ((Measure.comap_preimage_le measurable_subtypeVal _ _).trans_eq ?_) bot_le
  apply (withDensity_apply_eq_zero hf).2
  have hd : {x : E | ((θ x).natAbs : ℝ≥0∞) ≠ 0} ∩ {x | θ x = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro x ⟨hx₁, hx₂⟩
    exact hx₁ (by simp [show θ x = 0 from hx₂])
  rw [hd, measure_empty]

private theorem quasiMeasurePreserving_massMeasure_frameCurrent {θ : E → ℤ}
    {τ : E → Fin k → E} (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    QuasiMeasurePreserving ((↑) : Ω → E)
      (massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C)) μHE[k] := by
  refine ⟨measurable_subtypeVal.aemeasurable, ?_⟩
  rw [massMeasure_frameCurrent_intCast hθ hτ hτo]
  let μ := μHE[k].withDensity fun x ↦ ((θ x).natAbs : ℝ≥0∞)
  have hmap : (μ.comap ((↑) : Ω → E)).map ((↑) : Ω → E) = μ.restrict Ω :=
    map_comap_subtypeVal Ω.isOpen.measurableSet μ
  rw [hmap]
  exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)

/-- The tangent-plane measure of an integer-rectifiable current is independent of the
frame representation. On the mass measure, both multiplicities are nonzero and the
approximate tangent planes of the two carriers agree almost everywhere. -/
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
    exact quasiMeasurePreserving_massMeasure_frameCurrent hθ₁ hτ₁ hτo₁
  have h₁ : ∀ᵐ x : Ω ∂massMeasure T, θ₁ x ≠ 0 := by
    rw [hT₁]
    exact ae_ne_zero_massMeasure_frameCurrent_intCast hθ₁m hθ₁ hτ₁ hτo₁
  have h₂ : ∀ᵐ x : Ω ∂massMeasure T, θ₂ x ≠ 0 := by
    rw [hT₂]
    exact ae_ne_zero_massMeasure_frameCurrent_intCast hθ₂m hθ₂ hτ₂ hτo₂
  have hlift : frameLift (Ω := Ω) τ₁ =ᵐ[massMeasure T] frameLift τ₂ := by
    filter_upwards [hq.ae hU, h₁, h₂] with x hx hx₁ hx₂
    change (x, (Submodule.span ℝ (range (τ₁ x))).starProjection) =
      (x, (Submodule.span ℝ (range (τ₂ x))).starProjection)
    rw [(hx x.property).2.2 hx₁ hx₂]
  rw [frameVarifold, frameVarifold, Measure.map_congr hlift]

/-- The unoriented varifold of an integer-rectifiable current on an open Euclidean domain.
Its position measure is the mass of the current, with the plane supplied by an oriented
frame representation. -/
noncomputable def IsIntegerRectifiable.toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    Measure (Ω × G) :=
  frameVarifold (massMeasure T) ((isIntegerRectifiable_iff.mp hT).choose_spec.choose)

/-- The varifold of a locally integral current, obtained by forgetting its orientation. -/
@[expose]
noncomputable def IsLocallyIntegral.toVarifold {T : C} (hT : IsLocallyIntegral T) :
    Measure (Ω × G) :=
  hT.isIntegerRectifiable.toVarifold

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

/-- The first marginal of the varifold is the current's mass measure on the open domain. -/
theorem IsIntegerRectifiable.map_fst_toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    hT.toVarifold.map Prod.fst = massMeasure T := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf]
  apply map_fst_frameVarifold _ hτ
  rw [hTf]
  exact (ae_ne_zero_massMeasure_frameCurrent_intCast hθm hθ hτ hτo).mono
    fun x hx ↦ hτo x hx

/-- The weight of the associated varifold is the ambient mass measure of the current. -/
theorem IsIntegerRectifiable.weight_toVarifold {T : C} (hT : IsIntegerRectifiable T) :
    Euclidean.weight hT.toVarifold = (massMeasure T).map ((↑) : Ω → E) := by
  rw [Euclidean.weight_def]
  change hT.toVarifold.map (((↑) : Ω → E) ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_subtypeVal measurable_fst, hT.map_fst_toVarifold]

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
theorem IsLocallyIntegral.weight_toVarifold_apply {T : C} (hT : IsLocallyIntegral T)
    {U : Set E} (hU : IsOpen U) :
    Euclidean.weight hT.toVarifold U = localMass T U := by
  rw [hT.weight_toVarifold, Measure.map_apply measurable_subtypeVal hU.measurableSet,
    massMeasure_preimage_coe hT.isIntegerRectifiable.hasLocallyFiniteMass hU]

/-- The support of the weight is the distributional support of the locally integral current. -/
theorem IsLocallyIntegral.support_weight_toVarifold {T : C} (hT : IsLocallyIntegral T) :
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
theorem IsLocallyIntegral.toVarifold_univ {T : C} (hT : IsLocallyIntegral T) :
    hT.toVarifold univ = mass T := by
  rw [← Euclidean.weight_univ, hT.weight_toVarifold, Measure.map_apply measurable_subtypeVal
      MeasurableSet.univ, preimage_univ,
    massMeasure_univ hT.isIntegerRectifiable.hasLocallyFiniteMass]

/-- The varifold of an integer-rectifiable current is finite on compact subsets
of the Grassmann product over the open domain. -/
instance IsIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold {T : C}
    (hT : IsIntegerRectifiable T) : IsFiniteMeasureOnCompacts hT.toVarifold := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf]
  apply isFiniteMeasureOnCompacts_frameVarifold _ hτ
  rw [hTf]
  exact (ae_ne_zero_massMeasure_frameCurrent_intCast hθm hθ hτ hτo).mono
    fun x hx ↦ hτo x hx

/-- The varifold of a locally integral current is finite on compact sets in its open domain. -/
instance IsLocallyIntegral.isFiniteMeasureOnCompacts_toVarifold {T : C}
    (hT : IsLocallyIntegral T) : IsFiniteMeasureOnCompacts hT.toVarifold :=
  hT.isIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold

end Distribution
