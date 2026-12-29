/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.VectorMeasure.SeparableRange
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# The Radon–Nikodým property

A real normed space `X` has the *Radon–Nikodým property with respect to* a positive measure `μ`
(`TauCeti.HasRNPWith X μ`) if every `X`-valued vector measure of finite total variation whose
variation is absolutely continuous with respect to `μ` is given by a Bochner-integrable density,
`m = μ.withDensityᵥ f`. The intrinsic property `TauCeti.HasRNP X` is the relative property for
Lebesgue measure on the unit interval `[0, 1]`.

This file develops the relative property for a fixed measure. It is invariant under continuous
linear equivalences of the target and inherited by closed subspaces, hence by every Banach space
that embeds by a continuous linear map bounded below. It passes from a measure to its restriction to
a measurable set, and to every σ-finite measure `ν ≪ μ` admitting a Lebesgue decomposition with
respect to `μ` (for instance when `μ` is also σ-finite). Equivalent σ-finite measures therefore give
the same property. It is also transported backwards along a measure-preserving map whose preimages
exhaust the measurable sets of its source up to null sets. The property is local: it holds for `μ`
exactly when it holds for the restrictions of `μ` to the pieces of a countable measurable cover,
because densities on the pieces glue. Scalar targets have it for every σ-finite measure, by the
scalar Radon–Nikodým theorem.

On a countably generated measurable space, such as ℝ (on which `TauCeti.HasRNP` uses Lebesgue
measure restricted to `[0, 1]`), the property is separably determined: `X` has it exactly when
every closed separable subspace has it, because every vector measure there has separable range.

For closed subspaces, the density of the pushed-forward measure takes values in the subspace almost
everywhere, because its image in the quotient has vanishing set integrals. For an absolutely
continuous measure `ν ≪ μ` the `μ`-density `f` becomes the `ν`-density `(dν/dμ)⁻¹ • f`; the set
where `dν/dμ` vanishes is `ν`-null and hence invisible to the vector measure.

## Main declarations

* `TauCeti.HasRNPWith`: the Radon–Nikodým property with respect to a fixed measure, with
  `TauCeti.hasRNPWith_def` and the eliminator `TauCeti.HasRNPWith.exists_density`.
* `TauCeti.HasRNP`: the Radon–Nikodým property with respect to Lebesgue measure on `[0, 1]`,
  with `TauCeti.hasRNP_def`.
* `ContinuousLinearEquiv.hasRNPWith_iff`: invariance under continuous linear equivalences.
* `TauCeti.HasRNPWith.submodule`: inheritance by closed subspaces.
* `TauCeti.HasRNPWith.of_antilipschitzWith`: inheritance by Banach spaces that embed into a space
  having the property by a continuous linear map bounded below.
* `TauCeti.HasRNPWith.restrict`: passage to the restriction to a measurable set.
* `TauCeti.HasRNPWith.exists_density_of_restrict`: conversely, the property with respect to
  `μ.restrict s` gives `μ`-integrable densities to vector measures whose variation is absolutely
  continuous with respect to `μ.restrict s`.
* `TauCeti.hasRNPWith_iff_forall_restrict`: locality along a countable measurable cover.
* `TauCeti.hasRNPWith_zero`: every space has the property with respect to the zero measure.
* `TauCeti.HasRNPWith.of_measurePreserving_of_ae_eq_preimage`: transport along a
  measure-preserving map whose preimages exhaust the measurable sets of its source up to null
  sets.
* `TauCeti.HasRNPWith.of_measurePreserving_of_comap_eq`: the special case of a map along which
  the σ-algebra of the target pulls back to that of the source.
* `TauCeti.hasRNP_iff_volume_unitInterval`: the Radon–Nikodým property is the property with
  respect to Lebesgue measure on the unit interval regarded as a measure space in its own right.
* `TauCeti.HasRNPWith.mono_ac`: passage to an absolutely continuous σ-finite measure with a
  Lebesgue decomposition.
* `TauCeti.hasRNPWith_congr_ac`: equivalent σ-finite measures give the same property.
* `TauCeti.HasRNPWith.completeSpace` and `TauCeti.HasRNP.completeSpace`: the property with respect
  to a measure dominating a nonzero finite measure, in particular the intrinsic property, forces
  completeness.
* `TauCeti.HasRNPWith.eq_zero_of_forall_apply_mem_of_not_completeSpace`: a vector measure with
  values in an incomplete subspace having the property vanishes.
* `TauCeti.HasRNPWith.exists_density_of_forall_apply_mem`: for complete `X`, a vector measure with
  values in a subspace having the property has a density.
* `TauCeti.hasRNPWith_iff_forall_isSeparable` and `TauCeti.hasRNP_iff_forall_isSeparable`:
  separable determination on countably generated measurable spaces, and for Lebesgue measure on
  `[0, 1]`.
* `TauCeti.hasRNPWith_rclike`: real and complex scalars have the property for σ-finite measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.3.9 and Definition 1.3.27.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Chapter III.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

section Definitions

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real normed space `X` has the *Radon–Nikodým property with respect to* the measure `μ` if
every `X`-valued vector measure of finite total variation whose variation is absolutely continuous
with respect to `μ` has a Bochner-integrable density with respect to `μ`. -/
def HasRNPWith (μ : Measure S) : Prop :=
  ∀ m : VectorMeasure S X, IsFiniteMeasure m.variation → m.variation ≪ μ →
    ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f

/-- A real normed space `X` has the *Radon–Nikodým property* if it has the Radon–Nikodým property
with respect to Lebesgue measure on the unit interval `[0, 1]`.

The usual definition asks for the property with respect to every finite measure;
`TauCeti.hasRNP_iff_finite_measures`, in
`TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal`, proves that the two agree. -/
def HasRNP : Prop :=
  HasRNPWith X (volume.restrict (Icc (0 : ℝ) 1))

end Definitions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ ν : Measure S}

/-- The Radon–Nikodým property with respect to `μ` holds exactly when every vector measure of
finite variation whose variation is absolutely continuous with respect to `μ` has a
`μ`-integrable density. -/
theorem hasRNPWith_def :
    HasRNPWith X μ ↔ ∀ m : VectorMeasure S X, IsFiniteMeasure m.variation → m.variation ≪ μ →
      ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f :=
  Iff.rfl

/-- The Radon–Nikodým property is the Radon–Nikodým property with respect to Lebesgue measure on
the unit interval. -/
theorem hasRNP_def : HasRNP X ↔ HasRNPWith X (volume.restrict (Icc (0 : ℝ) 1)) :=
  Iff.rfl

/-- Under the Radon–Nikodým property with respect to `μ`, a vector measure of finite variation
whose variation is absolutely continuous with respect to `μ` has a `μ`-integrable density. -/
theorem HasRNPWith.exists_density (h : HasRNPWith X μ) (m : VectorMeasure S X)
    [IsFiniteMeasure m.variation] (hac : m.variation ≪ μ) :
    ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f :=
  hasRNPWith_def.1 h m inferInstance hac

/-- The Radon–Nikodým property with respect to `μ` passes along a continuous linear
equivalence. -/
private theorem HasRNPWith.of_continuousLinearEquiv (h : HasRNPWith X μ) (e : X ≃L[ℝ] Y) :
    HasRNPWith Y μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨f, hf, hm⟩ := h.exists_density (VectorMeasure.mapRangeL (e.symm : Y →L[ℝ] X) m)
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ m).trans hac)
  have hef : Integrable (fun s => e (f s)) μ := (e : X →L[ℝ] Y).integrable_comp hf
  refine ⟨fun s => e (f s), hef, ?_⟩
  ext A hA
  rw [withDensityᵥ_apply hef hA, e.integral_comp_comm, ← withDensityᵥ_apply hf hA, ← hm,
    VectorMeasure.mapRangeL_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

end TauCeti

/-- The Radon–Nikodým property with respect to a fixed measure is invariant under continuous
linear equivalences. -/
theorem ContinuousLinearEquiv.hasRNPWith_iff {S X Y : Type*} [MeasurableSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : MeasureTheory.Measure S} (e : X ≃L[ℝ] Y) :
    TauCeti.HasRNPWith X μ ↔ TauCeti.HasRNPWith Y μ :=
  ⟨fun h => h.of_continuousLinearEquiv e, fun h => h.of_continuousLinearEquiv e.symm⟩

/-- The Radon–Nikodým property is invariant under continuous linear equivalences. -/
theorem ContinuousLinearEquiv.hasRNP_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) : TauCeti.HasRNP X ↔ TauCeti.HasRNP Y := by
  rw [TauCeti.hasRNP_def, TauCeti.hasRNP_def]
  exact e.hasRNPWith_iff

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {μ ν : Measure S}

/-- The Radon–Nikodým property with respect to `μ` is inherited by closed subspaces. -/
theorem HasRNPWith.submodule (h : HasRNPWith X μ) (E : Submodule ℝ X)
    (hE : IsClosed (E : Set X)) : HasRNPWith E μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨f, hf, hm⟩ := h.exists_density (VectorMeasure.mapRangeL E.subtypeL m)
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ m).trans hac)
  -- The pushed-forward measure has the set integrals of `f` as values.
  have hval : ∀ A, MeasurableSet A → (m A : X) = ∫ s in A, f s ∂μ := fun A hA => by
    rw [← withDensityᵥ_apply hf hA, ← hm, VectorMeasure.mapRangeL_apply,
      Submodule.subtypeL_apply]
  by_cases hX : CompleteSpace X
  swap
  · -- In an incomplete space every integral vanishes, so the measure is zero.
    refine ⟨0, integrable_zero _ _ _, ?_⟩
    ext A hA
    rw [withDensityᵥ_zero, zero_apply, hval A hA, integral_of_not_completeSpace hX,
      ZeroMemClass.coe_zero]
  have : CompleteSpace E := hE.completeSpace_coe
  -- The image of `f` in the quotient has vanishing set integrals, so `f` lies in `E` a.e.
  have hmem : ∀ᵐ s ∂μ, f s ∈ E := by
    have hq : (fun s => E.mkQL (f s)) =ᵐ[μ] 0 := by
      refine (E.mkQL.integrable_comp hf).ae_eq_zero_of_forall_setIntegral_eq_zero
        fun A hA _ => ?_
      rw [E.mkQL.integral_comp_comm hf.integrableOn, ← hval A hA]
      exact (Submodule.Quotient.mk_eq_zero E).2 (m A).property
    filter_upwards [hq] with s hs
    exact (Submodule.Quotient.mk_eq_zero E).1 hs
  classical
  let g : S → E := fun s => if hs : f s ∈ E then ⟨f s, hs⟩ else 0
  have hgf : (fun s => (g s : X)) =ᵐ[μ] f := by
    filter_upwards [hmem] with s hs
    simp [g, hs]
  have hg' : Integrable (fun s => (g s : X)) μ := hf.congr hgf.symm
  have hg : Integrable g μ :=
    ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 hg'.aestronglyMeasurable,
      hg'.hasFiniteIntegral⟩
  refine ⟨g, hg, ?_⟩
  ext A hA
  rw [hval A hA, withDensityᵥ_apply hg hA, ← Submodule.subtypeL_apply,
    ← E.subtypeL.integral_comp_comm hg.integrableOn]
  simp only [Submodule.subtypeL_apply]
  exact setIntegral_congr_ae hA (hgf.mono fun s hs _ => hs.symm)

/-- The Radon–Nikodým property with respect to `μ` passes to every Banach space `X` that embeds into
a space `Y` having it by a continuous linear map `L` bounded below, `‖x‖ ≤ K * ‖L x‖`. Completeness
of `X` is needed: a dense proper subspace of a separable Hilbert space does not have the property
with respect to Lebesgue measure. -/
theorem HasRNPWith.of_antilipschitzWith {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace X] (h : HasRNPWith Y μ) (L : X →L[ℝ] Y) {K : NNReal}
    (hL : AntilipschitzWith K L) : HasRNPWith X μ := by
  have hrange : IsClosed (L.range : Set Y) := by
    rw [LinearMap.coe_range]
    exact hL.isClosed_range L.uniformContinuous
  obtain ⟨e, -⟩ := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (L := L.rangeRestrict) L.toLinearMap.surjective_rangeRestrict (L.bound_of_antilipschitz hL)
  exact e.hasRNPWith_iff.2 (h.submodule _ hrange)

/-- The Radon–Nikodým property with respect to `μ` passes to the restriction of `μ` to a
measurable set. No σ-finiteness is needed. -/
theorem HasRNPWith.restrict (h : HasRNPWith X μ) {A : Set S} (hA : MeasurableSet A) :
    HasRNPWith X (μ.restrict A) := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨f, hf, rfl⟩ :=
    h.exists_density m (hac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  refine ⟨f, hf.restrict, ?_⟩
  ext B hB
  have hvar : (μ.withDensityᵥ f).variation Aᶜ = 0 :=
    hac (by rw [Measure.restrict_apply hA.compl, compl_inter_self, measure_empty])
  rw [← VectorMeasure.apply_sdiff_of_variation_eq_zero hB hA.compl hvar,
    withDensityᵥ_apply hf (hB.diff hA.compl), withDensityᵥ_apply hf.restrict hB,
    Measure.restrict_restrict hB, sdiff_compl]

/-- A vector measure of finite variation whose variation is absolutely continuous with respect to
the restriction of `μ` to a measurable set `s` has a `μ`-integrable density as soon as `X` has the
Radon–Nikodým property with respect to `μ.restrict s`. -/
theorem HasRNPWith.exists_density_of_restrict {s : Set S} (hs : MeasurableSet s)
    (h : HasRNPWith X (μ.restrict s)) (m : VectorMeasure S X) [IsFiniteMeasure m.variation]
    (hac : m.variation ≪ μ.restrict s) :
    ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f := by
  obtain ⟨f, hf, rfl⟩ := h.exists_density m hac
  have hfs : Integrable (s.indicator f) μ := (integrable_indicator_iff hs).2 hf
  refine ⟨s.indicator f, hfs, ?_⟩
  ext A hA
  rw [withDensityᵥ_apply hf hA, withDensityᵥ_apply hfs hA, setIntegral_indicator hs,
    Measure.restrict_restrict hA]

/-- Every normed space has the Radon–Nikodým property with respect to the zero measure: the only
vector measure whose variation vanishes is the zero measure. -/
@[simp]
theorem hasRNPWith_zero : HasRNPWith X (0 : Measure S) := by
  refine hasRNPWith_def.2 fun m _ hac => ⟨0, integrable_zero _ _ _, ?_⟩
  rw [Measure.absolutelyContinuous_zero_iff] at hac
  rw [VectorMeasure.variation_eq_zero.1 hac, withDensityᵥ_zero]

/-- **Locality of the Radon–Nikodým property.** For a countable measurable cover `T` of the space,
the Radon–Nikodým property with respect to `μ` holds exactly when it holds with respect to each
restriction `μ.restrict (T n)`. -/
theorem hasRNPWith_iff_forall_restrict {T : ℕ → Set S} (hT : ∀ n, MeasurableSet (T n))
    (hcover : ⋃ n, T n = univ) : HasRNPWith X μ ↔ ∀ n, HasRNPWith X (μ.restrict (T n)) := by
  refine ⟨fun h n => h.restrict (hT n), fun h => hasRNPWith_def.2 fun m _ hac => ?_⟩
  have hden (n : ℕ) : ∃ f : S → X, Integrable f (μ.restrict (T n)) ∧
      m.restrict (T n) = (μ.restrict (T n)).withDensityᵥ f :=
    (h n).exists_density _ (by rw [VectorMeasure.variation_restrict (hT n)]; exact hac.restrict _)
  choose f hf hmf using hden
  by_cases hX : CompleteSpace X
  · exact VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict hT hcover hmf
  -- In an incomplete space every integral vanishes, so `m` vanishes on every measurable subset of
  -- a piece, and hence everywhere by countable additivity.
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  ext B hB
  set D := disjointed fun n => B ∩ T n
  have hD (n : ℕ) : MeasurableSet (D n) := .disjointed (fun k => hB.inter (hT k)) n
  have hDT (n : ℕ) : D n ⊆ T n := (disjointed_subset _ n).trans inter_subset_right
  rw [withDensityᵥ_zero, zero_apply, ← inter_univ B, ← hcover, inter_iUnion, ← iUnion_disjointed,
    m.of_disjoint_iUnion hD (disjoint_disjointed _)]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [← VectorMeasure.restrict_eq_self m (hT n) (hD n) (hDT n), hmf n,
    withDensityᵥ_apply (hf n) (hD n), integral_of_not_completeSpace hX]

/-- **Transport of the Radon–Nikodým property along a measure-preserving map.** Let
`F : (S, μ) → (T, ν)` be measure preserving, and suppose that every measurable set of `S` agrees
`μ`-almost everywhere with the preimage of a measurable set of `T`. Then the Radon–Nikodým property
with respect to `ν` gives the Radon–Nikodým property with respect to `μ`. -/
theorem HasRNPWith.of_measurePreserving_of_ae_eq_preimage {T : Type*} [MeasurableSpace T]
    {ν : Measure T} {F : S → T} (h : HasRNPWith X ν) (hF : MeasurePreserving F μ ν)
    (hgen : ∀ A, MeasurableSet A → ∃ B, MeasurableSet B ∧ A =ᵐ[μ] F ⁻¹' B) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  have hacF : (m.map F).variation ≪ ν := by
    rw [← hF.map_eq]
    exact (Measure.absolutelyContinuous_of_le VectorMeasure.variation_map_le).trans
      (hac.map hF.measurable)
  obtain ⟨g, hg, hmg⟩ := h.exists_density (m.map F) hacF
  have hgF : Integrable (g ∘ F) μ := hF.integrable_comp_of_integrable hg
  refine ⟨g ∘ F, hgF, ?_⟩
  ext A hA
  obtain ⟨B, hB, hAB⟩ := hgen A hA
  calc m A = m.map F B := by
        rw [VectorMeasure.map_apply m hF.measurable hB]
        exact VectorMeasure.apply_eq_of_ae_eq hA (hF.measurable hB) (hac.ae_le hAB)
    _ = ∫ y in B, g y ∂ν := by rw [hmg, withDensityᵥ_apply hg hB]
    _ = ∫ x in F ⁻¹' B, g (F x) ∂μ := by
        rw [← hF.map_eq]
        exact setIntegral_map hB (hF.map_eq ▸ hg.aestronglyMeasurable)
          hF.measurable.aemeasurable
    _ = μ.withDensityᵥ (g ∘ F) A := by
        rw [withDensityᵥ_apply hgF hA, setIntegral_congr_set hAB, Function.comp_def]

/-- **Transport of the Radon–Nikodým property along a measure-preserving map** `F` along which
the σ-algebra of the target pulls back to the σ-algebra of the source, so that every measurable
set of the source is the preimage of a measurable set of the target. -/
theorem HasRNPWith.of_measurePreserving_of_comap_eq {T : Type*} [mT : MeasurableSpace T]
    {ν : Measure T} {F : S → T} (h : HasRNPWith X ν) (hF : MeasurePreserving F μ ν)
    (hc : mT.comap F = ‹MeasurableSpace S›) : HasRNPWith X μ :=
  h.of_measurePreserving_of_ae_eq_preimage hF fun A hA => by
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hc.symm ▸ hA)
    exact ⟨B, hB, .rfl⟩

/-- The Radon–Nikodým property is the Radon–Nikodým property with respect to Lebesgue measure on
the unit interval regarded as a measure space in its own right. The inclusion of the unit interval
into `ℝ` and the projection of `ℝ` onto it transport the property in either direction. -/
theorem hasRNP_iff_volume_unitInterval :
    HasRNP X ↔ HasRNPWith X (volume : Measure unitInterval) := by
  have hproj : MeasurePreserving (projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Icc (0 : ℝ) 1)) volume := by
    refine ⟨continuous_projIcc.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply continuous_projIcc.measurable hA,
      Measure.restrict_apply (continuous_projIcc.measurable hA), unitInterval.volume_apply]
    congr 1
    ext x
    refine ⟨fun hx => ⟨projIcc 0 1 zero_le_one x, hx.1, by simp [projIcc_of_mem _ hx.2]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa [mem_preimage, projIcc_val] using hy, y.property⟩
  refine ⟨fun h => (hasRNP_def.1 h).of_measurePreserving_of_comap_eq
    unitInterval.measurePreserving_subtypeVal rfl, fun h => hasRNP_def.2 <|
    h.of_measurePreserving_of_ae_eq_preimage hproj fun A hA =>
      ⟨Subtype.val ⁻¹' A, measurable_subtypeVal hA, ?_⟩⟩
  refine Filter.eventuallyEqSet_iff.2 <| (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
  simp [projIcc_of_mem _ hx]

/-- The Radon–Nikodým property with respect to `μ` passes to every σ-finite measure `ν ≪ μ` that
has a Lebesgue decomposition with respect to `μ`, for instance when `μ` is σ-finite as well. A
`μ`-density `f` gives the `ν`-density `(dν/dμ)⁻¹ • f`. -/
theorem HasRNPWith.mono_ac [SigmaFinite ν] [ν.HaveLebesgueDecomposition μ]
    (h : HasRNPWith X μ) (hνμ : ν ≪ μ) : HasRNPWith X ν := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨f, hf, rfl⟩ := h.exists_density m (hac.trans hνμ)
  set r : S → ℝ := fun s => (ν.rnDeriv μ s).toReal
  set Z : Set S := {s | r s = 0} with hZdef
  have hZ : MeasurableSet Z :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal (measurableSet_singleton 0)
  -- The density `dν/dμ` is positive and finite `ν`-almost everywhere.
  have hνZ : ν Z = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [Measure.rnDeriv_pos hνμ, hνμ.ae_le (Measure.rnDeriv_lt_top ν μ)]
      with s hs₁ hs₂
    exact (ENNReal.toReal_pos hs₁.ne' hs₂.ne).ne'
  let g : S → X := fun s => (r s)⁻¹ • f s
  have hrg : (fun s => r s • g s) = Zᶜ.indicator f := by
    ext s
    by_cases hs : r s = 0
    · simp [g, hZdef, hs]
    · simp [g, hZdef, hs, smul_smul]
  have hg : Integrable g ν :=
    (integrable_rnDeriv_smul_iff hνμ).1 (by rw [hrg]; exact hf.indicator hZ.compl)
  refine ⟨g, hg, ?_⟩
  ext A hA
  rw [withDensityᵥ_apply hg hA, ← setIntegral_rnDeriv_smul hνμ hA, hrg,
    setIntegral_indicator hZ.compl, ← withDensityᵥ_apply hf (hA.inter hZ.compl), ← sdiff_eq,
    VectorMeasure.apply_sdiff_of_variation_eq_zero hA hZ (hac hνZ)]

/-- Equivalent σ-finite measures give the same Radon–Nikodým property. -/
theorem hasRNPWith_congr_ac [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    HasRNPWith X μ ↔ HasRNPWith X ν :=
  ⟨fun h => h.mono_ac hνμ, fun h => h.mono_ac hμν⟩

/-- The Radon–Nikodým property is inherited by closed subspaces. -/
theorem HasRNP.submodule (h : HasRNP X) (E : Submodule ℝ X) (hE : IsClosed (E : Set X)) :
    HasRNP E :=
  hasRNP_def.2 ((hasRNP_def.1 h).submodule E hE)

/-- The Radon–Nikodým property passes to every Banach space that embeds into a space having it by a
continuous linear map bounded below. -/
theorem HasRNP.of_antilipschitzWith {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace X] (h : HasRNP Y) (L : X →L[ℝ] Y) {K : NNReal}
    (hL : AntilipschitzWith K L) : HasRNP X :=
  hasRNP_def.2 ((hasRNP_def.1 h).of_antilipschitzWith L hL)

/-- In an incomplete space every Bochner integral vanishes, so the Radon–Nikodým property with
respect to `μ` forces every vector measure of finite variation whose variation is absolutely
continuous with respect to `μ` to vanish. -/
theorem HasRNPWith.eq_zero_of_not_completeSpace (h : HasRNPWith X μ) (hX : ¬CompleteSpace X)
    (m : VectorMeasure S X) [IsFiniteMeasure m.variation] (hac : m.variation ≪ μ) : m = 0 := by
  obtain ⟨f, hf, rfl⟩ := h.exists_density m hac
  ext A hA
  rw [withDensityᵥ_apply hf hA, integral_of_not_completeSpace hX]
  simp

/-- The Radon–Nikodým property with respect to a measure `μ` forces completeness as soon as some
nonzero finite measure `ν` is absolutely continuous with respect to `μ`: in an incomplete space
no nonzero vector measure, such as `A ↦ (ν A).toReal • x` for `x ≠ 0`, has a Bochner-integrable
density. -/
theorem HasRNPWith.completeSpace (h : HasRNPWith X μ) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hνμ : ν ≪ μ) : CompleteSpace X := by
  by_contra hX
  -- Every `x` is zero, since the vector measure `A ↦ (ν A).toReal • x` vanishes.
  have hzero (x : X) : x = 0 := by
    have hm := h.eq_zero_of_not_completeSpace hX (VectorMeasure.mapRangeL
      (ContinuousLinearMap.toSpanSingleton ℝ x) ν.toSignedMeasure)
      ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ _).trans
        (by rwa [Measure.variation_toSignedMeasure]))
    have hmu := congrArg (fun m : VectorMeasure S X => m univ) hm
    simp only [VectorMeasure.mapRangeL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      zero_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at hmu
    exact (smul_eq_zero.1 hmu).resolve_left
      (ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 hν, measure_ne_top ν univ⟩)
  have : Subsingleton X := ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact hX inferInstance

/-- A real normed space with the Radon–Nikodým property is complete. -/
theorem HasRNP.completeSpace (h : HasRNP X) : CompleteSpace X :=
  (hasRNP_def.1 h).completeSpace (ν := volume.restrict (Icc 0 1)) (by simp) .rfl

/-- A vector measure of finite variation, absolutely continuous with respect to `μ`, whose values
lie in an incomplete subspace `E` with the Radon–Nikodým property with respect to `μ` vanishes. -/
theorem HasRNPWith.eq_zero_of_forall_apply_mem_of_not_completeSpace {E : Submodule ℝ X}
    (hE : HasRNPWith E μ) (hEc : ¬CompleteSpace E) (m : VectorMeasure S X)
    [IsFiniteMeasure m.variation] (hac : m.variation ≪ μ) (hmE : ∀ s, m s ∈ E) : m = 0 :=
  VectorMeasure.codRestrict_eq_zero_iff.1 <| hE.eq_zero_of_not_completeSpace hEc _ <| by
    rwa [VectorMeasure.variation_codRestrict]

/-- For complete `X`, a vector measure of finite variation, absolutely continuous with respect to
`μ`, whose values lie in a subspace `E` with the Radon–Nikodým property with respect to `μ` has a
`μ`-integrable density. The subspace need not be closed. -/
theorem HasRNPWith.exists_density_of_forall_apply_mem [CompleteSpace X] {E : Submodule ℝ X}
    (hE : HasRNPWith E μ) (m : VectorMeasure S X) [IsFiniteMeasure m.variation]
    (hac : m.variation ≪ μ) (hmE : ∀ s, m s ∈ E) :
    ∃ f : S → X, Integrable f μ ∧ m = μ.withDensityᵥ f := by
  by_cases hEc : CompleteSpace E
  swap
  · exact ⟨0, integrable_zero _ _ _, by
      rw [hE.eq_zero_of_forall_apply_mem_of_not_completeSpace hEc m hac hmE, withDensityᵥ_zero]⟩
  obtain ⟨g, hg, hm⟩ := hE.exists_density (m.codRestrict E hmE)
    (by rwa [VectorMeasure.variation_codRestrict])
  have hg' : Integrable (fun s => (g s : X)) μ := E.subtypeL.integrable_comp hg
  refine ⟨fun s => (g s : X), hg', ?_⟩
  rw [← VectorMeasure.mapRange_codRestrict m E hmE, hm]
  ext A hA
  rw [VectorMeasure.mapRange_apply, withDensityᵥ_apply hg hA, withDensityᵥ_apply hg' hA]
  exact (E.subtypeL.integral_comp_comm hg.integrableOn).symm

/-- **Separable determination of the Radon–Nikodým property.** On a countably generated
measurable space, a real normed space has the Radon–Nikodým property with respect to `μ` exactly
when each of its closed separable subspaces has it. The measure `μ` is arbitrary. -/
theorem hasRNPWith_iff_forall_isSeparable [MeasurableSpace.CountablyGenerated S] :
    HasRNPWith X μ ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) →
      TopologicalSpace.IsSeparable (E : Set X) → HasRNPWith E μ := by
  refine ⟨fun h E hE _ => h.submodule E hE, fun h => hasRNPWith_def.2 fun m _ hac => ?_⟩
  by_cases hX : CompleteSpace X
  · -- The values of `m` lie in the closed span of its range, which is separable.
    set E := (Submodule.span ℝ (range m)).topologicalClosure
    refine (h E (Submodule.isClosed_topologicalClosure _) ?_).exists_density_of_forall_apply_mem
      m hac fun s => Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self s))
    rw [Submodule.topologicalClosure_coe]
    exact m.isSeparable_range.span.closure
  -- Otherwise add a non-convergent Cauchy sequence `u` to the range of `m`. The closed span `E`
  -- of both is separable and incomplete, so its Radon–Nikodým property forces `m = 0`.
  obtain ⟨u, hu, hlim⟩ : ∃ u : ℕ → X, CauchySeq u ∧ ∀ a, ¬Tendsto u atTop (𝓝 a) := by
    by_contra! H
    exact hX (UniformSpace.complete_of_cauchySeq_tendsto H)
  set E := (Submodule.span ℝ (range m ∪ range u)).topologicalClosure
  have hmem : range m ∪ range u ⊆ E := fun x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have hmE : ∀ s, m s ∈ E := fun s => hmem (Or.inl (mem_range_self s))
  have hEc : ¬CompleteSpace E := fun hE => by
    obtain ⟨a, -, ha⟩ := cauchySeq_tendsto_of_isComplete (completeSpace_coe_iff_isComplete.1 hE)
      (fun n => hmem (Or.inr (mem_range_self n))) hu
    exact hlim a ha
  have hsep : TopologicalSpace.IsSeparable (E : Set X) := by
    rw [Submodule.topologicalClosure_coe]
    exact (m.isSeparable_range.union (countable_range u).isSeparable).span.closure
  have hE := h E (Submodule.isClosed_topologicalClosure _) hsep
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  rw [hE.eq_zero_of_forall_apply_mem_of_not_completeSpace hEc m hac hmE, withDensityᵥ_zero]

/-- **Separable determination of the Radon–Nikodým property.** A real normed space has the
Radon–Nikodým property exactly when each of its closed separable subspaces has it. -/
theorem hasRNP_iff_forall_isSeparable :
    HasRNP X ↔ ∀ E : Submodule ℝ X, IsClosed (E : Set X) →
      TopologicalSpace.IsSeparable (E : Set X) → HasRNP E := by
  simp only [hasRNP_def]
  exact hasRNPWith_iff_forall_isSeparable

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The real and complex scalars have the Radon–Nikodým property with respect to every σ-finite
measure. Finiteness of the total variation is not needed here. -/
theorem hasRNPWith_rclike (μ : Measure S) [SigmaFinite μ] : HasRNPWith 𝕜 μ :=
  hasRNPWith_def.2 fun m _ hac => ⟨VectorMeasure.scalarRNDeriv m μ,
    VectorMeasure.integrable_scalarRNDeriv m μ,
    (VectorMeasure.withDensityᵥ_scalarRNDeriv m μ hac).symm⟩

/-- The real and complex scalars have the Radon–Nikodým property. -/
theorem hasRNP_rclike : HasRNP 𝕜 :=
  hasRNP_def.2 (hasRNPWith_rclike 𝕜 _)

end TauCeti
