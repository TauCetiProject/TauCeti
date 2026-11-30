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
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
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
linear equivalences of the target and inherited by closed subspaces. It passes from a measure to
its restriction to a measurable set, and to every σ-finite measure `ν ≪ μ` admitting a Lebesgue
decomposition with respect to `μ` (for instance when `μ` is also σ-finite). Equivalent σ-finite
measures therefore give the same property. It is also transported backwards along a
measure-preserving map whose preimages exhaust the measurable sets of its source up to null
sets. For a Banach space it holds with respect to `μ` exactly when it holds with respect to the
restrictions of `μ` to the pieces of a countable measurable cover, and it holds with respect to
every σ-finite measure carried by a countable set of points of a space with measurable singletons:
the density at a point `x` of positive mass is `m {x} / μ {x}`. Scalar targets have it for every
σ-finite measure, by the scalar Radon–Nikodým theorem.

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
* `TauCeti.HasRNPWith.restrict`: passage to the restriction to a measurable set.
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
* `TauCeti.hasRNPWith_iff_forall_restrict`: for a Banach space, the property with respect to `μ`
  is the property with respect to the restrictions of `μ` to the pieces of a countable measurable
  cover.
* `TauCeti.hasRNPWith_of_countable_of_ae_mem`: every Banach space has the property with respect to
  a σ-finite measure carried by a countable set of points.
* `TauCeti.hasRNPWith_rclike`: real and complex scalars have the property for σ-finite measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.3.9 and Definition 1.3.27.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Chapter III.
-/

public section

open MeasureTheory Set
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
with respect to Lebesgue measure on the unit interval `[0, 1]`. -/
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

/-- **Gluing.** Let the measurable sets `s n` cover `S`. A Banach space has the Radon–Nikodým
property with respect to `μ` exactly when it has the Radon–Nikodým property with respect to each
restriction `μ.restrict (s n)`. No σ-finiteness is needed. -/
theorem hasRNPWith_iff_forall_restrict [CompleteSpace X] {s : ℕ → Set S}
    (hs : ∀ n, MeasurableSet (s n)) (hcover : ⋃ n, s n = univ) :
    HasRNPWith X μ ↔ ∀ n, HasRNPWith X (μ.restrict (s n)) := by
  refine ⟨fun h n => h.restrict (hs n), fun h => hasRNPWith_def.2 fun m _ hac => ?_⟩
  -- The restriction of `m` to `s n` has a density with respect to `μ.restrict (s n)`.
  have hdens (n : ℕ) : ∃ f : S → X, Integrable f (μ.restrict (s n)) ∧
      m.restrict (s n) = (μ.restrict (s n)).withDensityᵥ f := by
    have : IsFiniteMeasure (m.restrict (s n)).variation := by
      rw [VectorMeasure.variation_restrict (hs n)]
      infer_instance
    exact (h n).exists_density _ (by
      rw [VectorMeasure.variation_restrict (hs n)]
      exact hac.restrict (s n))
  choose f _ hf using hdens
  exact VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict hs hcover hf

/-- Every Banach space has the Radon–Nikodým property with respect to a σ-finite measure `μ`
carried by a countable set `C` of points of a space with measurable singletons. The density of a
vector measure `m` takes the value `(μ {x}).toReal⁻¹ • m {x}` at each point `x`. -/
theorem hasRNPWith_of_countable_of_ae_mem [CompleteSpace X] [MeasurableSingletonClass S]
    [SigmaFinite μ] {C : Set S} (hC : C.Countable) (hμC : ∀ᵐ x ∂μ, x ∈ C) :
    HasRNPWith X μ := by
  have := hC.to_subtype
  refine hasRNPWith_def.2 fun m _ hac => ?_
  have hfin (x : S) : μ {x} ≠ ∞ :=
    ((measure_mono (singleton_subset_iff.2 (mem_spanningSetsIndex μ x))).trans_lt
      (measure_spanningSets_lt_top μ _)).ne
  set f : S → X := fun x => (μ {x}).toReal⁻¹ • m {x}
  -- The density recovers the value of `m` at every point; at a null point both sides vanish.
  have hf (x : S) : (μ {x}).toReal • f x = m {x} := by
    rcases eq_or_ne (μ {x}) 0 with h0 | h0
    · rw [h0, ENNReal.toReal_zero, zero_smul, eq_comm, ← eNorm_eq_zero, ← nonpos_iff_eq_zero,
        ← hac h0]
      exact VectorMeasure.eNorm_measure_le_variation m _
    · exact smul_inv_smul₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin x⟩) _
  -- On the countable set `C`, the measure `μ` is a sum of point masses.
  have hCc : μ Cᶜ = 0 := mem_ae_iff.1 hμC
  have hμ : μ = Measure.sum fun x : C => μ {(x : S)} • Measure.dirac (x : S) := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hμC, ← iUnion_of_singleton_coe C,
      Measure.restrict_iUnion (fun x y hxy => disjoint_singleton.2 (Subtype.val_injective.ne hxy))
        fun _ => measurableSet_singleton _]
    simp_rw [Measure.restrict_singleton]
  -- The point masses of `m` are summable, being bounded by the variation of `m`.
  have hsum : ∑' x : C, ‖m {(x : S)}‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top m.variation C) ?_
    calc ∑' x : C, ‖m {(x : S)}‖ₑ ≤ ∑' x : C, m.variation {(x : S)} :=
          tsum_le_tsum fun x => VectorMeasure.eNorm_measure_le_variation m _
      _ = m.variation C := by
          rw [← measure_iUnion (fun x y hxy => disjoint_singleton.2 (Subtype.val_injective.ne hxy))
            fun _ => measurableSet_singleton _, iUnion_of_singleton_coe]
  have hfi : Integrable f μ := by
    rw [hμ]
    refine integrable_sum_dirac (fun x => hfin x) ?_
    have hnorm : (fun x : C => (μ {(x : S)}).toReal * ‖f x‖) = fun x : C => ‖m {(x : S)}‖ₑ.toReal :=
      funext fun x => by
        rw [toReal_eNorm, ← hf x, norm_smul (μ {(x : S)}).toReal (f x),
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hnorm ▸ ENNReal.summable_toReal hsum
  refine ⟨f, hfi, VectorMeasure.ext fun B hB => ?_⟩
  -- Both sides only see `B ∩ C`, a countable disjoint union of singletons.
  have hBC : (B ∩ C).Countable := hC.mono inter_subset_right
  have := hBC.to_subtype
  rw [withDensityᵥ_apply hfi hB, ← VectorMeasure.apply_sdiff_of_variation_eq_zero hB
      hC.measurableSet.compl (hac hCc), Set.sdiff_compl,
    ← setIntegral_congr_set (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hCc)),
    setIntegral_countable f hBC hfi.integrableOn]
  simp_rw [measureReal_def, hf]
  conv_lhs => rw [← iUnion_of_singleton_coe (B ∩ C)]
  exact VectorMeasure.of_disjoint_iUnion (fun _ => measurableSet_singleton _)
    fun x y hxy => disjoint_singleton.2 (Subtype.val_injective.ne hxy)

/-- The Radon–Nikodým property is inherited by closed subspaces. -/
theorem HasRNP.submodule (h : HasRNP X) (E : Submodule ℝ X) (hE : IsClosed (E : Set X)) :
    HasRNP E :=
  hasRNP_def.2 ((hasRNP_def.1 h).submodule E hE)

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
