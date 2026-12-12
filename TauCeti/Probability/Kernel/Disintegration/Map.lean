/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Composition.IntegralCompProd

/-!
# Disintegration along a measurable map

This file develops generic measure- and kernel-theoretic identities for a disintegration of the
graph pushforward along a measurable map `T : X → S`, i.e. a relation
`μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K` for a measure `μ : Measure X` and an s-finite
kernel `K : Kernel S X`.

It builds directly on Mathlib's `MeasureTheory.Measure.compProd`,
`MeasureTheory.Measure.integral_compProd`, and `MeasureTheory.Measure.withDensity_compProd`,
together with Tau Ceti's `MeasureTheory.Measure.map_withDensity_comp` and
`MeasureTheory.Integrable.integral_measure_compProd`.

## Main statements

* `ProbabilityTheory.sfinite_of_map_prodMk_eq_compProd`: projecting a graph disintegration
  `μ.map (T, id) = ν ⊗ₘ K` onto the second coordinate shows `μ` is s-finite.
* `ProbabilityTheory.comp_map_eq_self_of_map_prodMk_eq_compProd`: marginal reconstruction
  `K ∘ₘ μ.map T = μ`.
* `ProbabilityTheory.map_prodMk_eq_compProd_iff`: rectangle characterization of disintegration
  for a finite measure `μ`.
* `ProbabilityTheory.lintegral_eq_lintegral_lintegral_of_map_prodMk_eq_compProd`: Lebesgue iterated
  integral identity.
* `ProbabilityTheory.integrable_integral_of_map_prodMk_eq_compProd`: averaging an integrable
  function against `K` along `T` gives an integrable function.
* `ProbabilityTheory.integral_eq_integral_integral_of_map_prodMk_eq_compProd`,
  `ProbabilityTheory.integral_smul_eq_integral_smul_integral_of_map_prodMk_eq_compProd`, and
  `ProbabilityTheory.integral_mul_eq_integral_mul_integral_of_map_prodMk_eq_compProd`: Bochner
  iterated integral identities.
* `ProbabilityTheory.condExp_ae_eq_integral_of_map_prodMk_eq_compProd`: conditional expectation
  given `σ(T)` as fiberwise integration against `K`.
* `ProbabilityTheory.setIntegral_fst_map_prodMk_eq_measureReal_of_condExp_ae_eq`: rectangle mass
  identity for a conditional-expectation version `ψ ∘ T` of an indicator `1_{e ∈ B}`.
* `ProbabilityTheory.map_prodMk_comp_eq_compProd`: preservation of disintegrations under mixtures
  `P ∘ₘ Λ`.
* `ProbabilityTheory.eq_withDensity_rnDeriv_map_of_map_prodMk_eq_compProd`: if `P ≪ L` share a
  disintegrating kernel `K` given `T`, then `P = L.withDensity ((P.map T).rnDeriv (L.map T) ∘ T)`.
* `ProbabilityTheory.map_prodMk_withDensity_comp_eq_compProd`: tilting `L` by a measurable weight
  `q ∘ T` preserves any disintegrating kernel `K` given `T`.
* `ProbabilityTheory.map_prodMk_eq_compProd_comap_of_ae_eq`: transporting a graph disintegration
  along measurable maps `f` and `g` that are almost-everywhere inverses on the observed values.
* `ProbabilityTheory.ae_ae_of_map_prodMk_eq_compProd`: a disintegrating kernel is concentrated on
  the fibres of `T`.
* `ProbabilityTheory.map_prodMk_comp_eq_compProd_of_ae_ae`: conversely, a kernel concentrated on
  the fibres of `T` disintegrates its own average.
* `ProbabilityTheory.condDistrib_id_ae_eq_of_ae_ae`: uniqueness of the disintegration among finite
  kernels concentrated on the fibres of `T` and averaging to `μ`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- A measure whose graph pushforward along an almost-everywhere measurable map `T` equals a
composition-product `ν ⊗ₘ K` is s-finite, obtained by projecting onto the second coordinate. -/
theorem sfinite_of_map_prodMk_eq_compProd {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {T : X → S} {ν : Measure S} {K : Kernel S X}
    (hT : AEMeasurable T μ) (h : μ.map (fun x ↦ (T x, x)) = ν ⊗ₘ K) :
    SFinite μ := by
  rw [← Measure.snd_map_prodMk_id₀ hT, h]
  infer_instance

variable {Θ X S F : Type*} [MeasurableSpace X] [MeasurableSpace S]
  {μ : Measure X} {T : X → S} {K : Kernel S X} [IsSFiniteKernel K]

/-- Reconstructing `μ` from a disintegration `μ.map (T, id) = μ.map T ⊗ₘ K`: composing the kernel
with the marginal law `μ.map T` recovers `μ`. -/
theorem comp_map_eq_self_of_map_prodMk_eq_compProd (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) :
    K ∘ₘ μ.map T = μ := by
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable h
  rw [← Measure.snd_compProd, ← h, Measure.snd_map_prodMk_id hT]

/-- Rectangle characterization of graph disintegration for a finite measure `μ`:
`μ.map (T, id) = μ.map T ⊗ₘ K` holds if and only if for all measurable `A : Set S` and
`B : Set X`, `∫⁻ x in T ⁻¹' A, K (T x) B ∂μ = μ (T ⁻¹' A ∩ B)`. -/
theorem map_prodMk_eq_compProd_iff [IsFiniteMeasure μ] (hT : Measurable T) :
    μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K ↔
      ∀ {A : Set S} {B : Set X}, MeasurableSet A → MeasurableSet B →
        ∫⁻ x in T ⁻¹' A, K (T x) B ∂μ = μ (T ⁻¹' A ∩ B) := by
  rw [Measure.ext_prod_iff]
  refine forall₂_congr fun A B ↦ forall₂_congr fun hA hB ↦ ?_
  rw [Measure.map_apply (hT.prodMk measurable_id') (hA.prod hB), Set.mk_preimage_prod,
    Set.preimage_id', Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (Kernel.measurable_coe K hB) hT, eq_comm]

/-- Lebesgue integral disintegration identity for `μ.map (T, id) = μ.map T ⊗ₘ K`. -/
theorem lintegral_eq_lintegral_lintegral_of_map_prodMk_eq_compProd (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {f : S × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (T x, x) ∂μ = ∫⁻ x, ∫⁻ y, f (T x, y) ∂K (T x) ∂μ := by
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable h
  have hpair : Measurable fun x ↦ (T x, x) := hT.prodMk measurable_id
  have hmeas : Measurable fun s ↦ ∫⁻ y, f (s, y) ∂K s :=
    Measurable.lintegral_kernel_prod_right' hf
  rw [← lintegral_map hf hpair, h, Measure.lintegral_compProd hf, lintegral_map hmeas hT]

section Bochner

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bochner integral disintegration identity for `μ.map (T, id) = μ.map T ⊗ₘ K`. -/
theorem integral_eq_integral_integral_of_map_prodMk_eq_compProd (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {f : S × X → F}
    (hfm : AEStronglyMeasurable f (μ.map (fun x ↦ (T x, x))))
    (hf : Integrable (fun x ↦ f (T x, x)) μ) :
    ∫ x, f (T x, x) ∂μ = ∫ x, ∫ y, f (T x, y) ∂K (T x) ∂μ := by
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable h
  have hpair : Measurable fun x ↦ (T x, x) := hT.prodMk measurable_id
  have hf_map : Integrable f (μ.map (fun x ↦ (T x, x))) :=
    (integrable_map_measure hfm hpair.aemeasurable).mpr hf
  have hf_cp : Integrable f (μ.map T ⊗ₘ K) := h ▸ hf_map
  have hinner : AEStronglyMeasurable (fun s ↦ ∫ y, f (s, y) ∂K s) (μ.map T) :=
    hf_cp.integral_measure_compProd.aestronglyMeasurable
  rw [← MeasureTheory.integral_map hpair.aemeasurable hfm, h, Measure.integral_compProd hf_cp,
    MeasureTheory.integral_map hT.aemeasurable hinner]

/-- Averaging an integrable function against a kernel disintegrating `μ` along `T` gives an
integrable function. -/
theorem integrable_integral_of_map_prodMk_eq_compProd (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {φ : X → F} (hφ : Integrable φ μ) :
    Integrable (fun x ↦ ∫ y, φ y ∂K (T x)) μ := by
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable h
  have hpair : Measurable fun x ↦ (T x, x) := hT.prodMk measurable_id
  -- `Prod.snd` carries the graph pushforward back to `μ`.
  have hsnd : QuasiMeasurePreserving Prod.snd (μ.map fun x ↦ (T x, x)) μ :=
    ⟨measurable_snd.aemeasurable, (Measure.snd_map_prodMk_id hT).le.absolutelyContinuous⟩
  have hφcp : Integrable (fun p : S × X ↦ φ p.2) (μ.map T ⊗ₘ K) := by
    rw [← h]
    exact (integrable_map_measure (hφ.1.comp_quasiMeasurePreserving hsnd)
      hpair.aemeasurable).mpr hφ
  exact (integrable_map_measure hφcp.integral_measure_compProd.aestronglyMeasurable
    hT.aemeasurable).mp hφcp.integral_measure_compProd

/-- Product-form Bochner integration identity under a disintegration `μ.map (T, id) = μ.map T ⊗ₘ K`,
with scalar multiplication `g (T x) • φ x`. -/
theorem integral_smul_eq_integral_smul_integral_of_map_prodMk_eq_compProd (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {g : S → ℝ} (hg : Measurable g)
    {φ : X → F} (hφ : StronglyMeasurable φ) (hint : Integrable (fun x ↦ g (T x) • φ x) μ) :
    ∫ x, g (T x) • φ x ∂μ = ∫ x, g (T x) • ∫ y, φ y ∂K (T x) ∂μ := by
  have hf : StronglyMeasurable fun p : S × X ↦ g p.1 • φ p.2 :=
    (hg.comp measurable_fst).stronglyMeasurable.smul (hφ.comp_measurable measurable_snd)
  simpa [integral_smul] using
    integral_eq_integral_integral_of_map_prodMk_eq_compProd hT h hf.aestronglyMeasurable hint

/-- Product-form Bochner integration identity for bounded measurable real functions under a
disintegration of a finite measure. -/
theorem integral_mul_eq_integral_mul_integral_of_map_prodMk_eq_compProd [IsFiniteMeasure μ]
    (hT : Measurable T) (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K)
    {g : S → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ s, |g s| ≤ C)
    {φ : X → ℝ} (hφ : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ x, g (T x) * φ x ∂μ = ∫ x, g (T x) * ∫ y, φ y ∂K (T x) ∂μ := by
  obtain ⟨Cg, hCg⟩ := hgb
  obtain ⟨Cφ, hCφ⟩ := hφb
  have hint : Integrable (fun x ↦ g (T x) * φ x) μ := by
    refine Integrable.of_bound ((hg.comp hT).mul hφ).aestronglyMeasurable (Cg * Cφ)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCg (T x)) (hCφ x) (abs_nonneg _) ((abs_nonneg _).trans (hCg (T x)))
  simpa [smul_eq_mul] using
    integral_smul_eq_integral_smul_integral_of_map_prodMk_eq_compProd hT h hg
      hφ.stronglyMeasurable hint

/-- Conditional expectation given `σ(T)` equals integration against a disintegrating kernel `K`. -/
theorem condExp_ae_eq_integral_of_map_prodMk_eq_compProd [CompleteSpace F]
    (hT : Measurable T) [SigmaFinite (μ.trim hT.comap_le)]
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K)
    {φ : X → F} (hφ : Integrable φ μ) :
    μ[φ | MeasurableSpace.comap T inferInstance] =ᵐ[μ] fun x ↦ ∫ y, φ y ∂K (T x) := by
  -- Replace `φ` by a strongly measurable `μ`-a.e. equal version `φ'` so fiberwise integrals are
  -- measurable, and show both sides have the same set integrals over `T ⁻¹' B`.
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable h
  let φ' : X → F := hφ.aestronglyMeasurable.mk φ
  have hφ'm : StronglyMeasurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hφ'ae : φ =ᵐ[μ] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hcomp : K ∘ₘ μ.map T = μ := comp_map_eq_self_of_map_prodMk_eq_compProd hT h
  have hinner_ae : (fun x ↦ ∫ y, φ' y ∂K (T x)) =ᵐ[μ] fun x ↦ ∫ y, φ y ∂K (T x) := by
    have hae_s : ∀ᵐ s ∂μ.map T, φ =ᵐ[K s] φ' :=
      Measure.ae_ae_of_ae_comp (p := fun y ↦ φ y = φ' y) (hcomp.symm ▸ hφ'ae)
    exact (ae_of_ae_map hT.aemeasurable hae_s).mono fun _ hs ↦
      integral_congr_ae (Filter.EventuallyEq.symm hs)
  have hgm : StronglyMeasurable[MeasurableSpace.comap T inferInstance]
      (fun x ↦ ∫ y, φ' y ∂K (T x)) :=
    hφ'm.integral_kernel.comp_measurable (Measurable.of_comap_le le_rfl)
  have hφ'int : Integrable φ' μ := hφ.congr hφ'ae
  have hg_int : Integrable (fun x ↦ ∫ y, φ' y ∂K (T x)) μ :=
    integrable_integral_of_map_prodMk_eq_compProd hT h hφ'int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le hφ
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_)
    hgm.aestronglyMeasurable).symm.trans hinner_ae
  rcases hA with ⟨B, hB, rfl⟩
  have hind (u : X → F) :
      (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (T x) • u x) = (T ⁻¹' B).indicator u := by
    ext x
    rw [← Set.indicator_comp_right (f := T), ← Set.indicator_smul_apply_left]
    simp
  have hBφ : Integrable (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (T x) • φ' x) μ :=
    (hind φ').symm ▸ hφ'int.indicator (hT hB)
  rw [← integral_indicator₀ (hT hB).nullMeasurableSet, ← hind,
    ← integral_smul_eq_integral_smul_integral_of_map_prodMk_eq_compProd hT h
      (measurable_const.indicator hB) hφ'm hBφ,
    hind, integral_indicator₀ (hT hB).nullMeasurableSet]
  exact setIntegral_congr_ae (hT hB) (hφ'ae.symm.mono fun _ hx _ ↦ hx)

end Bochner

/-- Set-integral identity for a conditional-expectation version `ψ ∘ T` of the indicator
`1_{e ∈ B}`: integrating `ψ` over `A` under the first marginal of `μ.map (T, e)` gives the
real joint mass `(μ.map (T, e)).real (A ×ˢ B)`. -/
theorem setIntegral_fst_map_prodMk_eq_measureReal_of_condExp_ae_eq {Y : Type*}
    [MeasurableSpace Y] {μ : Measure X} {T : X → S} (hT : Measurable T)
    [SigmaFinite (μ.trim hT.comap_le)] {e : X → Y} (he : Measurable e)
    {B : Set Y} (hB : MeasurableSet B) {ψ : S → ℝ}
    (hψ : AEStronglyMeasurable ψ (μ.map T))
    (hce : μ[(e ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap T inferInstance] =ᵐ[μ] ψ ∘ T)
    {A : Set S} (hA : MeasurableSet A) (hBfin : μ (e ⁻¹' B) ≠ ∞ := by finiteness) :
    ∫ s in A, ψ s ∂(μ.map (fun x ↦ (T x, e x))).fst =
      (μ.map (fun x ↦ (T x, e x))).real (A ×ˢ B) := by
  have hφint : Integrable ((e ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hBfin).integrable_indicator (he hB)
  calc ∫ s in A, ψ s ∂(μ.map (fun x ↦ (T x, e x))).fst
    _ = ∫ s in A, ψ s ∂μ.map T := by rw [Measure.fst_map_prodMk hT he]
    _ = ∫ x in T ⁻¹' A, ψ (T x) ∂μ :=
        setIntegral_map hA hψ hT.aemeasurable
    _ = ∫ x in T ⁻¹' A,
          μ[(e ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap T inferInstance] x ∂μ :=
        setIntegral_congr_ae (hT hA) (hce.symm.mono fun _ hx _ ↦ hx)
    _ = ∫ x in T ⁻¹' A, (e ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        setIntegral_condExp hT.comap_le hφint ⟨A, hA, rfl⟩
    _ = μ.real (T ⁻¹' A ∩ e ⁻¹' B) := by
        rw [setIntegral_indicator (he hB), setIntegral_one_eq_measureReal]
    _ = (μ.map (fun x ↦ (T x, e x))).real (A ×ˢ B) := by
        rw [Measure.real, Measure.real,
          Measure.map_apply (hT.prodMk he) (hA.prod hB), Set.mk_preimage_prod]

/-- Disintegration is preserved under mixtures `P ∘ₘ Λ`: if `K` disintegrates `(P θ).map (T, id)`
for `Λ`-almost every `θ`, then `K` disintegrates `(P ∘ₘ Λ).map (T, id)`. -/
theorem map_prodMk_comp_eq_compProd [MeasurableSpace Θ] {P : Kernel Θ X} [IsSFiniteKernel P]
    {Λ : Measure Θ} [SFinite Λ] (hT : Measurable T)
    (h : ∀ᵐ θ ∂Λ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K) :
    (P ∘ₘ Λ).map (fun x ↦ (T x, x)) = (P ∘ₘ Λ).map T ⊗ₘ K := by
  have hpair : Measurable fun x ↦ (T x, x) := hT.prodMk measurable_id
  ext A hA
  rw [Measure.map_comp Λ P hpair, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.compProd_apply hA, Measure.map_comp Λ P hT,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  refine lintegral_congr_ae (h.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [Kernel.map_apply _ hpair, Kernel.map_apply _ hT, hθ, Measure.compProd_apply hA]

/-- Reweighting a measure `L` by a measurable density `q ∘ T` factoring through `T` preserves any
disintegrating kernel `K` given `T`. -/
theorem map_prodMk_withDensity_comp_eq_compProd {L : Measure X} {T : X → S}
    (hT : Measurable T) {K : Kernel S X} [IsSFiniteKernel K]
    (hL : L.map (fun x ↦ (T x, x)) = L.map T ⊗ₘ K) {q : S → ℝ≥0∞} (hq : Measurable q) :
    (L.withDensity (q ∘ T)).map (fun x ↦ (T x, x)) = (L.withDensity (q ∘ T)).map T ⊗ₘ K := by
  have : SFinite L := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable hL
  have hpair : Measurable fun x ↦ (T x, x) := hT.prodMk measurable_id
  calc (L.withDensity (q ∘ T)).map (fun x ↦ (T x, x))
    _ = (L.map (fun x ↦ (T x, x))).withDensity (fun p ↦ q p.1) :=
        Measure.map_withDensity_comp hpair.aemeasurable (hq.comp measurable_fst).aemeasurable
    _ = (L.map T ⊗ₘ K).withDensity (fun p ↦ q p.1) := by rw [hL]
    _ = (L.map T).withDensity q ⊗ₘ K := (Measure.withDensity_compProd hq).symm
    _ = (L.withDensity (q ∘ T)).map T ⊗ₘ K := by
        rw [← Measure.map_withDensity_comp hT.aemeasurable hq.aemeasurable]

/-- If `P ≪ L` share a disintegrating kernel `K` given a measurable map `T`, then `P` has
`L`-density `((P.map T).rnDeriv (L.map T)) ∘ T`. -/
theorem eq_withDensity_rnDeriv_map_of_map_prodMk_eq_compProd {P L : Measure X}
    {T : X → S} (hT : Measurable T) [(P.map T).HaveLebesgueDecomposition (L.map T)]
    {K : Kernel S X} [IsSFiniteKernel K] (hPL : P ≪ L)
    (hP : P.map (fun x ↦ (T x, x)) = P.map T ⊗ₘ K)
    (hL : L.map (fun x ↦ (T x, x)) = L.map T ⊗ₘ K) :
    P = L.withDensity ((P.map T).rnDeriv (L.map T) ∘ T) := by
  have : SFinite L := sfinite_of_map_prodMk_eq_compProd hT.aemeasurable hL
  let q : S → ℝ≥0∞ := (P.map T).rnDeriv (L.map T)
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hmarg : (L.withDensity (q ∘ T)).map T = P.map T := by
    rw [Measure.map_withDensity_comp hT.aemeasurable hq.aemeasurable,
      Measure.withDensity_rnDeriv_eq (P.map T) (L.map T) (hPL.map hT)]
  have hjoint : P.map (fun x ↦ (T x, x)) = (L.withDensity (q ∘ T)).map (fun x ↦ (T x, x)) := by
    rw [map_prodMk_withDensity_comp_eq_compProd hT hL hq, hmarg, hP]
  have hsnd := congrArg Measure.snd hjoint
  rwa [Measure.snd_map_prodMk_id hT, Measure.snd_map_prodMk_id hT] at hsnd

/-- Transporting a graph disintegration `μ.map (U₁, id) = μ.map U₁ ⊗ₘ K` along measurable
maps `f : S₁ → S₂` and `g : S₂ → S₁` that are almost-everywhere inverses on the observed values:
if `f ∘ U₁ =ᵐ[μ] U₂` and `g ∘ U₂ =ᵐ[μ] U₁`, then `K.comap g hg` disintegrates
`μ.map (U₂, id)`. -/
theorem map_prodMk_eq_compProd_comap_of_ae_eq {S₁ S₂ : Type*} [MeasurableSpace S₁]
    [MeasurableSpace S₂] {μ : Measure X} {U₁ : X → S₁} (hU₁ : Measurable U₁)
    {U₂ : X → S₂} (hU₂ : Measurable U₂) {f : S₁ → S₂} (hf : Measurable f)
    {g : S₂ → S₁} (hg : Measurable g) (h12 : f ∘ U₁ =ᵐ[μ] U₂) (h21 : g ∘ U₂ =ᵐ[μ] U₁)
    {K : Kernel S₁ X} [IsSFiniteKernel K]
    (hdis : μ.map (fun x ↦ (U₁ x, x)) = μ.map U₁ ⊗ₘ K) :
    μ.map (fun x ↦ (U₂ x, x)) = μ.map U₂ ⊗ₘ K.comap g hg := by
  have : SFinite μ := sfinite_of_map_prodMk_eq_compProd hU₁.aemeasurable hdis
  ext A hA
  let B : Set (S₁ × X) := Prod.map f id ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (hf.prodMap measurable_id)
  have hpair : (fun x ↦ (U₂ x, x)) =ᵐ[μ] fun x ↦ (f (U₁ x), x) :=
    h12.mono fun x hx ↦ congrArg (·, x) hx.symm
  have hLHS : (μ.map (fun x ↦ (U₂ x, x))) A =
      ∫⁻ x, K (U₁ x) (Prod.mk (f (U₁ x)) ⁻¹' A) ∂μ := by
    have hcomp : (fun x ↦ (f (U₁ x), x)) = Prod.map f id ∘ fun x ↦ (U₁ x, x) := rfl
    rw [Measure.map_congr hpair, hcomp,
      ← Measure.map_map (hf.prodMap measurable_id) (hU₁.prodMk measurable_id'),
      Measure.map_apply (hf.prodMap measurable_id) hA, hdis, Measure.compProd_apply hB,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hU₁]
    simp only [B, Set.preimage_preimage, Prod.map_apply, id_eq]
  have hRHS : (μ.map U₂ ⊗ₘ K.comap g hg) A =
      ∫⁻ x, K (g (U₂ x)) (Prod.mk (U₂ x) ⁻¹' A) ∂μ := by
    rw [Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hU₂]
    simp [Kernel.comap_apply]
  rw [hLHS, hRHS]
  refine lintegral_congr_ae ?_
  filter_upwards [h12, h21] with x hx12 hx21
  rw [Function.comp_apply] at hx12 hx21
  rw [hx12, hx21]

section Fibres

variable [MeasurableEq S]

/-- A kernel `K` disintegrating `μ.map (T, id) = ν ⊗ₘ K` along a measurable map `T` is concentrated
on the fibres of `T`: for `ν`-almost every `s`, `T x = s` for `K s`-almost every `x`. -/
theorem ae_ae_of_map_prodMk_eq_compProd {ν : Measure S} [SFinite ν] (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = ν ⊗ₘ K) :
    ∀ᵐ s ∂ν, ∀ᵐ x ∂K s, T x = s := by
  refine Measure.ae_ae_of_ae_compProd (p := fun p : S × X ↦ T p.2 = p.1) ?_
  rw [← h]
  exact (ae_map_iff (hT.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst)).2 (.of_forall fun _ ↦ rfl)

/-- If a kernel `K` is concentrated on the fibres of a measurable map `T` for `ν`-almost every
point, then `ν ⊗ₘ K` is the graph pushforward along `T` of the average `K ∘ₘ ν`. -/
theorem map_prodMk_comp_eq_compProd_of_ae_ae {ν : Measure S} [SFinite ν] (hT : Measurable T)
    (h : ∀ᵐ s ∂ν, ∀ᵐ x ∂K s, T x = s) :
    (K ∘ₘ ν).map (fun x ↦ (T x, x)) = ν ⊗ₘ K := by
  have hae : (fun p : S × X ↦ (T p.2, p.2)) =ᵐ[ν ⊗ₘ K] id :=
    (Measure.ae_compProd_of_ae_ae (p := fun p : S × X ↦ T p.2 = p.1)
      (measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst) h).mono
      fun p hp ↦ Prod.ext hp rfl
  rw [← Measure.snd_compProd, Measure.snd,
    Measure.map_map (hT.prodMk measurable_id') measurable_snd, Function.comp_def,
    Measure.map_congr hae, Measure.map_id]

/-- **Uniqueness of the disintegration along a map.** If a finite kernel `η` is concentrated on the
fibres of a measurable map `T` and averages to `μ` over the law of `T`, then the conditional
distribution `condDistrib id T μ` agrees with `η` almost everywhere for the law of `T`. -/
theorem condDistrib_id_ae_eq_of_ae_ae [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure μ]
    (hT : Measurable T) {η : Kernel S X} [IsFiniteKernel η]
    (hfib : ∀ᵐ s ∂μ.map T, ∀ᵐ x ∂η s, T x = s) (hcomp : η ∘ₘ μ.map T = μ) :
    condDistrib id T μ =ᵐ[μ.map T] η := by
  have h := map_prodMk_comp_eq_compProd_of_ae_ae hT hfib
  rw [hcomp] at h
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hT measurable_id h

end Fibres

end ProbabilityTheory
