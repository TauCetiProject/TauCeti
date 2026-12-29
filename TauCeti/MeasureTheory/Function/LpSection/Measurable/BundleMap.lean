/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
public import TauCeti.Topology.VectorBundle.BundleMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Almost everywhere strongly measurable bundle maps

Let `E → M` and `E' → N` be vector bundles, let `ψ : N → M` be a map of the bases and let
`A y : E (ψ y) →L[𝕜] E' y` be a family of continuous linear maps, a *bundle map covering `ψ`*. It
is *a.e.-strongly measurable* (`TauCeti.AEStronglyMeasurableBundleMap`) when, for every vector `v`
of the model fibre of `E` and every pair of atlas charts, the coordinates of `A y` applied to the
vector with coordinates `v` are a.e.-strongly measurable. Bundle maps that are continuous in charts
(`TauCeti.IsContinuousBundleMap`) have this property.

Let `M` be second countable and `ψ` quasi-measure-preserving. Then `A` is a.e.-strongly measurable
exactly when it sends every a.e.-strongly measurable section `s` of `E` to an a.e.-strongly
measurable section `y ↦ A y (s (ψ y))` of `E'`
(`TauCeti.aestronglyMeasurableBundleMap_iff_forall_section`), a description that does not mention
charts. This is the regularity that a bundle map needs to act on `Lᵖ` sections
(`TauCeti.LpSection.compBundleMap`).

## Main definitions

* `TauCeti.AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A`: measurability in charts of a bundle map.

## Main results

* `TauCeti.IsContinuousBundleMap.aestronglyMeasurableBundleMap`: continuity in charts implies
  measurability.
* `TauCeti.AEStronglyMeasurableSection.comp_bundleMap`: transported measurable sections are
  measurable.
* `TauCeti.AEStronglyMeasurableBundleMap.add`, `TauCeti.AEStronglyMeasurableBundleMap.smul`,
  `TauCeti.AEStronglyMeasurableBundleMap.comp`, `TauCeti.AEStronglyMeasurableBundleMap.adjoint`:
  sums, scalar multiples, composites and fibrewise adjoints of measurable bundle maps are
  measurable.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, §XIII.16
  (measurable families of operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Measure Set Module
open scoped InnerProductSpace

namespace TauCeti

section Normed

variable {𝕜 M N P F F' F'' : Type*} [RCLike 𝕜]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  {E'' : P → Type*} [TopologicalSpace (TotalSpace F'' E'')] [∀ z, NormedAddCommGroup (E'' z)]
  [∀ z, NormedSpace 𝕜 (E'' z)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
  [MeasurableSpace N] {ν : Measure N} {ψ : N → M} {A A₂ : ∀ y, E (ψ y) →L[𝕜] E' y}

/-! ### Definition and closure under pointwise operations -/

variable (𝕜 F F') in
/-- A family of continuous linear maps `A y : E (ψ y) →L[𝕜] E' y`, a bundle map covering
`ψ : N → M`, is *a.e.-strongly measurable* for the measure `ν` on `N` when, for every atlas chart
`e` of `E`, every atlas chart `e'` of `E'` and every vector `v` of the model fibre of `E`, the
coordinates in `e'` of `A y` applied to the vector of `E (ψ y)` with coordinates `v` in `e` are
a.e.-strongly measurable for `ν` restricted to the set where both charts are defined. -/
def AEStronglyMeasurableBundleMap (ψ : N → M) (ν : Measure N) (A : ∀ y, E (ψ y) →L[𝕜] E' y) :
    Prop :=
  ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
    AEStronglyMeasurable (fun y ↦ e'.continuousLinearMapAt 𝕜 y (A y (e.symmL 𝕜 (ψ y) v)))
      (ν.restrict (ψ ⁻¹' e.baseSet ∩ e'.baseSet))

theorem aestronglyMeasurableBundleMap_iff :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A ↔
      ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
        (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
        AEStronglyMeasurable (fun y ↦ e'.continuousLinearMapAt 𝕜 y (A y (e.symmL 𝕜 (ψ y) v)))
          (ν.restrict (ψ ⁻¹' e.baseSet ∩ e'.baseSet)) :=
  Iff.rfl

namespace AEStronglyMeasurableBundleMap

/-- A bundle map almost everywhere equal to an a.e.-strongly measurable bundle map is a.e.-strongly
measurable. -/
protected theorem congr (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (h : ∀ᵐ y ∂ν, A y = A₂ y) : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A₂ :=
  fun e _ e' _ v ↦ (hA e e' v).congr (ae_restrict_of_ae (h.mono fun y hy ↦ by simp only [hy]))

variable (𝕜 F F' E E' ψ ν) in
/-- The zero bundle map is a.e.-strongly measurable. -/
protected theorem zero :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν (fun y ↦ (0 : E (ψ y) →L[𝕜] E' y)) :=
  fun e _ e' _ v ↦ by
    simpa only [_root_.zero_apply, map_zero] using aestronglyMeasurable_const

/-- The fibrewise sum of a.e.-strongly measurable bundle maps is a.e.-strongly measurable. -/
protected theorem add (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A₂) :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν (fun y ↦ A y + A₂ y) :=
  fun e _ e' _ v ↦ ((hA e e' v).add (hA₂ e e' v)).congr
    (.of_forall fun y ↦ by simp only [Pi.add_apply, _root_.add_apply, map_add])

/-- The product of an a.e.-strongly measurable scalar function and an a.e.-strongly measurable
bundle map is an a.e.-strongly measurable bundle map. -/
protected theorem smul {φ : N → 𝕜} (hφ : AEStronglyMeasurable φ ν)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν (fun y ↦ φ y • A y) :=
  fun e _ e' _ v ↦ ((hφ.mono_measure restrict_le_self).smul (hA e e' v)).congr
    (.of_forall fun y ↦ by simp only [Pi.smul_apply', _root_.smul_apply, map_smul])

/-- The composite `z ↦ A₂ z ∘ A (ψ₂ z)` of a.e.-strongly measurable bundle maps `A`, covering any
map `ψ`, and `A₂`, covering a quasi-measure-preserving map `ψ₂`, is a.e.-strongly measurable. -/
protected theorem comp [OpensMeasurableSpace N] [SecondCountableTopology N] [MeasurableSpace P]
    {ρ : Measure P} {ψ₂ : P → N} {A₂ : ∀ z, E' (ψ₂ z) →L[𝕜] E'' z}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' ψ₂ ρ A₂)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hψ₂ : QuasiMeasurePreserving ψ₂ ρ ν) :
    AEStronglyMeasurableBundleMap 𝕜 F F'' (ψ ∘ ψ₂) ρ (fun z ↦ (A₂ z).comp (A (ψ₂ z))) := by
  intro e _ e'' _ v
  cases isEmpty_or_nonempty N
  · have : IsEmpty P := Function.isEmpty ψ₂
    exact .of_subsingleton_dom
  -- Cover the domain by the parts lying over the base sets of countably many charts `e'` of the
  -- middle bundle. On each part, the chart expression of the composite is that of `A₂` applied to
  -- that of `A`, and the former is continuous in the vector and measurable in the point.
  obtain ⟨p, hp⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ F' E' (B := N)
  have hcover : (ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet =
      ⋃ n, (ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet ∩
        ψ₂ ⁻¹' (trivializationAt F' E' (p n)).baseSet := by
    rw [← inter_iUnion, ← preimage_iUnion, hp, preimage_univ, inter_univ]
  rw [hcover, aestronglyMeasurable_iUnion_iff]
  intro n
  set e' := trivializationAt F' E' (p n)
  have hsub : (ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet ∩ ψ₂ ⁻¹' e'.baseSet ⊆
      ψ₂ ⁻¹' (ψ ⁻¹' e.baseSet ∩ e'.baseSet) := fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hsub₂ : (ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet ∩ ψ₂ ⁻¹' e'.baseSet ⊆
      ψ₂ ⁻¹' e'.baseSet ∩ e''.baseSet := fun _ hz ↦ ⟨hz.2, hz.1.2⟩
  have hc : AEStronglyMeasurable
      (fun z ↦ e'.continuousLinearMapAt 𝕜 (ψ₂ z) (A (ψ₂ z) (e.symmL 𝕜 (ψ (ψ₂ z)) v)))
      (ρ.restrict ((ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet ∩ ψ₂ ⁻¹' e'.baseSet)) :=
    ((hA e e' v).comp_quasiMeasurePreserving (hψ₂.restrict (mapsTo_preimage _ _))).mono_measure
      (restrict_mono hsub le_rfl)
  refine (hc.apply_of_forall_of_continuousAt
    (g := fun z w ↦ e''.continuousLinearMapAt 𝕜 z (A₂ z (e'.symmL 𝕜 (ψ₂ z) w)))
    (fun w ↦ (hA₂ e' e'' w).mono_measure (restrict_mono hsub₂ le_rfl))
    (ae_of_all _ fun z ↦ ((e''.continuousLinearMapAt 𝕜 z).continuous.comp
      ((A₂ z).continuous.comp (e'.symmL 𝕜 (ψ₂ z)).continuous)).continuousAt)).congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem₀
    (hψ₂.aemeasurable.nullMeasurableSet_preimage e'.open_baseSet.measurableSet))] with z hz
  -- The two sides differ by unfolding `ψ ∘ ψ₂` inside the fibre, which `rw` cannot reach.
  rw [e'.symmL_continuousLinearMapAt hz, ContinuousLinearMap.comp_apply]
  rfl

end AEStronglyMeasurableBundleMap

/-! ### Bundle maps continuous in charts -/

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- A bundle map continuous in charts, covering an a.e.-measurable map, is a.e.-strongly
measurable. -/
theorem IsContinuousBundleMap.aestronglyMeasurableBundleMap [OpensMeasurableSpace N]
    [SecondCountableTopologyEither N F']
    (hA : IsContinuousBundleMap 𝕜 F F' ψ A) (hψ : AEMeasurable ψ ν) :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A := by
  intro e _ e' _ v
  -- `ψ` is only a.e.-measurable, so replace the domain by a measurable subset of full measure.
  obtain ⟨S, hSsub, hS, hSae⟩ := ((hψ.nullMeasurableSet_preimage
    e.open_baseSet.measurableSet).inter
    e'.open_baseSet.measurableSet.nullMeasurableSet).exists_measurable_subset_ae_eq
  rw [← restrict_congr_set hSae]
  exact ((isContinuousBundleMap_iff.1 hA e e' v).mono hSsub).aestronglyMeasurable hS

/-! ### Action on sections -/

variable [SecondCountableTopology M]

/-- An a.e.-strongly measurable bundle map, covering a quasi-measure-preserving map, transports
a.e.-strongly measurable sections to a.e.-strongly measurable sections. -/
theorem AEStronglyMeasurableSection.comp_bundleMap
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hψ : QuasiMeasurePreserving ψ ν μ)
    {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s) :
    AEStronglyMeasurableSection 𝕜 F' ν (fun y ↦ A y (s (ψ y))) := by
  cases isEmpty_or_nonempty M
  · have : IsEmpty N := Function.isEmpty ψ
    exact .of_isEmpty _
  obtain ⟨p, hp⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ F E (B := M)
  refine .mk fun e' _ ↦ ?_
  have hcover : e'.baseSet = ⋃ n, ψ ⁻¹' (trivializationAt F E (p n)).baseSet ∩ e'.baseSet := by
    rw [← iUnion_inter, ← preimage_iUnion, hp, preimage_univ, univ_inter]
  rw [hcover, aestronglyMeasurable_iUnion_iff]
  intro n
  -- On the part of the base set of `e'` lying over the base set of `e`, the coordinates of the
  -- transported section in `e'` are the coordinates of `s ∘ ψ` in `e` followed by the chart
  -- expression of the bundle map, which is continuous in the vector and measurable in the point.
  set e := trivializationAt F E (p n)
  -- The coordinates of `s ∘ ψ` in `e`, on the preimage of the base set of `e`.
  have hc : AEStronglyMeasurable (fun y ↦ e.continuousLinearMapAt 𝕜 (ψ y) (s (ψ y)))
      (ν.restrict (ψ ⁻¹' e.baseSet ∩ e'.baseSet)) :=
    ((hs.aestronglyMeasurable_continuousLinearMapAt e).comp_quasiMeasurePreserving
      (hψ.restrict (mapsTo_preimage _ _))).mono_measure (restrict_mono inter_subset_left le_rfl)
  refine (hc.apply_of_forall_of_continuousAt
    (g := fun y w ↦ e'.continuousLinearMapAt 𝕜 y (A y (e.symmL 𝕜 (ψ y) w)))
    (fun w ↦ hA e e' w)
    (ae_of_all _ fun y ↦ ((e'.continuousLinearMapAt 𝕜 y).continuous.comp
      ((A y).continuous.comp (e.symmL 𝕜 (ψ y)).continuous)).continuousAt)).congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem₀
    (hψ.aemeasurable.nullMeasurableSet_preimage e.open_baseSet.measurableSet))] with y hy
  rw [e.symmL_continuousLinearMapAt hy]

/-- **Measurability of a bundle map, without charts**: a bundle map covering a
quasi-measure-preserving map is a.e.-strongly measurable exactly when it transports a.e.-strongly
measurable sections to a.e.-strongly measurable sections. -/
theorem aestronglyMeasurableBundleMap_iff_forall_section (hψ : QuasiMeasurePreserving ψ ν μ) :
    AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A ↔ ∀ s : ∀ x, E x,
      AEStronglyMeasurableSection 𝕜 F μ s →
        AEStronglyMeasurableSection 𝕜 F' ν (fun y ↦ A y (s (ψ y))) :=
  ⟨fun hA _ hs ↦ hs.comp_bundleMap hA hψ, fun h e _ e' _ v ↦
    ((h _ (e.aestronglyMeasurableSection_symmL v)).aestronglyMeasurable_continuousLinearMapAt
      e').mono_measure (restrict_mono inter_subset_right le_rfl)⟩

namespace AEStronglyMeasurableBundleMap

variable (𝕜 F E μ) in
/-- The identity bundle map is a.e.-strongly measurable. -/
protected theorem id :
    AEStronglyMeasurableBundleMap 𝕜 F F id μ (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) :=
  (aestronglyMeasurableBundleMap_iff_forall_section (.id μ)).2 fun _ hs ↦ hs

end AEStronglyMeasurableBundleMap

end Normed

/-! ### Fibrewise adjoints -/

section Inner

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [∀ x, CompleteSpace (E x)] [ContinuousFiberNorm F E]
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [∀ x, CompleteSpace (E' x)] [ContinuousFiberNorm F' E']
  {μ : Measure B} {A : ∀ x, E x →L[𝕜] E' x}

/-- **The fibrewise adjoint of a measurable bundle map** over the identity of the base, out of a
bundle of finite rank, is measurable when the fibre metrics are continuous. -/
protected theorem AEStronglyMeasurableBundleMap.adjoint [FiniteDimensional 𝕜 F]
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' id μ A) :
    AEStronglyMeasurableBundleMap 𝕜 F' F id μ (fun x ↦ ContinuousLinearMap.adjoint (A x)) := by
  refine (aestronglyMeasurableBundleMap_iff_forall_section (.id μ)).2 fun t ht ↦ ?_
  -- In a measurable isometric frame `Φ` of `E`, the coordinates of `x ↦ (A x)† (t x)` are the
  -- inner products `⟪A x (Φ x (b i)), t x⟫` with the images of the frame vectors.
  obtain ⟨Φ, hΦ⟩ := exists_isMeasurableIsometricFrame F E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)))
    finrank_euclideanSpace_fin
  let b := EuclideanSpace.basisFun (Fin (finrank 𝕜 F)) 𝕜
  refine (isMeasurableIsometricFrame_iff.1 (hΦ μ) _).2 ?_
  have hcoord (i : Fin (finrank 𝕜 F)) :
      AEStronglyMeasurable (fun x ↦ ⟪A x (Φ x (b i)), t x⟫_𝕜 • b i) μ :=
    ((((hΦ μ).aestronglyMeasurableSection_apply (f := fun _ ↦ b i)
      aestronglyMeasurable_const).comp_bundleMap hA (.id μ)).aestronglyMeasurable_inner
        ht).smul_const (b i)
  refine (Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ hcoord i).congr
    (.of_forall fun x ↦ ?_)
  calc ∑ i, ⟪A x (Φ x (b i)), t x⟫_𝕜 • b i
      = ∑ i, ⟪b i, (Φ x).symm (ContinuousLinearMap.adjoint (A x) (t x))⟫_𝕜 • b i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_right]
    _ = (Φ x).symm (ContinuousLinearMap.adjoint (A x) (t x)) := b.sum_repr' _

end Inner

end TauCeti
