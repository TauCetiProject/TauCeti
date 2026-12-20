/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# `L²` sections of an orthogonal direct sum of Hermitian bundles

Let `E₁`, `E₂` be vector bundles over a second-countable base `B` whose fibres are inner product
spaces over `𝕜 = ℝ` or `ℂ`, with continuous fibre norms, and let
`TauCeti.HermitianSum 𝕜 E₁ E₂` be their direct sum with the orthogonal sum
`⟪(v₁, v₂), (w₁, w₂)⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of their metrics. This file identifies the space of
`L²` sections of the sum with the orthogonal direct sum of the spaces of `L²` sections of the
summands:

`L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`,

where `⊕₂` is the `L²` product `WithLp 2 (L²(E₁, μ) × L²(E₂, μ))`
(`TauCeti.LpSection.hermitianSumEquiv`). A section is sent to the pair of its components, and a
pair of sections to the section they form together.

Operators acting between orthogonal direct sums of bundles, such as the folded operator `d + d*`
of an elliptic complex or the block `[[P ⊗ 1, -(1 ⊗ Q*)], [1 ⊗ Q, P* ⊗ 1]]` of the external
product of two elliptic operators, are classical pseudodifferential operators between the sums,
while the Hilbert-space constructions of their realizations, such as Hermitian dilations and
graded tensor sums, act on the `L²` products of the spaces of sections of the summands. This unitary
moves operators between the two descriptions.

The fibrewise projections onto the summands and the isometric inclusions
`TauCeti.HermitianSum.inl`, `TauCeti.HermitianSum.inr` are continuous on total spaces, so they are
bundle maps continuous in charts over the identity of the base, and the unitary is assembled from
the transports along them (`TauCeti.LpSection.compBundleMap`,
`TauCeti.LpSection.compBundleMapₗᵢ`): a section is sent to its transports along the projections,
and a pair of sections to the sum of their transports along the inclusions. In the same way the
components of a section are measurable exactly when the section is
(`TauCeti.aestronglyMeasurableSection_hermitianSum_iff`).

## Main definitions

* `TauCeti.LpSection.hermitianSumEquiv`: the unitary `L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`.

## Main results

* `TauCeti.aestronglyMeasurableSection_hermitianSum_iff`: a section of the sum is a.e.-strongly
  measurable exactly when both of its components are.
* `TauCeti.memLp_norm_hermitianSum_toProd_fst`, `TauCeti.memLp_norm_hermitianSum_toProd_snd`,
  `TauCeti.memLp_norm_hermitianSum_toProd_symm`: `p`-integrability of the fibre norms of the
  components of a section, and of the section formed by two sections.
* `TauCeti.LpSection.hermitianSumEquiv_mk`, `TauCeti.LpSection.hermitianSumEquiv_symm_toLp_mk`:
  the unitary on classes of sections, in both directions.
* `TauCeti.LpSection.coeFn_hermitianSumEquiv_fst`, `TauCeti.LpSection.coeFn_hermitianSumEquiv_snd`,
  `TauCeti.LpSection.coeFn_hermitianSumEquiv_symm`: its representatives, almost everywhere.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 B : Type*} [RCLike 𝕜] {E₁ E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace 𝕜 (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace 𝕜 (E₂ x)]

/-! ### The projections and inclusions of the fibres -/

variable (𝕜 E₁ E₂) in
/-- The projection of a fibre of `HermitianSum 𝕜 E₁ E₂` onto the fibre of `E₁`, of norm at most
`1`. -/
private def fstL (x : B) : HermitianSum 𝕜 E₁ E₂ x →L[𝕜] E₁ x :=
  (LinearMap.fst 𝕜 (E₁ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap).mkContinuous 1
    fun v ↦ (one_mul ‖v‖).symm ▸ HermitianSum.norm_toProd_fst_le x v

variable (𝕜 E₁ E₂) in
/-- The projection of a fibre of `HermitianSum 𝕜 E₁ E₂` onto the fibre of `E₂`, of norm at most
`1`. -/
private def sndL (x : B) : HermitianSum 𝕜 E₁ E₂ x →L[𝕜] E₂ x :=
  (LinearMap.snd 𝕜 (E₁ x) (E₂ x) ∘ₗ (HermitianSum.toProd x).toLinearMap).mkContinuous 1
    fun v ↦ (one_mul ‖v‖).symm ▸ HermitianSum.norm_toProd_snd_le x v

private theorem fstL_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) :
    fstL 𝕜 E₁ E₂ x v = (HermitianSum.toProd x v).1 :=
  (rfl)

private theorem sndL_apply (x : B) (v : HermitianSum 𝕜 E₁ E₂ x) :
    sndL 𝕜 E₁ E₂ x v = (HermitianSum.toProd x v).2 :=
  (rfl)

private theorem inl_add_inr (x : B) (v : E₁ x) (w : E₂ x) :
    HermitianSum.inl 𝕜 E₂ x v + HermitianSum.inr 𝕜 E₁ x w = (HermitianSum.toProd x).symm (v, w) :=
  (HermitianSum.toProd x).injective (by simp)

/-! ### The projections and inclusions as bundle maps -/

variable [TopologicalSpace B] {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]
  [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [TopologicalSpace (TotalSpace V₁ E₁)]
  [TopologicalSpace (TotalSpace V₂ E₂)] [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]
  [VectorBundle 𝕜 V₁ E₁] [VectorBundle 𝕜 V₂ E₂]

/-- A family of fibre maps over the identity of the base that is continuous on total spaces is
continuous in charts. -/
private theorem isContinuousBundleMap_id_of_continuous {F F' : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E E' : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [TopologicalSpace (TotalSpace F' E')]
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace 𝕜 (E' x)] [FiberBundle F' E']
    [VectorBundle 𝕜 F' E'] {A : ∀ x, E x →L[𝕜] E' x}
    (hA : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (A z.proj z.snd)) :
    IsContinuousBundleMap 𝕜 F F' id A := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  -- The image under `A` of the chart section through `v` is a continuous section.
  have h : ContinuousOn (fun y ↦ TotalSpace.mk' F' y (A y (e.symm y v)))
      (e.baseSet ∩ e'.baseSet) :=
    hA.comp_continuousOn (e.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun y (hy : y ∈ e.baseSet ∩ e'.baseSet) ↦ ⟨hy.1, mem_univ _⟩)
  refine ((e'.continuousOn_section_iff inter_subset_right).1 h).congr fun y hy ↦ ?_
  simp [e'.continuousLinearMapAt_apply_of_mem 𝕜 hy.2, e.symmL_apply hy.1]

-- The total space of `HermitianSum 𝕜 E₁ E₂` is that of `E₁ ×ᵇ E₂`, embedded in the product of the
-- total spaces of the summands.
private theorem isContinuousBundleMap_fstL :
    IsContinuousBundleMap 𝕜 (V₁ × V₂) V₁ id (fstL 𝕜 E₁ E₂) :=
  isContinuousBundleMap_id_of_continuous
    (continuous_fst.comp (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous)

private theorem isContinuousBundleMap_sndL :
    IsContinuousBundleMap 𝕜 (V₁ × V₂) V₂ id (sndL 𝕜 E₁ E₂) :=
  isContinuousBundleMap_id_of_continuous
    (continuous_snd.comp (FiberBundle.Prod.isInducing_diag V₁ E₁ V₂ E₂).continuous)

variable (E₂ V₂) in
private theorem isContinuousBundleMap_inl :
    IsContinuousBundleMap 𝕜 V₁ (V₁ × V₂) (E := E₁) (E' := HermitianSum 𝕜 E₁ E₂) id
      fun x ↦ (HermitianSum.inl 𝕜 E₂ x).toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (HermitianSum.continuous_totalSpaceMk_inl V₂)

variable (E₁ V₁) in
private theorem isContinuousBundleMap_inr :
    IsContinuousBundleMap 𝕜 V₂ (V₁ × V₂) (E := E₂) (E' := HermitianSum 𝕜 E₁ E₂) id
      fun x ↦ (HermitianSum.inr 𝕜 E₁ x).toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (HermitianSum.continuous_totalSpaceMk_inr V₁)

variable [MeasurableSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] {μ : Measure B}

omit [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] in
private theorem exists_ae_norm_fstL_le : ∃ C, ∀ᵐ x ∂μ, ‖fstL 𝕜 E₁ E₂ x‖ ≤ C :=
  ⟨1, ae_of_all _ fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

omit [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] in
private theorem exists_ae_norm_sndL_le : ∃ C, ∀ᵐ x ∂μ, ‖sndL 𝕜 E₁ E₂ x‖ ≤ C :=
  ⟨1, ae_of_all _ fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩

/-! ### Measurability and integrability -/

/-- **Measurability of sections of an orthogonal direct sum.** A section of
`HermitianSum 𝕜 E₁ E₂` is a.e.-strongly measurable exactly when both of its components are. -/
theorem aestronglyMeasurableSection_hermitianSum_iff {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x} :
    AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s ↔
      AEStronglyMeasurableSection 𝕜 V₁ μ (fun x ↦ (HermitianSum.toProd x (s x)).1) ∧
        AEStronglyMeasurableSection 𝕜 V₂ μ (fun x ↦ (HermitianSum.toProd x (s x)).2) := by
  -- The components are the transports of `s` along the projections, and `s` is the sum of the
  -- transports of its components along the inclusions.
  have hid := (MeasurePreserving.id μ).quasiMeasurePreserving
  refine ⟨fun hs ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · simpa only [id_eq, fstL_apply] using hs.comp_bundleMap isContinuousBundleMap_fstL hid
  · simpa only [id_eq, sndL_apply] using hs.comp_bundleMap isContinuousBundleMap_sndL hid
  refine ((h₁.comp_bundleMap (isContinuousBundleMap_inl E₂ V₂) hid).add
    (h₂.comp_bundleMap (isContinuousBundleMap_inr E₁ V₁) hid)).congr (.of_forall fun x ↦ ?_)
  simp only [id, LinearIsometry.coe_toContinuousLinearMap, inl_add_inr, Prod.mk.eta,
    LinearEquiv.symm_apply_apply]

variable [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂]

omit [ContinuousFiberNorm V₂ E₂] in
/-- The first component of a measurable section of `HermitianSum 𝕜 E₁ E₂` with `p`-integrable
fibre norm has `p`-integrable fibre norm. -/
theorem memLp_norm_hermitianSum_toProd_fst {p : ENNReal} {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x}
    (hs : AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    MemLp (fun x ↦ ‖(HermitianSum.toProd x (s x)).1‖) p μ := by
  simpa only [id_eq, fstL_apply] using memLp_norm_comp_bundleMap isContinuousBundleMap_fstL
    (.id μ) exists_ae_norm_fstL_le.choose_spec hs hsp

omit [ContinuousFiberNorm V₁ E₁] in
/-- The second component of a measurable section of `HermitianSum 𝕜 E₁ E₂` with `p`-integrable
fibre norm has `p`-integrable fibre norm. -/
theorem memLp_norm_hermitianSum_toProd_snd {p : ENNReal} {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x}
    (hs : AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    MemLp (fun x ↦ ‖(HermitianSum.toProd x (s x)).2‖) p μ := by
  simpa only [id_eq, sndL_apply] using memLp_norm_comp_bundleMap isContinuousBundleMap_sndL
    (.id μ) exists_ae_norm_sndL_le.choose_spec hs hsp

/-- The section of `HermitianSum 𝕜 E₁ E₂` formed by a pair of measurable sections of `E₁` and `E₂`
with `p`-integrable fibre norms has `p`-integrable fibre norm. -/
theorem memLp_norm_hermitianSum_toProd_symm {p : ENNReal} {s₁ : ∀ x, E₁ x} {s₂ : ∀ x, E₂ x}
    (h₁ : AEStronglyMeasurableSection 𝕜 V₁ μ s₁) (h₁p : MemLp (fun x ↦ ‖s₁ x‖) p μ)
    (h₂ : AEStronglyMeasurableSection 𝕜 V₂ μ s₂) (h₂p : MemLp (fun x ↦ ‖s₂ x‖) p μ) :
    MemLp (fun x ↦ ‖(HermitianSum.toProd (𝕜 := 𝕜) x).symm (s₁ x, s₂ x)‖) p μ := by
  -- The section is the sum of the transports of `s₁` and `s₂` along the isometric inclusions.
  have hid := (MeasurePreserving.id μ).quasiMeasurePreserving
  simpa only [id, LinearIsometry.coe_toContinuousLinearMap, inl_add_inr] using
    memLp_norm_add (h₁.comp_bundleMap (isContinuousBundleMap_inl E₂ V₂) hid)
      (memLp_norm_comp_bundleMap (isContinuousBundleMap_inl E₂ V₂) (.id μ)
        (ae_of_all _ fun x ↦ (HermitianSum.inl 𝕜 E₂ x).norm_toContinuousLinearMap_le) h₁ h₁p)
      (h₂.comp_bundleMap (isContinuousBundleMap_inr E₁ V₁) hid)
      (memLp_norm_comp_bundleMap (isContinuousBundleMap_inr E₁ V₁) (.id μ)
        (ae_of_all _ fun x ↦ (HermitianSum.inr 𝕜 E₁ x).norm_toContinuousLinearMap_le) h₂ h₂p)

namespace LpSection

/-! ### The forward and inverse maps -/

variable (μ) in
/-- The first component of an `L²` section of the sum: its transport along the projection onto
`E₁`. -/
private def toFst :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ →L[𝕜] LpSection 𝕜 V₁ E₁ 2 μ :=
  compBundleMap 2 (.id μ) _ isContinuousBundleMap_fstL exists_ae_norm_fstL_le

variable (μ) in
/-- The second component of an `L²` section of the sum: its transport along the projection onto
`E₂`. -/
private def toSnd :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ →L[𝕜] LpSection 𝕜 V₂ E₂ 2 μ :=
  compBundleMap 2 (.id μ) _ isContinuousBundleMap_sndL exists_ae_norm_sndL_le

/-- The `L²` section of the sum formed by `g₁` and `g₂`: the sum of their transports along the
isometric inclusions. -/
private def pair (g₁ : LpSection 𝕜 V₁ E₁ 2 μ) (g₂ : LpSection 𝕜 V₂ E₂ 2 μ) :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ :=
  compBundleMapₗᵢ 2 (.id μ) _ (isContinuousBundleMap_inl E₂ V₂) g₁ +
    compBundleMapₗᵢ 2 (.id μ) _ (isContinuousBundleMap_inr E₁ V₁) g₂

private theorem coeFn_toFst (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, toFst μ f x = (HermitianSum.toProd x (f x)).1 := by
  simpa only [toFst, id_eq, fstL_apply] using
    coeFn_compBundleMap (.id μ) isContinuousBundleMap_fstL exists_ae_norm_fstL_le f

private theorem coeFn_toSnd (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, toSnd μ f x = (HermitianSum.toProd x (f x)).2 := by
  simpa only [toSnd, id_eq, sndL_apply] using
    coeFn_compBundleMap (.id μ) isContinuousBundleMap_sndL exists_ae_norm_sndL_le f

private theorem coeFn_pair (g₁ : LpSection 𝕜 V₁ E₁ 2 μ) (g₂ : LpSection 𝕜 V₂ E₂ 2 μ) :
    ∀ᵐ x ∂μ, pair g₁ g₂ x = (HermitianSum.toProd x).symm (g₁ x, g₂ x) := by
  filter_upwards [coeFn_add (compBundleMapₗᵢ 2 (.id μ) _ (isContinuousBundleMap_inl E₂ V₂) g₁)
      (compBundleMapₗᵢ 2 (.id μ) _ (isContinuousBundleMap_inr E₁ V₁) g₂),
    coeFn_compBundleMapₗᵢ (.id μ) (isContinuousBundleMap_inl E₂ V₂) g₁,
    coeFn_compBundleMapₗᵢ (.id μ) (isContinuousBundleMap_inr E₁ V₁) g₂] with x h h₁ h₂
  dsimp only [id_eq] at h₁ h₂
  exact h.trans (by rw [h₁, h₂, inl_add_inr])

private theorem pair_toFst_toSnd (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    pair (toFst μ f) (toSnd μ f) = f := by
  refine ext _ _ ?_
  filter_upwards [coeFn_pair (toFst μ f) (toSnd μ f), coeFn_toFst f, coeFn_toSnd f]
    with x h h₁ h₂
  simp [h, h₁, h₂]

private theorem toFst_pair (g₁ : LpSection 𝕜 V₁ E₁ 2 μ) (g₂ : LpSection 𝕜 V₂ E₂ 2 μ) :
    toFst μ (pair g₁ g₂) = g₁ := by
  refine ext _ _ ?_
  filter_upwards [coeFn_toFst (pair g₁ g₂), coeFn_pair g₁ g₂] with x h₁ h
  simp [h₁, h]

private theorem toSnd_pair (g₁ : LpSection 𝕜 V₁ E₁ 2 μ) (g₂ : LpSection 𝕜 V₂ E₂ 2 μ) :
    toSnd μ (pair g₁ g₂) = g₂ := by
  refine ext _ _ ?_
  filter_upwards [coeFn_toSnd (pair g₁ g₂), coeFn_pair g₁ g₂] with x h₂ h
  simp [h₂, h]

/-- The pair of components of an `L²` section of the sum has the same norm as the section, by the
orthogonality of the sum: both squared norms are `∫ ‖(f x).1‖² + ∫ ‖(f x).2‖²`. -/
private theorem norm_toLp_toFst_toSnd (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ‖WithLp.toLp 2 (toFst μ f, toSnd μ f)‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h₁ := (memLp_norm (toFst μ f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h₂ := (memLp_norm (toSnd μ f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_norm] at h₁ h₂
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_sq_eq_integral,
    norm_sq_eq_integral, norm_sq_eq_integral, ← integral_add h₁ h₂]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toFst f, coeFn_toSnd f] with x hx₁ hx₂
  rw [hx₁, hx₂, HermitianSum.norm_sq_apply]

/-! ### The unitary -/

/-- **`L²` sections of an orthogonal direct sum.** The space of `L²` sections of
`HermitianSum 𝕜 E₁ E₂`, the direct sum of `E₁` and `E₂` with the orthogonal sum of their metrics,
is the orthogonal direct sum `WithLp 2 (L²(E₁, μ) × L²(E₂, μ))` of the spaces of `L²` sections of
`E₁` and `E₂`: a section is sent to the pair of its components. -/
def hermitianSumEquiv :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ ≃ₗᵢ[𝕜]
      WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ) where
  toFun f := WithLp.toLp 2 (toFst μ f, toSnd μ f)
  invFun g := pair g.fst g.snd
  map_add' f g := by
    rw [map_add, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]
  map_smul' c f := by
    rw [map_smul, map_smul, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk]
  left_inv f := by
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using pair_toFst_toSnd f
  right_inv g := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, toFst_pair, toSnd_pair]
  norm_map' := norm_toLp_toFst_toSnd

private theorem hermitianSumEquiv_apply (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    hermitianSumEquiv f = WithLp.toLp 2 (toFst μ f, toSnd μ f) :=
  (rfl)

private theorem hermitianSumEquiv_symm_apply
    (g : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ)) :
    hermitianSumEquiv.symm g = pair g.fst g.snd :=
  (rfl)

/-- The first component of the image under `TauCeti.LpSection.hermitianSumEquiv` of an `L²`
section of the sum is its first component, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_fst (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, (hermitianSumEquiv f).fst x = (HermitianSum.toProd x (f x)).1 := by
  rw [hermitianSumEquiv_apply, WithLp.toLp_fst]
  exact coeFn_toFst f

/-- The second component of the image under `TauCeti.LpSection.hermitianSumEquiv` of an `L²`
section of the sum is its second component, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_snd (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, (hermitianSumEquiv f).snd x = (HermitianSum.toProd x (f x)).2 := by
  rw [hermitianSumEquiv_apply, WithLp.toLp_snd]
  exact coeFn_toSnd f

/-- The inverse of `TauCeti.LpSection.hermitianSumEquiv` sends a pair of `L²` sections to the
section of the sum they form, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_symm
    (g : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ)) :
    ∀ᵐ x ∂μ, hermitianSumEquiv.symm g x = (HermitianSum.toProd x).symm (g.fst x, g.snd x) := by
  rw [hermitianSumEquiv_symm_apply]
  exact coeFn_pair g.fst g.snd

/-- The inverse of `TauCeti.LpSection.hermitianSumEquiv` sends a pair of classes of sections of
`E₁` and `E₂` to the class of the section of the sum they form. -/
@[simp]
theorem hermitianSumEquiv_symm_toLp_mk {s₁ : ∀ x, E₁ x} {s₂ : ∀ x, E₂ x}
    (h₁ : AEStronglyMeasurableSection 𝕜 V₁ μ s₁) (h₁p : MemLp (fun x ↦ ‖s₁ x‖) 2 μ)
    (h₂ : AEStronglyMeasurableSection 𝕜 V₂ μ s₂) (h₂p : MemLp (fun x ↦ ‖s₂ x‖) 2 μ) :
    hermitianSumEquiv.symm (WithLp.toLp 2 (mk s₁ h₁ h₁p, mk s₂ h₂ h₂p)) =
      mk (fun x ↦ (HermitianSum.toProd (𝕜 := 𝕜) x).symm (s₁ x, s₂ x))
        (aestronglyMeasurableSection_hermitianSum_iff.2 ⟨h₁, h₂⟩)
        (memLp_norm_hermitianSum_toProd_symm h₁ h₁p h₂ h₂p) := by
  refine ext _ _ ?_
  filter_upwards [coeFn_hermitianSumEquiv_symm (WithLp.toLp 2 (mk s₁ h₁ h₁p, mk s₂ h₂ h₂p)),
    coeFn_mk h₁ h₁p, coeFn_mk h₂ h₂p,
    coeFn_mk (aestronglyMeasurableSection_hermitianSum_iff.2 ⟨h₁, h₂⟩)
      (memLp_norm_hermitianSum_toProd_symm h₁ h₁p h₂ h₂p)] with x h hx₁ hx₂ h'
  rw [h, WithLp.toLp_fst, WithLp.toLp_snd, hx₁, hx₂, h']

/-- `TauCeti.LpSection.hermitianSumEquiv` sends the class of a section of the sum to the pair of
the classes of its components. -/
@[simp]
theorem hermitianSumEquiv_mk {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x}
    (hs : AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s) (hsp : MemLp (fun x ↦ ‖s x‖) 2 μ) :
    hermitianSumEquiv (mk s hs hsp) =
      WithLp.toLp 2
        (mk (fun x ↦ (HermitianSum.toProd x (s x)).1)
          (aestronglyMeasurableSection_hermitianSum_iff.1 hs).1
          (memLp_norm_hermitianSum_toProd_fst hs hsp),
        mk (fun x ↦ (HermitianSum.toProd x (s x)).2)
          (aestronglyMeasurableSection_hermitianSum_iff.1 hs).2
          (memLp_norm_hermitianSum_toProd_snd hs hsp)) := by
  rw [← LinearIsometryEquiv.eq_symm_apply, hermitianSumEquiv_symm_toLp_mk]
  exact mk_eq_mk_iff.2 (.of_forall fun x ↦ by simp)

end LpSection

end TauCeti
