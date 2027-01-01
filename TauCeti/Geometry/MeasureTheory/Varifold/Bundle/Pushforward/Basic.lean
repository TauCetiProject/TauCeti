/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Convergence
public import TauCeti.Topology.VectorBundle.GrassmannBundle.ImagePlane
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Map
import TauCeti.Analysis.Normed.Module.ContinuousSMul
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.VectorBundle.GrassmannBundle.LinearEquiv
import TauCeti.Topology.VectorBundle.Hom

/-!
# Push-forward of varifolds on Grassmann bundles

Let `E → B` and `E' → B'` be real vector bundles whose fibres are real inner product spaces, and let
`f : B → B'` be covered by continuous linear maps `A_x : E_x →L[ℝ] E'_{f x}`. For a `C¹` map between
Riemannian manifolds, `A_x` is the differential `df_x`; that case is
`TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Pushforward.Manifold`. The **push-forward** of a
measure `V` on `G_k(E)`, for instance a `k`-varifold, is the measure on `G_k(E')` with

`f_# V (s) = ∫ 1_s(f x, A_x S) J_S A_x dV(x, S)`,

where `J_S A_x` is the Jacobian of `A_x` along the plane `S` (`TauCeti.grassmannBundle.jacobian`).
Where `J_S A_x = 0` the image `A_x S` is not a `k`-plane and the integrand is taken to be `0`. This
is not the image of the measure `V` under a map of planes: the Jacobian accounts for the change of
`k`-dimensional volume.

The definition makes sense for all `f` and `A`. Most identities hold when both bundles have
continuous fibre norms (`TauCeti.ContinuousFiberNorm`), `f` is continuous and `A` is continuous in
the coordinates of the bundles. Even then the push-forward of a varifold need not be a varifold,
since it need not be finite on compact sets. It is one when `f` is proper on the support of `V`,
which is stated as: for every compact `K ⊆ B'`, the set `f⁻¹ K ∩ spt ‖V‖` is compact.
The ranks of the bundles are arbitrary; if the rank of `E'` is less than `k`, then `G_k(E')` is
empty and `f_# V = 0`.

## Main declarations

* `TauCeti.grassmannBundle.pushforward`: the push-forward `f_# V`.
* `TauCeti.grassmannBundle.lintegral_pushforward`, `TauCeti.grassmannBundle.integral_pushforward`,
  `TauCeti.grassmannBundle.pushforward_apply`: integrals against `f_# V`, and its values.
* `TauCeti.grassmannBundle.weight_pushforward_apply`: `‖f_# V‖(s) = ∫ J_S A_x dV(x, S)` over the
  planes at points of `f⁻¹ s`.
* `TauCeti.grassmannBundle.weight_pushforward_apply_le`: `‖f_# V‖(s) ≤ Cᵏ ‖V‖(f⁻¹ s)`.
* `TauCeti.grassmannBundle.pushforward_id`, `TauCeti.grassmannBundle.pushforward_comp`:
  functoriality.
* `TauCeti.grassmannBundle.pushforward_of_isometry`,
  `TauCeti.grassmannBundle.pushforward_linearIsometryEquiv`: for isometric fibre maps there is no
  density.
* `TauCeti.grassmannBundle.support_weight_pushforward_subset`,
  `TauCeti.grassmannBundle.support_weight_pushforward_eq`: the support of `f_# V`.
* `TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_pushforward`: `f_# V` is a varifold when `f` is
  proper on the support of `V`; `TauCeti.grassmannBundle.pushforward_lt_top_of_isCompact` is the
  statement for a single compact set.
* `TauCeti.grassmannBundle.varifoldTendsto_pushforward`: continuity under varifold convergence;
  `TauCeti.grassmannBundle.tendsto_integral_pushforward` is the statement for a single test
  function.

The corresponding theory for open subsets of Euclidean spaces, with planes in a fixed space, is
`TauCeti.Geometry.MeasureTheory.Varifold.Pushforward`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), §3.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function MeasureTheory Module Set Topology
open scoped CompactlySupported ENNReal

namespace TauCeti.grassmannBundle

variable {B B' B'' F F' F'' : Type*} {E : B → Type*} {E' : B' → Type*} {E'' : B'' → Type*}
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E')]
  [TopologicalSpace (TotalSpace F'' E'')]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)]
  [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)]
  [∀ b, NormedAddCommGroup (E'' b)] [∀ b, InnerProductSpace ℝ (E'' b)]
  [∀ b, FiniteDimensional ℝ (E'' b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [FiberBundle F'' E''] [VectorBundle ℝ F'' E''] {k : ℕ}
  {f : B → B'} {A : ∀ x, E x →L[ℝ] E' (f x)} {g : B' → B''} {A' : ∀ y, E' y →L[ℝ] E'' (g y)}
  {V V₁ V₂ : Measure (grassmannBundle F E k)}

/-! ### The push-forward -/

variable (F' f A) in
/-- The **push-forward** `f_# V` of a measure `V` on `G_k(E)`, for instance a `k`-varifold, along a
map `f : B → B'` covered by continuous linear maps `A_x : E_x →L[ℝ] E'_{f x}`: the image of
`J_S A_x dV(x, S)` under `(x, S) ↦ (f x, A_x S)`, where `J_S A_x` is the Jacobian of `A_x`
along `S`. Planes with `J_S A_x = 0`, for which `A_x S` is not a `k`-plane, do not contribute. -/
def pushforward (V : Measure (grassmannBundle F E k)) : Measure (grassmannBundle F' E' k) :=
  ((V.withDensity fun p ↦ ENNReal.ofReal (jacobian f A p)).comap
    (Subtype.val : {p : grassmannBundle F E k // jacobian f A p ≠ 0} → grassmannBundle F E k)).map
      (imagePlane F' f A)

variable (F' f A) in
/-- The defining formula of the push-forward. -/
theorem pushforward_def (V : Measure (grassmannBundle F E k)) :
    pushforward F' f A V = ((V.withDensity fun p ↦ ENNReal.ofReal (jacobian f A p)).comap
      (Subtype.val : {p : grassmannBundle F E k // jacobian f A p ≠ 0} →
        grassmannBundle F E k)).map (imagePlane F' f A) :=
  (rfl)

variable (F' f A) in
/-- The push-forward of the zero varifold is zero. -/
@[simp]
theorem pushforward_zero : pushforward F' f A (0 : Measure (grassmannBundle F E k)) = 0 := by
  rw [pushforward_def, withDensity_zero_left, Measure.comap_zero, Measure.map_zero]

/-- If `A_x` is not injective on `S` for almost every plane `(x, S)`, then `f_# V = 0`. -/
theorem pushforward_eq_zero_of_not_injOn
    (h : ∀ᵐ p ∂V, ¬ InjOn (A p.val.proj) (p.val.snd.range : Set (E p.val.proj))) :
    pushforward F' f A V = 0 := by
  have h₀ : (fun p : grassmannBundle F E k ↦ ENNReal.ofReal (jacobian f A p)) =ᵐ[V] 0 := by
    filter_upwards [h] with p hp
    rw [jacobian_eq_zero_iff.2 hp, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [pushforward_def, withDensity_congr_ae h₀, withDensity_zero, Measure.comap_zero,
    Measure.map_zero]

variable (f A V) in
/-- A bundle of rank less than `k` carries no nonzero `k`-varifold, so every push-forward to it is
zero. -/
theorem pushforward_eq_zero_of_finrank_lt (hk : finrank ℝ F' < k) :
    pushforward F' f A V = 0 := by
  have : IsEmpty (grassmannBundle F' E' k) := by
    refine ⟨fun q ↦ ?_⟩
    have hfin : finrank ℝ (E' q.val.proj) < k := by
      rwa [(VectorBundle.continuousLinearEquivAt ℝ F' E' q.val.proj).toLinearEquiv.finrank_eq]
    have hq := mem_grassmannBundle.1 q.property
    rw [Euclidean.grassmannian_eq_empty hfin] at hq
    exact Set.notMem_empty _ hq
  exact Measure.eq_zero_of_isEmpty _

/-! ### Constant Jacobian: the identity and isometric fibre maps -/

/-- If the Jacobian along every plane is the constant `c`, then `f_# V` is `c` times the image of
`V` under the map of planes. -/
theorem pushforward_eq_smul_map {c : ℝ} (hc : ∀ p : grassmannBundle F E k, jacobian f A p = c)
    {Φ : grassmannBundle F E k → grassmannBundle F' E' k} (hΦ : Measurable Φ)
    (h : ∀ p, imagePlane F' f A p = Φ p.val) :
    pushforward F' f A V = ENNReal.ofReal c • V.map Φ := by
  obtain rfl | hc₀ := eq_or_ne c 0
  · rw [pushforward_def]
    simp [hc]
  have huniv : {p : grassmannBundle F E k | jacobian f A p ≠ 0} = univ :=
    eq_univ_of_forall fun p ↦ (hc p).trans_ne hc₀
  have hs : MeasurableSet {p : grassmannBundle F E k | jacobian f A p ≠ 0} :=
    huniv ▸ MeasurableSet.univ
  rw [pushforward_def, show imagePlane F' f A = Φ ∘ Subtype.val from funext h,
    ← Measure.map_map hΦ measurable_subtypeVal]
  simp_rw [hc]
  rw [withDensity_const, ← Measure.map_smul _ hΦ.aemeasurable]
  exact congrArg (Measure.map Φ)
    ((map_comap_subtypeVal hs _).trans (by rw [huniv, Measure.restrict_univ]))

/-- **The identity**: `id_# V = V`. -/
@[simp]
theorem pushforward_id (V : Measure (grassmannBundle F E k)) :
    pushforward F id (fun x ↦ ContinuousLinearMap.id ℝ (E x)) V = V := by
  rw [pushforward_eq_smul_map jacobian_id measurable_id imagePlane_id, ENNReal.ofReal_one, one_smul,
    Measure.map_id]

section Continuity

variable [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] [ContinuousFiberNorm F'' E'']

section

variable (hf : Continuous f)
  (hA : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x) (A x)) x₀)
include hf hA

/-- **Isometric fibre maps**: if every `A_x` is an isometry, then `f_# V` is the image of `V` under
`(x, P) ↦ (f x, A_x P A_x†)` (`TauCeti.grassmannBundle.coe_imagePlane_of_isometry`), without any
density. -/
theorem pushforward_of_isometry (h : ∀ x, Isometry (A x)) :
    pushforward F' f A V = V.map fun p ↦ imagePlane F' f A
      ⟨p, (jacobian_eq_one_of_isometry (h _)).trans_ne one_ne_zero⟩ := by
  have hΦ : Continuous fun p : grassmannBundle F E k ↦ imagePlane F' f A
      ⟨p, (jacobian_eq_one_of_isometry (h _)).trans_ne one_ne_zero⟩ :=
    (continuous_imagePlane hf hA).comp (continuous_id.subtype_mk _)
  rw [pushforward_eq_smul_map (fun p ↦ jacobian_eq_one_of_isometry (h _)) hΦ.measurable fun _ ↦ rfl,
    ENNReal.ofReal_one, one_smul]

private theorem measurable_ofReal_jacobian :
    Measurable fun p : grassmannBundle F E k ↦ ENNReal.ofReal (jacobian f A p) :=
  (continuous_jacobian hf hA).measurable.ennreal_ofReal

private theorem measurableSet_jacobian_ne_zero :
    MeasurableSet {p : grassmannBundle F E k | jacobian f A p ≠ 0} :=
  (isOpen_setOf_jacobian_ne_zero hf hA).measurableSet

/-- **Integrals against a push-forward** of nonnegative functions:
`∫ φ d(f_# V) = ∫ J_S A_x φ(f x, A_x S) dV(x, S)`, the integrand being `0` where `J_S A_x = 0`. -/
theorem lintegral_pushforward {φ : grassmannBundle F' E' k → ℝ≥0∞}
    (hφ : AEMeasurable φ (pushforward F' f A V)) :
    ∫⁻ q, φ q ∂pushforward F' f A V =
      ∫⁻ p, if h : jacobian f A p ≠ 0 then
        ENNReal.ofReal (jacobian f A p) * φ (imagePlane F' f A ⟨p, h⟩) else 0 ∂V := by
  have hs := measurableSet_jacobian_ne_zero (F := F) (F' := F') (k := k) hf hA
  let ψ (p : grassmannBundle F E k) : ℝ≥0∞ :=
    if h : jacobian f A p ≠ 0 then φ (imagePlane F' f A ⟨p, h⟩) else 0
  have hψ (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
      φ (imagePlane F' f A p) = ψ p := by simp [ψ, p.property]
  rw [pushforward_def] at hφ ⊢
  rw [lintegral_map' hφ (continuous_imagePlane hf hA).measurable.aemeasurable]
  refine (lintegral_congr hψ).trans ((lintegral_subtype_comap hs ψ).trans ?_)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    (measurable_ofReal_jacobian hf hA) ψ hs (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_indicator hs]
  refine lintegral_congr fun p ↦ ?_
  by_cases h : jacobian f A p = 0 <;> simp [ψ, h]

/-- **Integrals against a push-forward** of vector-valued functions:
`∫ φ d(f_# V) = ∫ J_S A_x φ(f x, A_x S) dV(x, S)`, the integrand being `0` where `J_S A_x = 0`. -/
theorem integral_pushforward {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : grassmannBundle F' E' k → H} (hφ : AEStronglyMeasurable φ (pushforward F' f A V)) :
    ∫ q, φ q ∂pushforward F' f A V =
      ∫ p, if h : jacobian f A p ≠ 0 then
        jacobian f A p • φ (imagePlane F' f A ⟨p, h⟩) else 0 ∂V := by
  have hs := measurableSet_jacobian_ne_zero (F := F) (F' := F') (k := k) hf hA
  let ψ (p : grassmannBundle F E k) : H :=
    if h : jacobian f A p ≠ 0 then φ (imagePlane F' f A ⟨p, h⟩) else 0
  have hψ (p : {p : grassmannBundle F E k // jacobian f A p ≠ 0}) :
      φ (imagePlane F' f A p) = ψ p := by simp [ψ, p.property]
  rw [pushforward_def] at hφ ⊢
  rw [integral_map (continuous_imagePlane hf hA).measurable.aemeasurable hφ]
  refine (integral_congr_ae (.of_forall hψ)).trans ((integral_subtype_comap hs ψ).trans ?_)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_ofReal_jacobian hf hA)
    (.of_forall fun p ↦ ENNReal.ofReal_lt_top) ψ hs,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
  · refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases h : jacobian f A p = 0 <;> simp [ψ, h, jacobian_nonneg]
  · simp [not_ne_iff.1 hp]

/-- **The push-forward of a set** `s` of planes is the integral of `J_S A_x` over the planes whose
image plane lies in `s`. -/
theorem pushforward_apply {s : Set (grassmannBundle F' E' k)} (hs : MeasurableSet s) :
    pushforward F' f A V s =
      ∫⁻ p in {p | ∃ h : jacobian f A p ≠ 0, imagePlane F' f A ⟨p, h⟩ ∈ s},
        ENNReal.ofReal (jacobian f A p) ∂V := by
  have hJ := measurableSet_jacobian_ne_zero (F := F) (F' := F') (k := k) hf hA
  have hm := (continuous_imagePlane (F := F) (k := k) hf hA).measurable
  have he : MeasurableEmbedding
      (Subtype.val : {p : grassmannBundle F E k // jacobian f A p ≠ 0} → _) := .subtypeVal hJ
  have hset : Subtype.val '' (imagePlane F' f A ⁻¹' s) =
      {p : grassmannBundle F E k | ∃ h : jacobian f A p ≠ 0, imagePlane F' f A ⟨p, h⟩ ∈ s} := by
    ext p
    simp
  rw [pushforward_def, Measure.map_apply hm hs, he.comap_apply, hset,
    withDensity_apply _ (hset ▸ he.measurableSet_image.2 (hm hs))]

/-- The push-forward is additive in the varifold. -/
theorem pushforward_add :
    pushforward F' f A (V₁ + V₂) = pushforward F' f A V₁ + pushforward F' f A V₂ := by
  refine Measure.ext fun s hs ↦ ?_
  simp only [add_apply, pushforward_apply hf hA hs, Measure.restrict_add,
    lintegral_add_measure]

/-- The push-forward commutes with multiplication by a constant. -/
theorem pushforward_smul (c : ℝ≥0∞) : pushforward F' f A (c • V) = c • pushforward F' f A V := by
  refine Measure.ext fun s hs ↦ ?_
  simp only [smul_apply, pushforward_apply hf hA hs, Measure.restrict_smul,
    lintegral_smul_measure]

/-! ### Weight -/

section Weight

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace B'] [BorelSpace B']

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Weight formula**: `‖f_# V‖(s)` is the integral of `J_S A_x` over the planes at the points of
`f⁻¹ s`. -/
theorem weight_pushforward_apply {s : Set B'} (hs : MeasurableSet s) :
    weight (pushforward F' f A V) s =
      ∫⁻ p in proj ⁻¹' (f ⁻¹' s), ENNReal.ofReal (jacobian f A p) ∂V := by
  have hs' := measurable_proj (F := F') (E := E') (k := k) hs
  have hset : {p : grassmannBundle F E k | ∃ h : jacobian f A p ≠ 0,
      imagePlane F' f A ⟨p, h⟩ ∈ proj ⁻¹' s} =
        {p | jacobian f A p ≠ 0} ∩ proj ⁻¹' (f ⁻¹' s) := by
    ext p
    simp only [mem_preimage, proj_imagePlane, exists_prop, mem_ofPred_eq, mem_inter_iff]
  have hJ := measurableSet_jacobian_ne_zero (F := F) (k := k) hf hA
  rw [weight_apply hs, pushforward_apply hf hA hs', hset, ← Measure.restrict_restrict hJ,
    ← lintegral_indicator hJ]
  refine lintegral_congr fun p ↦ ?_
  by_cases h : jacobian f A p = 0
  · rw [indicator_of_notMem (not_ne_iff.2 h), h, ENNReal.ofReal_zero]
  · exact indicator_of_mem h _

omit [MeasurableSpace B] [BorelSpace B] in
/-- **The weight of a push-forward** is the image under `f` of `J_S A_x dV(x, S)`. -/
theorem weight_pushforward :
    weight (pushforward F' f A V) =
      (V.withDensity fun p ↦ ENNReal.ofReal (jacobian f A p)).map (f ∘ proj) := by
  refine Measure.ext fun s hs ↦ ?_
  have hm : Measurable (f ∘ (proj : grassmannBundle F E k → B)) :=
    (hf.comp continuous_proj).measurable
  rw [weight_pushforward_apply hf hA hs, Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    preimage_comp]

/-- **Mass bound**: if `‖A_x‖ ≤ C` at the points `x` of the support of `V` with `f x ∈ s`, then
`‖f_# V‖(s) ≤ Cᵏ ‖V‖(f⁻¹ s)`. -/
theorem weight_pushforward_apply_le [HereditarilyLindelofSpace B] {s : Set B'}
    (hs : MeasurableSet s) {C : ℝ}
    (hC : ∀ x ∈ (weight V).support, f x ∈ s → ‖A x‖ ≤ C) :
    weight (pushforward F' f A V) s ≤ ENNReal.ofReal (C ^ k) * weight V (f ⁻¹' s) := by
  rw [weight_pushforward_apply hf hA hs, weight_apply (hf.measurable hs), ← setLIntegral_const]
  refine setLIntegral_mono_ae' (measurable_proj (hf.measurable hs)) ?_
  filter_upwards [ae_mem_support_weight (V := V)] with p hp hps
  rw [mem_preimage, proj_apply] at hps
  rw [proj_apply] at hp
  exact ENNReal.ofReal_le_ofReal ((jacobian_le_norm_pow _ _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hC _ hp hps) k))

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Restriction**: `(f_# V)⌞s = f_# (V⌞f⁻¹ s)`. -/
theorem pushforward_restrict {s : Set B'} (hs : MeasurableSet s) :
    pushforward F' f A (V.restrict (proj ⁻¹' (f ⁻¹' s))) =
      (pushforward F' f A V).restrict (proj ⁻¹' s) := by
  refine Measure.ext fun t ht ↦ ?_
  have hs' := measurable_proj (F := F') (E := E') (k := k) hs
  have hfs : MeasurableSet (proj ⁻¹' (f ⁻¹' s) : Set (grassmannBundle F E k)) :=
    (hf.comp continuous_proj).measurable hs
  rw [Measure.restrict_apply ht, pushforward_apply hf hA ht, pushforward_apply hf hA (ht.inter hs'),
    Measure.restrict_restrict' hfs]
  congr 2
  ext p
  simp

/-! ### Support and local finiteness -/

/-- If `f` is proper on the support of `V`, the support of `f_# V` is contained in the image of the
support of `V`. -/
theorem support_weight_pushforward_subset [HereditarilyLindelofSpace B] [T2Space B']
    [CompactlyCoherentSpace B']
    (hprop : ∀ K : Set B', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support)) :
    (weight (pushforward F' f A V)).support ⊆ f '' (weight V).support := by
  have hcl : IsClosed (f '' (weight V).support) :=
    Measure.isClosed_support.image_of_isCompact_inter_preimage hf.continuousOn subset_rfl
      fun K hK ↦ inter_comm _ (f ⁻¹' K) ▸ hprop K hK
  have hac : weight (pushforward F' f A V) ≪ (weight V).map f := by
    rw [weight_pushforward hf hA, weight_def, Measure.map_map hf.measurable measurable_proj]
    exact (withDensity_absolutelyContinuous _ _).map (hf.comp continuous_proj).measurable
  refine hac.support_mono.trans ?_
  rw [Measure.support_map_eq_closure_image _ Measure.support_mem_ae hf, hcl.closure_eq]

/-- If `A_x` is injective on `S` for almost every plane `(x, S)`, as it is for an immersion, then
the image of the support of `V` lies in the support of `f_# V`. -/
theorem image_support_subset_support_weight_pushforward
    (hinj : ∀ᵐ p ∂V, InjOn (A p.val.proj) (p.val.snd.range : Set (E p.val.proj))) :
    f '' (weight V).support ⊆ (weight (pushforward F' f A V)).support := by
  have hac : weight V ≪ (V.withDensity fun p ↦ ENNReal.ofReal (jacobian f A p)).map proj := by
    rw [weight_def]
    refine (withDensity_absolutelyContinuous'
      (measurable_ofReal_jacobian hf hA).aemeasurable ?_).map measurable_proj
    filter_upwards [hinj] with p hp
    exact (ENNReal.ofReal_pos.2 ((jacobian_nonneg f A p).lt_of_ne' (jacobian_ne_zero_iff.2 hp))).ne'
  rw [weight_pushforward hf hA, ← Measure.map_map hf.measurable measurable_proj]
  rintro _ ⟨x, hx, rfl⟩
  exact Measure.mem_support_map_of_continuousAt hf.measurable.aemeasurable hf.continuousAt
    (hac.support_mono hx)

/-- If `f` is proper on the support of `V` and `A_x` is injective on `S` for almost every plane
`(x, S)`, as it is for an immersion, then the support of `f_# V` is the image of the support of
`V`. -/
theorem support_weight_pushforward_eq [HereditarilyLindelofSpace B] [T2Space B']
    [CompactlyCoherentSpace B']
    (hprop : ∀ K : Set B', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support))
    (hinj : ∀ᵐ p ∂V, InjOn (A p.val.proj) (p.val.snd.range : Set (E p.val.proj))) :
    (weight (pushforward F' f A V)).support = f '' (weight V).support :=
  (support_weight_pushforward_subset hf hA hprop).antisymm
    (image_support_subset_support_weight_pushforward hf hA hinj)

omit [MeasurableSpace B'] [BorelSpace B'] in
/-- The push-forward of a varifold gives finite measure to a compact set `K` of planes, provided
that the points of the support of `V` that `f` sends to base points of `K` form a compact set. -/
theorem pushforward_lt_top_of_isCompact [FiniteDimensional ℝ F]
    [HereditarilyLindelofSpace B] [T2Space B'] [IsFiniteMeasureOnCompacts V]
    {K : Set (grassmannBundle F' E' k)} (hK : IsCompact K)
    (hprop : IsCompact (f ⁻¹' (proj '' K) ∩ (weight V).support)) :
    pushforward F' f A V K < ∞ := by
  borelize B'
  have hK' : IsCompact (proj '' K) := hK.image continuous_proj
  have hS : IsCompact (proj ⁻¹' (f ⁻¹' (proj '' K) ∩ (weight V).support) :
      Set (grassmannBundle F E k)) := (isProperMap_proj F E k).isCompact_preimage hprop
  refine (measure_mono (subset_preimage_image proj K)).trans_lt ?_
  rw [← weight_apply hK'.measurableSet, weight_pushforward_apply hf hA hK'.measurableSet]
  have hle : V.restrict (proj ⁻¹' (f ⁻¹' (proj '' K))) ≤
      V.restrict (proj ⁻¹' (f ⁻¹' (proj '' K) ∩ (weight V).support)) := by
    refine Measure.restrict_mono_ae ?_
    filter_upwards [ae_mem_support_weight (V := V)] with p hp hpK
    exact ⟨hpK, hp⟩
  refine (lintegral_mono' hle le_rfl).trans_lt ?_
  exact setLIntegral_lt_top_of_isCompact hS.measure_lt_top.ne hS
    (continuous_real_toNNReal.comp (continuous_jacobian hf hA))

omit [MeasurableSpace B'] [BorelSpace B'] in
/-- **The push-forward is a varifold**: if `f` is proper on the support of `V`, that is, the points
of the support that `f` sends into a compact set form a compact set, then `f_# V` is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_pushforward [FiniteDimensional ℝ F]
    [HereditarilyLindelofSpace B] [T2Space B'] [IsFiniteMeasureOnCompacts V]
    (hprop : ∀ K : Set B', IsCompact K → IsCompact (f ⁻¹' K ∩ (weight V).support)) :
    IsFiniteMeasureOnCompacts (pushforward F' f A V) :=
  ⟨fun _ hK ↦ pushforward_lt_top_of_isCompact hf hA hK (hprop _ (hK.image continuous_proj))⟩

end Weight

/-! ### Continuity under varifold convergence -/

/-- The product of the Jacobian and a bounded continuous function of the image plane, extended by
`0` to the planes where the Jacobian vanishes, is continuous. -/
private theorem continuous_jacobian_mul_comp_imagePlane {φ : grassmannBundle F' E' k → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ q, ‖φ q‖ ≤ C) :
    Continuous fun p : grassmannBundle F E k ↦ if h : jacobian f A p ≠ 0 then
      jacobian f A p • φ (imagePlane F' f A ⟨p, h⟩) else 0 := by
  have h : Continuous fun p : grassmannBundle F E k ↦ jacobian f A p •
      if h : jacobian f A p ≠ 0 then φ (imagePlane F' f A ⟨p, h⟩) else 0 := by
    refine (continuous_jacobian hf hA).smul_of_continuousOn_of_isBoundedUnder
      (continuousOn_iff_continuous_domRestrict.2 ?_) fun _ _ ↦
        isBoundedUnder_of ⟨max C 0, fun p ↦ ?_⟩
    · refine (hφ.comp (continuous_imagePlane hf hA)).congr fun p ↦ ?_
      simp only [Set.domRestrict_apply, dite_eq_left p.property, Function.comp_apply]
    · rw [Function.comp_apply]
      split_ifs with h
      · exact (hC _).trans (le_max_left _ _)
      · simp
  simpa only [smul_dite, smul_zero] using h

/-- **Continuity of the push-forward against one test function.** Let `V_n → V` be varifolds whose
supports all lie in a set `C`, and let `φ` be a compactly supported continuous function on `G_k(E')`
such that the points of `C` that `f` sends to base points of the support of `φ` form a compact set.
Then `∫ φ d(f_# V_n) → ∫ φ d(f_# V)`. -/
theorem tendsto_integral_pushforward [FiniteDimensional ℝ F] [T2Space B]
    [HereditarilyLindelofSpace B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {V : ℕ → Measure (grassmannBundle F E k)} {V₀ : Measure (grassmannBundle F E k)}
    (h : VarifoldTendsto V V₀) (φ : C_c(grassmannBundle F' E' k, ℝ)) {C : Set B}
    (hprop : IsCompact (f ⁻¹' (proj '' tsupport φ) ∩ C))
    (hV : ∀ n, (weight (V n)).support ⊆ C) (hV₀ : (weight V₀).support ⊆ C) :
    Tendsto (fun n ↦ ∫ q, φ q ∂pushforward F' f A (V n)) atTop
      (𝓝 (∫ q, φ q ∂pushforward F' f A V₀)) := by
  -- The planes over `C` that `f` sends over the support of `φ` form a compact set; cut off outside
  -- it.
  have : LocallyCompactSpace (grassmannBundle F E k) := inferInstance
  have : T2Space (grassmannBundle F E k) := inferInstance
  obtain ⟨χ, hχ, -, hχc, -⟩ := exists_continuous_one_zero_of_isCompact
    ((isProperMap_proj F E k).isCompact_preimage hprop) isClosed_empty (disjoint_empty _)
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let T : C_c(grassmannBundle F E k, ℝ) :=
    ⟨⟨fun p ↦ χ p * if h : jacobian f A p ≠ 0 then
        jacobian f A p • φ (imagePlane F' f A ⟨p, h⟩) else 0,
      χ.continuous.mul (continuous_jacobian_mul_comp_imagePlane hf hA φ.continuous hM)⟩,
      hχc.mul_right⟩
  have key (U : Measure (grassmannBundle F E k)) (hU : (weight U).support ⊆ C) :
      ∫ q, φ q ∂pushforward F' f A U = ∫ p, T p ∂U := by
    refine (integral_pushforward hf hA (φ := φ) φ.continuous.aestronglyMeasurable).trans
      (integral_congr_ae ?_)
    filter_upwards [ae_mem_support_weight (V := U)] with p hp
    simp only [T, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
    by_cases hpK : f (proj p) ∈ proj '' tsupport φ
    · rw [hχ ⟨hpK, hU hp⟩, Pi.one_apply, one_mul]
    · split_ifs with hJ
      · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦
          hpK ⟨_, hmem, proj_imagePlane f A ⟨p, hJ⟩⟩, smul_zero, mul_zero]
      · rw [mul_zero]
  simp_rw [key _ (hV _), key _ hV₀]
  exact h.tendsto_integral T

/-- **Continuity of the push-forward under varifold convergence.** Let `V_n → V` be varifolds whose
supports all lie in a set `C` on which `f` is proper: the points of `C` that `f` sends into a
compact set form a compact set. Then `f_# V_n → f_# V`. -/
theorem varifoldTendsto_pushforward [FiniteDimensional ℝ F] [T2Space B]
    [HereditarilyLindelofSpace B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {V : ℕ → Measure (grassmannBundle F E k)} {V₀ : Measure (grassmannBundle F E k)}
    (h : VarifoldTendsto V V₀) {C : Set B}
    (hprop : ∀ K : Set B', IsCompact K → IsCompact (f ⁻¹' K ∩ C))
    (hV : ∀ n, (weight (V n)).support ⊆ C) (hV₀ : (weight V₀).support ⊆ C) :
    VarifoldTendsto (fun n ↦ pushforward F' f A (V n)) (pushforward F' f A V₀) :=
  varifoldTendsto_iff.2 fun φ ↦ tendsto_integral_pushforward hf hA h φ
    (hprop _ (φ.hasCompactSupport.isCompact.image continuous_proj)) hV hV₀

end

/-- **Linear isometry equivalences**: if `f` is covered by linear isometry equivalences `U_x`, then
`f_# V` is the image of `V` under `(x, P) ↦ (f x, U_x P U_x⁻¹)` (`TauCeti.grassmannBundle.map`). -/
theorem pushforward_linearIsometryEquiv {U : ∀ x, E x ≃ₗᵢ[ℝ] E' (f x)} (hf : Continuous f)
    (hU : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x)
      ((U x).toContinuousLinearEquiv : E x →L[ℝ] E' (f x))) x₀) :
    pushforward F' f (fun x ↦ ((U x).toContinuousLinearEquiv : E x →L[ℝ] E' (f x))) V =
      V.map (map f U) := by
  rw [pushforward_of_isometry hf hU fun x ↦ (U x).isometry,
    ← mapLinearEquiv_toContinuousLinearEquiv]
  congr 1
  funext p
  exact (mapLinearEquiv_eq_imagePlane f (fun x ↦ (U x).toContinuousLinearEquiv) p).symm

/-! ### Functoriality -/

/-- **Functoriality**: `(g ∘ f)_# V = g_# (f_# V)`, for `f` covered by `A`, `g` covered by `A'` and
`g ∘ f` covered by `A' ∘ A`. No properness is needed for this identity of measures. -/
theorem pushforward_comp (hf : Continuous f)
    (hA : ∀ x₀, ContinuousAt (fun x ↦ inCoordinates F E F' E' x₀ x (f x₀) (f x) (A x)) x₀)
    (hg : Continuous g)
    (hA' : ∀ y₀, ContinuousAt (fun y ↦ inCoordinates F' E' F'' E'' y₀ y (g y₀) (g y) (A' y)) y₀) :
    pushforward F'' (g ∘ f) (fun x ↦ A' (f x) ∘L A x) V =
      pushforward F'' g A' (pushforward F' f A V) := by
  have hgA (x₀ : B) : ContinuousAt (fun x ↦ inCoordinates F E F'' E'' x₀ x ((g ∘ f) x₀) ((g ∘ f) x)
      (A' (f x) ∘L A x)) x₀ :=
    ContinuousAt.inCoordinates_clm_comp (b₁ := id) (b₂ := f) (b₃ := g ∘ f)
      ((hA' (f x₀)).comp (f := f) hf.continuousAt) (hA x₀) hf.continuousAt
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hψ : Measurable fun q : grassmannBundle F' E' k ↦ if h : jacobian g A' q ≠ 0 then
      ENNReal.ofReal (jacobian g A' q) * φ (imagePlane F'' g A' ⟨q, h⟩) else 0 := by
    have hm : Measurable fun q : {q : grassmannBundle F' E' k // jacobian g A' q ≠ 0} ↦
        ENNReal.ofReal (jacobian g A' q.val) * φ (imagePlane F'' g A' q) :=
      ((measurable_ofReal_jacobian hg hA').comp measurable_subtypeVal).mul
        (hφ.comp (continuous_imagePlane hg hA').measurable)
    exact hm.dite measurable_const (measurableSet_jacobian_ne_zero hg hA')
  rw [lintegral_pushforward (hg.comp hf) hgA hφ.aemeasurable,
    lintegral_pushforward hg hA' hφ.aemeasurable, lintegral_pushforward hf hA hψ.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : jacobian f A p = 0
  · rw [dite_eq_right (not_ne_iff.2 (jacobian_comp_eq_zero g A' hp)),
      dite_eq_right (not_ne_iff.2 hp)]
  have hJ := jacobian_comp (F' := F') f A g A' ⟨p, hp⟩
  rw [dite_eq_left hp]
  by_cases hq : jacobian g A' (imagePlane F' f A ⟨p, hp⟩) = 0
  · rw [dite_eq_right (not_ne_iff.2 (by rw [hJ, hq, zero_mul])), dite_eq_right (not_ne_iff.2 hq),
      mul_zero]
  have hpq : jacobian (g ∘ f) (fun x ↦ A' (f x) ∘L A x) p ≠ 0 := by
    rw [hJ]
    exact mul_ne_zero hq hp
  rw [dite_eq_left hq, dite_eq_left hpq, imagePlane_comp f A g A' ⟨p, hp⟩ hq hpq, hJ,
    ENNReal.ofReal_mul (jacobian_nonneg _ _ _)]
  ring

end Continuity

end TauCeti.grassmannBundle
