/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pushforward
import TauCeti.Analysis.Normed.Module.Cone

/-!
# Continuity of the pushforward along a map proper on a fixed support

Let `Φ` be smooth on an open set `Ω` of a finite-dimensional real inner product space `E`, with
values in `E'`, and let `C ⊆ E` be a set on which `Φ` is proper relative to an open set `Ω' ⊆ E'`:
the part `Ω ∩ C ∩ Φ⁻¹(K)` of `C` over every compact `K ⊆ Ω'` is compact. Every distribution `T`
on `Ω` supported in `C` then has a pushforward `Φ_* T` to `Ω'` (`Distribution.pushforward`),
`⟨Φ_* T, f⟩ = ⟨T, χ (f ∘ Φ)⟩` with a cutoff `χ` equal to one near `Ω ∩ C ∩ Φ⁻¹(supp f)`. Let `Γ`
be a cone of nonzero covectors over `Ω`, closed in `Ω × (E \ {0})`, whose base points lie in `C`.
If the wave front set of `T` lies in `Γ`, the wave front set of `Φ_* T` lies in the fixed set

`Φ_* Γ = {(Φ x, η) | x ∈ Ω ∩ C, η ≠ 0, (x, DΦ(x)ᵀ η) ∈ Γ ∪ ((Ω ∩ C) × {0})}`
(`TauCeti.covectorPushforward`),

which depends on `Γ` and `C` but not on `T`
(`Distribution.waveFrontSet_pushforward_subset_covectorPushforward`). This file proves that the
pushforward is continuous for the normal topologies on this carrier
(`TauCeti.WaveFrontSpace.pushforwardCLM`):

`Φ_* : {u ∈ 𝓓'_Γ(Ω) | supp u ⊆ C} →L[ℂ] 𝓓'_{Φ_* Γ}(Ω')`,

where the source is the subspace `TauCeti.WaveFrontSpace.supportedIn Ω Γ C` of `𝓓'_Γ(Ω)`. The
target cone is fixed in advance; it does not vary with the distribution. Unlike the pushforward
`Φ_* (χ ·)` with one fixed cutoff (`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`), the support of
`T` need not be compact.

## The argument

Continuity into `𝓓'_{Φ_* Γ}(Ω')` is a family of estimates, each involving the values of `Φ_* T`
on test functions supported in one compact set `K ⊆ Ω'`. On those test functions `Φ_* T` agrees
with `Φ_* (χ T)` for any cutoff `χ` equal to one near the compact set `Ω ∩ C ∩ Φ⁻¹(K)`
(`Distribution.localFourier_pushforward`), and `Φ_* (χ ·)` is continuous into
`𝓓'_{Φ_* (Γ, supp χ)}(Ω')`, where `Φ_* (Γ, supp χ) = covectorPushforward (supp χ) Φ Γ`.

The cone `Φ_* (Γ, supp χ)` is larger than `Φ_* Γ`: it also contains the covectors `(Φ x, η)`
with `DΦ(x)ᵀ η = 0` at the points `x ∈ supp χ` outside `C`. So a seminorm `‖·‖_{φ,V,N}` of the
target, whose data avoid `Φ_* Γ` over `K = supp φ`, need not be a seminorm of
`𝓓'_{Φ_* (Γ, supp χ)}(Ω')`. It is one if `χ` is supported in the open set of points `x ∈ Ω`
with `Φ x ∉ K` or `DΦ(x)ᵀ η ≠ 0` for every nonzero `η ∈ V`: this set is open since `V` is a
closed cone and `DΦ` is continuous on `Ω`, and it contains `Ω ∩ C ∩ Φ⁻¹(K)` because the data of
the seminorm avoid `Φ_* Γ`. The covectors of `Γ` itself lie over `C`, so they contribute only
covectors of `Φ_* Γ`.

## Main declarations

* `TauCeti.WaveFrontSpace.supportedIn Ω Γ C`: the members of `𝓓'_Γ(Ω)` supported in `C`.
* `TauCeti.WaveFrontSpace.pushforwardCLM`: the pushforward
  `Φ_* : supportedIn Ω Γ C →L[ℂ] 𝓓'_{Φ_* Γ}(Ω')`.
* `TauCeti.WaveFrontSpace.toDistribution_pushforwardCLM`: it is `Distribution.pushforward`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2, Theorem 8.2.13 (the wave front set of a pushforward along a map proper on
  the support).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Distribution Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProduct Topology

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Ω : Opens E} {Ω' : Opens E'} {Φ : E → E'} {Γ : Set (E × E)} {C : Set E}

namespace WaveFrontSpace

variable (Ω Γ C) in
/-- The members of `𝓓'_Γ(Ω)` supported in `C`, with the topology induced by the normal topology:
the carrier of the pushforward along a map proper on `C` (`TauCeti.WaveFrontSpace.pushforwardCLM`).
-/
def supportedIn : Submodule ℂ (WaveFrontSpace Ω Γ) where
  carrier := {u | dsupport u.toDistribution ⊆ C}
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq, map_add] at hu hv ⊢
    exact (dsupport_add_subset _ _).trans (union_subset hu hv)
  zero_mem' := by simp [dsupport_zero]
  smul_mem' c u hu := by
    simp only [mem_ofPred_eq, map_smul] at hu ⊢
    exact (dsupport_smul_subset c _).trans hu

@[simp]
theorem mem_supportedIn {u : WaveFrontSpace Ω Γ} :
    u ∈ supportedIn Ω Γ C ↔ dsupport u.toDistribution ⊆ C :=
  Iff.rfl

omit [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] in
/-- A map proper on `C` is proper on the support of every member of `𝓓'_Γ(Ω)` supported in `C`, so
these members have pushforwards (`Distribution.pushforward`). -/
theorem isProperOnSupport_of_mem_supportedIn
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    {u : WaveFrontSpace Ω Γ} (hu : u ∈ supportedIn Ω Γ C) :
    IsProperOnSupport u.toDistribution Φ Ω' :=
  isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 hu)

omit [FiniteDimensional ℝ E'] in
/-- On the members of `𝓓'_Γ(Ω)` supported in `C`, the pushforward `Φ_* u` along a map proper on `C`
agrees, on the test functions supported in a compact `K ⊆ Ω'`, with the pushforward `Φ_* (χ u)`
for any cutoff `χ` equal to one near `Ω ∩ C ∩ Φ⁻¹(K)`. -/
private theorem localFourier_pushforward_eq (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    {K : Set E'} {χ : 𝓓(Ω, ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K), χ x = 1)
    (u : supportedIn Ω Γ C) {φ : 𝓓(Ω', ℂ)} (hφK : tsupport φ ⊆ K) (η : E') :
    (pushforward (u : WaveFrontSpace Ω Γ).toDistribution Φ hΦ
        (isProperOnSupport_of_mem_supportedIn hC u.property)).localFourier φ η =
      (Distribution.cutoffPushforwardCLM χ Φ hΦ
        (u : WaveFrontSpace Ω Γ).toDistribution).localFourier φ η :=
  localFourier_pushforward hΦ _ (hχ.filter_mono (nhdsSet_mono
    (inter_subset_inter (inter_subset_inter_right _ (mem_supportedIn.1 u.property))
      (preimage_mono hφK)))) η

/-- On a compact set of test functions supported in a compact `K ⊆ Ω'`, the values of the
pushforwards `Φ_* u` of the members of `𝓓'_Γ(Ω)` supported in `C` are bounded by a continuous
seminorm of `u`. -/
private theorem exists_continuous_seminorm_norm_localFourier_zero_le (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    {K : Set E'} (hK : IsCompact K) (hKΩ' : K ⊆ Ω') {S : Set 𝓓(Ω', ℂ)} (hS : IsCompact S)
    (hSK : ∀ φ ∈ S, tsupport φ ⊆ K) :
    ∃ q : Seminorm ℂ (supportedIn Ω Γ C), Continuous q ∧ ∀ u : supportedIn Ω Γ C, ∀ φ ∈ S,
      ‖(pushforward (u : WaveFrontSpace Ω Γ).toDistribution Φ hΦ
        (isProperOnSupport_of_mem_supportedIn hC u.property)).localFourier φ 0‖ ≤ q u := by
  -- A cutoff `χ` equal to one near `Ω ∩ C ∩ Φ⁻¹(K)`, and the continuous map `u ↦ Φ_* (χ u)`.
  obtain ⟨χ, -, hχ, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤) (hC K hK hKΩ')
    Ω.isOpen (inter_subset_left.trans inter_subset_left) subset_rfl
  let B := cutoffPushforwardCLM (Ω' := Ω') χ Φ hΦ hΓ hcone hΓ0 ∘L (supportedIn Ω Γ C).subtypeL
  obtain ⟨q, hq, hqS⟩ := exists_continuous_seminorm_norm_complexPairing_le
    (Γ := covectorPushforward (tsupport χ) Φ Γ) hS
  refine ⟨q.comp B.toLinearMap, hq.comp B.continuous, fun u φ hφ ↦ ?_⟩
  rw [localFourier_pushforward_eq hΦ hC hχ u (hSK φ hφ), localFourier_at_zero]
  simpa [B] using hqS (B u) φ hφ

/-- The decay estimates of the pushforwards `Φ_* u` of the members of `𝓓'_Γ(Ω)` supported in `C`,
for the data `(φ, V, N)` of a seminorm of `𝓓'_{Φ_* Γ}(Ω')`, are bounded by a continuous seminorm
of `u`. -/
private theorem exists_continuous_seminorm_decay_le (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    (hΓC : ∀ p ∈ Γ, p.1 ∈ C) (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (i : WaveFrontSeminormIndex Ω' (covectorPushforward ((Ω : Set E) ∩ C) Φ Γ)) :
    ∃ q : Seminorm ℂ (supportedIn Ω Γ C), Continuous q ∧ ∀ u : supportedIn Ω Γ C, ∀ η ∈ i.cone,
      (1 + ‖η‖) ^ i.order * ‖(pushforward (u : WaveFrontSpace Ω Γ).toDistribution Φ hΦ
        (isProperOnSupport_of_mem_supportedIn hC u.property)).localFourier i.cutoff η‖ ≤ q u := by
  set K := tsupport i.cutoff
  -- The open set `W` of points `x ∈ Ω` at which `Φ x ∉ K` or `DΦ(x)ᵀ` vanishes on no nonzero
  -- covector of `V` contains `Ω ∩ C ∩ Φ⁻¹(K)`, since the data of the seminorm avoid `Φ_* Γ`.
  set W := {x | x ∈ Ω ∧ (Φ x ∈ K → ∀ η ∈ i.cone, ((fderiv ℝ Φ x)†) η = 0 → η = 0)}
  have hW : IsOpen W := by
    have hD : ContinuousOn (fun x ↦ (fderiv ℝ Φ x)†) Ω :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        (hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp))
    have hWeq : W = ((Ω : Set E) ∩ Φ ⁻¹' Kᶜ) ∪ ((Ω : Set E) ∩ (fun x ↦ (fderiv ℝ Φ x)†) ⁻¹'
        {L | ∀ η ∈ i.cone, L η = 0 → η = 0}) := by
      ext x
      simp only [W, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [hWeq]
    exact (hΦ.continuousOn.isOpen_inter_preimage Ω.isOpen (isClosed_tsupport _).isOpen_compl).union
      (hD.isOpen_inter_preimage Ω.isOpen
        (ContinuousLinearMap.isOpen_setOf_forall_mem_apply_eq_zero_imp i.isClosed_cone
          i.smul_mem_cone))
  have hLW : (Ω : Set E) ∩ C ∩ Φ ⁻¹' K ⊆ W := fun x ⟨⟨hxΩ, hxC⟩, hxK⟩ ↦
    ⟨hxΩ, fun _ η hη h0 ↦ by_contra fun hη0 ↦ disjoint_left.1 i.disjoint (mk_mem_prod hxK hη)
      (mem_covectorPushforward.2 ⟨x, ⟨hxΩ, hxC⟩, rfl, Or.inr ⟨hη0, h0⟩⟩)⟩
  -- A cutoff `χ` equal to one near `Ω ∩ C ∩ Φ⁻¹(K)` and supported in `W`.
  obtain ⟨χ, -, hχ, hχW⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (hC K i.cutoff.hasCompactSupport.isCompact i.cutoff.tsupport_subset) hW hLW fun _ hx ↦ hx.1
  -- The data of the seminorm also avoid the cone `Φ_* (Γ, supp χ)` of `Φ_* (χ ·)`: the covectors
  -- of `Γ` lie over `C`, and `χ` is supported in `W`.
  let i' : WaveFrontSeminormIndex Ω' (covectorPushforward (tsupport χ) Φ Γ) :=
    { i with
      disjoint := disjoint_left.2 fun p ⟨hpK, hpV⟩ hp ↦ by
        obtain ⟨x, hxχ, hxp, h⟩ := mem_covectorPushforward.1 hp
        rcases h with hΓx | ⟨hp0, h0⟩
        · exact disjoint_left.1 i.disjoint ⟨hpK, hpV⟩
            (mem_covectorPushforward.2 ⟨x, ⟨(hχW hxχ).1, hΓC _ hΓx⟩, hxp, Or.inl hΓx⟩)
        · exact hp0 ((hχW hxχ).2 (hxp ▸ hpK) p.2 hpV h0) }
  let B := cutoffPushforwardCLM (Ω' := Ω') χ Φ hΦ hΓ hcone hΓ0 ∘L (supportedIn Ω Γ C).subtypeL
  refine ⟨(WaveFrontSpace.seminorm i').comp B.toLinearMap,
    (continuous_seminorm i').comp B.continuous, fun u η hη ↦ ?_⟩
  rw [localFourier_pushforward_eq hΦ hC hχ u subset_rfl]
  simpa [B] using le_seminorm i' (B u) hη

/-- **Continuity of the pushforward along a map proper on a fixed support.** Let `Φ` be smooth on
`Ω` and proper on `C` relative to `Ω'`: the part `Ω ∩ C ∩ Φ⁻¹(K)` of `C` over every compact
`K ⊆ Ω'` is compact. Let `Γ` be a cone of nonzero covectors over `Ω`, closed in
`Ω × (E \ {0})`, whose base points lie in `C`. Then the pushforward `T ↦ Φ_* T`
(`Distribution.pushforward`) is a continuous linear map from the members of `𝓓'_Γ(Ω)` supported
in `C` to `𝓓'_{Γ'}(Ω')`, for the fixed cone `Γ' = covectorPushforward (Ω ∩ C) Φ Γ` of the nonzero
covectors `(Φ x, η)`, `x ∈ Ω ∩ C`, with `(x, DΦ(x)ᵀ η) ∈ Γ ∪ ((Ω ∩ C) × {0})`, which contains the
wave front set of every such pushforward by Hörmander's bound (Hörmander, Theorem 8.2.13). -/
def pushforwardCLM (Φ : E → E') (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    (hΓC : ∀ p ∈ Γ, p.1 ∈ C) (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) :
    supportedIn Ω Γ C →L[ℂ] WaveFrontSpace Ω' (covectorPushforward ((Ω : Set E) ∩ C) Φ Γ) :=
  let A : supportedIn Ω Γ C →ₗ[ℂ] WaveFrontSpace Ω' (covectorPushforward ((Ω : Set E) ∩ C) Φ Γ) :=
    { toFun u := mk (pushforward (u : WaveFrontSpace Ω Γ).toDistribution Φ hΦ
          (isProperOnSupport_of_mem_supportedIn hC u.property))
        (waveFrontSet_pushforward_subset_covectorPushforward hΦ _
          (u : WaveFrontSpace Ω Γ).waveFrontSet_toDistribution_subset
          (mem_supportedIn.1 u.property))
      map_add' u v := ext <| by
        rw [toDistribution_mk, map_add, toDistribution_mk, toDistribution_mk,
          ← pushforward_add
            (isProperOnSupport_of_mem_supportedIn hC u.property)
            (hT := isProperOnSupport_of_mem_supportedIn hC v.property)]
        congr 1
        rw [Submodule.coe_add, map_add]
      map_smul' c u := ext <| by
        rw [toDistribution_mk, map_smul, toDistribution_mk, RingHom.id_apply,
          ← pushforward_smul
            (hT := isProperOnSupport_of_mem_supportedIn hC u.property) c]
        congr 1
        rw [Submodule.coe_smul, map_smul] }
  ⟨A, continuous_linearMap_of_forall_isCompact_le A
    (fun K hKΩ' _ hS hSK ↦ by
      simpa [A] using exists_continuous_seminorm_norm_localFourier_zero_le hΦ hC hΓ hcone hΓ0
        K.isCompact hKΩ' hS hSK)
    (fun i ↦ by simpa [A] using exists_continuous_seminorm_decay_le hΦ hC hΓC hΓ hcone hΓ0 i)⟩

/-- The pushforward `TauCeti.WaveFrontSpace.pushforwardCLM` is `Distribution.pushforward`. -/
@[simp]
theorem toDistribution_pushforwardCLM (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hC : ∀ K : Set E', IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ C ∩ Φ ⁻¹' K))
    (hΓC : ∀ p ∈ Γ, p.1 ∈ C) (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (u : supportedIn Ω Γ C) :
    (pushforwardCLM Φ hΦ hC hΓC hΓ hcone hΓ0 u).toDistribution =
      pushforward (u : WaveFrontSpace Ω Γ).toDistribution Φ hΦ
        (isProperOnSupport_of_mem_supportedIn hC u.property) :=
  toDistribution_mk _ _

end WaveFrontSpace

end TauCeti
