/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Topology.VectorBundle.DiscSphere
import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Linearization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Norms along the fibre inclusions of a mapping torus

Let `φ` be a smooth diffeomorphism of a compact manifold `M`, with continuous Riemannian metrics on
`M` and on its mapping torus. The two metrics need not be related. The differentials of the fibre
inclusions `x ↦ [t, x]` are injective, and by compactness of the unit sphere bundle of `M` they
distort norms by a bounded factor, uniformly for `t ∈ [0, 1]`. Every point of the mapping torus is
of the form `[t, x]` with `t ∈ [0, 1]`, so this compares growth rates on `M` with growth rates
along the fibres.

The linearized suspension flow moves fibre vectors along the fibres, and an integer shift of the
height is the differential of a power of `φ`, so the norm of `DΦ_s (Dι_t v)` is that of
`Dι_r (Dφᵏ v)` whenever `t + s = r + k`. This needs neither compactness nor a metric on `M`.

## Main results

* `TauCeti.SmoothMappingTorus.norm_mfderiv_flow_mfderiv_mk`: if `t + s = r + k` for an integer `k`,
  then `‖DΦ_s (Dι_t v)‖ = ‖Dι_r (Dφᵏ v)‖`.
* `TauCeti.SmoothMappingTorus.exists_norm_mfderiv_mk_le`: the uniform comparison of the norms of `v`
  and of its image under the differential of `x ↦ [t, x]`, for `t ∈ [0, 1]`.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Flow

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- If `t + s = r + k` for an integer `k`, the linearized suspension flow at time `s` carries
`Dι_t v` to `Dι_r (Dφᵏ v)`, where `ι_t` is the fibre inclusion `x ↦ [t, x]`. The two vectors lie in
the tangent spaces at equal points written differently, so this is stated for their norms. -/
theorem norm_mfderiv_flow_mfderiv_mk {t s r : ℝ} {k : ℤ} (h : t + s = r + k) (x : M)
    (v : TangentSpace I x) :
    ‖mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v)‖ =
      ‖mfderiv I (𝓘(ℝ).prod I) (mk φ r) ((φ ^ k) x) (mfderiv I I (φ ^ k) x v)‖ := by
  have hcongr {y y' : SmoothMappingTorus φ} (hy : y = y')
      (w : TangentSpace (𝓘(ℝ).prod I) y) (w' : TangentSpace (𝓘(ℝ).prod I) y')
      (hw : (show ℝ × E from w) = w') : ‖w‖ = ‖w'‖ := by
    subst hy
    exact congrArg norm hw
  refine (hcongr (flow_mk φ s t x) _ _ (mfderiv_flow_mfderiv_mk φ s t x v)).trans ?_
  rw [h]
  exact hcongr (mk_add_intCast φ r k x) _ _ (mfderiv_mk_add_intCast φ (by simp) r k x v)

end Flow

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  (φ : M ≃ₘ⟮I, I⟯ M)
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- The differentials of the fibre inclusions at heights in `[0, 1]` distort norms by at most a
uniform factor. -/
theorem exists_norm_mfderiv_mk_le : ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M)
    (v : TangentSpace I x), ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ ≤ K * ‖v‖ ∧
      ‖v‖ ≤ K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := by
  let ρ : ℝ × TangentBundle I M → ℝ :=
    fun q ↦ ‖mfderiv I (𝓘(ℝ).prod I) (mk φ q.1) q.2.proj q.2.snd‖
  have hρ : Continuous ρ :=
    (continuous_norm_bundle (ℝ × E)
      (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)).comp
      ((contMDiff_uncurry_mk φ).contMDiff_tangentMap_family (n := 0) (by simp)).continuous
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1}) :=
    isCompact_Icc.prod (isCompact_setOf_norm_eq_bundle (r := fun _ ↦ 1) continuous_const)
  have hpos : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1}, ρ q ≠ 0 := by
    rintro ⟨t, x, v⟩ ⟨-, hv⟩ h
    have hv0 : v = 0 := injective_mfderiv_mk φ (by simp) t x
      ((norm_eq_zero.1 h).trans (map_zero _).symm)
    rw [mem_ofPred_eq, hv0, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨K₁, hK₁⟩ := hS.bddAbove_image hρ.continuousOn
  obtain ⟨K₂, hK₂⟩ := hS.bddAbove_image (hρ.continuousOn.inv₀ hpos)
  refine ⟨max 1 (max K₁ K₂), lt_max_of_lt_left one_pos, fun t ht x v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ((t, ⟨x, ‖v‖⁻¹ • v⟩) : ℝ × TangentBundle I M) ∈
      Icc (0 : ℝ) 1 ×ˢ {p : TangentBundle I M | ‖p.snd‖ = 1} := by
    refine ⟨ht, ?_⟩
    rw [mem_ofPred_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
  have hscale : ρ (t, ⟨x, ‖v‖⁻¹ • v⟩) =
      ‖v‖⁻¹ * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := by
    dsimp only [ρ]
    rw [map_smul, norm_smul, norm_inv, norm_norm]
  have hw : 0 < ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ := norm_pos_iff.2 fun h ↦
    hv (injective_mfderiv_mk φ (by simp) t x (h.trans (map_zero _).symm))
  have hu := hK₁ (mem_image_of_mem ρ hmem)
  have hl := hK₂ (mem_image_of_mem (fun q ↦ (ρ q)⁻¹) hmem)
  rw [hscale] at hu
  simp only [hscale, mul_inv, inv_inv] at hl
  constructor
  · rw [inv_mul_le_iff₀ hv', mul_comm] at hu
    exact hu.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_inv_le_iff₀ hw] at hl
    exact hl.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

end TauCeti.SmoothMappingTorus
