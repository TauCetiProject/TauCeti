/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Neat.Embedding
public import TauCeti.Geometry.Manifold.Immersion.Stabilization

/-!
# Neat embeddings are isotopic after stabilization

Let `M` be a manifold with boundary, `c` a `C^k` collar of `M`, and `Φ₀, Φ₁ : M → V × ℝ`
two neat embeddings along `c` (`TauCeti.SmoothCollar.IsNeatEmbedding`). Rotating only the
tangential coordinates by the stabilization track (`TauCeti.stabilizationTrack`) while holding the
depth coordinate fixed gives the family

`TauCeti.SmoothCollar.neatIsotopy Φ₀ Φ₁ t x = (stabilizationTrack Φ₀₁ Φ₁₁ (π / 2 * σ t) x, ρ x)`

of maps `M → (V × V) × ℝ`, where `Φᵢ₁ x = (Φᵢ x).1`, `ρ` is the global depth of `c` and `σ` is
the smooth transition function. Every member is a neat embedding along `c`; the family starts at
`x ↦ (((Φ₀ x).1, 0), ρ x)` for `t ≤ 0`, which is the stabilization of `Φ₀` since `Φ₀` is neat,
and ends at the stabilization of `Φ₁` for `1 ≤ t`, so that it is collared in time; it is constant
at every point where the tangential coordinates of `Φ₀` and `Φ₁` agree; and for `k ≤ ∞` it is
jointly `C^k` in `(t, x)`.

## Main definitions

* `TauCeti.SmoothCollar.neatIsotopy Φ₀ Φ₁ t`: the stabilized isotopy from `Φ₀` to `Φ₁`.

## Main results

* `TauCeti.SmoothCollar.IsNeatEmbedding.neatIsotopy`: every member is a neat embedding.
* `TauCeti.SmoothCollar.IsNeatEmbedding.exists_neatIsotopy_apply_collar_eq`: a common collar
  width for all members.
* `TauCeti.SmoothCollar.neatIsotopy_of_nonpos`, `TauCeti.SmoothCollar.neatIsotopy_of_one_le`:
  the endpoints, the stabilized tangential coordinates of `Φ₀` and `Φ₁` paired with the global
  depth, which are the stabilizations of `Φ₀` and `Φ₁` when these are neat.
* `TauCeti.SmoothCollar.neatIsotopy_of_fst_eq`: the isotopy is constant where the tangential
  coordinates of `Φ₀` and `Φ₁` agree.
* `TauCeti.SmoothCollar.contMDiff_neatIsotopy`, for `C^k` maps, and
  `TauCeti.SmoothCollar.IsNeatEmbedding.contMDiff_neatIsotopy`: joint smoothness in time and the
  source point.
-/

public section

noncomputable section

open Function Real Set
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) M

namespace SmoothCollar

variable {k : WithTop ℕ∞} (c : SmoothCollar n k M)

/-- The stabilized isotopy between two maps `Φ₀, Φ₁ : M → V × ℝ`: at time `t`, the stabilization
track of their tangential coordinates at angle `π / 2 * σ t`, for the smooth transition function
`σ`, together with the global depth of `c`. -/
def neatIsotopy (Φ₀ Φ₁ : M → V × ℝ) (t : ℝ) (x : M) : (V × V) × ℝ :=
  (stabilizationTrack (fun x ↦ (Φ₀ x).1) (fun x ↦ (Φ₁ x).1) (π / 2 * smoothTransition t) x,
    c.globalDepth x)

/-- The defining formula of `neatIsotopy`. -/
theorem neatIsotopy_def (Φ₀ Φ₁ : M → V × ℝ) (t : ℝ) (x : M) :
    c.neatIsotopy Φ₀ Φ₁ t x =
      (stabilizationTrack (fun x ↦ (Φ₀ x).1) (fun x ↦ (Φ₁ x).1) (π / 2 * smoothTransition t) x,
        c.globalDepth x) :=
  (rfl)

/-- The last coordinate of every member of the isotopy is the global depth. -/
@[simp]
theorem neatIsotopy_snd (Φ₀ Φ₁ : M → V × ℝ) (t : ℝ) (x : M) :
    (c.neatIsotopy Φ₀ Φ₁ t x).2 = c.globalDepth x :=
  (rfl)

/-- Up to time `0`, the isotopy is the stabilized tangential coordinate of `Φ₀` paired with the
global depth: the stabilization of `Φ₀` when `Φ₀` is a neat embedding along `c`. -/
@[simp]
theorem neatIsotopy_of_nonpos (Φ₀ Φ₁ : M → V × ℝ) {t : ℝ} (ht : t ≤ 0) (x : M) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₀ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, smoothTransition.zero_of_nonpos ht, mul_zero, stabilizationTrack_zero]

/-- From time `1` on, the isotopy is the stabilized tangential coordinate of `Φ₁` paired with the
global depth: the stabilization of `Φ₁` when `Φ₁` is a neat embedding along `c`. -/
@[simp]
theorem neatIsotopy_of_one_le (Φ₀ Φ₁ : M → V × ℝ) {t : ℝ} (ht : 1 ≤ t) (x : M) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₁ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, smoothTransition.one_of_one_le ht, mul_one, stabilizationTrack_pi_div_two]

/-- At a point where the tangential coordinates of `Φ₀` and `Φ₁` agree, the isotopy is constant. -/
@[simp]
theorem neatIsotopy_of_fst_eq {Φ₀ Φ₁ : M → V × ℝ} {x : M} (h : (Φ₀ x).1 = (Φ₁ x).1) (t : ℝ) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₀ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, stabilizationTrack_of_eq h]

variable {c} {Φ₀ Φ₁ : M → V × ℝ}

/-- A continuous injective member of the stabilized isotopy between two neat embeddings is a
closed embedding. At angle `θ`, the member recovers `Φ₀` when `cos θ ≠ 0`, through
`((u, v), d) ↦ (u - (sin θ / cos θ) • v, d)`, and `Φ₁` when `sin θ ≠ 0`, through
`((u, v), d) ↦ (u + (cos θ / sin θ) • v, d)`. The recovered endpoint is a closed embedding, hence
proper, so the member is proper. -/
private theorem IsNeatEmbedding.isClosedEmbedding_neatIsotopy (h₀ : c.IsNeatEmbedding Φ₀)
    (h₁ : c.IsNeatEmbedding Φ₁) {t : ℝ} (hcont : Continuous (c.neatIsotopy Φ₀ Φ₁ t))
    (hinj : Injective (c.neatIsotopy Φ₀ Φ₁ t)) :
    Topology.IsClosedEmbedding (c.neatIsotopy Φ₀ Φ₁ t) := by
  set θ := π / 2 * smoothTransition t
  have hcs := sin_sq_add_cos_sq θ
  obtain ⟨R, Φ, hR, hΦ, hRΦ⟩ : ∃ (R : (V × V) × ℝ → V × ℝ) (Φ : M → V × ℝ), Continuous R ∧
      Topology.IsClosedEmbedding Φ ∧ R ∘ c.neatIsotopy Φ₀ Φ₁ t = Φ := by
    by_cases hc : cos θ = 0
    · have hs : sin θ ≠ 0 := fun hs ↦ by simp [hs, hc] at hcs
      refine ⟨fun p ↦ (p.1.1 + (cos θ / sin θ) • p.1.2, p.2), Φ₁, by fun_prop,
        h₁.isClosedEmbedding, funext fun x ↦ Prod.ext ?_ (h₁.snd_apply x).symm⟩
      simp only [Function.comp_apply, neatIsotopy_def, stabilizationTrack_def,
        stabilizationMap_apply]
      rw [smul_smul, show cos θ / sin θ * (sin θ * cos θ) = cos θ ^ 2 by field_simp]
      linear_combination (norm := module) hcs • (Φ₁ x).1
    · refine ⟨fun p ↦ (p.1.1 - (sin θ / cos θ) • p.1.2, p.2), Φ₀, by fun_prop,
        h₀.isClosedEmbedding, funext fun x ↦ Prod.ext ?_ (h₀.snd_apply x).symm⟩
      simp only [Function.comp_apply, neatIsotopy_def, stabilizationTrack_def,
        stabilizationMap_apply]
      rw [smul_smul, show sin θ / cos θ * (sin θ * cos θ) = sin θ ^ 2 by field_simp]
      linear_combination (norm := module) hcs • (Φ₀ x).1
  exact .of_continuous_injective_isClosedMap hcont hinj
    (isProperMap_of_comp_of_t2 hcont hR (hRΦ ▸ hΦ.isProperMap)).isClosedMap

/-- The spatial collar width can be chosen uniformly over the entire isotopy. -/
theorem IsNeatEmbedding.exists_neatIsotopy_apply_collar_eq (h₀ : c.IsNeatEmbedding Φ₀)
    (h₁ : c.IsNeatEmbedding Φ₁) :
    ∃ ε > 0, ∀ (t : ℝ) (p : ↥B × normalIioOpens 1),
      (p.2 : EuclideanHalfSpace 1).val 0 < ε →
      c.neatIsotopy Φ₀ Φ₁ t (c p) =
        ((c.neatIsotopy Φ₀ Φ₁ t p.1).1, (p.2 : EuclideanHalfSpace 1).val 0) := by
  obtain ⟨ε₀, hε₀, hc₀⟩ := h₀.exists_apply_collar_eq
  obtain ⟨ε₁, hε₁, hc₁⟩ := h₁.exists_apply_collar_eq
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t p hp ↦ ?_⟩
  have e₀ := hc₀ p (hp.trans_le (min_le_left _ _))
  have e₁ := hc₁ p (hp.trans_le (min_le_right _ _))
  have hρp : c.globalDepth (c p) = (p.2 : EuclideanHalfSpace 1).val 0 := by
    rw [← h₀.snd_apply, e₀]
  simp only [neatIsotopy_def, stabilizationTrack_def, e₀, e₁, hρp]

/-- **Members of the stabilized isotopy are neat embeddings.** Every member of the stabilized
isotopy between two neat embeddings is a neat embedding. -/
theorem IsNeatEmbedding.neatIsotopy (h₀ : c.IsNeatEmbedding Φ₀)
    (h₁ : c.IsNeatEmbedding Φ₁) (t : ℝ) : c.IsNeatEmbedding (c.neatIsotopy Φ₀ Φ₁ t) := by
  set θ := π / 2 * smoothTransition t
  have hd₀ := h₀.fst_prodMk_globalDepth
  have hd₁ := h₁.fst_prodMk_globalDepth
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, (V × V) × ℝ) k (c.neatIsotopy Φ₀ Φ₁ t) :=
    (((contDiff_fst.contMDiff.comp h₀.contMDiff).stabilizationTrack
      (contDiff_fst.contMDiff.comp h₁.contMDiff)).comp
      (contMDiff_const.prodMk contMDiff_id)).prodMk_space h₀.contMDiff_globalDepth
  have hinj : Injective (c.neatIsotopy Φ₀ Φ₁ t) :=
    (hd₀ ▸ h₀.isClosedEmbedding.injective).stabilizationTrack_prodMk
      (hd₁ ▸ h₁.isClosedEmbedding.injective) θ
  obtain ⟨ε, hε, hc⟩ := h₀.exists_neatIsotopy_apply_collar_eq h₁
  refine ⟨hsm, h₀.isClosedEmbedding_neatIsotopy h₁ hsm.continuous hinj, fun x ↦ ?_, fun _ ↦ rfl,
    ⟨ε, hε, hc t⟩⟩
  exact (hd₀ ▸ h₀.mfderiv_injective x).mfderiv_stabilizationTrack_prodMk
    (hd₁ ▸ h₁.mfderiv_injective x) θ

/-- **Joint smoothness of the stabilized isotopy.** For `l ≤ ∞`, the stabilized isotopy between
two `C^l` maps is jointly `C^l` in time and the source point, when the global depth is `C^l`. -/
theorem contMDiff_neatIsotopy {l : WithTop ℕ∞} (hl : l ≤ ∞)
    (h₀ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) l Φ₀) (h₁ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V × ℝ) l Φ₁)
    (hd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) l c.globalDepth) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) 𝓘(ℝ, (V × V) × ℝ) l
      fun p : ℝ × M ↦ c.neatIsotopy Φ₀ Φ₁ p.1 p.2 := by
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) 𝓘(ℝ) l
      fun p : ℝ × M ↦ π / 2 * smoothTransition p.1 :=
    ((contDiff_const.mul ((smoothTransition.contDiff (n := ⊤)).of_le hl)).contMDiff).comp
      contMDiff_fst
  exact (((contDiff_fst.contMDiff.comp h₀).stabilizationTrack
    (contDiff_fst.contMDiff.comp h₁)).comp (hσ.prodMk contMDiff_snd)).prodMk_space
    (hd.comp contMDiff_snd)

/-- The stabilized isotopy between two neat embeddings is jointly `C^k` in time and the source
point, for `k ≤ ∞`. -/
theorem IsNeatEmbedding.contMDiff_neatIsotopy (hk : k ≤ ∞) (h₀ : c.IsNeatEmbedding Φ₀)
    (h₁ : c.IsNeatEmbedding Φ₁) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) 𝓘(ℝ, (V × V) × ℝ) k
      fun p : ℝ × M ↦ c.neatIsotopy Φ₀ Φ₁ p.1 p.2 :=
  c.contMDiff_neatIsotopy hk h₀.contMDiff h₁.contMDiff h₀.contMDiff_globalDepth

end SmoothCollar

end TauCeti
