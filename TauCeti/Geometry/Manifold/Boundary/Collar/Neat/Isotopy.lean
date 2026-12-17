/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Neat.Embedding
public import TauCeti.Geometry.Manifold.Immersion.Stabilization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Neat embeddings are isotopic after stabilization

Let `M` be a compact manifold with boundary, `c` a `C^k` collar of `M`, and `Φ₀, Φ₁ : M → V × ℝ`
two neat embeddings along `c` (`TauCeti.SmoothCollar.IsNeatEmbedding`). Rotating only the
tangential coordinates by the stabilization track (`TauCeti.stabilizationTrack`) while holding the
depth coordinate fixed gives the family

`TauCeti.SmoothCollar.neatIsotopy Φ₀ Φ₁ t x = (stabilizationTrack Φ₀₁ Φ₁₁ (π / 2 * σ t) x, ρ x)`

of maps `M → (V × V) × ℝ`, where `Φᵢ₁ x = (Φᵢ x).1`, `ρ` is the global depth of `c` and `σ` is
the smooth transition function. Every member is a neat embedding along `c`; the family starts at
the stabilization `x ↦ (((Φ₀ x).1, 0), ρ x)` of `Φ₀` for `t ≤ 0` and ends at that of `Φ₁` for
`1 ≤ t`, so that it is collared in time; it is constant at every point where the tangential
coordinates of `Φ₀` and `Φ₁` agree; and for `k ≤ ∞` it is jointly `C^k` in `(t, x)`.

## Main definitions

* `TauCeti.SmoothCollar.neatIsotopy Φ₀ Φ₁ t`: the stabilized isotopy from `Φ₀` to `Φ₁`.

## Main results

* `TauCeti.SmoothCollar.IsNeatEmbedding.neatIsotopy`: every member is a neat embedding.
* `TauCeti.SmoothCollar.neatIsotopy_of_nonpos`, `TauCeti.SmoothCollar.neatIsotopy_of_one_le`:
  the endpoints, the stabilizations of `Φ₀` and `Φ₁`.
* `TauCeti.SmoothCollar.neatIsotopy_of_fst_eq`: the isotopy is constant where the tangential
  coordinates of `Φ₀` and `Φ₁` agree.
* `TauCeti.SmoothCollar.IsNeatEmbedding.contMDiff_neatIsotopy`: joint smoothness in time and the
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

/-- Up to time `0`, the isotopy is the stabilization of `Φ₀`. -/
theorem neatIsotopy_of_nonpos (Φ₀ Φ₁ : M → V × ℝ) {t : ℝ} (ht : t ≤ 0) (x : M) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₀ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, smoothTransition.zero_of_nonpos ht, mul_zero, stabilizationTrack_zero]

/-- From time `1` on, the isotopy is the stabilization of `Φ₁`. -/
theorem neatIsotopy_of_one_le (Φ₀ Φ₁ : M → V × ℝ) {t : ℝ} (ht : 1 ≤ t) (x : M) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₁ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, smoothTransition.one_of_one_le ht, mul_one, stabilizationTrack_pi_div_two]

/-- At a point where the tangential coordinates of `Φ₀` and `Φ₁` agree, the isotopy is constant. -/
theorem neatIsotopy_of_fst_eq {Φ₀ Φ₁ : M → V × ℝ} {x : M} (h : (Φ₀ x).1 = (Φ₁ x).1) (t : ℝ) :
    c.neatIsotopy Φ₀ Φ₁ t x = (((Φ₀ x).1, 0), c.globalDepth x) := by
  rw [neatIsotopy_def, stabilizationTrack_of_eq h]

variable {c} {Φ₀ Φ₁ : M → V × ℝ}

/-- A neat embedding is its tangential coordinate paired with the global depth. -/
private theorem IsNeatEmbedding.fst_prodMk_globalDepth {Φ : M → V × ℝ} (hΦ : c.IsNeatEmbedding Φ) :
    (fun x ↦ ((Φ x).1, c.globalDepth x)) = Φ :=
  funext fun x ↦ Prod.ext rfl (hΦ.snd_apply x).symm

/-- The global depth is `C^k` along a neat embedding, as its last coordinate. -/
theorem IsNeatEmbedding.contMDiff_globalDepth {Φ : M → V × ℝ} (hΦ : c.IsNeatEmbedding Φ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.globalDepth :=
  funext hΦ.snd_apply ▸ contDiff_snd.contMDiff.comp hΦ.contMDiff

/-- **Neat embeddings are isotopic after stabilization.** Every member of the stabilized isotopy
between two neat embeddings of a compact manifold is a neat embedding. -/
theorem IsNeatEmbedding.neatIsotopy [CompactSpace M] (h₀ : c.IsNeatEmbedding Φ₀)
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
  obtain ⟨ε₀, hε₀, hc₀⟩ := h₀.exists_apply_collar_eq
  obtain ⟨ε₁, hε₁, hc₁⟩ := h₁.exists_apply_collar_eq
  refine ⟨hsm, hsm.continuous.isClosedEmbedding hinj, fun x ↦ ?_, fun _ ↦ rfl,
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun p hp ↦ ?_⟩⟩
  · exact (hd₀ ▸ h₀.mfderiv_injective x).mfderiv_stabilizationTrack_prodMk
      (hd₁ ▸ h₁.mfderiv_injective x) θ
  · have e₀ := hc₀ p (hp.trans_le (min_le_left _ _))
    have e₁ := hc₁ p (hp.trans_le (min_le_right _ _))
    have hρp : c.globalDepth (c p) = (p.2 : EuclideanHalfSpace 1).val 0 := by
      rw [← h₀.snd_apply, e₀]
    simp only [neatIsotopy_def, stabilizationTrack_def, e₀, e₁, hρp]

/-- **Joint smoothness of the stabilized isotopy.** For `k ≤ ∞`, the stabilized isotopy between
two neat embeddings is jointly `C^k` in time and the source point. -/
theorem IsNeatEmbedding.contMDiff_neatIsotopy (hk : k ≤ ∞) (h₀ : c.IsNeatEmbedding Φ₀)
    (h₁ : c.IsNeatEmbedding Φ₁) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) 𝓘(ℝ, (V × V) × ℝ) k
      fun p : ℝ × M ↦ c.neatIsotopy Φ₀ Φ₁ p.1 p.2 := by
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡∂ (n + 1))) 𝓘(ℝ) k
      fun p : ℝ × M ↦ π / 2 * smoothTransition p.1 :=
    ((contDiff_const.mul ((smoothTransition.contDiff (n := ⊤)).of_le hk)).contMDiff).comp
      contMDiff_fst
  exact (((contDiff_fst.contMDiff.comp h₀.contMDiff).stabilizationTrack
    (contDiff_fst.contMDiff.comp h₁.contMDiff)).comp (hσ.prodMk contMDiff_snd)).prodMk_space
    (h₀.contMDiff_globalDepth.comp contMDiff_snd)

end SmoothCollar

end TauCeti
