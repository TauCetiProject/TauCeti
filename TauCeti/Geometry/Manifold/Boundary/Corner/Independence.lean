/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Atlas
public import TauCeti.Geometry.Manifold.Boundary.Collar.Uniqueness
public import TauCeti.Geometry.Manifold.Boundary.Collar.GlobalDepth
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Prod

/-!
# Independence of the rounded product from the collars

The rounded atlas `TauCeti.roundedChartedSpace c d` of a product `M × N` of manifolds with boundary
depends on the collars `c` of `M` and `d` of `N`. This file shows that for two other collars `c'`
and `d'` the two rounded products are `C^k` diffeomorphic. The diffeomorphism is the identity
outside the collar `c' × d` of the corner, namely outside the product of the parts of depth less
than `3 / 8` of `c'` and `d`. It reads as the identity in the corner charts near the corner, and it
preserves the two pieces `∂M × N` and `M × ∂N` of the boundary.

## Construction

Collar uniqueness (`TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet`) gives
diffeotopies `Φ` of `M` and `Ψ` of `N`, fixing the boundaries, supported in the parts of depth less
than `3 / 8` of `c'` and of `d`, whose final maps carry `c` to `c'` and `d` to `d'` near the
boundaries. The diffeomorphism is the composite of two sliced motions
(`TauCeti.Diffeotopy.sliceProdLeft`, `TauCeti.Diffeotopy.sliceProdRight`):

`(x, y) ↦ (Φ (τ y, x), y) ↦ (x', Ψ (ρ x', y))`,

where `τ` is the depth cut-off of `d` and `ρ` that of `c'` (`TauCeti.SmoothCollar.depthCutoff`).
Both slices are `C^k` diffeomorphisms for the product atlas. Near the corner, `τ` and `ρ` are `1`,
so the composite sends `(c (x, s), d (y, t))` to `(c' (x, s), d' (y, t))`.

Smoothness for the rounded atlases is local. Away from `∂M × ∂N` the rounded atlas of the source
agrees locally with the product atlas (`TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`), and
the identity from the product atlas to the rounded atlas of the target is `C^k`
(`TauCeti.contMDiff_id_roundedChartedSpace`). At the corner the map reads as a `C^k` map in the
corner charts (`TauCeti.isLocalDiffeomorph_roundedCorner`), so it is a diffeomorphism of the
rounded products by `TauCeti.roundedDiffeomorph`.

## Main results

* `TauCeti.exists_diffeomorph_roundedChartedSpace`: the rounded products for two choices of collars
  are `C^k` diffeomorphic, by a map that is the identity outside the collar `c' × d` of the corner,
  is `c' × d' ∘ (c × d)⁻¹` near the corner and preserves `∂M × N` and `M × ∂N`.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6, and Chapter 8, §2.
-/

public noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

open TauCeti.EuclideanHalfSpace

namespace TauCeti

variable {p q : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]

/-! ### The comparison diffeomorphism -/

/-- Near `(x, 0)`, the collar depths read from a point of the corner chart are less than `δ > 0`. -/
private theorem eventually_depth_lt_roundedSquareHomeomorph_symm {δ : ℝ} (hδ : 0 < δ)
    (x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) :
    ∀ᶠ v in 𝓝 (x, roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos)),
      ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < δ ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < δ := by
  have hopen : IsOpen {r : normalIioOpens 1 × normalIioOpens 1 |
      (r.1 : EuclideanHalfSpace 1).val 0 < δ ∧ (r.2 : EuclideanHalfSpace 1).val 0 < δ} :=
    have h₁ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.1 : EuclideanHalfSpace 1).val 0 := by fun_prop
    have h₂ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.2 : EuclideanHalfSpace 1).val 0 := by fun_prop
    (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  refine (hopen.preimage (roundedSquareHomeomorph.symm.continuous.comp continuous_snd)).mem_nhds ?_
  simpa [coe_normalIioOpensZero] using hδ

/-- The part of depth less than `a > 0` of a smooth collar is a neighbourhood of the boundary. -/
private theorem image_depth_lt_mem_nhdsSet {n : ℕ} {k : WithTop ℕ∞} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] (c : SmoothCollar n k X)
    {a : ℝ} (ha : 0 < a) :
    c '' {s | (s.2 : EuclideanHalfSpace 1).val 0 < a} ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary X) := by
  have hopen : IsOpen {s : ↥((𝓡∂ (n + 1)).boundary X) × normalIioOpens 1 |
      (s.2 : EuclideanHalfSpace 1).val 0 < a} :=
    isOpen_lt (by fun_prop) continuous_const
  refine (c.isOpenEmbedding.isOpenMap _ hopen).mem_nhdsSet.2 fun x hx ↦
    ⟨(⟨x, hx⟩, normalIioOpensZero one_pos), ?_, c.apply_zero _⟩
  simpa [coe_normalIioOpensZero] using ha

section Comparison

variable [T2Space M] [T2Space N] [CompactSpace ↥((𝓡∂ (p + 1)).boundary M)]
  [CompactSpace ↥((𝓡∂ (q + 1)).boundary N)] [IsManifold (𝓡∂ (p + 1)) ∞ M]
  [IsManifold (𝓡∂ (q + 1)) ∞ N] {k : ℕ∞}

/-- The comparison map for the product atlas: the composite of the motion of the collars of `M`,
damped by the depth cut-off of `d`, and the motion of the collars of `N`, damped by the depth
cut-off of `c'`. The motions are supported in the parts of depth less than `3 / 8` of `c'` and of
`d`, where those cut-offs live. -/
private theorem exists_diffeomorph_prod_collar (c c' : SmoothCollar p k M)
    (d d' : SmoothCollar q k N) (hk : 1 ≤ k) :
    ∃ F : (M × N) ≃ₘ^k⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))⟯ (M × N),
      (∀ z ∉ (c' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 < 3 / 8}) ×ˢ
          (d '' {s | (s.2 : EuclideanHalfSpace 1).val 0 < 3 / 8}), F z = z) ∧
      (∃ δ, 0 < δ ∧ ∀ (x : ↥((𝓡∂ (p + 1)).boundary M)) (y : ↥((𝓡∂ (q + 1)).boundary N))
          (s t : normalIioOpens 1), (s : EuclideanHalfSpace 1).val 0 < δ →
          (t : EuclideanHalfSpace 1).val 0 < δ →
          F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))) ∧
      (∀ z, F z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ ↔ z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ) ∧
      ∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨Φ, hΦb, hΦK, δ₁, hδ₁, hΦ⟩ := c.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet c' hk
    (image_depth_lt_mem_nhdsSet c' (by norm_num : (0 : ℝ) < 3 / 8))
  obtain ⟨Ψ, hΨb, hΨK, δ₂, hδ₂, hΨ⟩ := d.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet d' hk
    (image_depth_lt_mem_nhdsSet d (by norm_num : (0 : ℝ) < 3 / 8))
  let G := (Φ.sliceProdLeft (d.contMDiff_depthCutoff hk')).trans
    (Ψ.sliceProdRight (c'.contMDiff_depthCutoff hk'))
  have hG (z : M × N) : G z = (Φ (d.depthCutoff z.2, z.1),
      Ψ (c'.depthCutoff (Φ (d.depthCutoff z.2, z.1)), z.2)) := by
    simp only [G, Diffeomorph.coe_trans, comp_apply, Diffeotopy.sliceProdLeft_apply,
      Diffeotopy.sliceProdRight_apply]
  refine ⟨G, fun z hz ↦ ?_, ⟨min (min δ₁ δ₂) (1 / 8), by positivity, fun x y s t hs ht ↦ ?_⟩,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [mem_prod, not_and_or] at hz
    rcases hz with hx | hy
    · rw [hG, hΦK _ _ hx, c'.depthCutoff_eq_zero hx, Ψ.apply_zero]
    · rw [hG, d.depthCutoff_eq_zero hy, Φ.apply_zero, hΨK _ _ hy]
  · have hs' := lt_min_iff.1 hs
    have ht' := lt_min_iff.1 ht
    have h₁ : (Φ.toDiffeomorph (1, c (x, s))).2 = c' (x, s) := by
      have h := hΦ (x, s) (lt_min_iff.1 hs'.1).1
      rwa [Φ.final_apply] at h
    have h₂ : (Ψ.toDiffeomorph (1, d (y, t))).2 = d' (y, t) := by
      have h := hΨ (y, t) (lt_min_iff.1 ht'.1).2
      rwa [Ψ.final_apply] at h
    rw [hG]
    dsimp only
    rw [d.depthCutoff_apply_eq_one (p := (y, t)) ht'.2, h₁,
      c'.depthCutoff_apply_eq_one (p := (x, s)) hs'.2, h₂]
  · simp only [hG, mem_prod, mem_univ, and_true, Φ.apply_mem_iff_of_forall_apply_eq _ (hΦb _)]
  · simp only [hG, mem_prod, mem_univ, true_and, Ψ.apply_mem_iff_of_forall_apply_eq _ (hΨb _)]

/-- **Independence of the rounded product from the collars.** Let `M` and `N` be smooth Hausdorff
manifolds with compact boundaries, `c, c'` two `C^k` collars of `M` and `d, d'` two `C^k` collars
of `N`, `1 ≤ k`. There is a `C^k` diffeomorphism `F` from `M × N` with the rounded atlas for
`(c, d)` to `M × N` with the rounded atlas for `(c', d')` such that:
* `F` is the identity outside the collar `c' × d` of the corner, the product of the parts of depth
  less than `3 / 8` of `c'` and `d`;
* near the corner, for depths `s, t` less than some `δ > 0`,
  `F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))`, so that `F` reads as the identity in the corner
  charts;
* `F` preserves the two pieces `∂M × N` and `M × ∂N` of the boundary. -/
theorem exists_diffeomorph_roundedChartedSpace (c c' : SmoothCollar p k M)
    (d d' : SmoothCollar q k N) (hk : 1 ≤ k) :
    ∃ F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1))
        (M × N) _ (roundedChartedSpace c d) (M × N) _ (roundedChartedSpace c' d') k,
      (∀ z ∉ (c' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 < 3 / 8}) ×ˢ
          (d '' {s | (s.2 : EuclideanHalfSpace 1).val 0 < 3 / 8}), F z = z) ∧
      (∃ δ, 0 < δ ∧ ∀ (x : ↥((𝓡∂ (p + 1)).boundary M)) (y : ↥((𝓡∂ (q + 1)).boundary N))
          (s t : normalIioOpens 1), (s : EuclideanHalfSpace 1).val 0 < δ →
          (t : EuclideanHalfSpace 1).val 0 < δ →
          F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))) ∧
      (∀ z, F z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ ↔ z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ) ∧
      ∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold (𝓡∂ (p + 1)) k M := .of_le hk'
  have : IsManifold (𝓡∂ (q + 1)) k N := .of_le hk'
  obtain ⟨G, hsupp, ⟨δ, hδ, hcorner⟩, hb₁, hb₂⟩ := exists_diffeomorph_prod_collar c c' d d' hk
  -- Near the corner locus, `G` reads as the identity in the corner charts.
  have hGc (v : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare)
      (hv : ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < δ ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < δ) :
      G (roundedCorner c d v) = roundedCorner c' d' v := by
    simp only [roundedCorner_apply]
    exact hcorner _ _ _ _ hv.1 hv.2
  refine ⟨roundedDiffeomorph c d c' d' G
      (fun x ↦ ⟨id, contMDiffAt_id, by
        filter_upwards [eventually_depth_lt_roundedSquareHomeomorph_symm hδ x] with v hv
        exact hGc v hv⟩)
      (fun x ↦ ⟨id, contMDiffAt_id, by
        filter_upwards [eventually_depth_lt_roundedSquareHomeomorph_symm hδ x] with v hv
        simp only [comp_apply, id_eq]
        rw [← hGc v hv]
        exact G.symm_apply_apply _⟩), ?_⟩
  simp only [coe_roundedDiffeomorph]
  exact ⟨hsupp, ⟨δ, hδ, hcorner⟩, hb₁, hb₂⟩

end Comparison

end TauCeti
