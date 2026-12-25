/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Atlas
public import TauCeti.Geometry.Manifold.Boundary.Collar.Uniqueness
public import TauCeti.Geometry.Manifold.Boundary.Collar.GlobalDepth
public import TauCeti.Geometry.Manifold.Boundary.Corner.Orientation
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation
import TauCeti.Order.Filter.Basic

/-!
# Independence of the rounded product from the collars

The rounded atlas `TauCeti.roundedChartedSpace c d` of a product `M × N` of manifolds with boundary
depends on the collars `c` of `M` and `d` of `N`. Let `M` and `N` be smooth (`C^∞`) Hausdorff
manifolds with compact boundaries, `1 ≤ k ≤ ∞`, and `c, c'` and `d, d'` two `C^k` collars of `M`
and of `N`. This file shows that the two rounded products are `C^k` diffeomorphic. The
diffeomorphism is the identity outside the collar `c' × d` of the corner, namely outside the
product of the parts of depth less than `3 / 8` of `c'` and `d`. It reads as the identity in the
corner charts near the corner, and it preserves the two pieces `∂M × N` and `M × ∂N` of the
boundary. For orientations `o₁` of `M` and `o₂` of `N` it preserves the rounded orientations
(`TauCeti.roundedOrientation`).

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

The sliced motions are isotopic to the identity, so they preserve every orientation of the product
(`TauCeti.Diffeotopy.isOrientationPreservingAt_sliceProdLeft`). A rounded orientation is determined
by the interior, where the rounded atlas is the product atlas, so the diffeomorphism preserves the
rounded orientations.

## Main results

* `TauCeti.isOrientationPreservingAt_roundedOrientation_of_interior`: a diffeomorphism between
  rounded products preserves the rounded orientations if it does so for the product orientations
  at the interior points and keeps them off the corner.
* `TauCeti.exists_diffeomorph_roundedChartedSpace`: for smooth Hausdorff manifolds with compact
  boundaries, `1 ≤ k`, the rounded products for two choices of `C^k` collars are `C^k`
  diffeomorphic, by a map that is the identity outside the collar `c' × d` of the corner, is
  `c' × d' ∘ (c × d)⁻¹` near the corner, preserves `∂M × N` and `M × ∂N`, and preserves the
  rounded orientations.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6, and Chapter 8, §2.
-/

public noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

open TauCeti.EuclideanHalfSpace TauCeti.Manifold.Orientation

namespace TauCeti

variable {p q : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]

/-! ### An orientation criterion between rounded products -/

section OrientationCriterion

variable {k : WithTop ℕ∞} {M' N' : Type*}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (p + 1)) M']
  [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace (q + 1)) N']
  [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) 1 M'] [IsManifold (𝓡∂ (q + 1)) 1 N']
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  [IsManifold (𝓡∂ (p + 1)) k M'] [IsManifold (𝓡∂ (q + 1)) k N']
  (c : SmoothCollar p k M) (d : SmoothCollar q k N)
  (c' : SmoothCollar p k M') (d' : SmoothCollar q k N') (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))
  (o₁' : Manifold.Orientation (𝓡∂ (p + 1)) M' (Fin (p + 1)))
  (o₂' : Manifold.Orientation (𝓡∂ (q + 1)) N' (Fin (q + 1)))

include hk in
/-- **Orientations between rounded products.** A diffeomorphism `F` between rounded products
preserves the rounded orientations everywhere if, at the interior points, it lands off the corner
and preserves the product orientations. The interior points are dense, and near them the rounded
atlases are the product atlases. -/
theorem isOrientationPreservingAt_roundedOrientation_of_interior
    (F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1))
      (M × N) _ (roundedChartedSpace c d) (M' × N') _ (roundedChartedSpace c' d') k)
    (hFc : ∀ z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
      F z ∉ ((𝓡∂ (p + 1)).boundary M') ×ˢ ((𝓡∂ (q + 1)).boundary N'))
    (hF : ∀ z ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
      IsOrientationPreservingAt (reindexedProdOrientation o₁ o₂)
        (reindexedProdOrientation o₁' o₂') F z)
    (z : M × N) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    haveI := (isManifold_roundedChartedSpace c' d').of_le hk
    IsOrientationPreservingAt (roundedOrientation c d hk o₁ o₂)
      (roundedOrientation c' d' hk o₁' o₂') F z := by
  let _ := roundedChartedSpace c d
  let _ := roundedChartedSpace c' d'
  have := (isManifold_roundedChartedSpace c d).of_le hk
  have := (isManifold_roundedChartedSpace c' d').of_le hk
  have hint : ∀ w ∈ (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N,
      w ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
    rintro w ⟨hw, -⟩ ⟨hw', -⟩
    rw [← ModelWithCorners.compl_boundary] at hw
    exact hw hw'
  have hd : Dense ((𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N) := by
    rw [← interior_roundedChartedSpace c d]
    exact ModelWithCorners.dense_interior_of_finiteDimensional
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  refine Manifold.Orientation.isOrientationPreservingAt_of_mem_closure (hd z)
    ((F.contMDiff.of_le hk).contMDiffAt) (F.isInvertible_mfderiv hk0) fun w hw ↦ ?_
  -- At an interior point, `F` is the identity into the product atlas, then `F` for the product
  -- atlases, then the identity into the rounded atlas.
  have h₁ := (hF w hw).comp
    (isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂ (hint w hw))
  have h₂ : IsOrientationPreservingAt (reindexedProdOrientation o₁' o₂')
      (roundedOrientation c' d' hk o₁' o₂') id (F w) :=
    IsOrientationPreservingAt.of_comp_right (f := id) (g := id)
      (isOrientationPreservingAt_id _ (F w))
      (isOrientationPreservingAt_id_roundedOrientation c' d' hk o₁' o₂' (hFc w hw))
      (((contMDiff_id_roundedChartedSpace c' d').of_le hk).mdifferentiableAt one_ne_zero)
  exact h₂.comp h₁

end OrientationCriterion

/-! ### The comparison diffeomorphism -/

section Comparison

variable [T2Space M] [T2Space N] [CompactSpace ↥((𝓡∂ (p + 1)).boundary M)]
  [CompactSpace ↥((𝓡∂ (q + 1)).boundary N)] [IsManifold (𝓡∂ (p + 1)) ∞ M]
  [IsManifold (𝓡∂ (q + 1)) ∞ N] {k : ℕ∞}

/-- The comparison map for the product atlas: the composite of the motion of the collars of `M`,
damped by the depth cut-off of `d`, and the motion of the collars of `N`, damped by the depth
cut-off of `c'`. The motions are supported in the parts of depth less than `3 / 8` of `c'` and of
`d`, where those cut-offs live. It preserves every orientation of the product. -/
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
      (∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N) ∧
      ∀ (o : Manifold.Orientation ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (M × N) (Fin (p + q + 1 + 1)))
        (z : M × N), IsOrientationPreservingAt o o F z := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have hk₁ : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  obtain ⟨Φ, -, hΦK, δ₁, hδ₁, hΦ⟩ := c.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet c' hk
    (c'.image_depth_lt_mem_nhdsSet (by norm_num : (0 : ℝ) < 3 / 8))
  obtain ⟨Ψ, -, hΨK, δ₂, hδ₂, hΨ⟩ := d.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet d' hk
    (d.image_depth_lt_mem_nhdsSet (by norm_num : (0 : ℝ) < 3 / 8))
  let G := (Φ.sliceProdLeft (d.contMDiff_depthCutoff hk')).trans
    (Ψ.sliceProdRight (c'.contMDiff_depthCutoff hk'))
  have hG (z : M × N) : G z = (Φ (d.depthCutoff z.2, z.1),
      Ψ (c'.depthCutoff (Φ (d.depthCutoff z.2, z.1)), z.2)) := by
    simp only [G, Diffeomorph.coe_trans, comp_apply, Diffeotopy.sliceProdLeft_apply,
      Diffeotopy.sliceProdRight_apply]
  refine ⟨G, fun z hz ↦ ?_, ⟨min (min δ₁ δ₂) (1 / 8), by positivity, fun x y s t hs ht ↦ ?_⟩,
    fun z ↦ ?_, fun z ↦ ?_, fun o z ↦ ?_⟩
  · simp only [G, Diffeomorph.coe_trans, comp_apply]
    rw [mem_prod, not_and_or] at hz
    rcases hz with hx | hy
    · rw [Diffeotopy.sliceProdLeft_apply_of_forall_eq _ _ fun t ↦ hΦK t _ hx,
        Diffeotopy.sliceProdRight_apply_of_eq_zero _ _ (c'.depthCutoff_eq_zero hx)]
    · rw [Diffeotopy.sliceProdLeft_apply_of_eq_zero _ _ (d.depthCutoff_eq_zero hy),
        Diffeotopy.sliceProdRight_apply_of_forall_eq _ _ fun t ↦ hΨK t _ hy]
  · have hs' := lt_min_iff.1 hs
    have ht' := lt_min_iff.1 ht
    simp only [G, Diffeomorph.coe_trans, comp_apply]
    rw [Diffeotopy.sliceProdLeft_apply_of_eq_one _ _
        (d.depthCutoff_apply_eq_one (p := (y, t)) ht'.2.le), hΦ (x, s) (lt_min_iff.1 hs'.1).1,
      Diffeotopy.sliceProdRight_apply_of_eq_one _ _
        (c'.depthCutoff_apply_eq_one (p := (x, s)) hs'.2.le), hΨ (y, t) (lt_min_iff.1 ht'.1).2]
  · have h := Set.ext_iff.1 ((Φ.timeSlice (d.depthCutoff z.2)).preimage_boundary hk0) z.1
    rw [mem_preimage, Diffeotopy.timeSlice_apply] at h
    simpa only [hG, mem_prod, mem_univ, and_true] using h
  · have h := Set.ext_iff.1 ((Ψ.timeSlice
      (c'.depthCutoff (Φ (d.depthCutoff z.2, z.1)))).preimage_boundary hk0) z.2
    rw [mem_preimage, Diffeotopy.timeSlice_apply] at h
    simpa only [hG, mem_prod, mem_univ, true_and] using h
  · -- Both sliced motions are isotopic to the identity.
    exact (Ψ.isOrientationPreservingAt_sliceProdRight _ hk₁ o _).comp
      (Φ.isOrientationPreservingAt_sliceProdLeft _ hk₁ o z)

/-- **Independence of the rounded product from the collars.** Let `M` and `N` be smooth Hausdorff
manifolds with compact boundaries, `c, c'` two `C^k` collars of `M` and `d, d'` two `C^k` collars
of `N`, `1 ≤ k`. There is a `C^k` diffeomorphism `F` from `M × N` with the rounded atlas for
`(c, d)` to `M × N` with the rounded atlas for `(c', d')` such that:
* `F` is the identity outside the collar `c' × d` of the corner, the product of the parts of depth
  less than `3 / 8` of `c'` and `d`;
* near the corner, for depths `s, t` less than some `δ > 0`,
  `F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))`, so that `F` reads as the identity in the corner
  charts;
* `F` preserves the two pieces `∂M × N` and `M × ∂N` of the boundary;
* for orientations `o₁` of `M` and `o₂` of `N`, `F` preserves orientation from the rounded
  orientation for `(c, d)` to the rounded orientation for `(c', d')`. -/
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
      (∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N) ∧
      ∀ (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
        (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1))) (z : M × N),
        @IsOrientationPreservingAt _ _ (M × N) _ _ _ (𝓡∂ (p + q + 1 + 1)) _
          (roundedChartedSpace c d) _ _ _ (M × N) _ _ _ (𝓡∂ (p + q + 1 + 1)) _
          (roundedChartedSpace c' d') _ _ _
          (letI := roundedChartedSpace c d;
            (isManifold_roundedChartedSpace c d).of_le (by exact_mod_cast hk))
          (letI := roundedChartedSpace c' d';
            (isManifold_roundedChartedSpace c' d').of_le (by exact_mod_cast hk))
          (roundedOrientation c d (by exact_mod_cast hk) o₁ o₂)
          (roundedOrientation c' d' (by exact_mod_cast hk) o₁ o₂) F z := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hk₁ : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have : IsManifold (𝓡∂ (p + 1)) k M := .of_le hk'
  have : IsManifold (𝓡∂ (q + 1)) k N := .of_le hk'
  obtain ⟨G, hsupp, ⟨δ, hδ, hcorner⟩, hb₁, hb₂, hor⟩ := exists_diffeomorph_prod_collar c c' d d' hk
  -- Near the corner locus, `G` reads as the identity in the corner charts.
  have hGc (v : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare)
      (hv : ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < δ ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < δ) :
      G (roundedCorner c d v) = roundedCorner c' d' v := by
    simp only [roundedCorner_apply]
    exact hcorner _ _ _ _ hv.1 hv.2
  have hforward (x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) :
      G ∘ roundedCorner c d =ᶠ[𝓝 (x, roundedSquareHomeomorph
        (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c' d' ∘ id := by
    filter_upwards [eventually_normalCoord_lt_roundedSquareHomeomorph_symm hδ x] with v hv
    exact hGc v hv
  refine ⟨roundedDiffeomorph c d c' d' le_rfl G (fun x ↦ ⟨id, contMDiffAt_id, hforward x⟩)
      (fun x ↦ ⟨id, contMDiffAt_id,
        G.toEquiv.symm_comp_eventuallyEq_iff.2 (hforward x).symm⟩), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, fun o₁ o₂ ↦
    isOrientationPreservingAt_roundedOrientation_of_interior c d c' d' hk₁ o₁ o₂ o₁ o₂ _
      (fun z hz hGz ↦ ?_) fun z _ ↦ ?_⟩
  all_goals try simp only [coe_roundedDiffeomorph]
  · exact hsupp
  · exact ⟨δ, hδ, hcorner⟩
  · exact hb₁
  · exact hb₂
  · -- An interior point stays off `∂M × N`, hence off the corner.
    rw [coe_roundedDiffeomorph] at hGz
    have h := (hb₁ z).1 ⟨hGz.1, mem_univ _⟩
    rw [← ModelWithCorners.compl_boundary] at hz
    exact hz.1 h.1
  · exact hor _ z

end Comparison

end TauCeti
