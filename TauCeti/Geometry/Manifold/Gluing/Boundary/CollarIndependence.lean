/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
import TauCeti.Geometry.Manifold.Boundary.Collar.Transport
import TauCeti.Geometry.Manifold.Boundary.Collar.Uniqueness
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Gluing along the boundary does not depend on the collars

Let `M` and `N` be smooth Hausdorff manifolds with boundary, and let `e : ∂M ≃ ∂N` be a `C^k`
diffeomorphism of compact boundaries, `k ≤ ∞`. The glued space `M ∪_e N` is a pushout and
involves no collars, but its atlas `TauCeti.BoundaryPushout.chartedSpace c d e` does. This file
shows that another choice of collars gives a diffeomorphic manifold, by a diffeomorphism which
fixes the seam pointwise and every point outside a prescribed neighbourhood of the seam.

The atlases themselves differ in general, so the identity of `M ∪_e N` need not be such a
diffeomorphism. By the uniqueness of collars there are diffeomorphisms of `M` and of `N`, equal to
the identity on the boundary and away from it, which carry the given collars to the other ones near
the boundary. They glue to a homeomorphism of `M ∪_e N`, and it is smooth because smoothness across
the seam only depends on the germs of the collars (`TauCeti.BoundaryPushout.congrDiffeomorph`).
This argument needs `1 ≤ k`; for `k = 0` the identity of `M ∪_e N` is already a diffeomorphism.

For the double of `M` the same diffeomorphism can be used on both copies, so the comparison of the
two smooth structures commutes with the exchange of the copies.

## Main results

* `TauCeti.BoundaryPushout.exists_diffeomorph_chartedSpace`: two choices of collars give
  diffeomorphic glued manifolds, by a diffeomorphism induced by diffeomorphisms of the pieces which
  fix the boundaries, and which fixes every point outside a prescribed neighbourhood of the seam.
* `TauCeti.BoundaryPushout.exists_diffeomorph_chartedSpace_eventually_eq`: the diffeomorphism can be
  taken to be the identity on the seam and near the complement of the seam collar.
* `TauCeti.BoundaryPushout.exists_diffeomorph_of_intertwine`: diffeomorphisms of the pieces which
  intertwine the boundary identifications give a diffeomorphism of the glued manifolds, for any
  collars, which agrees with them on the seam and away from it.
* `TauCeti.SmoothCollar.exists_diffeomorph_doubleChartedSpace`: the smooth structures on the double
  given by two collars are diffeomorphic, by a diffeomorphism which acts in the same way on both
  copies.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Section 2.
-/

public section

open CategoryTheory Filter Limits Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

variable {n : ℕ} {k : ℕ∞} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- At regularity `0`, a homeomorphism is a diffeomorphism for any two atlases. This is the
topological case of the comparison theorems below, whose proofs use derivatives of the collars. -/
private theorem exists_diffeomorph_zero_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] (h : X ≃ₜ Y) :
    ∃ F : X ≃ₘ^((0 : ℕ∞) : ℕ∞ω)⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ Y, ∀ x, F x = h x :=
  ⟨{ toEquiv := h.toEquiv
     contMDiff_toFun := contMDiff_zero_iff.2 h.continuous
     contMDiff_invFun := contMDiff_zero_iff.2 h.symm.continuous }, fun _ ↦ rfl⟩

/-- A diffeomorphism which fixes the boundary restricts to the identity there. -/
private theorem restrictBoundary_apply_eq_self {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M}
    (hφ : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) (x : (𝓡∂ (n + 1)).boundary M) :
    φ.restrictBoundary x = x :=
  Subtype.ext ((φ.coe_restrictBoundary_apply x).trans (hφ x x.property))

namespace SmoothCollar

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- Two collars of a compact boundary are carried to each other near the boundary by a
diffeomorphism which fixes the boundary and every point outside a prescribed neighbourhood of it. -/
private theorem exists_diffeomorph_eventually_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    {U : Set M} (hU : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, U ∈ 𝓝 x) :
    ∃ φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) ∧ (∀ x ∉ U, φ x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos), φ (c p) = c' p := by
  obtain ⟨Φ, hb, hΦU, δ, hδ, hΦ⟩ :=
    c.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet c' hk (mem_nhdsSet_iff_forall.2 hU)
  exact ⟨Φ.final, fun x hx ↦ (Φ.final_apply x).trans (hb 1 x hx),
    fun x hx ↦ (Φ.final_apply x).trans (hΦU 1 x hx),
    fun x ↦ mem_of_superset (setOf_depth_lt_mem_nhds hδ x) hΦ⟩

/-- A diffeomorphism `φ : M ≃ M'` can be corrected near the compact boundary of `M`, by a
diffeomorphism `α` of `M` fixing the boundary, so that it carries a given collar of `M` to a given
collar of `M'` near the boundary. -/
private theorem exists_diffeomorph_trans_eventually_eq {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] (c : SmoothCollar n k M)
    (c' : SmoothCollar n k M') (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (hk : 1 ≤ k)
    {U : Set M} (hU : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, U ∈ 𝓝 x) :
    ∃ α : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, α x = x) ∧ (∀ x ∉ U, α x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
        (α.trans φ) (c p) = c' ((α.trans φ).restrictBoundary p.1, p.2) := by
  obtain ⟨α, hα, hαU, hαc⟩ := c.exists_diffeomorph_eventually_eq (c'.map φ.symm) hk hU
  refine ⟨α, hα, hαU, fun x ↦ ?_⟩
  filter_upwards [hαc x] with p hp
  rw [Diffeomorph.coe_trans, Function.comp_apply, hp, map_apply, Diffeomorph.apply_symm_apply,
    Diffeomorph.restrictBoundary_trans, Diffeomorph.coe_trans, Function.comp_apply,
    restrictBoundary_apply_eq_self hα, Diffeomorph.symm_symm]

end SmoothCollar

namespace BoundaryPushout

section Induced

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]
  {c c' : SmoothCollar n k M} {d d' : SmoothCollar n k N}
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))
  {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M} {ψ : N ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N}

/-- Diffeomorphisms of the pieces which fix the boundaries and carry the collars to each other near
the boundaries induce a diffeomorphism between the two smooth structures on `M ∪_e N`. -/
private theorem exists_diffeomorph_of_fixes_boundary
    (hφ : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) (hψ : ∀ y ∈ (𝓡∂ (n + 1)).boundary N, ψ y = y)
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos), φ (c p) = c' p)
    (hd : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos), ψ (d p) = d' p) :
    ∃ F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (n + 1)) (𝓡 (n + 1))
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c d e)
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c' d' e) k,
      (∀ x, F (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
        pushout.inl (seamInl M) (seamInr e.toHomeomorph) (φ x)) ∧
      ∀ y, F (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
        pushout.inr (seamInl M) (seamInr e.toHomeomorph) (ψ y) := by
  have hφ' := restrictBoundary_apply_eq_self hφ
  have hψ' := restrictBoundary_apply_eq_self hψ
  have hc' (x) : ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2) := by simpa only [hφ'] using hc x
  have hd' (y) : ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ (d p) = d' (ψ.restrictBoundary p.1, p.2) := by simpa only [hψ'] using hd y
  have he (x) : ψ.restrictBoundary (e x) = e (φ.restrictBoundary x) := by rw [hφ', hψ']
  exact ⟨congrDiffeomorph φ ψ hc' hd' he, congrDiffeomorph_inl φ ψ hc' hd' he,
    congrDiffeomorph_inr φ ψ hc' hd' he⟩

end Induced

section Independence

variable [T2Space M] [T2Space N] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ N]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]
  (c c' : SmoothCollar n k M) (d d' : SmoothCollar n k N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))

/-- **Gluing along the boundary does not depend on the collars.** Let `M` and `N` be Hausdorff
smooth manifolds glued along a `C^k` diffeomorphism `e` of their compact boundaries, `k ≤ ∞`,
and let `U` be a neighbourhood of the seam in `M ∪_e N`. The smooth structures on `M ∪_e N` given by
the collars `c`, `d` and by the collars `c'`, `d'` are diffeomorphic, by a diffeomorphism which
is the identity outside `U` and is induced by diffeomorphisms `φ` of `M` and `ψ` of `N` fixing the
boundaries pointwise. In particular it fixes the seam pointwise and preserves both pieces. -/
theorem exists_diffeomorph_chartedSpace {U : Set (BoundaryPushout e.toHomeomorph)}
    (hU : U ∈ 𝓝ˢ (range fun x : (𝓡∂ (n + 1)).boundary M ↦
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M))) :
    ∃ (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M) (ψ : N ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N)
      (F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (n + 1)) (𝓡 (n + 1))
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c d e)
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c' d' e) k),
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) ∧ (∀ y ∈ (𝓡∂ (n + 1)).boundary N, ψ y = y) ∧
      (∀ x, F (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
        pushout.inl (seamInl M) (seamInr e.toHomeomorph) (φ x)) ∧
      (∀ y, F (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
        pushout.inr (seamInl M) (seamInr e.toHomeomorph) (ψ y)) ∧
      ∀ z ∉ U, F z = z := by
  obtain rfl | hk := eq_zero_or_pos k
  · obtain ⟨F, hF⟩ := @exists_diffeomorph_zero_eq _ _ _ _ _ (chartedSpace c d e)
      (chartedSpace c' d' e) (Homeomorph.refl (BoundaryPushout e.toHomeomorph))
    exact ⟨.refl _ _ _, .refl _ _ _, F, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ hF _, fun _ ↦ hF _,
      fun _ _ ↦ hF _⟩
  replace hk : 1 ≤ k := Order.one_le_iff_pos.2 hk
  have hk' : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold (𝓡∂ (n + 1)) k M := .of_le hk'
  have : IsManifold (𝓡∂ (n + 1)) k N := .of_le hk'
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary N) := e.toHomeomorph.compactSpace
  rw [mem_nhdsSet_iff_forall] at hU
  obtain ⟨φ, hφ, hφU, hφc⟩ := c.exists_diffeomorph_eventually_eq c' hk
    (U := pushout.inl (seamInl M) (seamInr e.toHomeomorph) ⁻¹' U) fun x hx ↦
      (isClosedEmbedding_inl e.toHomeomorph).continuous.continuousAt.preimage_mem_nhds
        (hU _ ⟨⟨x, hx⟩, rfl⟩)
  obtain ⟨ψ, hψ, hψU, hψd⟩ := d.exists_diffeomorph_eventually_eq d' hk
    (U := pushout.inr (seamInl M) (seamInr e.toHomeomorph) ⁻¹' U) fun y hy ↦
      (isClosedEmbedding_inr e.toHomeomorph).continuous.continuousAt.preimage_mem_nhds
        (hU _ ⟨e.symm ⟨y, hy⟩, by
          have h := inl_boundary_eq_inr e.toHomeomorph (e.symm ⟨y, hy⟩)
          rwa [Diffeomorph.coe_toHomeomorph, Diffeomorph.apply_symm_apply] at h⟩)
  obtain ⟨F, hFl, hFr⟩ := exists_diffeomorph_of_fixes_boundary e hφ hψ hφc hψd
  refine ⟨φ, ψ, F, hφ, hψ, hFl, hFr, fun z hz ↦ ?_⟩
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := (range_inl_union_range_inr e.toHomeomorph).symm ▸ mem_univ z
  · rw [hFl, hφU x hz]
  · rw [hFr, hψU y hz]

/-- **Gluing along the boundary does not depend on the collars**, with the comparison supported
inside the seam collar: the diffeomorphism between the smooth structures on `M ∪_e N` given by two
choices of collars can be taken to be the identity on the seam and near every point outside the
image of the seam collar of `c` and `d`. -/
theorem exists_diffeomorph_chartedSpace_eventually_eq :
    ∃ F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (n + 1)) (𝓡 (n + 1))
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c d e)
        (BoundaryPushout e.toHomeomorph) _ (chartedSpace c' d' e) k,
      (∀ x : (𝓡∂ (n + 1)).boundary M,
        F (pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M)) =
          pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M)) ∧
      ∀ᶠ z in 𝓝ˢ (range (seamCollar c d e))ᶜ, F z = z := by
  let := chartedSpace c d e
  have : LocallyCompactSpace (BoundaryPushout e.toHomeomorph) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) _
  -- Choose a compact neighbourhood of the seam inside the image of the seam collar.
  obtain ⟨K, hK, hsK, hKs⟩ := exists_compact_between
    (isCompact_range ((isClosedEmbedding_inl e.toHomeomorph).continuous.comp
      (continuous_subtypeVal (p := (· ∈ (𝓡∂ (n + 1)).boundary M)))))
    (isOpenEmbedding_seamCollar c d e).isOpen_range (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, seamCollar_depthOfNormal_zero c d e x⟩)
  obtain ⟨φ, -, F, hφ, -, hFl, -, hF⟩ := exists_diffeomorph_chartedSpace c c' d d' e
    (subset_interior_iff_mem_nhdsSet.1 hsK)
  exact ⟨F, fun x ↦ by rw [hFl, hφ x x.property],
    mem_of_superset (hK.isClosed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2 hKs)) hF⟩

/-- **Naturality of gluing along the boundary, for any collars.** Diffeomorphisms `φ : M ≃ M'` and
`ψ : N ≃ N'` which intertwine the diffeomorphisms `e` and `e'` of compact boundaries give a
diffeomorphism `M ∪_e N ≃ M' ∪_{e'} N'`, whichever collars are used to glue. It agrees with `φ` and
`ψ` on the boundaries and outside prescribed neighbourhoods `U` and `V` of them. -/
theorem exists_diffeomorph_of_intertwine {M' N' : Type u} [TopologicalSpace M']
    [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N'] [IsManifold (𝓡∂ (n + 1)) k M']
    [IsManifold (𝓡∂ (n + 1)) k N'] (c' : SmoothCollar n k M') (d' : SmoothCollar n k N')
    {e' : ↥((𝓡∂ (n + 1)).boundary M') ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N')}
    (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (ψ : N ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N')
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M))
    {V : Set N} (hV : V ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary N)) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    ∃ F : BoundaryPushout e.toHomeomorph ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯
        BoundaryPushout e'.toHomeomorph,
      (∀ x, x ∈ (𝓡∂ (n + 1)).boundary M ∨ x ∉ U →
        F (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
          pushout.inl (seamInl M') (seamInr e'.toHomeomorph) (φ x)) ∧
      ∀ y, y ∈ (𝓡∂ (n + 1)).boundary N ∨ y ∉ V →
        F (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
          pushout.inr (seamInl M') (seamInr e'.toHomeomorph) (ψ y) := by
  obtain rfl | hk := eq_zero_or_pos k
  · let := chartedSpace c d e
    let := chartedSpace c' d' e'
    obtain ⟨F, hF⟩ := exists_diffeomorph_zero_eq (n := n) (congr (e' := e'.toHomeomorph)
      e.toHomeomorph φ.toHomeomorph ψ.toHomeomorph φ.restrictBoundary.toHomeomorph
      φ.coe_restrictBoundary_apply fun x ↦ by
        simp only [Diffeomorph.coe_toHomeomorph, ← he, Diffeomorph.coe_restrictBoundary_apply])
    exact ⟨F, fun x _ ↦ (hF _).trans (congr_inl _ _ _ _ _ _ x),
      fun y _ ↦ (hF _).trans (congr_inr _ _ _ _ _ _ y)⟩
  replace hk : 1 ≤ k := Order.one_le_iff_pos.2 hk
  have hk' : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold (𝓡∂ (n + 1)) k M := .of_le hk'
  have : IsManifold (𝓡∂ (n + 1)) k N := .of_le hk'
  have : CompactSpace ↥((𝓡∂ (n + 1)).boundary N) := e.toHomeomorph.compactSpace
  -- Correct `φ` and `ψ` near the boundaries, so that they carry `c` and `d` to `c'` and `d'` there.
  obtain ⟨α, hα, hαU, hc⟩ := c.exists_diffeomorph_trans_eventually_eq c' φ hk
    (mem_nhdsSet_iff_forall.1 hU)
  obtain ⟨β, hβ, hβV, hd⟩ := d.exists_diffeomorph_trans_eventually_eq d' ψ hk
    (mem_nhdsSet_iff_forall.1 hV)
  have he' (x) : (β.trans ψ).restrictBoundary (e x) = e' ((α.trans φ).restrictBoundary x) := by
    simp only [Diffeomorph.restrictBoundary_trans, Diffeomorph.coe_trans, Function.comp_apply,
      restrictBoundary_apply_eq_self hα, restrictBoundary_apply_eq_self hβ, he]
  refine ⟨congrDiffeomorph (α.trans φ) (β.trans ψ) hc hd he', fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [congrDiffeomorph_inl, Diffeomorph.coe_trans, Function.comp_apply, hx.elim (hα x) (hαU x)]
  · rw [congrDiffeomorph_inr, Diffeomorph.coe_trans, Function.comp_apply, hy.elim (hβ y) (hβV y)]

end Independence

end BoundaryPushout

namespace SmoothCollar

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **The double does not depend on the collar.** Let `M` be a Hausdorff smooth manifold with
compact boundary and `U` a neighbourhood of the seam in its double `D(M)`. The smooth structures on
`D(M)` given by two `C^k` collars of `M`, `k ≤ ∞`, are diffeomorphic, by a diffeomorphism which
is the identity outside `U` and acts on both copies of `M` by the same diffeomorphism `φ` of `M`
fixing `∂M` pointwise. In particular it fixes the seam pointwise and commutes with the exchange of
the two copies. -/
theorem exists_diffeomorph_doubleChartedSpace (c c' : SmoothCollar n k M)
    {U : Set (BoundaryDouble n M)}
    (hU : U ∈ 𝓝ˢ (BoundaryDouble.inl '' (𝓡∂ (n + 1)).boundary M)) :
    ∃ (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M)
      (F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (n + 1)) (𝓡 (n + 1))
        (BoundaryDouble n M) _ c.doubleChartedSpace (BoundaryDouble n M) _ c'.doubleChartedSpace k),
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) ∧
      (∀ x, F (BoundaryDouble.inl x) = BoundaryDouble.inl (φ x)) ∧
      (∀ x, F (BoundaryDouble.inr x) = BoundaryDouble.inr (φ x)) ∧
      ∀ z ∉ U, F z = z := by
  obtain rfl | hk := eq_zero_or_pos k
  · obtain ⟨F, hF⟩ := @exists_diffeomorph_zero_eq _ _ _ _ _ c.doubleChartedSpace
      c'.doubleChartedSpace (Homeomorph.refl (BoundaryDouble n M))
    exact ⟨.refl _ _ _, F, fun _ _ ↦ rfl, fun _ ↦ hF _, fun _ ↦ hF _, fun _ _ ↦ hF _⟩
  replace hk : 1 ≤ k := Order.one_le_iff_pos.2 hk
  have : IsManifold (𝓡∂ (n + 1)) k M := .of_le (n := ∞) (by exact_mod_cast le_top)
  rw [mem_nhdsSet_iff_forall] at hU
  obtain ⟨φ, hφ, hφU, hφc⟩ := c.exists_diffeomorph_eventually_eq c' hk
    (U := BoundaryDouble.inl ⁻¹' U ∩ BoundaryDouble.inr ⁻¹' U) fun x hx ↦ inter_mem
      (BoundaryDouble.isClosedEmbedding_inl.continuous.continuousAt.preimage_mem_nhds
        (hU _ (mem_image_of_mem _ hx)))
      (BoundaryDouble.isClosedEmbedding_inr.continuous.continuousAt.preimage_mem_nhds
        (BoundaryDouble.inl_eq_inr_of_mem_boundary hx ▸ hU _ (mem_image_of_mem _ hx)))
  obtain ⟨F, hFl, hFr⟩ : ∃ F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (n + 1)) (𝓡 (n + 1))
      (BoundaryDouble n M) _ c.doubleChartedSpace (BoundaryDouble n M) _ c'.doubleChartedSpace k,
      (∀ x, F (BoundaryDouble.inl x) = BoundaryDouble.inl (φ x)) ∧
        ∀ x, F (BoundaryDouble.inr x) = BoundaryDouble.inr (φ x) := by
    rw [BoundaryDouble.inl_eq_pushout_inl, BoundaryDouble.inr_eq_pushout_inr]
    exact BoundaryPushout.exists_diffeomorph_of_fixes_boundary
      (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k) hφ hφ hφc hφc
  refine ⟨φ, F, hφ, hFl, hFr, fun z hz ↦ ?_⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
    (BoundaryDouble.range_inl_union_range_inr (n := n) (M := M)).symm ▸ mem_univ z
  · rw [hFl, hφU x fun h ↦ hz h.1]
  · rw [hFr, hφU x fun h ↦ hz h.2]

end SmoothCollar

end TauCeti
