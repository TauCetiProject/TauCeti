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
outside a collar of the corner, it reads as the identity in the corner charts near the corner, and
it preserves the two pieces `∂M × N` and `M × ∂N` of the boundary.

## Construction

Collar uniqueness (`TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq`) gives diffeotopies `Φ`
of `M` and `Ψ` of `N`, fixing the boundaries, whose final maps carry `c` to `c'` and `d` to `d'`
near the boundaries. The diffeomorphism is the composite of two sliced motions
(`TauCeti.Diffeotopy.sliceProdLeft`, `TauCeti.Diffeotopy.sliceProdRight`):

`(x, y) ↦ (Φ (τ y, x), y) ↦ (x', Ψ (ρ x', y))`,

where `τ` is the depth cut-off of `d` and `ρ` that of `c'` (`TauCeti.SmoothCollar.depthCutoff`).
Both slices are `C^k` diffeomorphisms for the product atlas. Near the corner, `τ` and `ρ` are `1`,
so the composite sends `(c (x, s), d (y, t))` to `(c' (x, s), d' (y, t))`.

Smoothness for the rounded atlases is local. Away from `∂M × ∂N` the rounded atlas of the source
agrees locally with the product atlas (`TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`), and
the identity from the product atlas to the rounded atlas of the target is `C^k`
(`TauCeti.contMDiff_id_roundedChartedSpace`). At the corner the map reads as a `C^k` map in the
corner charts (`TauCeti.isLocalDiffeomorph_roundedCorner`).

## Main results

* `TauCeti.contMDiff_roundedChartedSpace_of_eventuallyEq`: a map between products that is `C^k`
  for the product atlases is `C^k` for the rounded atlases, if near the corner it reads as a `C^k`
  map in the corner charts.
* `TauCeti.roundedDiffeomorph`: a diffeomorphism for the product atlases that reads as `C^k` maps
  in the corner charts near the corner, in both directions, is a diffeomorphism for the rounded
  atlases.
* `TauCeti.exists_diffeomorph_roundedChartedSpace`: the rounded products for two choices of collars
  are `C^k` diffeomorphic, by a map that is the identity outside a collar of the corner, is
  `c' × d' ∘ (c × d)⁻¹` near the corner and preserves `∂M × N` and `M × ∂N`.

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

/-! ### A smoothness criterion between rounded products -/

section Criterion

variable {k : WithTop ℕ∞} {M' N' : Type*}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (p + 1)) M']
  [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace (q + 1)) N']
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  [IsManifold (𝓡∂ (p + 1)) k M'] [IsManifold (𝓡∂ (q + 1)) k N']
  (c : SmoothCollar p k M) (d : SmoothCollar q k N)
  (c' : SmoothCollar p k M') (d' : SmoothCollar q k N')

/-- **Smoothness between rounded products.** A map `G : M × N → M' × N'` that is `C^k` for the
product atlases is `C^k` for the rounded atlases, provided that near every point `(x, 0)` of the
corner chart of `M × N` it reads as a `C^k` map `h` in the corner charts:
`G ∘ roundedCorner c d = roundedCorner c' d' ∘ h` near `(x, 0)`. -/
theorem contMDiff_roundedChartedSpace_of_eventuallyEq {G : M × N → M' × N'}
    (hG : ContMDiff ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k G)
    (hcorner : ∀ x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N),
      ∃ h : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare →
          (↥((𝓡∂ (p + 1)).boundary M') × ↥((𝓡∂ (q + 1)).boundary N')) × roundedSquare,
        ContMDiffAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
          k h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G ∘ roundedCorner c d =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c' d' ∘ h) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    ContMDiff (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1)) k G := by
  let _ := roundedChartedSpace c d
  let _ := roundedChartedSpace c' d'
  intro z
  by_cases hz : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)
  · -- At the corner, invert the corner chart of the source.
    obtain ⟨hz₁, hz₂⟩ := hz
    let x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N) := (⟨z.1, hz₁⟩, ⟨z.2, hz₂⟩)
    obtain ⟨h, hh, hGh⟩ := hcorner x
    let w := (x, roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos))
    have hw : roundedCorner c d w = z := roundedCorner_zero c d x
    have hR := isLocalDiffeomorph_roundedCorner c d w
    have hR' := isLocalDiffeomorph_roundedCorner c' d' (h w)
    have hLw : hR.localInverse (roundedCorner c d w) = w :=
      hR.localInverse_left_inv hR.localInverse_mem_target
    have hL : Tendsto hR.localInverse (𝓝 (roundedCorner c d w)) (𝓝 w) := by
      have := hR.continuousAt_localInverse
      rwa [ContinuousAt, hLw] at this
    have heq : G =ᶠ[𝓝 (roundedCorner c d w)] roundedCorner c' d' ∘ h ∘ hR.localInverse := by
      filter_upwards [hR.localInverse_eventuallyEq_right, hL.eventually hGh] with y hy₁ hy₂
      simp only [comp_apply, id_eq] at hy₁ hy₂ ⊢
      rw [← hy₂, hy₁]
    rw [← hw]
    exact (hR'.contMDiffAt.comp_of_eq (hh.comp_of_eq hR.contMDiffAt_localInverse hLw)
      (congrArg h hLw)).congr_of_eventuallyEq heq
  · -- Away from the corner, pass through the product atlases.
    exact (contMDiff_id_roundedChartedSpace c' d' (G z)).comp z
      ((hG z).comp z (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).contMDiffAt)

/-- **A diffeomorphism between rounded products.** A `C^k` diffeomorphism `G : M × N ≃ M' × N'` for
the product atlases is a `C^k` diffeomorphism for the rounded atlases, provided that near the corner
both `G` and its inverse read as `C^k` maps in the corner charts
(`TauCeti.contMDiff_roundedChartedSpace_of_eventuallyEq`). -/
def roundedDiffeomorph
    (G : (M × N) ≃ₘ^k⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))⟯ (M' × N'))
    (hG : ∀ x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N),
      ∃ h : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare →
          (↥((𝓡∂ (p + 1)).boundary M') × ↥((𝓡∂ (q + 1)).boundary N')) × roundedSquare,
        ContMDiffAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
          k h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G ∘ roundedCorner c d =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c' d' ∘ h)
    (hG' : ∀ x : ↥((𝓡∂ (p + 1)).boundary M') × ↥((𝓡∂ (q + 1)).boundary N'),
      ∃ h : (↥((𝓡∂ (p + 1)).boundary M') × ↥((𝓡∂ (q + 1)).boundary N')) × roundedSquare →
          (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare,
        ContMDiffAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
          k h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G.symm ∘ roundedCorner c' d' =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c d ∘ h) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    (M × N) ≃ₘ^k⟮𝓡∂ (p + q + 1 + 1), 𝓡∂ (p + q + 1 + 1)⟯ (M' × N') :=
  letI := roundedChartedSpace c d
  letI := roundedChartedSpace c' d'
  { toEquiv := G.toEquiv
    contMDiff_toFun := contMDiff_roundedChartedSpace_of_eventuallyEq c d c' d' G.contMDiff hG
    contMDiff_invFun :=
      contMDiff_roundedChartedSpace_of_eventuallyEq c' d' c d G.symm.contMDiff hG' }

@[simp]
theorem coe_roundedDiffeomorph
    (G : (M × N) ≃ₘ^k⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))⟯ (M' × N'))
    (hG hG') : ⇑(roundedDiffeomorph c d c' d' G hG hG') = G := by
  unfold roundedDiffeomorph
  rfl

end Criterion

/-! ### The comparison diffeomorphism -/

/-- Near `(x, 0)`, the collar depths read from a point of the corner chart are less than `1 / 8`. -/
private theorem eventually_depth_lt_roundedSquareHomeomorph_symm
    (x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) :
    ∀ᶠ v in 𝓝 (x, roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos)),
      ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < 1 / 8 ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < 1 / 8 := by
  have hopen : IsOpen {r : normalIioOpens 1 × normalIioOpens 1 |
      (r.1 : EuclideanHalfSpace 1).val 0 < 1 / 8 ∧ (r.2 : EuclideanHalfSpace 1).val 0 < 1 / 8} :=
    have h₁ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.1 : EuclideanHalfSpace 1).val 0 := by fun_prop
    have h₂ : Continuous fun r : normalIioOpens 1 × normalIioOpens 1 ↦
        (r.2 : EuclideanHalfSpace 1).val 0 := by fun_prop
    (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  refine (hopen.preimage (roundedSquareHomeomorph.symm.continuous.comp continuous_snd)).mem_nhds ?_
  simp [coe_normalIioOpensZero]

section Comparison

variable [T2Space M] [T2Space N] [CompactSpace ↥((𝓡∂ (p + 1)).boundary M)]
  [CompactSpace ↥((𝓡∂ (q + 1)).boundary N)] [IsManifold (𝓡∂ (p + 1)) ∞ M]
  [IsManifold (𝓡∂ (q + 1)) ∞ N] {k : ℕ∞}

/-- A diffeotopy fixing the boundary pointwise preserves the boundary and its complement. -/
private theorem Diffeotopy.apply_mem_boundary_iff {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {Φ : Diffeotopy (𝓡∂ (n + 1)) k X}
    (hΦ : ∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary X, Φ (t, x) = x) (t : unitInterval) (x : X) :
    Φ (t, x) ∈ (𝓡∂ (n + 1)).boundary X ↔ x ∈ (𝓡∂ (n + 1)).boundary X := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hΦ t x h).symm ▸ h⟩
  have h₁ : Φ.symm (t, Φ (t, x)) = Φ (t, x) :=
    Φ.symm_apply_eq_self_iff.2 (hΦ t _ h)
  rw [Φ.symm_apply_mk_apply] at h₁
  exact h₁ ▸ h

/-- The comparison map for the product atlas: the composite of the motion of the collars of `M`,
damped by the depth cut-off of `d`, and the motion of the collars of `N`, damped by the depth
cut-off of `c'`. -/
private theorem exists_diffeomorph_prod_collar (c c' : SmoothCollar p k M)
    (d d' : SmoothCollar q k N) (hk : 1 ≤ k) :
    ∃ F : (M × N) ≃ₘ^k⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))⟯ (M × N),
      (∀ z ∉ (c '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
          c' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}) ×ˢ
          (d '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
          d' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}), F z = z) ∧
      (∀ (x : ↥((𝓡∂ (p + 1)).boundary M)) (y : ↥((𝓡∂ (q + 1)).boundary N))
          (s t : normalIioOpens 1), (s : EuclideanHalfSpace 1).val 0 < 1 / 8 →
          (t : EuclideanHalfSpace 1).val 0 < 1 / 8 →
          F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))) ∧
      (∀ z, F z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ ↔ z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ) ∧
      ∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨Φ, hΦb, hΦK, hΦ⟩ := c.exists_diffeotopy_final_apply_eq c' hk
  obtain ⟨Ψ, hΨb, hΨK, hΨ⟩ := d.exists_diffeotopy_final_apply_eq d' hk
  let G := (Φ.sliceProdLeft (d.contMDiff_depthCutoff hk')).trans
    (Ψ.sliceProdRight (c'.contMDiff_depthCutoff hk'))
  have hG (z : M × N) : G z = (Φ (d.depthCutoff z.2, z.1),
      Ψ (c'.depthCutoff (Φ (d.depthCutoff z.2, z.1)), z.2)) := by
    simp only [G, Diffeomorph.coe_trans, comp_apply, Diffeotopy.sliceProdLeft_apply,
      Diffeotopy.sliceProdRight_apply]
  refine ⟨G, fun z hz ↦ ?_, fun x y s t hs ht ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [mem_prod, not_and_or] at hz
    rcases hz with hx | hy
    · have h₀ : c'.depthCutoff z.1 = 0 := c'.depthCutoff_eq_zero fun ⟨s, hs, hsz⟩ ↦
        hx (Or.inr ⟨s, (le_of_lt hs).trans (by norm_num : (3 : ℝ) / 8 ≤ 3 / 4), hsz⟩)
      rw [hG, hΦK _ _ hx, h₀, Ψ.apply_zero]
    · have h₀ : d.depthCutoff z.2 = 0 := d.depthCutoff_eq_zero fun ⟨s, hs, hsz⟩ ↦
        hy (Or.inl ⟨s, (le_of_lt hs).trans (by norm_num : (3 : ℝ) / 8 ≤ 3 / 4), hsz⟩)
      rw [hG, h₀, Φ.apply_zero, hΨK _ _ hy]
  · have h₁ : (Φ.toDiffeomorph (1, c (x, s))).2 = c' (x, s) := by
      have h := hΦ (x, s) (by linarith)
      rwa [Φ.final_apply] at h
    have h₂ : (Ψ.toDiffeomorph (1, d (y, t))).2 = d' (y, t) := by
      have h := hΨ (y, t) (by linarith)
      rwa [Ψ.final_apply] at h
    rw [hG]
    dsimp only
    rw [d.depthCutoff_apply_eq_one (p := (y, t)) ht, h₁,
      c'.depthCutoff_apply_eq_one (p := (x, s)) hs, h₂]
  · simp only [hG, mem_prod, mem_univ, and_true, Diffeotopy.apply_mem_boundary_iff hΦb]
  · simp only [hG, mem_prod, mem_univ, true_and, Diffeotopy.apply_mem_boundary_iff hΨb]

/-- **Independence of the rounded product from the collars.** Let `M` and `N` be smooth Hausdorff
manifolds with compact boundaries, `c, c'` two `C^k` collars of `M` and `d, d'` two `C^k` collars
of `N`, `1 ≤ k`. There is a `C^k` diffeomorphism `F` from `M × N` with the rounded atlas for
`(c, d)` to `M × N` with the rounded atlas for `(c', d')` such that:
* `F` is the identity outside the product of the parts of depth at most `3 / 4` of the collars of
  the two factors;
* near the corner, `F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))`, so that `F` reads as the
  identity in the corner charts;
* `F` preserves the two pieces `∂M × N` and `M × ∂N` of the boundary. -/
theorem exists_diffeomorph_roundedChartedSpace (c c' : SmoothCollar p k M)
    (d d' : SmoothCollar q k N) (hk : 1 ≤ k) :
    ∃ F : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1))
        (M × N) _ (roundedChartedSpace c d) (M × N) _ (roundedChartedSpace c' d') k,
      (∀ z ∉ (c '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
          c' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}) ×ˢ
          (d '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
          d' '' {s | (s.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}), F z = z) ∧
      (∀ (x : ↥((𝓡∂ (p + 1)).boundary M)) (y : ↥((𝓡∂ (q + 1)).boundary N))
          (s t : normalIioOpens 1), (s : EuclideanHalfSpace 1).val 0 < 1 / 8 →
          (t : EuclideanHalfSpace 1).val 0 < 1 / 8 →
          F (c (x, s), d (y, t)) = (c' (x, s), d' (y, t))) ∧
      (∀ z, F z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ ↔ z ∈ (𝓡∂ (p + 1)).boundary M ×ˢ univ) ∧
      ∀ z, F z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N ↔ z ∈ univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold (𝓡∂ (p + 1)) k M := .of_le hk'
  have : IsManifold (𝓡∂ (q + 1)) k N := .of_le hk'
  obtain ⟨G, hsupp, hcorner, hb₁, hb₂⟩ := exists_diffeomorph_prod_collar c c' d d' hk
  -- Near the corner locus, `G` reads as the identity in the corner charts.
  have hGc (v : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare)
      (hv : ((roundedSquareHomeomorph.symm v.2).1 : EuclideanHalfSpace 1).val 0 < 1 / 8 ∧
        ((roundedSquareHomeomorph.symm v.2).2 : EuclideanHalfSpace 1).val 0 < 1 / 8) :
      G (roundedCorner c d v) = roundedCorner c' d' v := by
    simp only [roundedCorner_apply]
    exact hcorner _ _ _ _ hv.1 hv.2
  refine ⟨roundedDiffeomorph c d c' d' G
      (fun x ↦ ⟨id, contMDiffAt_id, by
        filter_upwards [eventually_depth_lt_roundedSquareHomeomorph_symm x] with v hv
        exact hGc v hv⟩)
      (fun x ↦ ⟨id, contMDiffAt_id, by
        filter_upwards [eventually_depth_lt_roundedSquareHomeomorph_symm x] with v hv
        simp only [comp_apply, id_eq]
        rw [← hGc v hv]
        exact G.symm_apply_apply _⟩), ?_⟩
  simp only [coe_roundedDiffeomorph]
  exact ⟨hsupp, hcorner, hb₁, hb₂⟩

end Comparison

end TauCeti
