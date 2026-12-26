/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Transport
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Diffeomorphisms between manifolds glued along their boundaries

Let `M` and `N` be `C^k` manifolds modelled on the half-space `𝓡∂ (n + 1)`, with smooth collars
`c` of `M` and `d` of `N`, and let `e : ∂M ≃ ∂N` be a `C^k` diffeomorphism. The glued manifold
`M ∪_e N` is `TauCeti.BoundaryPushout e` with the atlas
`TauCeti.BoundaryPushout.chartedSpace c d e`. This file constructs two diffeomorphisms between
such glued manifolds.

* **Symmetry.** Exchanging the two pieces is a diffeomorphism `M ∪_e N ≃ N ∪_{e⁻¹} M`, where the
  right side is glued with the collars in the opposite order. Along the seam it reverses the signed
  depth: `(x, t) ↦ (e x, -t)` on the cylinder `∂M × (-1, 1)`.
* **Naturality.** Diffeomorphisms `φ : M ≃ M'` and `ψ : N ≃ N'` that carry the collars `c`, `d`
  to collars `c'`, `d'` near the boundary and intertwine the boundary identifications `e` and `e'`
  induce a diffeomorphism `M ∪_e N ≃ M' ∪_{e'} N'`, which is `φ` on `M` and `ψ` on `N`. Near the
  seam it is `φ` restricted to the boundary times the identity of `(-1, 1)`.

In both cases smoothness is checked piece by piece (`TauCeti.BoundaryPushout.contMDiff_iff`): on
the two interiors the maps are the given ones, and near the seam they are smooth maps of the
cylinder followed by a seam collar. Only the germs of the collars along the boundary matter: away
from depth zero the cylinder already lies in the two interiors. The compatibility with the collars
near the boundary is what makes the induced map smooth across the seam: for
`ℝ = [0, ∞) ∪ (-∞, 0]` glued with the collars `t ↦ ±t`, the identity of `[0, ∞)` and the doubling
of `(-∞, 0]` induce the homeomorphism of `ℝ` that doubles the negative half, which is not smooth
at `0`.

## Main definitions

* `TauCeti.BoundaryPushout.swapDiffeomorph`: the diffeomorphism `M ∪_e N ≃ N ∪_{e⁻¹} M`.
* `TauCeti.BoundaryPushout.congrDiffeomorph`: the diffeomorphism `M ∪_e N ≃ M' ∪_{e'} N'` induced
  by compatible diffeomorphisms of the pieces.

## Main results

* `TauCeti.BoundaryPushout.swap_seamCollar`: exchanging the pieces reverses the seam collar.
* `TauCeti.BoundaryPushout.congrDiffeomorph_seamCollar`: the induced map preserves the seam
  collar at every signed depth at which `φ` and `ψ` carry the collars to each other.
* `TauCeti.BoundaryPushout.eventually_congrDiffeomorph_seamCollar`: the induced map preserves the
  seam collar near every point of depth zero.
* `TauCeti.BoundaryPushout.congrDiffeomorph_symm`: the inverse of the induced map is induced by
  the inverses.
* `TauCeti.BoundaryPushout.congrDiffeomorph_refl` and `congrDiffeomorph_trans`: the induced maps
  respect identity and composition.
* `TauCeti.BoundaryPushout.diffeomorph_ext`: a diffeomorphism out of the pushout is determined
  by its values on the two pieces.
* `TauCeti.BoundaryPushout.isSmoothEmbedding_inr`: for `1 ≤ k`, the inclusion of `N` into
  `M ∪_e N` is a smooth embedding, since exchanging the pieces carries it to the inclusion of `N`
  into `N ∪_{e⁻¹} M`.
* `TauCeti.BoundaryPushout.isInvertible_mfderiv_inl`,
  `TauCeti.BoundaryPushout.isInvertible_mfderiv_inr`: for `1 ≤ k`, the derivatives of
  both inclusions into `M ∪_e N` are invertible at every point.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Section 2.
-/

public noncomputable section

open CategoryTheory Filter Limits
open scoped ContDiff Manifold Topology

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace BoundaryPushout

variable {n : ℕ} {k : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (c : SmoothCollar n k M) (d : SmoothCollar n k N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))

/-! ### Reversing the signed depth -/

/-- The reversal `t ↦ -t` of the signed depth. -/
private def negDepth (t : signedDepth) : signedDepth :=
  ⟨-(t : ℝ), neg_mem_signedDepth t⟩

private theorem contMDiff_negDepth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) k negDepth :=
  (ContMDiff.subtypeVal_comp_iff signedDepth _).1
    (contDiff_neg.contMDiff.comp contMDiff_subtypeVal)

/-! ### Exchanging the two pieces -/

/-- **Exchanging the pieces reverses the seam collar.** The point of depth `t` over `x ∈ ∂M` in
`M ∪_e N` is the point of depth `-t` over `e x ∈ ∂N` in `N ∪_{e⁻¹} M`. -/
theorem swap_seamCollar (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :
    swap e.toHomeomorph e.symm_toHomeomorph (seamCollar c d e p) =
      seamCollar d c e.symm (e p.1, ⟨-(p.2 : ℝ), neg_mem_signedDepth p.2⟩) := by
  rcases le_total 0 (p.2 : ℝ) with hp | hp
  · rw [seamCollar_of_nonneg c d e p hp, swap_inl,
      seamCollar_of_nonpos d c e.symm _ (neg_nonpos.2 hp)]
    simp only [Diffeomorph.symm_apply_apply, neg_neg]
  · rw [seamCollar_of_nonpos c d e p hp, swap_inr,
      seamCollar_of_nonneg d c e.symm _ (neg_nonneg.2 hp)]

/-- Exchanging the pieces back reverses the seam collar. -/
theorem swap_symm_seamCollar (q : ↥((𝓡∂ (n + 1)).boundary N) × signedDepth) :
    (swap e.toHomeomorph e.symm_toHomeomorph).symm
        (seamCollar d c e.symm q) =
      seamCollar c d e (e.symm q.1, ⟨-(q.2 : ℝ), neg_mem_signedDepth q.2⟩) := by
  rw [Homeomorph.symm_apply_eq, swap_seamCollar]
  congr 1
  ext <;> simp

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]

/-- Exchanging the pieces is a `C^k` map `M ∪_e N → N ∪_{e⁻¹} M`. -/
theorem contMDiff_swap :
    letI := chartedSpace c d e
    letI := chartedSpace d c e.symm
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (swap e.toHomeomorph e.symm_toHomeomorph) := by
  let := chartedSpace c d e
  let := chartedSpace d c e.symm
  refine (contMDiff_iff c d e).2 ⟨?_, ?_, ?_⟩
  · exact (isLocalDiffeomorph_inr_interior d c e.symm).contMDiff.congr fun x ↦
      swap_inl e.toHomeomorph e.symm_toHomeomorph (x : M)
  · exact (isLocalDiffeomorph_inl_interior d c e.symm).contMDiff.congr fun y ↦
      swap_inr e.toHomeomorph e.symm_toHomeomorph (y : N)
  · exact ((isLocalDiffeomorph_seamCollar d c e.symm).contMDiff.comp
      (e.contMDiff.prodMap contMDiff_negDepth)).congr fun p ↦ swap_seamCollar c d e p

/-- Exchanging the pieces back is a `C^k` map `N ∪_{e⁻¹} M → M ∪_e N`. -/
theorem contMDiff_swap_symm :
    letI := chartedSpace c d e
    letI := chartedSpace d c e.symm
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (swap e.toHomeomorph e.symm_toHomeomorph).symm := by
  let := chartedSpace c d e
  let := chartedSpace d c e.symm
  refine (contMDiff_iff d c e.symm).2 ⟨?_, ?_, ?_⟩
  · exact (isLocalDiffeomorph_inr_interior c d e).contMDiff.congr fun y ↦ by
      rw [Function.comp_apply, swap_symm]
      exact swap_inl e.symm.toHomeomorph _ (y : N)
  · exact (isLocalDiffeomorph_inl_interior c d e).contMDiff.congr fun x ↦ by
      rw [Function.comp_apply, swap_symm]
      exact swap_inr e.symm.toHomeomorph _ (x : M)
  · exact ((isLocalDiffeomorph_seamCollar c d e).contMDiff.comp
      (e.symm.contMDiff.prodMap contMDiff_negDepth)).congr fun q ↦
        swap_symm_seamCollar c d e q

/-- **Gluing along the boundary is symmetric up to diffeomorphism.** Exchanging the two pieces is
a `C^k` diffeomorphism from `M ∪_e N`, glued with the collars `c` and `d`, to `N ∪_{e⁻¹} M`, glued
with the collars `d` and `c`. -/
def swapDiffeomorph :
    letI := chartedSpace c d e
    letI := chartedSpace d c e.symm
    BoundaryPushout e.toHomeomorph ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯
      BoundaryPushout e.symm.toHomeomorph :=
  letI := chartedSpace c d e
  letI := chartedSpace d c e.symm
  { toEquiv := (swap e.toHomeomorph e.symm_toHomeomorph).toEquiv
    contMDiff_toFun := contMDiff_swap c d e
    contMDiff_invFun := contMDiff_swap_symm c d e }

/-- The diffeomorphism exchanging the pieces is the topological exchange `swap`. -/
theorem coe_swapDiffeomorph :
    letI := chartedSpace c d e
    letI := chartedSpace d c e.symm
    ⇑(swapDiffeomorph c d e) =
      swap e.toHomeomorph e.symm_toHomeomorph :=
  (rfl)

/-- The inverse of the diffeomorphism exchanging the pieces is the inverse of `swap`. -/
theorem coe_swapDiffeomorph_symm :
    letI := chartedSpace c d e
    letI := chartedSpace d c e.symm
    ⇑(swapDiffeomorph c d e).symm =
      (swap e.toHomeomorph e.symm_toHomeomorph).symm :=
  (rfl)

/-- **The inclusion of `N` into `M ∪_e N` is a smooth embedding**, for `1 ≤ k`: it is the inclusion
of `N` into `N ∪_{e⁻¹} M`, a smooth embedding by `TauCeti.BoundaryPushout.isSmoothEmbedding_inl`,
followed by the diffeomorphism exchanging the pieces. -/
theorem isSmoothEmbedding_inr (hk : 1 ≤ k) :
    letI := chartedSpace c d e
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) := by
  let := chartedSpace c d e
  let := chartedSpace d c e.symm
  have := isManifold c d e
  have := isManifold d c e.symm
  have h : pushout.inr (seamInl M) (seamInr e.toHomeomorph) =
      (swapDiffeomorph c d e).symm ∘ pushout.inl (seamInl N) (seamInr e.symm.toHomeomorph) := by
    ext y
    rw [Function.comp_apply, ← swap_inr e.toHomeomorph e.symm_toHomeomorph, ← coe_swapDiffeomorph,
      Diffeomorph.symm_apply_apply]
  rw [h]
  exact isSmoothEmbedding_diffeomorph_comp (isSmoothEmbedding_inl d c e.symm hk)
    (swapDiffeomorph c d e).symm

/-- For `1 ≤ k`, the derivative of the inclusion of `M` into `M ∪_e N` is invertible at every
point. -/
theorem isInvertible_mfderiv_inl (hk : 1 ≤ k) (x : M) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x).IsInvertible := by
  let := chartedSpace c d e
  exact (isInvertible_mfderiv_iff_injective rfl).2 <|
    (isSmoothEmbedding_inl c d e hk).isImmersion.mfderiv_injective
      (ENat.one_le_iff_ne_zero_withTop.mp hk) x

/-- For `1 ≤ k`, the derivative of the inclusion of `N` into `M ∪_e N` is invertible at every
point. -/
theorem isInvertible_mfderiv_inr (hk : 1 ≤ k) (y : N) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) y).IsInvertible := by
  let := chartedSpace c d e
  exact (isInvertible_mfderiv_iff_injective rfl).2 <|
    (isSmoothEmbedding_inr c d e hk).isImmersion.mfderiv_injective
      (ENat.one_le_iff_ne_zero_withTop.mp hk) y

/-! ### Diffeomorphisms of the pieces -/

section Congr

variable {c d e} {M' N' : Type u} [TopologicalSpace M'] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) N']
  [IsManifold (𝓡∂ (n + 1)) k M'] [IsManifold (𝓡∂ (n + 1)) k N']
  {c' : SmoothCollar n k M'} {d' : SmoothCollar n k N'}
  {e' : ↥((𝓡∂ (n + 1)).boundary M') ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N')}
  (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (ψ : N ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N')

section

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]
  [IsManifold (𝓡∂ (n + 1)) k M'] [IsManifold (𝓡∂ (n + 1)) k N']

/-- Diffeomorphisms intertwining the boundary identifications, read as homeomorphisms. -/
private theorem toHomeomorph_intertwine
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))
    (x : (𝓡∂ (n + 1)).boundary M) :
    (e'.toHomeomorph (φ.restrictBoundary.toHomeomorph x) : N') =
      ψ.toHomeomorph (e.toHomeomorph x) := by
  simp only [Diffeomorph.coe_toHomeomorph, ← he, Diffeomorph.coe_restrictBoundary_apply]

/-- The homeomorphism of the glued spaces induced by diffeomorphisms of the pieces that intertwine
the boundary identifications. -/
private def congrHomeomorph
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) :
    BoundaryPushout e.toHomeomorph ≃ₜ BoundaryPushout e'.toHomeomorph :=
  congr e.toHomeomorph φ.toHomeomorph ψ.toHomeomorph φ.restrictBoundary.toHomeomorph
    φ.coe_restrictBoundary_apply (toHomeomorph_intertwine φ ψ he)

private theorem congrHomeomorph_inl
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) (x : M) :
    congrHomeomorph φ ψ he (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
      pushout.inl (seamInl M') (seamInr e'.toHomeomorph) (φ x) :=
  congr_inl _ _ _ _ _ _ x

private theorem congrHomeomorph_inr
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) (y : N) :
    congrHomeomorph φ ψ he (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
      pushout.inr (seamInl M') (seamInr e'.toHomeomorph) (ψ y) :=
  congr_inr _ _ _ _ _ _ y

private theorem congrHomeomorph_seamCollar
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hc : φ (c (p.1, depthPos p.2)) = c' (φ.restrictBoundary p.1, depthPos p.2))
    (hd : ψ (d (e p.1, depthNeg p.2)) = d' (ψ.restrictBoundary (e p.1), depthNeg p.2)) :
    congrHomeomorph φ ψ he (seamCollar c d e p) =
      seamCollar c' d' e' (φ.restrictBoundary p.1, p.2) := by
  rcases le_total 0 (p.2 : ℝ) with hp | hp
  · rw [seamCollar_eq_inl_depthPos c d e hp, congrHomeomorph_inl, hc,
      seamCollar_eq_inl_depthPos c' d' e' (p := (φ.restrictBoundary p.1, p.2)) hp]
  · rw [seamCollar_eq_inr_depthNeg c d e hp, congrHomeomorph_inr, hd, he,
      seamCollar_eq_inr_depthNeg c' d' e' (p := (φ.restrictBoundary p.1, p.2)) hp]

/-- Near a point of depth zero, the homeomorphism of the glued spaces preserves the seam collar. -/
private theorem eventually_congrHomeomorph_seamCollar
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hd : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ (d p) = d' (ψ.restrictBoundary p.1, p.2))
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} (hp : (p.2 : ℝ) = 0) :
    ∀ᶠ q in 𝓝 p, congrHomeomorph φ ψ he (seamCollar c d e q) =
      seamCollar c' d' e' (φ.restrictBoundary q.1, q.2) := by
  have hpos : Tendsto (fun q : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth ↦ (q.1, depthPos q.2))
      (𝓝 p) (𝓝 (p.1, normalIioOpensZero one_pos)) := by
    rw [← depthPos_of_nonpos hp.le]
    exact (continuous_id.prodMap continuous_depthPos).continuousAt
  have hneg : Tendsto (fun q : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth ↦ (e q.1, depthNeg q.2))
      (𝓝 p) (𝓝 (e p.1, normalIioOpensZero one_pos)) := by
    rw [← depthNeg_of_nonneg hp.ge]
    exact (e.continuous.prodMap continuous_depthNeg).continuousAt
  filter_upwards [hpos.eventually (hc p.1), hneg.eventually (hd (e p.1))] with q hq hq'
  exact congrHomeomorph_seamCollar φ ψ he hq hq'

end

private theorem contMDiff_congrHomeomorph
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hd : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ (d p) = d' (ψ.restrictBoundary p.1, p.2))
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k (congrHomeomorph φ ψ he) := by
  let := chartedSpace c d e
  let := chartedSpace c' d' e'
  have hl : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k (congrHomeomorph φ ψ he ∘
      ((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e.toHomeomorph))) :=
    ((contMDiff_inl c' d' e').comp (φ.contMDiff.comp
      (ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ (n + 1))))).congr fun x ↦
        congrHomeomorph_inl φ ψ he (x : M)
  have hr : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k (congrHomeomorph φ ψ he ∘
      ((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e.toHomeomorph))) :=
    ((contMDiff_inr c' d' e').comp (ψ.contMDiff.comp
      (ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ (n + 1))))).congr fun y ↦
        congrHomeomorph_inr φ ψ he (y : N)
  refine (contMDiff_iff c d e).2 ⟨hl, hr, fun p ↦ ?_⟩
  have hs := (isLocalDiffeomorph_seamCollar c d e).contMDiff p
  obtain hp | hp | hp := lt_trichotomy (p.2 : ℝ) 0
  · -- At negative depth the seam collar lands in the interior of `N`.
    refine ContMDiffAt.comp p ?_ hs
    rw [seamCollar_eq_inr_depthNeg c d e hp.le]
    exact ((isLocalDiffeomorph_inr_interior c d e
      ⟨_, apply_depthNeg_mem_interior d e hp⟩).contMDiffAt_comp_iff le_rfl).1 (hr _)
  · exact ((isLocalDiffeomorph_seamCollar c' d' e').contMDiff.comp
      (φ.restrictBoundary.contMDiff.prodMap contMDiff_id)).contMDiffAt.congr_of_eventuallyEq
        (eventually_congrHomeomorph_seamCollar φ ψ hc hd he hp)
  · -- At positive depth the seam collar lands in the interior of `M`.
    refine ContMDiffAt.comp p ?_ hs
    rw [seamCollar_eq_inl_depthPos c d e hp.le]
    exact ((isLocalDiffeomorph_inl_interior c d e
      ⟨_, apply_depthPos_mem_interior c hp⟩).contMDiffAt_comp_iff le_rfl).1 (hl _)

section

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]
  [IsManifold (𝓡∂ (n + 1)) k M'] [IsManifold (𝓡∂ (n + 1)) k N']

variable {φ ψ} in
/-- The inverses of diffeomorphisms intertwining the boundary identifications intertwine them. -/
theorem symm_restrictBoundary_apply
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))
    (y : (𝓡∂ (n + 1)).boundary M') :
    ψ.symm.restrictBoundary (e' y) = e (φ.symm.restrictBoundary y) := by
  have h := he (φ.restrictBoundary.symm y)
  rw [Diffeomorph.apply_symm_apply] at h
  rw [Diffeomorph.restrictBoundary_symm, Diffeomorph.restrictBoundary_symm, ← h,
    Diffeomorph.symm_apply_apply]

/-- The inverse of the homeomorphism induced by `φ` and `ψ` is induced by their inverses. -/
private theorem congrHomeomorph_symm
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) :
    (congrHomeomorph φ ψ he).symm =
      congrHomeomorph φ.symm ψ.symm (symm_restrictBoundary_apply he) := by
  simp only [congrHomeomorph, Diffeomorph.restrictBoundary_symm, Diffeomorph.symm_toHomeomorph]
  -- `exact` rather than `rw`: the goal's compatibility proofs agree with those of `congr_symm`
  -- only up to unfolding `Diffeomorph.toHomeomorph`.
  exact congr_symm ..

end

/-- **Naturality of gluing along the boundary.** Diffeomorphisms `φ : M ≃ M'` and `ψ : N ≃ N'`
that carry the collars `c`, `d` to the collars `c'`, `d'` near the boundary and intertwine the
boundary identifications `e` and `e'` induce a `C^k` diffeomorphism `M ∪_e N ≃ M' ∪_{e'} N'`, which
is `φ` on `M` and `ψ` on `N`. Collars carried to each other at all depths are the special case of
hypotheses `hc` and `hd` that hold everywhere. -/
def congrDiffeomorph
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hd : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ (d p) = d' (ψ.restrictBoundary p.1, p.2))
    (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x)) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    BoundaryPushout e.toHomeomorph ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ BoundaryPushout e'.toHomeomorph :=
  letI := chartedSpace c d e
  letI := chartedSpace c' d' e'
  { toEquiv := (congrHomeomorph φ ψ he).toEquiv
    contMDiff_toFun := contMDiff_congrHomeomorph φ ψ hc hd he
    contMDiff_invFun := by
      have h := contMDiff_congrHomeomorph φ.symm ψ.symm
        (SmoothCollar.eventually_symm_apply_collar hc)
        (SmoothCollar.eventually_symm_apply_collar hd) (symm_restrictBoundary_apply he)
      rw [← congrHomeomorph_symm] at h
      exact h }

variable (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
    φ (c p) = c' (φ.restrictBoundary p.1, p.2))
  (hd : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
    ψ (d p) = d' (ψ.restrictBoundary p.1, p.2))
  (he : ∀ x, ψ.restrictBoundary (e x) = e' (φ.restrictBoundary x))

/-- The inverse of the diffeomorphism induced by `φ` and `ψ` is induced by their inverses. -/
@[simp]
theorem congrDiffeomorph_symm :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    (congrDiffeomorph φ ψ hc hd he).symm =
      congrDiffeomorph φ.symm ψ.symm (SmoothCollar.eventually_symm_apply_collar hc)
        (SmoothCollar.eventually_symm_apply_collar hd) (symm_restrictBoundary_apply he) := by
  let := chartedSpace c d e
  let := chartedSpace c' d' e'
  -- Both diffeomorphisms have the underlying maps of `congrHomeomorph`.
  exact Diffeomorph.ext fun x ↦ congrFun (congrArg DFunLike.coe (congrHomeomorph_symm φ ψ he)) x

/-- The diffeomorphism induced on the glued manifolds is `φ` on `M`. -/
@[simp]
theorem congrDiffeomorph_inl (x : M) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    congrDiffeomorph φ ψ hc hd he (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
      pushout.inl (seamInl M') (seamInr e'.toHomeomorph) (φ x) :=
  congrHomeomorph_inl φ ψ he x

/-- The diffeomorphism induced on the glued manifolds is `ψ` on `N`. -/
@[simp]
theorem congrDiffeomorph_inr (y : N) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    congrDiffeomorph φ ψ hc hd he (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
      pushout.inr (seamInl M') (seamInr e'.toHomeomorph) (ψ y) :=
  congrHomeomorph_inr φ ψ he y

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- Two diffeomorphisms out of a boundary pushout are equal if they agree on both pieces. -/
theorem diffeomorph_ext {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H' X] :
    letI := chartedSpace c d e
    ∀ (f g : BoundaryPushout e.toHomeomorph ≃ₘ^k⟮𝓡 (n + 1), I'⟯ X),
      (∀ x : M, f (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) =
        g (pushout.inl (seamInl M) (seamInr e.toHomeomorph) x)) →
      (∀ y : N, f (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) =
        g (pushout.inr (seamInl M) (seamInr e.toHomeomorph) y)) → f = g := by
  let := chartedSpace c d e
  intro f g hl hr
  exact Diffeomorph.ext fun x ↦ DFunLike.congr_fun
    ((IsPushout.of_hasPushout _ _).continuousMap_ext
      (f := ⟨f, f.continuous⟩) (g := ⟨g, g.continuous⟩) hl hr) x

/-- Gluing the identities of the two pieces gives the identity of the glued manifold. -/
@[simp]
theorem congrDiffeomorph_refl :
    letI := chartedSpace c d e
    congrDiffeomorph (Diffeomorph.refl _ M k) (Diffeomorph.refl _ N k)
      (by intro x; simp) (by intro y; simp) (by intro x; simp) =
      Diffeomorph.refl _ (BoundaryPushout e.toHomeomorph) k := by
  let := chartedSpace c d e
  apply diffeomorph_ext
  · intro x
    exact congrDiffeomorph_inl (Diffeomorph.refl _ M k) (Diffeomorph.refl _ N k) _ _ _ x
  · intro y
    exact congrDiffeomorph_inr (Diffeomorph.refl _ M k) (Diffeomorph.refl _ N k) _ _ _ y

/-- Two induced diffeomorphisms compose by composing the diffeomorphisms of the pieces. -/
theorem congrDiffeomorph_trans {M'' N'' : Type u} [TopologicalSpace M''] [TopologicalSpace N'']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M''] [ChartedSpace (EuclideanHalfSpace (n + 1)) N'']
    [IsManifold (𝓡∂ (n + 1)) k M''] [IsManifold (𝓡∂ (n + 1)) k N'']
    {c'' : SmoothCollar n k M''} {d'' : SmoothCollar n k N''}
    {e'' : ↥((𝓡∂ (n + 1)).boundary M'') ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N'')}
    (φ' : M' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'')
    (ψ' : N' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N'')
    (hc' : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ' (c' p) = c'' (φ'.restrictBoundary p.1, p.2))
    (hd' : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ' (d' p) = d'' (ψ'.restrictBoundary p.1, p.2))
    (he' : ∀ x, ψ'.restrictBoundary (e' x) = e'' (φ'.restrictBoundary x)) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    letI := chartedSpace c'' d'' e''
    (congrDiffeomorph φ ψ hc hd he).trans (congrDiffeomorph φ' ψ' hc' hd' he') =
      congrDiffeomorph (φ.trans φ') (ψ.trans ψ')
        (SmoothCollar.eventually_trans_apply_collar hc hc')
        (SmoothCollar.eventually_trans_apply_collar hd hd')
        (by intro x; simp only [Diffeomorph.restrictBoundary_trans, Diffeomorph.coe_trans,
          Function.comp_apply, he, he']) := by
  let := chartedSpace c d e
  let := chartedSpace c' d' e'
  let := chartedSpace c'' d'' e''
  apply diffeomorph_ext
  · intro x
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [congrDiffeomorph_inl φ ψ hc hd he x,
      congrDiffeomorph_inl φ' ψ' hc' hd' he' (φ x)]
    exact (congrDiffeomorph_inl (φ.trans φ') (ψ.trans ψ') _ _ _ x).symm
  · intro y
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [congrDiffeomorph_inr φ ψ hc hd he y,
      congrDiffeomorph_inr φ' ψ' hc' hd' he' (ψ y)]
    exact (congrDiffeomorph_inr (φ.trans φ') (ψ.trans ψ') _ _ _ y).symm

/-- **The induced diffeomorphism preserves the seam collar.** It moves the point of signed depth
`t` over `x ∈ ∂M` to the point of signed depth `t` over `φ x ∈ ∂M'`, if `φ` and `ψ` carry the
collars of `M` and `N` over `x` to those of `M'` and `N'` at the depths `max t 0` and `max (-t) 0`.
At the one of these depths that is zero, they always do. -/
theorem congrDiffeomorph_seamCollar {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hcp : φ (c (p.1, depthPos p.2)) = c' (φ.restrictBoundary p.1, depthPos p.2))
    (hdp : ψ (d (e p.1, depthNeg p.2)) = d' (ψ.restrictBoundary (e p.1), depthNeg p.2)) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    congrDiffeomorph φ ψ hc hd he (seamCollar c d e p) =
      seamCollar c' d' e' (φ.restrictBoundary p.1, p.2) :=
  congrHomeomorph_seamCollar φ ψ he hcp hdp

/-- **The induced diffeomorphism preserves the germ of the seam collar.** Near every point of signed
depth zero, it moves the point of signed depth `t` over `x ∈ ∂M` to the point of signed depth `t`
over `φ x ∈ ∂M'`. -/
theorem eventually_congrDiffeomorph_seamCollar {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : (p.2 : ℝ) = 0) :
    letI := chartedSpace c d e
    letI := chartedSpace c' d' e'
    ∀ᶠ q in 𝓝 p, congrDiffeomorph φ ψ hc hd he (seamCollar c d e q) =
      seamCollar c' d' e' (φ.restrictBoundary q.1, q.2) :=
  eventually_congrHomeomorph_seamCollar φ ψ hc hd he hp

end Congr

end BoundaryPushout

end TauCeti
