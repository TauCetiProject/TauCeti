/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic

/-!
# Transport of smooth collars along diffeomorphisms

A `C^k` diffeomorphism `φ : M ≃ M'` of manifolds with boundary carries a smooth collar `c` of `M`
to the smooth collar `c.map φ` of `M'`, which sends `(φ x, t)` to `φ (c (x, t))`.

A diffeomorphism need not carry a given collar `c` of `M` to a given collar `c'` of `M'`, but it may
do so near the boundary: for every boundary point `x`, the points `φ (c p)` and `c' (φ p.1, p.2)`
agree for `p` near `(x, 0)`. This is what matters for constructions that depend only on the germ of
the collar along the boundary, such as the smooth structure on a manifold glued along its boundary.
The relation is preserved by inversion and by composition along a common intermediate collar.

## Main definitions

* `TauCeti.SmoothCollar.map`: the image of a smooth collar under a diffeomorphism.

## Main results

* `TauCeti.SmoothCollar.map_restrictBoundary`: the image collar sends `(φ x, t)` to `φ (c (x, t))`.
* `TauCeti.SmoothCollar.map_refl`, `TauCeti.SmoothCollar.map_trans`: the image is compatible with
  identities and composites.
* `TauCeti.SmoothCollar.symm_apply_collar`: the inverse of a diffeomorphism carrying one collar to
  another carries the second back to the first.
* `TauCeti.SmoothCollar.eventually_symm_apply_collar`: if a diffeomorphism carries `c` to `c'` near
  the boundary, then its inverse carries `c'` to `c` near the boundary.
* `TauCeti.SmoothCollar.eventually_trans_apply_collar`: if `φ` carries `c` to `c'` and `ψ` carries
  `c'` to `c''` near the boundary, then `φ.trans ψ` carries `c` to `c''` near the boundary.
-/

public section

noncomputable section

open Filter Set Topology

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : ℕ∞ω} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']

/-- **The image of a collar under a diffeomorphism** `φ : M ≃ M'`: the smooth collar of `M'` which
sends `(φ x, t)` to `φ (c (x, t))`. -/
def map (c : SmoothCollar n k M) (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') :
    SmoothCollar n k M' where
  toFun p := φ (c (φ.symm.restrictBoundary p.1, p.2))
  isLocalDiffeomorph' p :=
    (((φ.symm.restrictBoundary.prodCongr
      (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k)).isLocalDiffeomorph p).comp
        (hg := c.isLocalDiffeomorph _)).comp (hg := φ.isLocalDiffeomorph _)
  injective' := φ.injective.comp <| c.injective.comp <|
    φ.symm.restrictBoundary.injective.prodMap Function.injective_id
  apply_zero' x := by
    rw [c.apply_zero, Diffeomorph.coe_restrictBoundary_apply, Diffeomorph.apply_symm_apply]

/-- The image collar evaluates the collar over the preimage of the boundary point. -/
theorem map_apply (c : SmoothCollar n k M) (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M')
    (p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1) :
    c.map φ p = φ (c (φ.symm.restrictBoundary p.1, p.2)) :=
  (rfl)

/-- The image under `φ` of a collar `c` sends `(φ x, t)` to `φ (c (x, t))`. -/
@[simp]
theorem map_restrictBoundary (c : SmoothCollar n k M)
    (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (x : ↥((𝓡∂ (n + 1)).boundary M))
    (t : normalIioOpens 1) : c.map φ (φ.restrictBoundary x, t) = φ (c (x, t)) := by
  rw [map_apply, Diffeomorph.restrictBoundary_symm, Diffeomorph.symm_apply_apply]

/-- The image of a collar under the identity is the collar. -/
@[simp]
theorem map_refl (c : SmoothCollar n k M) :
    c.map (Diffeomorph.refl (𝓡∂ (n + 1)) M k) = c :=
  ext fun p ↦ by simp [map_apply]

/-- The image of a collar under a composite of diffeomorphisms is the image under the second one of
the image under the first. -/
@[simp]
theorem map_trans {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M''] (c : SmoothCollar n k M)
    (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (ψ : M' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'') :
    c.map (φ.trans ψ) = (c.map φ).map ψ :=
  ext fun p ↦ by simp [map_apply]

/-- The inverse of a diffeomorphism carrying the collar `c` to the collar `c'` carries `c'`
to `c`. -/
theorem symm_apply_collar {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
    {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1) :
    φ.symm (c' p) = c (φ.symm.restrictBoundary p.1, p.2) := by
  rw [← φ.symm_apply_apply (c _), hc, Diffeomorph.restrictBoundary_symm,
    Diffeomorph.apply_symm_apply]

/-- Exact collar transport carries the product over a boundary subset to the product over its
image on the boundary. -/
theorem image_prod_univ_of_apply_collar {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
    {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (s : Set ((𝓡∂ (n + 1)).boundary M)) :
    φ '' (c '' (s ×ˢ univ)) = c' '' ((φ.restrictBoundary '' s) ×ˢ univ) := by
  calc
    _ = c' '' (Prod.map φ.restrictBoundary id '' (s ×ˢ univ)) := by
      rw [image_image, image_image]
      exact image_congr (fun p _ ↦ hc p)
    _ = _ := by rw [prodMap_image_prod, image_id]

/-- Exact collar transport carries the whole collar image onto the target collar image. -/
theorem image_range_of_apply_collar {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
    {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2)) :
    φ '' range c = range c' := by
  have hs : Function.Surjective (φ.restrictBoundary : _ → _) :=
    φ.restrictBoundary.toEquiv.surjective
  simpa only [univ_prod_univ, image_univ, hs.range_eq]
    using image_prod_univ_of_apply_collar hc univ

/-- A diffeomorphism fixing the collar image restricts to the identity on the boundary. -/
theorem restrictBoundary_apply_eq_self_of_mem_fixingSubgroup (c : SmoothCollar n k M)
    {g : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M}
    (hg : g ∈ Diffeomorph.fixingSubgroup (range c)) (x : (𝓡∂ (n + 1)).boundary M) :
    g.restrictBoundary x = x :=
  Diffeomorph.restrictBoundary_apply_eq_self
    (fun _ hx ↦ Diffeomorph.apply_eq_of_mem_fixingSubgroup hg (c.boundary_subset_range hx)) x

/-- A diffeomorphism fixing the collar image carries the collar to itself. -/
theorem apply_collar_of_mem_fixingSubgroup (c : SmoothCollar n k M)
    {g : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M}
    (hg : g ∈ Diffeomorph.fixingSubgroup (range c))
    (p : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    g (c p) = c (g.restrictBoundary p.1, p.2) := by
  rw [c.restrictBoundary_apply_eq_self_of_mem_fixingSubgroup hg, Prod.eta]
  exact Diffeomorph.apply_eq_of_mem_fixingSubgroup hg (mem_range_self p)

/-- **Germs of collars and inverses.** If a diffeomorphism `φ` carries the collar `c` to the collar
`c'` near the boundary, then `φ⁻¹` carries `c'` to `c` near the boundary. -/
theorem eventually_symm_apply_collar {c : SmoothCollar n k M} {c' : SmoothCollar n k M'}
    {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2)) (y : ↥((𝓡∂ (n + 1)).boundary M')) :
    ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      φ.symm (c' p) = c (φ.symm.restrictBoundary p.1, p.2) := by
  have h : Continuous fun p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1 ↦
      (φ.symm.restrictBoundary p.1, p.2) :=
    φ.symm.restrictBoundary.continuous.prodMap continuous_id
  filter_upwards [h.continuousAt.eventually (hc (φ.symm.restrictBoundary y))] with p hp
  rw [Diffeomorph.restrictBoundary_symm, Diffeomorph.apply_symm_apply] at hp
  rw [Diffeomorph.restrictBoundary_symm, ← hp, Diffeomorph.symm_apply_apply]

section Composition

variable {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n + 1)) M'']
  {c : SmoothCollar n k M} {c' : SmoothCollar n k M'} {c'' : SmoothCollar n k M''}
  {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'} {ψ : M' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M''}

/-- Collar compatibility near the boundary is preserved by composition. -/
theorem eventually_trans_apply_collar
    (hc : ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hc' : ∀ y, ∀ᶠ p in 𝓝 (y, normalIioOpensZero one_pos),
      ψ (c' p) = c'' (ψ.restrictBoundary p.1, p.2)) (x : (𝓡∂ (n + 1)).boundary M) :
    ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      (φ.trans ψ) (c p) = c'' ((φ.trans ψ).restrictBoundary p.1, p.2) := by
  have h : Continuous fun p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 ↦
      (φ.restrictBoundary p.1, p.2) :=
    φ.restrictBoundary.continuous.prodMap continuous_id
  filter_upwards [hc x, h.continuousAt.eventually (hc' (φ.restrictBoundary x))] with p hp hq
  simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.restrictBoundary_trans,
    hp, hq]

end Composition

end SmoothCollar

end TauCeti
