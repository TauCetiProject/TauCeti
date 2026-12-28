/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# Restricting a diffeomorphism to the boundary

A `C^k` diffeomorphism `Φ : M ≃ M'` of manifolds modelled on the half-space `𝓡∂ (n + 1)` maps the
boundary `∂M` onto `∂M'`, by topological invariance of the boundary
(`Homeomorph.isInteriorPoint_iff`), so it restricts to a bijection `∂M ≃ ∂M'`. With the induced
manifold structures on the boundaries, modelled on `ℝⁿ`, this bijection is a `C^k` diffeomorphism
`Diffeomorph.restrictBoundary Φ`, because both it and its inverse are smooth after the boundary
inclusions (`TauCeti.contMDiff_iff_comp_subtypeVal_boundary`). No condition on `k` is needed.

Constructions that are natural in a manifold with boundary, such as gluing two manifolds along
their boundaries, are transported along a diffeomorphism through this restriction.

## Main definitions

* `Diffeomorph.restrictBoundary`: the restriction `∂M ≃ ∂M'` of a diffeomorphism `M ≃ M'`.

## Main results

* `Diffeomorph.coe_restrictBoundary_apply`: the restriction has the values of the diffeomorphism.
* `Diffeomorph.restrictBoundary_refl`, `Diffeomorph.restrictBoundary_symm` and
  `Diffeomorph.restrictBoundary_trans`: the restriction is compatible with identities, inverses
  and composites.
* `Diffeomorph.restrictBoundary_eq_refl`: a diffeomorphism which fixes the boundary pointwise
  restricts to the identity there.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Diffeomorph

variable {n : ℕ} {k : ℕ∞ω} {M M' M'' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M'']

/-- **The restriction of a diffeomorphism to the boundary.** A `C^k` diffeomorphism `M ≃ M'` of
manifolds modelled on the half-space restricts to a `C^k` diffeomorphism `∂M ≃ ∂M'` of their
boundaries. -/
def restrictBoundary (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') :
    (𝓡∂ (n + 1)).boundary M ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary M' where
  toEquiv := Φ.toEquiv.subtypeEquiv fun x ↦ by
    -- Topological invariance of the interior, hence of its complement, the boundary.
    have h := Φ.toHomeomorph.isInteriorPoint_iff (𝓡∂ (n + 1)) x
    rw [coe_toHomeomorph] at h
    simp only [← ModelWithCorners.compl_interior, mem_compl_iff, coe_toEquiv]
    exact not_congr h.symm
  contMDiff_toFun := TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
    (Φ.contMDiff.comp_subtypeVal_boundary)
  contMDiff_invFun := TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
    (Φ.symm.contMDiff.comp_subtypeVal_boundary)

/-- The restriction of a diffeomorphism to the boundary has the values of the diffeomorphism. -/
@[simp]
theorem coe_restrictBoundary_apply (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M')
    (x : (𝓡∂ (n + 1)).boundary M) : (Φ.restrictBoundary x : M') = Φ x :=
  (rfl)

/-- The restriction of the inverse to the boundaries is the inverse of the restriction. -/
@[simp]
theorem restrictBoundary_symm (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') :
    Φ.symm.restrictBoundary = Φ.restrictBoundary.symm := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, Φ.restrictBoundary y = x := ⟨_, Φ.restrictBoundary.apply_symm_apply x⟩
  simp only [coe_restrictBoundary_apply, symm_apply_apply]

/-- The restriction of the identity to the boundary is the identity. -/
@[simp]
theorem restrictBoundary_refl :
    (Diffeomorph.refl (𝓡∂ (n + 1)) M k).restrictBoundary = Diffeomorph.refl (𝓡 n) _ k := by
  ext x
  simp

/-- The restriction of a composite to the boundaries is the composite of the restrictions. -/
@[simp]
theorem restrictBoundary_trans (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M')
    (Ψ : M' ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'') :
    (Φ.trans Ψ).restrictBoundary = Φ.restrictBoundary.trans Ψ.restrictBoundary := by
  ext x
  simp

/-- A diffeomorphism which fixes the boundary pointwise restricts to the identity there. -/
theorem restrictBoundary_apply_eq_self {Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M}
    (hΦ : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ x = x) (x : (𝓡∂ (n + 1)).boundary M) :
    Φ.restrictBoundary x = x :=
  Subtype.ext ((Φ.coe_restrictBoundary_apply x).trans (hΦ x x.property))

/-- The restriction to the boundary of a diffeomorphism which fixes the boundary pointwise is the
identity diffeomorphism. -/
theorem restrictBoundary_eq_refl {Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M}
    (hΦ : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ x = x) :
    Φ.restrictBoundary = Diffeomorph.refl (𝓡 n) _ k :=
  Diffeomorph.ext (restrictBoundary_apply_eq_self hΦ)

end Diffeomorph
