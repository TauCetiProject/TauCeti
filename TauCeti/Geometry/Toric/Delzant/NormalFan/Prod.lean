/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Basic
public import TauCeti.Geometry.Toric.Delzant.Prod

/-!
# The normal fan of a product of Delzant polytopes

Let `Δ` and `Δ'` be polytopes with facet presentations `(u, c)` and `(u', c')` in lattices
`i : N →+ V` and `i' : N' →+ V'`. Their product `Δ × Δ'` has the facet presentation
`(prodNormal u u', Sum.elim c c')` in the product lattice `i × i'`, with normals `(u j, 0)` and
`(0, u' j')` (`TauCeti.Geometry.Toric.Delzant.Prod`); it is the moment polytope of the product of
the two symplectic toric manifolds. This file proves that its normal fan is the product of the
normal fans of the factors (`TauCeti.Toric.IsDelzant.normalFan_prod`), the fan of the product of
the two toric varieties.

A point of the product is a pair `y.coprod y'` of points of the factors, and the facets through it
are those through `y` together with those through `y'`. So its normal cone is spanned by the
vectors `(n, 0)` and `(0, n')` for the normals `n` at `y` and `n'` at `y'`, which span the product
of the normal cones at `y` and at `y'` (`TauCeti.Toric.normalCone_prod`). As `y` and `y'` range
independently over the factors, these products are exactly the cones of the product fan.

## Main results

* `TauCeti.Toric.normalCone_prod`: the normal cone of the product at `y.coprod y'` is the product
  of the normal cones at `y` and at `y'`.
* `TauCeti.Toric.IsDelzant.normalFan_prod`: the normal fan of a product of Delzant polytopes is
  the product of their normal fans.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 1.4 and 1.5.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Section 3.1 (products of fans).
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {ι ι' N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {u : ι → N} {u' : ι' → N'} {c : ι → ℝ} {c' : ι' → ℝ}

/-- **Normal cones of a product.** The normal cone of the product polytope at the point
`y.coprod y'` is the product of the normal cones of the factors at `y` and at `y'`. -/
theorem normalCone_prod (y : StrongDual ℝ V) (y' : StrongDual ℝ V') :
    normalCone (i.prodMap i') (prodNormal u u') (Sum.elim c c') (y.coprod y') =
      (normalCone i u c y).prod (normalCone i' u' c' y') := by
  rw [normalCone_def, normalCone_def, normalCone_def, ← LinearMap.span_inl_union_inr,
    activeSet_prod, image_union, image_image, image_image, image_image, image_image]
  simp

namespace IsDelzant

/-- **The normal fan of a product.** The normal fan of the product of two Delzant polytopes, the
moment polytope of the product of their symplectic toric manifolds, is the product of their normal
fans. -/
theorem normalFan_prod [Finite ι] [Finite ι'] (hΔ : IsDelzant i u c) (hΔ' : IsDelzant i' u' c')
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i') :
    (hΔ.prod hi.injective hi'.injective hΔ').normalFan (hi.prod hi') =
      (hΔ.normalFan hi).prod (hΔ'.normalFan hi') := by
  ext σ
  rw [mem_normalFan_cones_iff, Fan.mem_prod_cones]
  simp only [mem_normalFan_cones_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← ContinuousLinearMap.coprod_comp_inl_inr x] at hx ⊢
    obtain ⟨hy, hy'⟩ := (coprod_mem_facetPolyhedron_prod_iff _ _).1 hx
    exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, hy', rfl⟩, normalCone_prod _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
    exact ⟨y.coprod y', (coprod_mem_facetPolyhedron_prod_iff _ _).2 ⟨hy, hy'⟩,
      normalCone_prod y y'⟩

end IsDelzant

end TauCeti.Toric
