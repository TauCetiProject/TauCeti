/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The tower of truncations of an object for a t-structure

Let `t` be a t-structure on a pretriangulated category. The truncations of an object `X` form a
tower `⋯ ⟶ τ^{≥ -(n+1)} X ⟶ τ^{≥ -n} X ⟶ ⋯ ⟶ τ^{≥ 0} X`, and the projections `X ⟶ τ^{≥ -n} X` form a
cone over it. The derived limit of this tower is compared with `X` in
`TauCeti.Algebra.Homology.DerivedCategory.LeftComplete`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.truncGETower`: the tower of the truncations `τ^{≥ -n} X`.
* `CategoryTheory.Triangulated.TStructure.truncGETowerCone`: the cone over it with vertex `X`.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], §1.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D) (X : D)

/-- The tower `⋯ ⟶ τ^{≥ -(n+1)} X ⟶ τ^{≥ -n} X ⟶ ⋯ ⟶ τ^{≥ 0} X` of the truncations of an object `X`
for a t-structure. The transition from `τ^{≥ -n} X` to `τ^{≥ -m} X`, for `m ≤ n`, is the canonical
map. -/
@[expose, simps]
def truncGETower : ℕᵒᵖ ⥤ D where
  obj n := (t.truncGE (-(n.unop : ℤ))).obj X
  map {n m} f := (t.natTransTruncGEOfLE (-(n.unop : ℤ)) (-(m.unop : ℤ))
    (neg_le_neg (Int.ofNat_le.2 (leOfHom f.unop)))).app X
  map_comp _ _ := (t.natTransTruncGEOfLE_trans_app _ _ _ _ _ X).symm

/-- The cone over the tower of truncations of `X`, with vertex `X` and the projections
`X ⟶ τ^{≥ -n} X`. -/
@[expose, simps]
def truncGETowerCone : Cone (t.truncGETower X) where
  pt := X
  π.app n := (t.truncGEπ (-(n.unop : ℤ))).app X
  π.naturality _ _ _ :=
    (Category.id_comp _).trans (t.π_natTransTruncGEOfLE_app _ _ _ X).symm

end CategoryTheory.Triangulated.TStructure
