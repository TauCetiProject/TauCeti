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
* `CategoryTheory.Triangulated.TStructure.truncGETowerObjIso`: its terms are the truncations of `X`,
  compatibly with the transitions
  (`CategoryTheory.Triangulated.TStructure.truncGETower_map_comp_truncGETowerObjIso_hom`).
* `CategoryTheory.Triangulated.TStructure.truncGETowerπ`: the projections from `X` to the tower.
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
map. The terms and the transitions are identified by `truncGETowerObjIso` and
`truncGETower_map_comp_truncGETowerObjIso_hom`. -/
def truncGETower : ℕᵒᵖ ⥤ D where
  obj n := (t.truncGE (-(n.unop : ℤ))).obj X
  map {n m} f := (t.natTransTruncGEOfLE (-(n.unop : ℤ)) (-(m.unop : ℤ))
    (neg_le_neg (Int.ofNat_le.2 (leOfHom f.unop)))).app X
  map_comp _ _ := (t.natTransTruncGEOfLE_trans_app _ _ _ _ _ X).symm

/-- The `n`-th term of the tower of truncations of `X` is `τ^{≥ -n} X`. -/
def truncGETowerObjIso (n : ℕᵒᵖ) :
    (t.truncGETower X).obj n ≅ (t.truncGE (-(n.unop : ℤ))).obj X :=
  Iso.refl _

/-- The transitions of the tower of truncations of `X` are the canonical maps between the
truncations. -/
@[reassoc (attr := simp)]
lemma truncGETower_map_comp_truncGETowerObjIso_hom {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (t.truncGETower X).map f ≫ (t.truncGETowerObjIso X m).hom =
      (t.truncGETowerObjIso X n).hom ≫ (t.natTransTruncGEOfLE (-(n.unop : ℤ)) (-(m.unop : ℤ))
        (neg_le_neg (Int.ofNat_le.2 (leOfHom f.unop)))).app X :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The projections `X ⟶ τ^{≥ -n} X`, as a morphism from the constant tower on `X` to the tower of
truncations of `X`. -/
def truncGETowerπ : (Functor.const ℕᵒᵖ).obj X ⟶ t.truncGETower X where
  app n := (t.truncGEπ (-(n.unop : ℤ))).app X
  naturality _ _ _ := (Category.id_comp _).trans (t.π_natTransTruncGEOfLE_app _ _ _ X).symm

/-- The components of `truncGETowerπ` are the canonical maps to the truncations. -/
@[reassoc (attr := simp)]
lemma truncGETowerπ_app_comp_truncGETowerObjIso_hom (n : ℕᵒᵖ) :
    (t.truncGETowerπ X).app n ≫ (t.truncGETowerObjIso X n).hom =
      (t.truncGEπ (-(n.unop : ℤ))).app X :=
  Category.comp_id _

/-- The cone over the tower of truncations of `X`, with vertex `X` and the projections
`X ⟶ τ^{≥ -n} X`. -/
@[simps]
abbrev truncGETowerCone : Cone (t.truncGETower X) where
  pt := X
  π := t.truncGETowerπ X

end CategoryTheory.Triangulated.TStructure
