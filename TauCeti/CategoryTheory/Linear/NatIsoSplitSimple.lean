/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pi.NatTransSplitSimple

/-!
# Natural isomorphisms of linear functors on a split simple family

Let `S : ι → C` be a split simple family in an `R`-linear category (`TauCeti.IsSplitSimpleFamily`),
and let `F` and `G` be `R`-linear functors on `C`. A natural transformation `F ⟶ G` is determined by
its components at the members of the family, and isomorphisms `F (S i) ≅ G (S i)` that satisfy no
further condition extend to a natural isomorphism `F ≅ G`. These are the statements of
`TauCeti.IsSplitSimpleFamily.natTransEquiv` for functors of one variable.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.natTrans_ext`: natural transformations that agree on the members of
  the family are equal.
* `TauCeti.IsSplitSimpleFamily.natIsoOfIso`: the extension of a family of isomorphisms.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S) {F G : C ⥤ D}

include hS in
/-- Natural transformations out of an additive functor are equal if they agree on the members of a
split simple family. -/
theorem natTrans_ext [F.Additive] {α β : F ⟶ G} (h : ∀ i, α.app (S i) = β.app (S i)) : α = β := by
  ext X
  obtain ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id X
  have key (γ : F ⟶ G) :
      γ.app X = ∑ k, F.map (p k) ≫ γ.app (S (f k)) ≫ G.map (q k) := by
    rw [← Category.id_comp (γ.app X), ← F.map_id, ← hpq, F.map_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [F.map_comp, Category.assoc, γ.naturality]
  rw [key α, key β]
  simp only [h]

section Extension

variable [Linear R D] [F.Additive] [F.Linear R] [G.Additive] [G.Linear R]

variable (F) in
/-- The functor `F`, as a functor of a family of one object. -/
private abbrev ofUnit : (Unit → C) ⥤ D := Pi.eval (fun _ ↦ C) () ⋙ F

private instance : (ofUnit F).Multilinear R where
  map_update_add f j g h := by
    obtain rfl : j = () := rfl
    simp [F.map_add]
  map_update_smul f j r g := by
    obtain rfl : j = () := rfl
    simp [F.map_smul]

/-- The natural transformation with prescribed components at the members of the family. -/
private def extend (η : ∀ i, F.obj (S i) ⟶ G.obj (S i)) : F ⟶ G where
  app X := ((natTransEquiv (ofUnit F) (ofUnit G) fun _ ↦ hS).symm fun s ↦ η (s ())).app fun _ ↦ X
  naturality _ _ f :=
    ((natTransEquiv (ofUnit F) (ofUnit G) fun _ ↦ hS).symm fun s ↦ η (s ())).naturality fun _ ↦ f

private theorem extend_app (η : ∀ i, F.obj (S i) ⟶ G.obj (S i)) (i : ι) :
    (extend hS η).app (S i) = η i :=
  natTransEquiv_symm_apply_app_self (Φ := ofUnit F) (Ψ := ofUnit G) (fun _ ↦ hS)
    (fun s ↦ η (s ())) fun _ ↦ i

/-- **Extension of isomorphisms from a split simple family.** Isomorphisms `F (S i) ≅ G (S i)` at
the members of a split simple family extend to a natural isomorphism of linear functors. -/
def natIsoOfIso (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) : F ≅ G where
  hom := extend hS fun i ↦ (η i).hom
  inv := extend hS fun i ↦ (η i).inv
  hom_inv_id := hS.natTrans_ext fun i ↦ by
    rw [NatTrans.comp_app, extend_app, extend_app, Iso.hom_inv_id, NatTrans.id_app]
  inv_hom_id := hS.natTrans_ext fun i ↦ by
    rw [NatTrans.comp_app, extend_app, extend_app, Iso.inv_hom_id, NatTrans.id_app]

@[simp]
theorem natIsoOfIso_hom_app (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) (i : ι) :
    (hS.natIsoOfIso η).hom.app (S i) = (η i).hom :=
  extend_app hS (fun i ↦ (η i).hom) i

@[simp]
theorem natIsoOfIso_inv_app (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) (i : ι) :
    (hS.natIsoOfIso η).inv.app (S i) = (η i).inv :=
  extend_app hS (fun i ↦ (η i).inv) i

end Extension

end TauCeti.IsSplitSimpleFamily
