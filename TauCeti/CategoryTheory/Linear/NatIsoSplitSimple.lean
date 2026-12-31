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
its components at the members of the family (`TauCeti.IsSplitSimpleFamily.natTrans_ext`), and
morphisms `F (S i) ⟶ G (S i)` that satisfy no further condition extend to a natural transformation
`F ⟶ G`. If they are isomorphisms, so is the extension. The extension is the inverse of
`TauCeti.IsSplitSimpleFamily.natTransEquiv` for functors of one variable.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.natTransOfHom`: the extension of a family of morphisms.
* `TauCeti.IsSplitSimpleFamily.natIsoOfIso`: the extension of a family of isomorphisms.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
variable {F G : C ⥤ D} [F.Additive] [F.Linear R] [G.Additive] [G.Linear R]

/-- **Extension of morphisms from a split simple family.** Morphisms `F (S i) ⟶ G (S i)` at the
members of a split simple family extend to a natural transformation of linear functors. -/
def natTransOfHom (η : ∀ i, F.obj (S i) ⟶ G.obj (S i)) : F ⟶ G :=
  -- The composite of the diagonal functor `C ⥤ (Unit → C)`, the evaluation and `F` is `F` by
  -- definition, so the whiskered transformation has the type `F ⟶ G`.
  Functor.whiskerLeft (Functor.pi' fun _ : Unit ↦ 𝟭 C)
    ((natTransEquiv (Pi.eval (fun _ : Unit ↦ C) () ⋙ F) (Pi.eval (fun _ : Unit ↦ C) () ⋙ G)
      fun _ ↦ hS).symm fun s ↦ η (s ()))

/-- The extension has the given component at each member of the family. -/
@[simp]
theorem natTransOfHom_app (η : ∀ i, F.obj (S i) ⟶ G.obj (S i)) (i : ι) :
    (hS.natTransOfHom η).app (S i) = η i :=
  natTransEquiv_symm_apply_app_self (Φ := Pi.eval (fun _ : Unit ↦ C) () ⋙ F)
    (Ψ := Pi.eval (fun _ : Unit ↦ C) () ⋙ G) (fun _ ↦ hS) (fun s ↦ η (s ())) fun _ ↦ i

/-- **Extension of isomorphisms from a split simple family.** Isomorphisms `F (S i) ≅ G (S i)` at
the members of a split simple family extend to a natural isomorphism of linear functors. -/
def natIsoOfIso (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) : F ≅ G where
  hom := hS.natTransOfHom fun i ↦ (η i).hom
  inv := hS.natTransOfHom fun i ↦ (η i).inv
  hom_inv_id := hS.natTrans_ext fun i ↦ by simp
  inv_hom_id := hS.natTrans_ext fun i ↦ by simp

@[simp]
theorem natIsoOfIso_hom_app (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) (i : ι) :
    (hS.natIsoOfIso η).hom.app (S i) = (η i).hom :=
  hS.natTransOfHom_app (fun i ↦ (η i).hom) i

@[simp]
theorem natIsoOfIso_inv_app (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) (i : ι) :
    (hS.natIsoOfIso η).inv.app (S i) = (η i).inv :=
  hS.natTransOfHom_app (fun i ↦ (η i).inv) i

/-- The extension has the given isomorphism as its component at each member of the family. -/
@[simp]
theorem natIsoOfIso_app (η : ∀ i, F.obj (S i) ≅ G.obj (S i)) (i : ι) :
    (hS.natIsoOfIso η).app (S i) = η i :=
  Iso.ext (hS.natIsoOfIso_hom_app η i)

end TauCeti.IsSplitSimpleFamily
