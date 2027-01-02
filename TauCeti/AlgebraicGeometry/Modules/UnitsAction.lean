/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-!
# Global units as automorphisms of a sheaf of modules

Let `M` be a sheaf of modules on a scheme `X`. A global unit `u` of `X` acts on `M` by
multiplication, which is an automorphism of `M`. This file bundles this action as a homomorphism
`Γ(X, 𝒪_X)ˣ → Aut M` (`AlgebraicGeometry.Scheme.Modules.unitsToAut`). For a line bundle it is the
isomorphism `AlgebraicGeometry.Scheme.Modules.unitsGlobalSectionsMulEquivAut`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.unitsToAut M`: the action of global units on `M`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M : X.Modules)

/-- **The action of global units on a sheaf of modules** by multiplication, as a homomorphism
`Γ(X, 𝒪_X)ˣ → Aut M`. -/
noncomputable def unitsToAut : Γ(X, ⊤)ˣ →* Aut M :=
  (Aut.unitsEndEquivAut M).toMonoidHom.comp (Units.map M.globalSectionsAction.toMonoidHom)

-- The `rfl` step unfolds `Units.map` and `Aut.unitsEndEquivAut`, which have no component lemmas:
-- the automorphism of a unit `u` is the image of `u` under `globalSectionsAction`.
/-- The automorphism attached to a unit `u` is the multiplication by `u`. -/
@[simp]
lemma unitsToAut_apply_hom (u : Γ(X, ⊤)ˣ) :
    (M.unitsToAut u).asIso.hom = M.globalSectionsSmul u := by
  have h : (M.unitsToAut u).asIso.hom = (M.globalSectionsAction u).asHom := rfl
  rw [h, globalSectionsAction_apply]

/-- The inverse of the automorphism attached to a unit `u` is the multiplication by `u⁻¹`. -/
@[simp]
lemma unitsToAut_apply_inv (u : Γ(X, ⊤)ˣ) :
    (M.unitsToAut u).asIso.inv = M.globalSectionsSmul ↑u⁻¹ := by
  rw [← unitsToAut_apply_hom, map_inv, Aut.inv_asIso, Iso.symm_hom]

/-- For a line bundle, the action of global units is the isomorphism with the group of
automorphisms. -/
theorem toMonoidHom_unitsGlobalSectionsMulEquivAut
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    (unitsGlobalSectionsMulEquivAut M : Γ(X, ⊤)ˣ →* Aut M) = M.unitsToAut :=
  MonoidHom.ext fun u ↦ Aut.ext (Iso.ext (by simp))

end AlgebraicGeometry.Scheme.Modules
