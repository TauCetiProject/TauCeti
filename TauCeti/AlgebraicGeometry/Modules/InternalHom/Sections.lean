/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Global sections of sheaf internal Hom

A global section of the sheaf of local homomorphisms `𝓗om(M, N)` is a sheaf morphism `M ⟶ N`.
This identification is additive and multiplication by a global function corresponds to
postcomposition with multiplication by that function on `N`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} (M N : X.Modules)

/-- The additive identification of global sections of sheaf internal Hom with sheaf morphisms. -/
noncomputable def ihomSectionsAddEquiv : Γ((ihom M).obj N, ⊤) ≃+ (M ⟶ N) := by
  let T : X.Modules := (ihom M).obj N
  let sectionHom (s : Γ(T, ⊤)) : (𝟙_ X.Modules) ⟶ T := T.unitHomEquivTop.symm s
  let : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  refine
    { __ := T.unitHomEquivTop.symm.trans (curryHomEquiv' (C := X.Modules) (X := M) (Y := N)).symm
      map_add' := ?_ }
  intro s t
  have hadd : sectionHom (s + t) = sectionHom s + sectionHom t := by
    apply T.unitHomEquivTop.injective
    rw [T.unitHomEquivTop.apply_symm_apply (s + t)]
    have h : T.unitHomEquivTop (sectionHom s + sectionHom t) =
        T.unitHomEquivTop (sectionHom s) + T.unitHomEquivTop (sectionHom t) :=
      (T.unitHomEquivTop_apply _).trans
        (congrArg₂ (· + ·) (T.unitHomEquivTop_apply _).symm (T.unitHomEquivTop_apply _).symm)
    simp only [h, sectionHom, Equiv.apply_symm_apply]
  have uncurryAdd : uncurry (sectionHom s + sectionHom t) =
      uncurry (sectionHom s) + uncurry (sectionHom t) :=
    (ihom.adjunction M).homAddEquiv_symm_add _ _ (sectionHom s) (sectionHom t)
  -- Unpack inverse currying to apply additivity to the two section morphisms.
  change (ρ_ M).inv ≫ uncurry (sectionHom (s + t)) =
    ((ρ_ M).inv ≫ uncurry (sectionHom s)) + ((ρ_ M).inv ≫ uncurry (sectionHom t))
  rw [hadd, uncurryAdd, Preadditive.comp_add]

/-- The morphism associated to a section of internal Hom is its uncurried section morphism. -/
theorem ihomSectionsAddEquiv_apply (s : Γ((ihom M).obj N, ⊤)) :
    ihomSectionsAddEquiv M N s =
      uncurry' (C := X.Modules) (X := M) (((ihom M).obj N).unitHomEquivTop.symm s) := (rfl)

/-- Multiplying an internal-Hom section by a global function multiplies its values by that
function. -/
@[simp]
theorem ihomSectionsAddEquiv_smul (r : Γ(X, ⊤)) (s : Γ((ihom M).obj N, ⊤)) :
    ihomSectionsAddEquiv M N (r • s) = ihomSectionsAddEquiv M N s ≫ globalSectionsSmul N r := by
  let T : X.Modules := (ihom M).obj N
  let sectionHom (s : Γ(T, ⊤)) : (𝟙_ X.Modules) ⟶ T := T.unitHomEquivTop.symm s
  have hs : sectionHom (r • s) = sectionHom s ≫ globalSectionsSmul T r := by
    apply T.unitHomEquivTop.injective
    have h := unitHomEquivTop_comp T (sectionHom s) (globalSectionsSmul T r)
    rw [globalSectionsSmul_app_top_apply] at h
    exact (T.unitHomEquivTop.apply_symm_apply _).trans <|
      (congrArg (r • ·) (T.unitHomEquivTop.apply_symm_apply s).symm).trans h.symm
  have h := congrArg (fun f ↦ (ρ_ M).inv ≫ uncurry f) hs
  rw [show globalSectionsSmul T r = (ihom M).map (globalSectionsSmul N r) from
    (ihom_map_globalSectionsSmul M N r).symm, uncurry_natural_right] at h
  rw [ihomSectionsAddEquiv_apply, ihomSectionsAddEquiv_apply]
  exact h

end AlgebraicGeometry.Scheme.Modules
