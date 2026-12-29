/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GenericSkyscraper
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic

/-!
# Maps from a vector bundle to the generic skyscraper

A linear map from the generic fiber to a space of rational vectors is equivalent to
a morphism of sheaves to the corresponding skyscraper. The maps in either direction
are `modelHom` and `genericFiberDesc`.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]
variable {V : Type u} [AddCommGroup V] [Module X.functionField V]
variable (E : FiniteLocallyFreeSheaf X)

-- Both scalar actions use the stalk of the structure sheaf at the generic point.
/-- The function-field action on rational vectors as an action by the generic stalk. -/
local instance skyscraperValueModule :
    Module (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj (genericPoint X)) V :=
  inferInstanceAs (Module X.functionField V)

/-- The generic stalk adjunction in the coordinates of the generic fiber. -/
private def modelHomEquiv :
    (((genericFiber X).obj E).obj →ₗ[X.functionField] V) ≃
      (E.obj ⟶ genericSkyscraper (X := X) V) :=
  (E.genericStalkEquiv.congrLeft V X.functionField).toEquiv.symm.trans
    (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj)

variable (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] V)

/-- A linear map on the generic fiber induces a morphism to the sheaf of rational vectors. -/
def modelHom : E.obj ⟶ genericSkyscraper (X := X) V :=
  modelHomEquiv E f

@[simp]
theorem modelHom_app_apply (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U))
    (p : PLift (genericPoint X ∈ U)) :
    (modelHom E f).app U s p = f (E.sectionsToGenericFiber U s) := by
  rw [← E.genericStalkEquiv_germ U s]
  -- Scheme.Modules.Hom.app on U evaluates the underlying morphism at op U.
  exact TauCeti.SheafOfModules.skyscraperHomEquiv_apply_val_app_apply
    (R := X.sheaf) _ V E.obj (f.comp E.genericStalkEquiv.toLinearMap) (op U) s p

variable (φ : E.obj ⟶ genericSkyscraper (X := X) V)

/-- The linear map from the generic fiber of `E` to `V` induced by the morphism `φ`
to the sheaf of rational vectors. -/
def genericFiberDesc : ((genericFiber X).obj E).obj →ₗ[X.functionField] V :=
  (modelHomEquiv E).symm φ

/-- The descended map evaluates the stalk map on the corresponding generic germ. -/
theorem genericFiberDesc_apply (v : ((genericFiber X).obj E).obj) :
    E.genericFiberDesc φ v =
      (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm
        φ (E.genericStalkEquiv.symm v) := by
  -- The skyscraper adjunction is linear over the generic stalk, definitionally
  -- X.functionField. This scalar identification prevents comp_apply from matching.
  rfl

private theorem genericFiberDesc_genericStalkEquiv (m : E.obj.presheaf.stalk (genericPoint X)) :
    E.genericFiberDesc φ (E.genericStalkEquiv m) =
      (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm
        φ m := by
  rw [genericFiberDesc_apply, LinearEquiv.symm_apply_apply]

/-- On the image of a section `s`, the induced map on the generic fiber evaluates
`φ.app U s` at the generic point. -/
@[simp]
theorem genericFiberDesc_sectionsToGenericFiber (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)) :
    E.genericFiberDesc φ (E.sectionsToGenericFiber U s) =
      φ.app U s ⟨Scheme.genericPoint_mem U⟩ := by
  rw [← E.genericStalkEquiv_germ U s, E.genericFiberDesc_genericStalkEquiv]
  -- Here φ.app U unfolds to φ.val.app (op U).
  exact TauCeti.SheafOfModules.skyscraperHomEquiv_symm_apply_germ
    (R := X.sheaf) _ V E.obj φ U (Scheme.genericPoint_mem U) s

/-- The image of each local lattice under the induced map on the generic fiber
consists of values represented by sections on a neighborhood of the point. -/
theorem mem_genericFiberDesc_image_localLattice_iff (x : X) (v : V) :
    v ∈ E.genericFiberDesc φ '' (E.localLattice x : Set _) ↔
      ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(E.obj, U)) (p : PLift (genericPoint X ∈ U)),
        φ.app U s p = v := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff _ _).mp hw
    obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨U, hx, s, ⟨Scheme.genericPoint_mem U⟩, by
      rw [stalkToGenericFiber_germ, genericFiberDesc_sectionsToGenericFiber]⟩
  · rintro ⟨U, hx, s, p, rfl⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨_, E.sectionsToGenericFiber_mem_localLattice hx s,
      E.genericFiberDesc_sectionsToGenericFiber φ U s⟩

/-- Passing to the generic fiber recovers the original linear map. -/
@[simp]
theorem genericFiberDesc_modelHom : E.genericFiberDesc (modelHom E f) = f :=
  (modelHomEquiv E).symm_apply_apply f

/-- The generic linear map determines the morphism to the sheaf of rational vectors. -/
@[simp]
theorem modelHom_genericFiberDesc : E.modelHom (E.genericFiberDesc φ) = φ :=
  (modelHomEquiv E).apply_symm_apply φ

/-- An embedding into the rational sheaf is injective on the generic fiber. -/
theorem genericFiberDesc_injective (h : ∀ U : X.Opens, Function.Injective (φ.app U)) :
    Function.Injective (E.genericFiberDesc φ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨U, hU, s, rfl⟩ := E.exists_sectionsToGenericFiber v
  rw [genericFiberDesc_sectionsToGenericFiber] at hv
  have hs : s = 0 := h U (by rw [map_zero]; exact funext fun _ ↦ hv)
  rw [hs, map_zero]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
