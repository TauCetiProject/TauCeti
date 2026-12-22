/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable

/-!
# The underlying sheaf of sets of an étale sheaf of modules

For a scheme `X` and a ring `Λ`, the forgetful functor from `Λ`-modules to sets preserves
sheafification on the small étale site of `X`
(`AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology_forget_moduleCat`): the
associated sheaf of a presheaf of `Λ`-modules has as underlying sheaf of sets the sheaf associated
to the underlying presheaf of sets. Mathlib has this for small sites; the small étale site is not
small, but the small affine étale site is a dense subsite of it and essentially small, so the
statement follows by Mathlib's
`CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`.

As a consequence, a presheaf of `Λ`-modules on the small étale site whose underlying presheaf of
sets is a sheaf is a sheaf of modules
(`AlgebraicGeometry.Scheme.isSheaf_of_isSheaf_comp_forget_moduleCat`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- The forgetful functor from modules to sets preserves sheafification on the small étale site. -/
instance preservesSheafification_smallEtaleTopology_forget_moduleCat :
    (smallEtaleTopology X).PreservesSheafification (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
  have : (AffineEtale.topology X).PreservesSheafification
      (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
    inferInstance
  GrothendieckTopology.PreservesSheafification.transport (A := ModuleCat.{u} Λ) (B := Type u)
    (smallEtaleTopology X) (AffineEtale.topology X) (AffineEtale.Spec X) _

variable {X Λ} in
/-- A presheaf of modules on the small étale site is a sheaf as soon as its underlying presheaf of
sets is one. -/
theorem isSheaf_of_isSheaf_comp_forget_moduleCat {P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ}
    (hP : Presheaf.IsSheaf (smallEtaleTopology X) (P ⋙ CategoryTheory.forget (ModuleCat.{u} Λ))) :
    Presheaf.IsSheaf (smallEtaleTopology X) P := by
  let U := CategoryTheory.forget (ModuleCat.{u} Λ)
  -- The sheafification map of `P` becomes a sheafification map between sheaves of sets, so an
  -- isomorphism.
  have hW : (smallEtaleTopology X).W
      (Functor.whiskerRight (toSheafify (smallEtaleTopology X) P) U) :=
    (smallEtaleTopology X).W_of_preservesSheafification U _
      ((smallEtaleTopology X).W_toSheafify P)
  have hQ : Presheaf.IsSheaf (smallEtaleTopology X) (sheafify (smallEtaleTopology X) P ⋙ U) :=
    ((sheafCompose (smallEtaleTopology X) U).obj ((presheafToSheaf _ _).obj P)).property
  let φ : (⟨P ⋙ U, hP⟩ : Sheaf (smallEtaleTopology X) (Type u)) ⟶ ⟨_, hQ⟩ :=
    ObjectProperty.homMk (Functor.whiskerRight (toSheafify (smallEtaleTopology X) P) U)
  have hφ : IsIso φ := (GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso _ φ).1 hW
  have hφ' : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  have (V : X.Etaleᵒᵖ) : IsIso ((toSheafify (smallEtaleTopology X) P).app V) := by
    have : IsIso (U.map ((toSheafify (smallEtaleTopology X) P).app V)) :=
      inferInstanceAs (IsIso (φ.hom.app V))
    exact isIso_of_reflects_iso _ U
  have : IsIso (toSheafify (smallEtaleTopology X) P) := NatIso.isIso_of_isIso_app _
  exact (Presheaf.isSheaf_of_iso_iff (asIso (toSheafify (smallEtaleTopology X) P))).2
    ((presheafToSheaf _ _).obj P).property

end AlgebraicGeometry.Scheme
