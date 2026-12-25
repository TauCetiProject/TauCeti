/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic

/-!
# The rank of the internal Hom of two vector bundles

Let `E` and `F` be finite locally free sheaves on a scheme `X`. The isomorphism
`E^∨ ⊗ F ≅ 𝓗om(E, F)` shows that the rank of `𝓗om(E, F)` at each point is the product of the ranks
of `E` and `F`. Consequently, if `E` and `F` have constant ranks `r` and `s`, then `𝓗om(E, F)` has
constant rank `r * s`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_ihom_apply`: the rank of `𝓗om(E, F)` at a
  point is the product of the ranks of `E` and `F`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.ihom`: the internal Hom of finite
  locally free sheaves of constant ranks `r` and `s`, of constant rank `r * s`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dualTensorIhomIso`: the isomorphism
  `E^∨ ⊗ F ≅ 𝓗om(E, F)` for sheaves of constant ranks.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- The rank of the internal Hom `𝓗om(E, F)` of finite locally free sheaves is, at each point, the
product of the ranks of `E` and `F`. -/
@[simp]
theorem rank_ihom_apply (E F : FiniteLocallyFreeSheaf X) (x : X) :
    ((ihom E).obj F).rank x = E.rank x * F.rank x := by
  rw [← rank_eq_of_iso ((ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E).app F))),
    ihom_obj_unit_eq_dual]
  simp

namespace FixedRank

variable {r s : ℕ}

/-- The internal Hom `𝓗om(E, F)` of finite locally free sheaves of constant ranks `r` and `s`, of
constant rank `r * s` (`rank_ihom_apply`). -/
noncomputable def ihom (E : FixedRank X r) (F : FixedRank X s) : FixedRank X (r * s) :=
  ⟨(CategoryTheory.ihom E.obj).obj F.obj,
    (isConstantRank_iff _ _).mpr fun x ↦ by rw [rank_ihom_apply, rank_apply, rank_apply]⟩

/-- Forgetting the fixed rank of `𝓗om(E, F)` gives the internal Hom of the underlying finite
locally free sheaves. -/
@[simp]
theorem ihom_obj (E : FixedRank X r) (F : FixedRank X s) :
    (E.ihom F).obj = (CategoryTheory.ihom E.obj).obj F.obj :=
  (rfl)

/-- The isomorphism `E^∨ ⊗ F ≅ 𝓗om(E, F)` for finite locally free sheaves of constant ranks, given
by the comparison `TauCeti.dualTensorIhom` in `FiniteLocallyFreeSheaf X`. -/
noncomputable def dualTensorIhomIso (E : FixedRank X r) (F : FixedRank X s) :
    E.dual.tensor F ≅ E.ihom F :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (eqToIso (by simp [ihom_obj_unit_eq_dual]) ≪≫
      (ObjectProperty.ι _).mapIso (asIso ((dualTensorIhom E.obj).app F.obj)) ≪≫
      eqToIso (by simp)))

/-- On underlying sheaves, `dualTensorIhomIso` is the comparison `TauCeti.dualTensorIhom`. -/
@[simp]
theorem dualTensorIhomIso_hom_hom_hom (E : FixedRank X r) (F : FixedRank X s) :
    (dualTensorIhomIso E F).hom.hom.hom =
      eqToHom (by simp [ihom_obj_unit_eq_dual]) ≫ ((dualTensorIhom E.obj).app F.obj).hom ≫
        eqToHom (by simp) :=
  (rfl)

/-- On underlying sheaves, the inverse of `dualTensorIhomIso` is the inverse of the comparison
`TauCeti.dualTensorIhom`. -/
@[simp]
theorem dualTensorIhomIso_inv_hom_hom (E : FixedRank X r) (F : FixedRank X s) :
    (dualTensorIhomIso E F).inv.hom.hom =
      eqToHom (by simp) ≫ (inv ((dualTensorIhom E.obj).app F.obj)).hom ≫
        eqToHom (by simp [ihom_obj_unit_eq_dual]) :=
  (rfl)

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
