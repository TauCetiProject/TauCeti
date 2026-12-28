/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic

/-!
# The first power of a split extension

The first power of an affine group `G`, that is, its power indexed by `Unit`, is isomorphic to `G`.
So the first power of a split extension of a finite monoid by an affine group is a split extension
(`TauCeti.ConstantGroup.IsSplitExtension.tensorPower_unit`).
-/

public section

open CategoryTheory CommHopfAlgCat WithConv

universe u

namespace TauCeti.ConstantGroup

variable {R Q : Type u} [CommRing R] [Monoid Q] {H N : CommHopfAlgCat.{u} R} {n : H ⟶ N}
  {s : Q →* WithConv (H →ₐ[R] R)} {ρ : Representation R Q N}

/-- The first power of a split extension is a split extension. -/
theorem IsSplitExtension.tensorPower_unit (h : IsSplitExtension n.hom s ρ) :
    IsSplitExtension (diagonalHom n Unit).hom
      ((BialgHom.mapDomain (diagonalHom (𝟙 H) Unit).hom).comp s) ρ := by
  have h1 : diagonalHom n Unit = diagonalHom (𝟙 H) Unit ≫ n := by
    simp only [diagonalHom_def, iteratedTensorProductDesc_comp, Category.id_comp]
  have h2 := congrArg CommHopfAlgCat.Hom.hom (iteratedTensorProductDesc_id_comp_includeFactor R H)
  rw [← diagonalHom_def] at h2
  rw [h1]
  exact h.comp_of_bijective (Function.bijective_iff_has_inverse.mpr
    ⟨(includeFactor R (fun _ : Unit ↦ H) ()).hom, DFunLike.congr_fun h2,
      diagonalHom_includeFactor_apply (𝟙 H) ()⟩)

end TauCeti.ConstantGroup
