/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Diagonal

/-!
# The cotangent line from the diagonal ideal

For a quasi-compact diagonal with effective Cartier kernel ideal, the signed conormal
comparison identifies the restriction of the ideal line bundle with the relative cotangent line.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

namespace CategoryTheory.IsPullback

variable {X Y P : Scheme.{u}} {p : X ⟶ Y} {g f : P ⟶ X} {δ : X ⟶ P}
  [QuasiCompact δ] (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)
  (hδ : δ.ker.IsEffectiveCartier)

include H hf hg hδ in
/-- If the diagonal is quasi-compact and its kernel ideal is effective Cartier,
the relative cotangent sheaf is invertible. -/
theorem isInvertible_relativeDifferentials_of_diagonal_ker_isEffectiveCartier :
    SheafOfModules.isInvertible X p.relativeDifferentials := by
  have := hδ.isInvertible_sheaf
  exact (SheafOfModules.isInvertible X).prop_of_iso (H.diagonalConormalIso hf hg)
    (SheafOfModules.isInvertible_pullback δ _)

/-- For a quasi-compact diagonal with effective Cartier kernel ideal, the signed comparison
identifies the pullback of the ideal line with the relative cotangent line. -/
def diagonalConormalLineIso (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)
    (hδ : δ.ker.IsEffectiveCartier) :
    (pullback δ).obj hδ.toInvertibleSheaf ≅
      (⟨p.relativeDifferentials,
        H.isInvertible_relativeDifferentials_of_diagonal_ker_isEffectiveCartier hf hg hδ⟩ :
        InvertibleSheaf X) :=
  (SheafOfModules.isInvertible X).isoMk
    (eqToIso (pullback_obj_obj δ hδ.toInvertibleSheaf) ≪≫
      (Scheme.Modules.pullback δ).mapIso (eqToIso hδ.toInvertibleSheaf_obj) ≪≫
      H.diagonalConormalIso hf hg)

/-- The underlying map of the cotangent line comparison uses the second projection. -/
@[simp]
lemma diagonalConormalLineIso_hom_hom :
    (H.diagonalConormalLineIso hf hg hδ).hom.hom =
      eqToHom (pullback_obj_obj δ hδ.toInvertibleSheaf) ≫
        (Scheme.Modules.pullback δ).map (eqToHom hδ.toInvertibleSheaf_obj) ≫
        (H.diagonalConormalIso hf hg).hom := by
  simp only [diagonalConormalLineIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]

/-- The inverse on underlying modules sends differentials to conormal classes. -/
@[simp]
lemma diagonalConormalLineIso_inv_hom :
    (H.diagonalConormalLineIso hf hg hδ).inv.hom =
      (H.diagonalConormalIso hf hg).inv ≫
        (Scheme.Modules.pullback δ).map (eqToHom hδ.toInvertibleSheaf_obj.symm) ≫
        eqToHom (pullback_obj_obj δ hδ.toInvertibleSheaf).symm := by
  simp only [diagonalConormalLineIso, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
    Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Category.assoc]

end CategoryTheory.IsPullback
