/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
# Pullback of the dual of a line bundle

For a morphism of schemes `f : X ⟶ Y` and a line bundle `L` on `Y`, the pullback of the dual
line bundle `L^∨ = 𝓗om(L, 𝒪_Y)` is the dual of the pullback: `f^*(L^∨) ≅ (f^* L)^∨`
(`InvertibleSheaf.pullbackDualIso`). A line bundle is a finite locally free sheaf, and its dual
as a line bundle is its dual as a finite locally free sheaf, so the comparison is the
internal-Hom base-change comparison `FiniteLocallyFreeSheaf.pullbackDualIso`.

Together with `InvertibleSheaf.pullbackTensorProductIso`, this computes the pullback of a line
bundle assembled from tensor products and duals, such as a canonical line twisted by the dual of
the ideal sheaf of an effective Cartier divisor.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : InvertibleSheaf Y)

/-- The underlying sheaf of the pullback of `L^∨` is the pullback of the dual of `L` regarded as a
finite locally free sheaf. -/
private lemma pullback_dual_obj :
    ((pullback f).obj (dual L)).obj =
      ((FiniteLocallyFreeSheaf.pullback f).obj
        (FiniteLocallyFreeSheaf.dual ((toFiniteLocallyFree Y).obj L))).obj := by
  rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
    FiniteLocallyFreeSheaf.dual_obj]
  rfl

/-- The underlying sheaf of the dual of `f^* L` is the dual of `f^* L` regarded as a finite locally
free sheaf. -/
private lemma dual_pullback_obj :
    (FiniteLocallyFreeSheaf.dual
        ((FiniteLocallyFreeSheaf.pullback f).obj ((toFiniteLocallyFree Y).obj L))).obj =
      (dual ((pullback f).obj L)).obj := by
  rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj]
  rfl

/-- **Pullback commutes with duals of line bundles**: `f^*(L^∨) ≅ (f^* L)^∨`. It is the
internal-Hom base-change comparison of `L` as a finite locally free sheaf
(`FiniteLocallyFreeSheaf.pullbackDualIso`). -/
def pullbackDualIso : (pullback f).obj (dual L) ≅ dual ((pullback f).obj L) :=
  ObjectProperty.isoMk _ <|
    eqToIso (pullback_dual_obj f L) ≪≫
      (ObjectProperty.ι _).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)) ≪≫
      eqToIso (dual_pullback_obj f L)

/-- On underlying sheaves, the forward map of `pullbackDualIso` is that of the finite locally
free comparison `FiniteLocallyFreeSheaf.pullbackDualIso`. -/
@[simp]
lemma pullbackDualIso_hom_hom :
    (pullbackDualIso f L).hom.hom =
      eqToHom (by
          rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.dual_obj]
          rfl) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)).hom.hom ≫
        eqToHom (by
          rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]
          rfl) :=
  (rfl)

/-- On underlying sheaves, the inverse map of `pullbackDualIso` is that of the finite locally
free comparison `FiniteLocallyFreeSheaf.pullbackDualIso`. -/
@[simp]
lemma pullbackDualIso_inv_hom :
    (pullbackDualIso f L).inv.hom =
      eqToHom (by
          rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]
          rfl) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)).inv.hom ≫
        eqToHom (by
          rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.dual_obj]
          rfl) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
