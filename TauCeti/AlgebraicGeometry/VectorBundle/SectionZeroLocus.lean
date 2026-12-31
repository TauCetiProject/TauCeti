/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Zero schemes of vector bundle sections

The image ideal of evaluation at a section of a finite locally free sheaf defines its
zero scheme. The section vanishes after pullback precisely when the test map factors
through this closed subscheme.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TauCeti
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- The image ideal of the pairing with a section lies in the kernel of a base change
exactly when the section pulls back to zero. -/
theorem evaluation_imageIdealSheaf_le_ker_iff (E : FiniteLocallyFreeSheaf S)
    (s : 𝟙_ S.Modules ⟶ E.obj) (t : X ⟶ S) :
    ((λ_ _).inv ≫ s ▷ E.dual.obj ≫
      (ihom.ev E.obj).app (𝟙_ S.Modules)).imageIdealSheaf ≤ t.ker ↔
      (Scheme.Modules.pullback t).map s = 0 := by
  have : IsIso (t.pullbackInternalDualComparison E.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullbackInternalDualComparison t E
  have := Scheme.Modules.isLocallyFree_pullback t E.obj
  have := Scheme.Modules.isFiniteType_pullback t E.obj
  rw [le_ker_iff_comap_eq_bot, ← Scheme.Modules.Hom.imageIdealSheaf_pullback,
    Scheme.Modules.Hom.imageIdealSheaf_eq_bot_iff,
    t.pullback_map_evaluation_comp_pullbackObjUnitIso_hom,
    ← Category.assoc, ← t.pullbackInternalDualComparison_def, comp_eq_zero_iff_of_epi]
  rw [← dualHomUnitEquiv_symm_apply, Equiv.symm_apply_eq, dualHomUnitEquiv_zero,
    comp_eq_zero_iff_of_epi]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
