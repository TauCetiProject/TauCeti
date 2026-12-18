/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Pullback of internal Hom from a finite locally free sheaf

For a finite locally free sheaf `E` and an arbitrary sheaf of modules `F` on `Y`, the canonical
comparison `f* 𝓗om(E, F) ⟶ 𝓗om(f* E, f* F)` is an isomorphism for every scheme morphism
`f : X ⟶ Y`. No flatness assumption on `f` or finiteness assumption on `F` is needed.

The comparison is `CategoryTheory.Functor.ihomComparison` for module pullback. Its
exact-pairing criterion applies using the internal-Hom dual of a finite locally free sheaf.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) (f : X ⟶ Y)

/-- The internal-Hom dual of `E` forms an exact pairing with `E` in sheaves of modules. -/
local instance : ExactPairing (dual E).obj E.obj :=
  exactPairingOfIsIsoDualTensorIhom (Y := E.obj)

/-- The canonical internal-Hom base-change comparison is invertible for a finite locally free
source and an arbitrary target sheaf of modules. -/
instance isIso_pullback_ihomComparison :
    IsIso ((Scheme.Modules.pullback f).ihomComparison E.obj) :=
  (Scheme.Modules.pullback f).ihomComparison_isIso_of_exactPairing (dual E).obj E.obj

/-- Arbitrary pullback commutes with internal Hom from a finite locally free sheaf, naturally
in every target sheaf of modules. -/
def pullbackIhomIso :
    ihom E.obj ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ ihom ((Scheme.Modules.pullback f).obj E.obj) :=
  asIso ((Scheme.Modules.pullback f).ihomComparison E.obj)

/-- The forward map of the base-change isomorphism is the canonical comparison. -/
@[simp]
theorem pullbackIhomIso_hom :
    (pullbackIhomIso E f).hom = (Scheme.Modules.pullback f).ihomComparison E.obj :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

/-- The internal-Hom pullback comparison is invertible when its source is a line bundle. -/
instance isIso_pullback_ihomComparison {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : InvertibleSheaf Y) : IsIso ((Scheme.Modules.pullback f).ihomComparison L.obj) := by
  have hL : ((toFiniteLocallyFree Y).obj L).obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ _
  rw [← hL]
  infer_instance

end TauCeti.AlgebraicGeometry.InvertibleSheaf
