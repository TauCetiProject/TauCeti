/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Pullback

/-!
# Flat pullback of internal Hom

For a flat morphism of schemes, pullback commutes with internal Hom from a finitely
presented source into an arbitrary target. The comparison is the component of the
ringed-space comparison in `SheafOfModules.isIso_pullback_ihomComparison`.
Flatness on stalks follows from `AlgebraicGeometry.Scheme.Modules.flat_ringStalkMap`.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]

/-- Flat pullback commutes with internal Hom from a finitely presented module sheaf into any
module sheaf. Neither scheme needs to be affine or Noetherian. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_pullback_ihomComparison_app
    (M N : Y.Modules) [M.IsFinitePresentation] :
    IsIso (((Scheme.Modules.pullback f).ihomComparison M).app N) := by
  have h := _root_.SheafOfModules.isIso_pullback_ihomComparison f.toRingCatSheafHom M
    (Scheme.Modules.flat_ringStalkMap f)
  exact (NatTrans.isIso_iff_isIso_app _).mp h N

end

end TauCeti.AlgebraicGeometry
