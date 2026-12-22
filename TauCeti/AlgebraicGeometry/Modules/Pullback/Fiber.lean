/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Pullback of scheme modules under fibre base change -/

public noncomputable section

open AlgebraicGeometry Scheme.Modules

universe u

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

namespace CategoryTheory.CommSq

/-- Pulling the coefficient sheaf to the new fibre in either order gives the same sheaf. -/
def fiberBaseChangeCoefficientIso (H : CommSq g' f' f g) (M : X.Modules) (s' : S') :
    (Scheme.Modules.pullback (fiberBaseChangeMap H s')).obj
        ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) ≅
      (Scheme.Modules.pullback (f'.fiberι s')).obj ((Scheme.Modules.pullback g').obj M) :=
  (pullbackCompIsoOfCommSq (CommSq.mk (H.fiberBaseChangeMap_comp_fiberι s'))).app M

/-- The coefficient comparison is the composite of pullback composition and congruence maps. -/
theorem fiberBaseChangeCoefficientIso_hom (H : CommSq g' f' f g) (M : X.Modules) (s' : S') :
    (fiberBaseChangeCoefficientIso H M s').hom =
      ((pullbackComp (fiberBaseChangeMap H s') (f.fiberι (g s'))).app M).hom ≫
        ((pullbackCongr (fiberBaseChangeMap_comp_fiberι H s')).app M).hom ≫
        ((pullbackComp (f'.fiberι s') g').app M).inv :=
  pullbackCompIsoOfCommSq_hom_app (CommSq.mk (H.fiberBaseChangeMap_comp_fiberι s')) M

end CategoryTheory.CommSq
