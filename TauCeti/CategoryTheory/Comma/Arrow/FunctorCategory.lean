/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.CategoryTheory.Comma.Pullback

import Mathlib.CategoryTheory.Limits.Comma

/-!
# Systems of functors to a category of arrows

A map `p : E ⟶ D` of systems of functors `K ⥤ C ⥤ T` is the same as a system of functors from `C`
to the category of arrows of `T`. This file constructs that system, the cone over it given by
cones over `E` and `D` with a compatible map between their vertices, and shows that this cone is
a limit cone if the given ones are pointwise limit cones.

## Main declarations

* `CategoryTheory.NatTrans.arrowSystem p`: the system `K ⥤ C ⥤ Arrow T` of a map `p : E ⟶ D`.
* `CategoryTheory.NatTrans.arrowSystemCone p φ h`: the cone over `arrowSystem p` of a map `φ`
  between the vertices of cones over `E` and `D`.
* `CategoryTheory.NatTrans.isLimitArrowSystemCone`: it is a limit cone if those are limit cones
  preserved by the evaluations.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {K : Type u₁} [Category.{v₁} K] {C : Type u₂} [Category.{v₂} C] {T : Type u₃}
  [Category.{v₃} T] {E D : K ⥤ C ⥤ T} (p : E ⟶ D)

/-- A map `p : E ⟶ D` of systems of functors `C ⥤ T`, as a system of functors from `C` to the
category of arrows of `T`. -/
@[expose, simps]
def arrowSystem : K ⥤ C ⥤ Arrow T where
  obj j := Comma.lift (E.obj j) (D.obj j) (p.app j)
  -- by definition of `Comma.lift` and `Arrow.homMk`, the two components of the naturality square
  -- are the naturality squares of `E.map g` and `D.map g`
  map g :=
    { app A := Arrow.homMk ((E.map g).app A) ((D.map g).app A)
        (congr_app (p.naturality g) A)
      naturality A A' f := by
        ext : 1
        · exact (E.map g).naturality f
        · exact (D.map g).naturality f }

/-- A map `φ` from the vertex of a cone over `E` to the vertex of a cone over `D`, compatible with
`p : E ⟶ D`, is the vertex of a cone over `p.arrowSystem`. -/
@[expose, simps]
def arrowSystemCone {cE : Cone E} {c : Cone D} (φ : cE.pt ⟶ c.pt)
    (h : ∀ j, φ ≫ c.π.app j = cE.π.app j ≫ p.app j) : Cone (arrowSystem p) where
  pt := Comma.lift cE.pt c.pt φ
  -- as for `arrowSystem`, the components of the squares are those for the cones `cE` and `c`
  π :=
    { app j :=
        { app A := Arrow.homMk ((cE.π.app j).app A) ((c.π.app j).app A)
            (congr_app (h j).symm A)
          naturality A A' f := by
            ext : 1
            · exact (cE.π.app j).naturality f
            · exact (c.π.app j).naturality f }
      naturality j j' g := by
        ext A : 3
        · exact congr_app (cE.π.naturality g) A
        · exact congr_app (c.π.naturality g) A }

/-- The cone `p.arrowSystemCone φ h` between limit cones is a limit cone. -/
noncomputable def isLimitArrowSystemCone {cE : Cone E} {c : Cone D} (hE : IsLimit cE)
    (hc : IsLimit c) (φ : cE.pt ⟶ c.pt) (h : ∀ j, φ ≫ c.π.app j = cE.π.app j ≫ p.app j)
    [∀ A : C, PreservesLimit E ((evaluation C T).obj A)]
    [∀ A : C, PreservesLimit D ((evaluation C T).obj A)] :
    IsLimit (arrowSystemCone p φ h) :=
  -- by definition of `Comma.lift` and `Arrow.homMk`, the images under `Comma.fst` and `Comma.snd`
  -- of the value of `arrowSystemCone p φ h` at `A` are the values of the cones `cE` and `c` at `A`
  evaluationJointlyReflectsLimits _ fun A ↦ Comma.fstSndJointlyReflectLimit
    (isLimitOfPreserves ((evaluation C T).obj A) hE)
    (isLimitOfPreserves ((evaluation C T).obj A) hc)

end CategoryTheory.NatTrans
