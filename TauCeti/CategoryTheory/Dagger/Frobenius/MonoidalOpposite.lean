/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Frobenius
public import TauCeti.CategoryTheory.Dagger.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Opposites of dagger Frobenius objects

Let `Q` be a monoid object of a dagger monoidal category `C`. The same object, multiplication and
unit form a monoid object `mop Q` of the monoidal opposite `Cᴹᵒᵖ`, in which the two tensor factors
are exchanged. This exchanges the two Frobenius equations `m†m = (m ⊗ 1)(1 ⊗ m†)` and
`m†m = (1 ⊗ m)(m† ⊗ 1)`, so `mop Q` is a dagger Frobenius object of `Cᴹᵒᵖ` exactly when `Q` is a
dagger Frobenius object of `C`.

The adjoint `x* = (x† ⊗ 1) m†i` of an element `x : 𝟙_ C ⟶ Q` need not be the same for `mop Q`,
where it is `(1 ⊗ x†) m†i`.

## Main declarations

* `TauCeti.daggerFrobeniusObj_mop_iff`,
  `CategoryTheory.MonoidalOpposite.daggerFrobeniusObj_unmop_iff`: a monoid object is a dagger
  Frobenius object exactly when its opposite is, with the corresponding instances.
* `CategoryTheory.MonObj.starPoint_mop`, `CategoryTheory.MonObj.starPoint_unmop`: the adjoint of an
  element of `mop Q`, and of `unmop Q` for a monoid object `Q` of `Cᴹᵒᵖ`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite TauCeti
open scoped CategoryTheory.MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- The adjoint of an element `x` of the opposite `mop Q` of a monoid object `Q` is
`(1 ⊗ x†) m†i`, whereas its adjoint in `Q` is `(x† ⊗ 1) m†i`. -/
theorem CategoryTheory.MonObj.starPoint_mop {Q : C} [MonObj Q] (x : 𝟙_ C ⟶ Q) :
    starPoint (P := mop Q) x.mop =
      (η[Q] ≫ dagger μ[Q] ≫ Q ◁ dagger x ≫ (ρ_ Q).hom).mop := by
  apply Quiver.Hom.unmop_inj
  simp [starPoint_def]

/-- For a monoid object `Q` of `Cᴹᵒᵖ`, the adjoint of an element `x` of `unmop Q` is `(1 ⊗ x†) m†i`,
computed in `Cᴹᵒᵖ`, whereas its adjoint in `Q` is `(x† ⊗ 1) m†i`. -/
theorem CategoryTheory.MonObj.starPoint_unmop {Q : Cᴹᵒᵖ} [MonObj Q] (x : 𝟙_ Cᴹᵒᵖ ⟶ Q) :
    starPoint (P := unmop Q) x.unmop =
      (η[Q] ≫ dagger μ[Q] ≫ Q ◁ dagger x ≫ (ρ_ Q).hom).unmop := by
  simp [starPoint_def, MonObj.unmopMonObj_one, MonObj.unmopMonObj_mul]

namespace TauCeti

variable [DaggerMonoidalCategory C]

/-- The opposite of a dagger Frobenius object is a dagger Frobenius object of the monoidal
opposite. -/
instance daggerFrobeniusObj_mop (Q : C) [MonObj Q] [DaggerFrobeniusObj Q] :
    DaggerFrobeniusObj (mop Q) where
  frobenius_right := Quiver.Hom.unmop_inj (by simpa using DaggerFrobeniusObj.frobenius_left Q)

end TauCeti

namespace CategoryTheory.MonoidalOpposite

variable [DaggerMonoidalCategory C]

/-- The object of `C` underlying a dagger Frobenius object of `Cᴹᵒᵖ` is a dagger Frobenius
object. -/
instance daggerFrobeniusObj_unmop (Q : Cᴹᵒᵖ) [MonObj Q] [DaggerFrobeniusObj Q] :
    DaggerFrobeniusObj (unmop Q) where
  frobenius_right := by
    simpa [MonObj.unmopMonObj_mul] using
      congrArg Quiver.Hom.unmop (DaggerFrobeniusObj.frobenius_left Q)

/-- A monoid object of `Cᴹᵒᵖ` is a dagger Frobenius object exactly when its underlying object of `C`
is. -/
@[simp]
theorem daggerFrobeniusObj_unmop_iff (Q : Cᴹᵒᵖ) [MonObj Q] :
    DaggerFrobeniusObj (unmop Q) ↔ DaggerFrobeniusObj Q :=
  ⟨fun _ => daggerFrobeniusObj_mop (unmop Q), fun _ => daggerFrobeniusObj_unmop Q⟩

end CategoryTheory.MonoidalOpposite

namespace TauCeti

variable [DaggerMonoidalCategory C]

/-- The opposite `mop Q` is a dagger Frobenius object exactly when `Q` is. -/
@[simp]
theorem daggerFrobeniusObj_mop_iff (Q : C) [MonObj Q] :
    DaggerFrobeniusObj (mop Q) ↔ DaggerFrobeniusObj Q :=
  ⟨fun _ => daggerFrobeniusObj_unmop (mop Q), fun _ => daggerFrobeniusObj_mop Q⟩

end TauCeti
