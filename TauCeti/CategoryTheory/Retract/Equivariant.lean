/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Retract.Basic

/-!
# Equivariant retracts

An `EquivariantRetract` models a direct summand stable under a family of endomorphisms:
its inclusion and projection intertwine the operators on the summand and the ambient object.
`EquivariantRetract.refl a` is the identity retract with the family `a` on both sides.
`EquivariantRetract.trans` composes equivariant retracts, using `Retract.trans`.
`EquivariantRetract.map` transports equivariant retracts along functors, using `Retract.map`.
`EquivariantRetract.i_comp_comp_r` recovers each operator on the summand as the compression
`i ≫ b j ≫ r` of the corresponding ambient operator.
For any `Retract`, `Retract.r_comp_i_idempotent` gives the associated idempotent on the ambient
object. For an `EquivariantRetract`, this idempotent commutes with the ambient operators.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §4.2, p. 969 (after Theorem 4.2.1), for the notion of an `R`-equivariant direct summand.
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category* C] {ι : Type*} {X Y : C}

/-- A `Retract X Y` whose inclusion and projection intertwine the operators `a j` and `b j`
for every index `j`. No algebraic laws on the families are required. -/
structure EquivariantRetract (a : ι → (X ⟶ X)) (b : ι → (Y ⟶ Y)) extends Retract X Y where
  /-- The inclusion intertwines each pair of operators. -/
  i_w (j : ι) : a j ≫ i = i ≫ b j
  /-- The projection intertwines each pair of operators. -/
  r_w (j : ι) : b j ≫ r = r ≫ a j

namespace EquivariantRetract

attribute [reassoc] i_w r_w

variable {a : ι → (X ⟶ X)} {b : ι → (Y ⟶ Y)}

/-- Equivariant retracts are determined by their inclusion and projection. -/
@[ext]
theorem ext {e e' : EquivariantRetract a b} (hi : e.i = e'.i) (hr : e.r = e'.r) : e = e' := by
  rcases e with ⟨⟨i, r, h⟩, hi₁, hr₁⟩
  rcases e' with ⟨⟨i', r', h'⟩, hi₂, hr₂⟩
  cases hi
  cases hr
  rfl

/-- Forgetting the intertwining equations is injective. -/
theorem toRetract_injective :
    Function.Injective (toRetract : EquivariantRetract a b → Retract X Y) :=
  fun _ _ h ↦ ext congr($(h).i) congr($(h).r)

/-- Each operator on the summand is the compression of the ambient operator by the inclusion
and the projection. -/
@[reassoc (attr := simp)]
theorem i_comp_comp_r (e : EquivariantRetract a b) (j : ι) : e.i ≫ b j ≫ e.r = a j := by
  rw [← e.i_w_assoc, Retract.retract, Category.comp_id]

/-- The identity inclusion and projection give an `EquivariantRetract` for `a`. -/
def refl (a : ι → (X ⟶ X)) : EquivariantRetract a a where
  toRetract := Retract.refl X
  i_w j := by simp
  r_w j := by simp

/-- The underlying retract of `EquivariantRetract.refl` is `Retract.refl`. -/
@[simp]
theorem toRetract_refl (a : ι → (X ⟶ X)) : (refl a).toRetract = Retract.refl X := by rfl

/-- The composite of an equivariant retract of `Y` onto `X` and one of `Z` onto `Y`. -/
def trans {Z : C} {c : ι → (Z ⟶ Z)} (e : EquivariantRetract a b) (e' : EquivariantRetract b c) :
    EquivariantRetract a c where
  toRetract := e.toRetract.trans e'.toRetract
  i_w j := by simp [e.i_w_assoc, e'.i_w]
  r_w j := by simp [e'.r_w_assoc, e.r_w]

/-- The underlying retract of a composite is the composite of the underlying retracts. -/
@[simp]
theorem toRetract_trans {Z : C} {c : ι → (Z ⟶ Z)} (e : EquivariantRetract a b)
    (e' : EquivariantRetract b c) : (e.trans e').toRetract = e.toRetract.trans e'.toRetract := by
  rfl

/-- A functor sends an equivariant retract to an equivariant retract for the image operators. -/
def map {D : Type*} [Category* D] (e : EquivariantRetract a b) (F : C ⥤ D) :
    EquivariantRetract (F.map ∘ a) (F.map ∘ b) where
  toRetract := e.toRetract.map F
  i_w j := by
    simpa only [Function.comp_apply, Retract.map_i, Functor.map_comp] using
      congrArg F.map (e.i_w j)
  r_w j := by
    simpa only [Function.comp_apply, Retract.map_r, Functor.map_comp] using
      congrArg F.map (e.r_w j)

/-- The underlying retract of a mapped equivariant retract is the mapped underlying retract. -/
@[simp]
theorem toRetract_map {D : Type*} [Category* D] (e : EquivariantRetract a b) (F : C ⥤ D) :
    (e.map F).toRetract = e.toRetract.map F := by rfl

/-- The ambient idempotent of an equivariant retract commutes with every ambient operator. -/
@[reassoc]
theorem r_comp_i_comm (e : EquivariantRetract a b) (j : ι) :
    b j ≫ (e.r ≫ e.i) = (e.r ≫ e.i) ≫ b j := by
  simp only [Category.assoc, e.r_w_assoc j, e.i_w j]

end EquivariantRetract

end TauCeti
