/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Order.Fin.Basic

/-!
# The `k`-linear path category of the quiver `1 → 2`

For a commutative ring `k`, `TauCeti.ArrowQuiverCat k` has two objects `1` and `2` (the elements
`0` and `1` of `Fin 2`), morphism modules `Hom(1, 1) = Hom(2, 2) = Hom(1, 2) = k` and
`Hom(2, 1) = 0`, realised as submodules of `k`, and composition by multiplication in `k`. It is
preadditive and `k`-linear.

Reversing the vertices and keeping the coefficient of each morphism is an additive functor
`TauCeti.ArrowQuiverCat.rev k : ArrowQuiverCat k ⥤ (ArrowQuiverCat k)ᵒᵖ`, which identifies the
quiver `1 → 2` with its opposite; it sends the arrow to the opposite of the arrow.

## Main definitions

* `TauCeti.ArrowQuiverCat k`, with the vertices `one` and `two` and the arrow `arrow : one ⟶ two`.
* `TauCeti.ArrowQuiverCat.homLinearEquiv`: each nonzero morphism module is `k`.
* `TauCeti.ArrowQuiverCat.rev`: the vertex reversal.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti

/-- The objects `1` and `2` of the `k`-linear path category of the quiver `1 → 2`. The vertex `1`
is `0 : Fin 2` and the vertex `2` is `1 : Fin 2`. -/
structure ArrowQuiverCat (k : Type u) where
  /-- The vertex, as an element of `Fin 2`. -/
  vertex : Fin 2

namespace ArrowQuiverCat

variable (k : Type u) [CommRing k]

/-- The morphisms from the vertex `i` to the vertex `j`, as a submodule of `k`: all of `k` when
`i ≤ j`, and `0` otherwise. -/
def homSubmodule (i j : Fin 2) : Submodule k k := if j < i then ⊥ else ⊤

variable {k}

theorem mem_homSubmodule_of_le {i j : Fin 2} (h : i ≤ j) (x : k) : x ∈ homSubmodule k i j := by
  simp [homSubmodule, not_lt.mpr h]

theorem eq_zero_of_mem_homSubmodule {i j : Fin 2} (h : j < i) {x : k}
    (hx : x ∈ homSubmodule k i j) : x = 0 := by
  simpa [homSubmodule, h] using hx

theorem mul_mem_homSubmodule {i j l : Fin 2} {x y : k} (hx : x ∈ homSubmodule k i j)
    (hy : y ∈ homSubmodule k j l) : y * x ∈ homSubmodule k i l := by
  by_cases hli : l < i
  · by_cases hji : j < i
    · rw [eq_zero_of_mem_homSubmodule hji hx, mul_zero]
      exact zero_mem _
    · rw [eq_zero_of_mem_homSubmodule (lt_of_lt_of_le hli (not_lt.mp hji)) hy, zero_mul]
      exact zero_mem _
  · exact mem_homSubmodule_of_le (not_lt.mp hli) _

variable (k)

/-- The `k`-linear path category of the quiver `1 → 2`: composition is multiplication in `k`. -/
instance category : Category.{u} (ArrowQuiverCat k) where
  Hom X Y := homSubmodule k X.vertex Y.vertex
  id _ := ⟨1, mem_homSubmodule_of_le le_rfl 1⟩
  comp f g := ⟨g.val * f.val, mul_mem_homSubmodule f.property g.property⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

instance preadditive : Preadditive (ArrowQuiverCat k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule k X.vertex Y.vertex))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.val f.val f'.val)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.val g'.val f.val)

instance linear : Linear k (ArrowQuiverCat k) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule k X.vertex Y.vertex))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.val f.val)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.val f.val)

variable {k}

/-- The coefficient of a composite is the product of the coefficients. -/
@[simp]
theorem val_comp {X Y Z : ArrowQuiverCat k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Subtype.val (f ≫ g) = Subtype.val g * Subtype.val f :=
  (rfl)

/-- The coefficient of an identity is `1`. -/
@[simp]
theorem val_id (X : ArrowQuiverCat k) : Subtype.val (𝟙 X) = 1 :=
  (rfl)

-- `Submodule.coe_add` does not fire on morphisms, whose type is only definitionally a submodule.
/-- The coefficient of a sum is the sum of the coefficients. -/
@[simp]
theorem val_add {X Y : ArrowQuiverCat k} (f g : X ⟶ Y) :
    Subtype.val (f + g) = Subtype.val f + Subtype.val g :=
  (rfl)

/-- A morphism from a later vertex to an earlier one is zero. -/
theorem val_eq_zero_of_lt {X Y : ArrowQuiverCat k} (f : X ⟶ Y) (h : Y.vertex < X.vertex) :
    f.val = 0 :=
  eq_zero_of_mem_homSubmodule h f.property

variable (k)

/-- The vertex `1`. -/
abbrev one : ArrowQuiverCat k := ⟨0⟩

/-- The vertex `2`. -/
abbrev two : ArrowQuiverCat k := ⟨1⟩

/-- The arrow `1 → 2`. -/
def arrow : one k ⟶ two k := ⟨1, mem_homSubmodule_of_le (i := 0) (j := 1) (by decide) 1⟩

/-- The arrow has coefficient `1`. -/
@[simp]
theorem val_arrow : Subtype.val (arrow k) = 1 :=
  (rfl)

/-- There are no nonzero morphisms from `2` to `1`. -/
instance : Subsingleton (two k ⟶ one k) :=
  ⟨fun f g ↦ Subtype.ext ((val_eq_zero_of_lt f (by decide : (0 : Fin 2) < 1)).trans
    (val_eq_zero_of_lt g (by decide : (0 : Fin 2) < 1)).symm)⟩

variable {k}

/-- The morphisms between two vertices `X ≤ Y` form the `k`-module `k`, by their coefficient. -/
noncomputable def homLinearEquiv {X Y : ArrowQuiverCat k} (h : X.vertex ≤ Y.vertex) :
    (X ⟶ Y) ≃ₗ[k] k :=
  (LinearEquiv.ofEq _ ⊤ (by simp [homSubmodule, not_lt.mpr h])).trans Submodule.topEquiv

@[simp]
theorem homLinearEquiv_apply {X Y : ArrowQuiverCat k} (h : X.vertex ≤ Y.vertex) (f : X ⟶ Y) :
    homLinearEquiv h f = f.val :=
  (rfl)

/-! ### Vertex reversal -/

theorem rev_mem_homSubmodule {i j : Fin 2} {x : k} (hx : x ∈ homSubmodule k i j) :
    x ∈ homSubmodule k j.rev i.rev := by
  by_cases h : j < i
  · rw [eq_zero_of_mem_homSubmodule h hx]
    exact zero_mem _
  · exact mem_homSubmodule_of_le (Fin.rev_le_rev.mpr (not_lt.mp h)) x

variable (k) in
/-- **The vertex reversal** `1 ↦ 2`, `2 ↦ 1`, keeping the coefficient of each morphism. It
identifies the quiver `1 → 2` with its opposite. -/
@[expose] def rev : ArrowQuiverCat k ⥤ (ArrowQuiverCat k)ᵒᵖ where
  obj X := op ⟨X.vertex.rev⟩
  map f := Quiver.Hom.op ⟨f.val, rev_mem_homSubmodule f.property⟩
  map_id _ := rfl
  map_comp f g := Quiver.Hom.unop_inj (Subtype.ext (mul_comm g.val f.val))

instance : (rev k).Additive where
  map_add := rfl

/-- The reversal acts on coefficients as the identity. -/
@[simp]
theorem val_unop_rev_map {X Y : ArrowQuiverCat k} (f : X ⟶ Y) :
    Subtype.val ((rev k).map f).unop = f.val :=
  (rfl)

/-- The reversal sends the arrow to the opposite of the arrow. -/
theorem rev_map_arrow : (rev k).map (arrow k) = (arrow k).op :=
  (rfl)

end ArrowQuiverCat

end TauCeti
