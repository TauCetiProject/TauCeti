/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# `Ext` restrictions along preorder functors

For a functor `Q : P ⥤ 𝒜` from a preorder `P` into an abelian category `𝒜` with `Ext` groups,
this file records functoriality and equality reflection for `Ext` precomposition along
`Q.map (homOfLE _)`.

## Main results

* `CategoryTheory.Functor.mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp`: composition of `Ext`
  restrictions along `Q.map (homOfLE _)`.
* `CategoryTheory.Functor.eq_of_mk₀_map_homOfLE_comp_eq`: restriction along `Q.map (homOfLE h.ge)`
  for `h : X = Y` is injective on `Ext`.
-/

public section

open CategoryTheory Abelian

universe t u v uP

namespace CategoryTheory.Functor

variable {P : Type uP} [Preorder P] {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasExt.{t} 𝒜] (Q : P ⥤ 𝒜)

/-- Composition of `Ext` restrictions along `Q.map (homOfLE _)` for a functor from a preorder. -/
theorem mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp {X Y Z : P} (h₁ : X ≤ Y) (h₂ : Y ≤ Z)
    {F : 𝒜} {n : ℕ} (z : Ext.{t} (Q.obj Z) F n) :
    (Ext.mk₀ (Q.map (homOfLE h₁))).comp ((Ext.mk₀ (Q.map (homOfLE h₂))).comp z (zero_add n))
      (zero_add n) = (Ext.mk₀ (Q.map (homOfLE (h₁.trans h₂)))).comp z (zero_add n) := by
  rw [Ext.mk₀_comp_mk₀_assoc, ← Q.map_comp, homOfLE_comp]

/-- If `X = Y` in a preorder, restriction along `Q.map (homOfLE h.ge)` is injective on `Ext`. -/
theorem eq_of_mk₀_map_homOfLE_comp_eq {X Y : P} (h : X = Y) {F : 𝒜} {n : ℕ}
    {z z' : Ext.{t} (Q.obj X) F n}
    (hz : (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z (zero_add n) =
      (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z' (zero_add n)) : z = z' := by
  subst h
  simpa [homOfLE_refl] using hz

end CategoryTheory.Functor
