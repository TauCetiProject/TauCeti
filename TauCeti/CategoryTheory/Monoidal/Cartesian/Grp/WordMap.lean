/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Word maps between powers of a group object

Let `H` be a group object of a cartesian monoidal category. A family `w : J → FreeGroup I` of words
gives a morphism `TauCeti.GrpObj.wordMap H w : Hᴵ ⟶ Hᴶ`. On generalized points it sends a
tuple `t` to the values of the words `w j` at `t` (`TauCeti.GrpObj.lift_comp_wordMap`). The
morphisms that forget, repeat or multiply entries of a tuple are of this form. The family of the
generators gives the identity
(`TauCeti.GrpObj.wordMap_of`), and a composite of word maps is the word map of the substituted words
(`TauCeti.GrpObj.wordMap_comp`).

If a monoid object acts on `H` by group automorphisms, then the word maps are equivariant for the
action in each factor (`TauCeti.GrpObj.isModHom_wordMap`).

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. **31** (2018), §11.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.GrpObj

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {H : C} [GrpObj H]

/-- The value of a word at generalized points commutes with a change of the test object. -/
theorem comp_freeGroup_lift {T T' : C} (f : T' ⟶ T) {I : Type w} (t : I → (T ⟶ H))
    (v : FreeGroup I) : f ≫ FreeGroup.lift t v = FreeGroup.lift (fun i ↦ f ≫ t i) v := by
  let φ : (T ⟶ H) →* (T' ⟶ H) := .mk' (f ≫ ·) fun a b ↦ MonObj.comp_mul _ _ _
  exact FreeGroup.hom_map_lift φ t v

variable {I J : Type w} [HasProduct fun _ : I ↦ H] [HasProduct fun _ : J ↦ H]

variable (H) in
/-- The morphism `Hᴵ ⟶ Hᴶ` whose entry `j` is the word `w j` in the coordinates of `Hᴵ`. -/
noncomputable def wordMap (w : J → FreeGroup I) : (∏ᶜ fun _ : I ↦ H) ⟶ ∏ᶜ fun _ : J ↦ H :=
  Pi.lift fun j ↦ FreeGroup.lift (Pi.π _) (w j)

/-- The entries of a word map are the words in the coordinates. -/
@[reassoc (attr := simp)]
theorem wordMap_π (w : J → FreeGroup I) (j : J) :
    wordMap H w ≫ Pi.π _ j = FreeGroup.lift (Pi.π fun _ : I ↦ H) (w j) :=
  Pi.lift_comp_π _ _

/-- A word map sends the tuple `t` to the tuple of the values of the words at `t`. -/
theorem lift_comp_wordMap (w : J → FreeGroup I) {T : C} (t : I → (T ⟶ H)) :
    Pi.lift t ≫ wordMap H w = Pi.lift fun j ↦ FreeGroup.lift t (w j) := by
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [Category.assoc, wordMap_π, Pi.lift_comp_π, comp_freeGroup_lift]
  simp only [Pi.lift_comp_π]

variable (H) in
/-- The word map of the generators is the identity. -/
@[simp]
theorem wordMap_of : wordMap H (FreeGroup.of : I → FreeGroup I) = 𝟙 _ :=
  Pi.hom_ext _ _ fun j ↦ by simp

/-- A composite of word maps substitutes the words `v` in the words `w`. -/
@[reassoc (attr := simp)]
theorem wordMap_comp {K : Type w} [HasProduct fun _ : K ↦ H] (v : J → FreeGroup I)
    (w : K → FreeGroup J) :
    wordMap H v ≫ wordMap H w = wordMap H fun l ↦ FreeGroup.lift v (w l) := by
  refine Pi.hom_ext _ _ fun l ↦ ?_
  rw [Category.assoc, wordMap_π, wordMap_π, comp_freeGroup_lift, FreeGroup.hom_map_lift]
  simp only [wordMap_π, Function.comp_def]

/-- If `G` acts on `H` by group automorphisms, then the word maps are equivariant. -/
theorem isModHom_wordMap {G : C} [MonObj G] [ModObj G H]
    (hG : ∀ (T : C) (g : T ⟶ G) (a b : T ⟶ H), g • (a * b) = g • a * g • b)
    (w : J → FreeGroup I) :
    letI := ModObj.pi (M := G) fun _ : I ↦ H
    letI := ModObj.pi (M := G) fun _ : J ↦ H
    IsModHom G (wordMap H w) := by
  let _ := ModObj.pi (M := G) fun _ : I ↦ H
  let _ := ModObj.pi (M := G) fun _ : J ↦ H
  have hI := ModObj.isModHom_pi_π (M := G) fun _ : I ↦ H
  have hJ := ModObj.isModHom_pi_π (M := G) fun _ : J ↦ H
  refine (isModHom_iff_map_smul _).mpr fun T g x ↦ Pi.hom_ext _ _ fun j ↦ ?_
  let φ : (T ⟶ H) →* (T ⟶ H) := .mk' (g • ·) (hG T g)
  rw [IsModHom.map_smul (Pi.π _ j), Category.assoc, Category.assoc, wordMap_π,
    comp_freeGroup_lift, comp_freeGroup_lift]
  simp only [IsModHom.map_smul]
  exact (FreeGroup.hom_map_lift φ (fun i ↦ x ≫ Pi.π _ i) (w j)).symm

end TauCeti.GrpObj
