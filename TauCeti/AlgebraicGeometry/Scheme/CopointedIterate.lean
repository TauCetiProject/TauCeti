/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.CopointedIterate
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Iterating a construction on schemes locally of finite type over a base

Let `F` be a construction on schemes locally of finite type over a scheme `S`, not assumed
functorial, with a morphism `ε Y : F Y ⟶ Y` over `S` for every `Y`. The Nash blowup and the
normalized Nash blowup in a given dimension are of this kind. For a scheme `X` locally of finite
type over `S` this file constructs the iterates `X⁽⁰⁾ = X` and `X⁽ⁱ⁺¹⁾ = F X⁽ⁱ⁾` as schemes over
`S`, with their maps to `X`, and the predicate that some iterate is smooth over `S`. It specializes
the iteration in a category of `TauCeti.CategoryTheory.CopointedIterate`.

The construction `F` acts on the category of schemes locally of finite type over `S`, the full
subcategory of `Over S` on the objects whose structure morphism is locally of finite type.

## Main definitions

* `TauCeti.AlgebraicGeometry.schemeIterate F X i`: the `i`-th iterate `X⁽ⁱ⁾`, a scheme locally of
  finite type over `S`.
* `TauCeti.AlgebraicGeometry.schemeIterateHom ε X i`: the map `X⁽ⁱ⁾ ⟶ X`, a morphism over `S`.
* `TauCeti.AlgebraicGeometry.schemeIterateAddIso F X i j`: the `j`-th iterate of `X⁽ⁱ⁾` is `X⁽ⁱ⁺ʲ⁾`.
* `TauCeti.AlgebraicGeometry.IterationResolves F X`: some iterate is smooth over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.schemeIterateHom_mem`: a multiplicative property of morphisms holds for
  the maps `X⁽ⁱ⁾ ⟶ X` if it holds for each step `X⁽ⁱ⁺¹⁾ ⟶ X⁽ⁱ⁾`.
* `TauCeti.AlgebraicGeometry.isProper_schemeIterateHom`: if the maps `ε Y` are proper, so are the
  maps `X⁽ⁱ⁾ ⟶ X`.
* `TauCeti.AlgebraicGeometry.isIso_schemeIterateHom`: if `ε Y` is an isomorphism for `Y` smooth of
  relative dimension `d`, the iterates of such a scheme are all isomorphic to it.
* `TauCeti.AlgebraicGeometry.iterationResolves_schemeIterate_iff`: if `F` preserves smoothness, the
  iteration resolves `X` if and only if it resolves any given iterate of `X`.
* `TauCeti.AlgebraicGeometry.exists_iso_schemeIterate`: the iteration is stationary once it reaches
  a scheme smooth of relative dimension `d`, if `ε Y` is an isomorphism for all such `Y`.

## Implementation notes

`X⁽ⁱ⁺¹⁾` is `F X⁽ⁱ⁾` by definition, and so is its structure morphism to `S`. The structure morphism
is an instance depending on the scheme, so one cannot rewrite with an equation between schemes.
Instead a statement on `F X⁽ⁱ⁾` is applied directly to `schemeIterate F X (i + 1)`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Obj

variable {S : Scheme.{u}}
  (F : (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory →
    (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory)
  (X : Scheme.{u}) [X.Over S] [hft : LocallyOfFiniteType (X ↘ S)]

/-- The `i`-th iterate `X⁽ⁱ⁾` of a scheme `X` locally of finite type over `S` under a construction
`F` on such schemes: `X⁽⁰⁾ = X` and `X⁽ⁱ⁺¹⁾ = F X⁽ⁱ⁾`. -/
@[expose]
def schemeIterate (i : ℕ) : Scheme.{u} :=
  (iterateObj F ⟨.mk (X ↘ S), hft⟩ i).obj.left

/-- The iterates of a scheme over `S` are schemes over `S`. -/
instance overSchemeIterate (i : ℕ) : (schemeIterate F X i).Over S :=
  ⟨(iterateObj F ⟨.mk (X ↘ S), hft⟩ i).obj.hom⟩

/-- The iterates are locally of finite type over the base. -/
instance locallyOfFiniteType_schemeIterate (i : ℕ) :
    LocallyOfFiniteType (schemeIterate F X i ↘ S) :=
  (iterateObj F ⟨.mk (X ↘ S), hft⟩ i).property

@[simp]
theorem schemeIterate_zero : schemeIterate F X 0 = X :=
  rfl

/-- The `(i + 1)`-th iterate is `F` applied to the `i`-th. -/
theorem schemeIterate_succ (i : ℕ) :
    schemeIterate F X (i + 1) =
      (F ⟨.mk (schemeIterate F X i ↘ S), locallyOfFiniteType_schemeIterate F X i⟩).obj.left :=
  rfl

/-- The `j`-th iterate of the `i`-th iterate of `X` is the `(i + j)`-th iterate of `X`. -/
def schemeIterateAddIso (i j : ℕ) :
    schemeIterate F (schemeIterate F X i) j ≅ schemeIterate F X (i + j) :=
  (ObjectProperty.ι _ ⋙ Over.forget _).mapIso (iterateAddIso F ⟨.mk (X ↘ S), hft⟩ i j)

/-- The identification of the `j`-th iterate of `X⁽ⁱ⁾` with `X⁽ⁱ⁺ʲ⁾` is a morphism over the base. -/
instance isOver_schemeIterateAddIso_hom (i j : ℕ) : (schemeIterateAddIso F X i j).hom.IsOver S :=
  ⟨Over.w (iterateAddIso F ⟨.mk (X ↘ S), hft⟩ i j).hom.hom⟩

/-- The iteration of `F` **resolves** `X` if some iterate of `X` is smooth over the base. -/
def IterationResolves : Prop :=
  ∃ i, Smooth (schemeIterate F X i ↘ S)

/-- The iteration of `F` resolves `X` exactly when some iterate is smooth over the base. -/
theorem iterationResolves_iff :
    IterationResolves F X ↔ ∃ i, Smooth (schemeIterate F X i ↘ S) :=
  Iff.rfl

/-- The iteration of `F` resolves a smooth scheme, already at the start. -/
theorem iterationResolves_of_smooth [h : Smooth (X ↘ S)] : IterationResolves F X :=
  ⟨0, h⟩

/-- If `F` preserves smoothness and the `i`-th iterate is smooth, so is every later iterate. -/
theorem smooth_schemeIterate_of_le (hF : ∀ Y, Smooth Y.obj.hom → Smooth (F Y).obj.hom) {i j : ℕ}
    (hij : i ≤ j) [h : Smooth (schemeIterate F X i ↘ S)] : Smooth (schemeIterate F X j ↘ S) := by
  induction hij with
  | refl => exact h
  | @step j _ ih => exact hF (iterateObj F ⟨.mk (X ↘ S), hft⟩ j) ih

/-- If `F` preserves smoothness, its iteration resolves `X` if and only if it resolves the `i`-th
iterate of `X`. -/
theorem iterationResolves_schemeIterate_iff (hF : ∀ Y, Smooth Y.obj.hom → Smooth (F Y).obj.hom)
    (i : ℕ) : IterationResolves F (schemeIterate F X i) ↔ IterationResolves F X := by
  have key (j : ℕ) : Smooth (schemeIterate F (schemeIterate F X i) j ↘ S) ↔
      Smooth (schemeIterate F X (i + j) ↘ S) := by
    rw [← HomIsOver.comp_over (f := (schemeIterateAddIso F X i j).hom) (S := S),
      MorphismProperty.cancel_left_of_respectsIso @Smooth]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨i + j, (key j).mp hj⟩, fun ⟨j, _⟩ ↦ ⟨j, (key j).mpr ?_⟩⟩
  exact smooth_schemeIterate_of_le F X hF (Nat.le_add_left j i)

/-- If `F` turns smooth schemes into schemes smooth of relative dimension `d`, its iteration
resolves `X` exactly when some iterate is smooth of relative dimension `d`. -/
theorem iterationResolves_iff_exists_smoothOfRelativeDimension {d : ℕ}
    (hF : ∀ Y, Smooth Y.obj.hom → SmoothOfRelativeDimension d (F Y).obj.hom) :
    IterationResolves F X ↔ ∃ i, SmoothOfRelativeDimension d (schemeIterate F X i ↘ S) :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, hF (iterateObj F ⟨.mk (X ↘ S), hft⟩ i) hi⟩,
    fun ⟨i, _⟩ ↦ ⟨i, SmoothOfRelativeDimension.smooth d _⟩⟩

end Obj

section Hom

variable {S : Scheme.{u}}
  {F : (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory →
    (MorphismProperty.overObj @LocallyOfFiniteType (X := S)).FullSubcategory}
  (ε : ∀ Y, F Y ⟶ Y) (X : Scheme.{u}) [X.Over S] [hft : LocallyOfFiniteType (X ↘ S)]

/-- The composite map `X⁽ⁱ⁾ ⟶ X⁽ⁱ⁻¹⁾ ⟶ ⋯ ⟶ X` from the `i`-th iterate to `X`. -/
def schemeIterateHom (i : ℕ) : schemeIterate F X i ⟶ X :=
  (iterateHom ε ⟨.mk (X ↘ S), hft⟩ i).hom.left

/-- The map from an iterate to `X` is a morphism over the base. -/
instance isOver_schemeIterateHom (i : ℕ) : (schemeIterateHom ε X i).IsOver S :=
  ⟨Over.w (iterateHom ε ⟨.mk (X ↘ S), hft⟩ i).hom⟩

@[simp]
theorem schemeIterateHom_zero : schemeIterateHom ε X 0 = 𝟙 X :=
  congrArg (·.hom.left) (iterateHom_zero ε ⟨.mk (X ↘ S), hft⟩)

/-- The map from the `(i + 1)`-th iterate to `X` is the map `ε` of the `i`-th iterate followed by
the map from the `i`-th iterate. -/
theorem schemeIterateHom_succ (i : ℕ) :
    schemeIterateHom ε X (i + 1) =
      (ε ⟨.mk (schemeIterate F X i ↘ S), locallyOfFiniteType_schemeIterate F X i⟩).hom.left ≫
        schemeIterateHom ε X i :=
  congrArg (·.hom.left) (iterateHom_succ ε ⟨.mk (X ↘ S), hft⟩ i)

/-- The identification of the `j`-th iterate of `X⁽ⁱ⁾` with `X⁽ⁱ⁺ʲ⁾` is compatible with the maps to
`X`. -/
@[reassoc (attr := simp)]
theorem schemeIterateAddIso_hom_schemeIterateHom (i j : ℕ) :
    (schemeIterateAddIso F X i j).hom ≫ schemeIterateHom ε X (i + j) =
      schemeIterateHom ε (schemeIterate F X i) j ≫ schemeIterateHom ε X i :=
  congrArg (·.hom.left) (iterateAddIso_hom_iterateHom ε ⟨.mk (X ↘ S), hft⟩ i j)

/-- A property of morphisms of schemes that contains the identities and is stable under composition
holds for the map from every iterate to `X` if it holds for each step `X⁽ⁱ⁺¹⁾ ⟶ X⁽ⁱ⁾`. For that step
one may assume that the property holds for `X⁽ⁱ⁾ ⟶ X`. -/
theorem schemeIterateHom_mem (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    (h : ∀ i, P (schemeIterateHom ε X i) →
      P (ε ⟨.mk (schemeIterate F X i ↘ S), locallyOfFiniteType_schemeIterate F X i⟩).hom.left)
    (i : ℕ) : P (schemeIterateHom ε X i) :=
  iterateHom_mem ε (P.inverseImage (ObjectProperty.ι _ ⋙ Over.forget S)) ⟨.mk (X ↘ S), hft⟩ h i

/-- If the maps `ε Y` are proper, so is the map from every iterate to `X`. -/
instance isProper_schemeIterateHom [hε : ∀ Y, IsProper (ε Y).hom.left] (i : ℕ) :
    IsProper (schemeIterateHom ε X i) :=
  schemeIterateHom_mem ε X @IsProper (fun _ _ ↦ hε _) i

/-- If the maps `ε Y` are proper, the iterates of a scheme quasi-compact over the base are
quasi-compact over the base. -/
theorem quasiCompact_schemeIterate [∀ Y, IsProper (ε Y).hom.left] [QuasiCompact (X ↘ S)] (i : ℕ) :
    QuasiCompact (schemeIterate F X i ↘ S) := by
  rw [← HomIsOver.comp_over (f := schemeIterateHom ε X i) (S := S)]
  infer_instance

/-- If the maps `ε Y` are proper, the iterates of a scheme separated over the base are separated
over the base. -/
theorem isSeparated_schemeIterate [∀ Y, IsProper (ε Y).hom.left] [IsSeparated (X ↘ S)] (i : ℕ) :
    IsSeparated (schemeIterate F X i ↘ S) := by
  rw [← HomIsOver.comp_over (f := schemeIterateHom ε X i) (S := S)]
  infer_instance

include ε in
/-- If an iterate is empty, so is every later iterate. -/
theorem isEmpty_schemeIterate_of_le {i j : ℕ} (hij : i ≤ j) [h : IsEmpty (schemeIterate F X i)] :
    IsEmpty (schemeIterate F X j) := by
  induction hij with
  | refl => exact h
  | @step j _ ih =>
    have : IsEmpty (iterateObj F ⟨.mk (X ↘ S), hft⟩ j).obj.left := ih
    exact Function.isEmpty (ε (iterateObj F ⟨.mk (X ↘ S), hft⟩ j)).hom.left

section Smooth

variable {ε} {d : ℕ}
  (hε : ∀ Y, SmoothOfRelativeDimension d Y.obj.hom → IsIso (ε Y).hom.left)

include hε

/-- If `ε Y` is an isomorphism for every `Y` smooth of relative dimension `d` and `X` is smooth of
relative dimension `d`, every iterate of `X` maps isomorphically to `X`. -/
theorem isIso_schemeIterateHom [SmoothOfRelativeDimension d (X ↘ S)] (i : ℕ) :
    IsIso (schemeIterateHom ε X i) := by
  refine schemeIterateHom_mem ε X (MorphismProperty.isomorphisms Scheme) (fun i hi ↦ ?_) i
  have : IsIso (schemeIterateHom ε X i) := hi
  have : SmoothOfRelativeDimension d (schemeIterate F X i ↘ S) := by
    rwa [← HomIsOver.comp_over (f := schemeIterateHom ε X i) (S := S),
      MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
  exact hε ⟨.mk (schemeIterate F X i ↘ S), _⟩ this

/-- **The iteration is stationary once it reaches a scheme smooth of relative dimension `d`**, if
`ε Y` is an isomorphism for every such `Y`: every later iterate is isomorphic to it over `X`. -/
theorem exists_iso_schemeIterate {i j : ℕ} (hij : i ≤ j)
    [SmoothOfRelativeDimension d (schemeIterate F X i ↘ S)] :
    ∃ e : schemeIterate F X j ≅ schemeIterate F X i,
      e.hom ≫ schemeIterateHom ε X i = schemeIterateHom ε X j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := isIso_schemeIterateHom (schemeIterate F X i) hε j
  refine ⟨(schemeIterateAddIso F X i j).symm ≪≫ asIso (schemeIterateHom ε _ j), ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.inv_comp_eq,
    schemeIterateAddIso_hom_schemeIterateHom]

end Smooth

end Hom

end

end TauCeti.AlgebraicGeometry
