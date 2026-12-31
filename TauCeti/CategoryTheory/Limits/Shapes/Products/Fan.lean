/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Endomorphisms of a product, and splitting off one factor

Let `c` be a limit fan over a family `X i` of objects of a category, so that its point is a product
of the `X i`.

* `CategoryTheory.Limits.Fan.IsLimit.piEnd`: a family of endomorphisms of the factors acts on the
  product, through a monoid homomorphism `(∀ i, End (X i)) →* End c.pt`.
* `CategoryTheory.Limits.Fan.IsLimit.splitAt`: the product is the binary product of the factor
  `X i₀` and of a product of the other factors.

Both are stated for given limit fans, so that no products need to be chosen, or to exist, in the
category. If finite products exist, `CategoryTheory.Limits.Fan.IsLimit.induction_splitAt` proves
statements about products of finite families by splitting off one factor at a time.

For products in a category `Over B`, this describes the underlying objects:

* `CategoryTheory.Over.isPullback_proj_lift_left`: the object underlying a product is the fibre
  product over `B` of one factor and of a product of the others.
* `CategoryTheory.Over.isIso_hom_of_isLimit_fan_of_isEmpty`: the product of the empty family is `B`.
-/

public section

namespace CategoryTheory

namespace Limits.Fan.IsLimit

variable {C : Type*} [Category* C] {ι : Type*} {X : ι → C} {c : Fan X} (hc : IsLimit c)

/-- The action of a family of endomorphisms of the factors on a product, as a monoid
homomorphism. -/
def piEnd : (∀ i, End (X i)) →* End c.pt where
  toFun e := .of (lift hc fun i ↦ c.proj i ≫ (e i).asHom)
  map_one' := by
    ext : 1
    exact hom_ext hc _ _ fun i ↦ by simp
  map_mul' e e' := by
    ext : 1
    exact hom_ext hc _ _ fun i ↦ by simp

/-- The endomorphism of a product given by a family `e` lies over `e i` under the projection to the
factor `X i`. -/
@[reassoc (attr := simp)]
theorem piEnd_apply_asHom_proj (e : ∀ i, End (X i)) (i : ι) :
    (piEnd hc e).asHom ≫ c.proj i = c.proj i ≫ (e i).asHom :=
  fac hc _ i

/-- The action of endomorphisms of the factors on products is natural: a morphism of products lying
over morphisms `u j : X (s j) ⟶ Y j` which intertwine `e (s j)` and `e' j` intertwines the actions
of `e` and `e'`. -/
@[reassoc]
theorem piEnd_naturality {κ : Type*} {Y : κ → C} {d : Fan Y} (hd : IsLimit d) {v : c.pt ⟶ d.pt}
    (s : κ → ι) {u : ∀ j, X (s j) ⟶ Y j} (hv : ∀ j, v ≫ d.proj j = c.proj (s j) ≫ u j)
    {e : ∀ i, End (X i)} {e' : ∀ j, End (Y j)}
    (he : ∀ j, (e (s j)).asHom ≫ u j = u j ≫ (e' j).asHom) :
    (piEnd hc e).asHom ≫ v = v ≫ (piEnd hd e').asHom :=
  hom_ext hd _ _ fun j ↦ by
    rw [Category.assoc, Category.assoc, hv, piEnd_apply_asHom_proj, piEnd_apply_asHom_proj_assoc,
      he, reassoc_of% hv]

/-- **Splitting off a factor.** A product of a family `X i` is the binary product of the factor
`X i₀` and of a product of the factors `X i` with `i ≠ i₀`. -/
def splitAt [DecidableEq ι] (i₀ : ι) {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c') :
    IsLimit (BinaryFan.mk (c.proj i₀) (lift hc' fun i ↦ c.proj i)) :=
  BinaryFan.isLimitMk
    (fun s ↦ lift hc fun i ↦
      if h : i = i₀ then s.fst ≫ eqToHom (congrArg X h.symm) else s.snd ≫ c'.proj ⟨i, h⟩)
    (fun s ↦ by simp)
    (fun s ↦ hom_ext hc' _ _ fun i ↦ by simp [i.property])
    fun s m h₁ h₂ ↦ hom_ext hc _ _ fun i ↦ by
      by_cases h : i = i₀
      · subst h
        simp [h₁]
      · simp [h, ← h₂]

/-- **Induction on the number of factors.** In a category with finite products, a property of
products of finite families, given by limit fans, holds in general if it holds for the empty family
and if it passes from a product of the factors `X i` with `i ≠ i₀` to a product of all `X i`. -/
@[elab_as_elim]
theorem induction_splitAt.{w} [HasFiniteProducts C]
    {motive : ∀ {ι : Type w} {X : ι → C} {c : Fan X}, IsLimit c → Prop}
    (empty : ∀ {ι : Type w} [IsEmpty ι] {X : ι → C} {c : Fan X} (hc : IsLimit c), motive hc)
    (splitAt : ∀ {ι : Type w} [Finite ι] {X : ι → C} {c : Fan X} (hc : IsLimit c) (i₀ : ι)
      {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c'), motive hc' → motive hc)
    {ι : Type w} [Finite ι] {X : ι → C} {c : Fan X} (hc : IsLimit c) : motive hc := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    subst hn
    obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
    · exact empty hc
    · exact splitAt hc i₀ (productIsProduct _)
        (ih _ (Finite.card_subtype_lt (x := i₀) (by simp)) (productIsProduct _) rfl)

end Limits.Fan.IsLimit

namespace Over

open Limits

variable {C : Type*} [Category* C] {B : C} {ι : Type*} {X : ι → Over B} {c : Fan X}

/-- **Splitting off a factor of a product over `B`.** The object underlying a product of objects
`X i` over `B` is the fibre product over `B` of the factor `X i₀` and of a product `c'` of the other
factors. -/
theorem isPullback_proj_lift_left (hc : IsLimit c) (i₀ : ι)
    {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c') :
    IsPullback (c.proj i₀).left (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left (X i₀).hom
      c'.pt.hom := by
  classical exact isPullback_of_binaryFan_isLimit _ (Fan.IsLimit.splitAt hc i₀ hc')

/-- The product of the empty family of objects over `B` is `B`. -/
theorem isIso_hom_of_isLimit_fan_of_isEmpty [IsEmpty ι] (hc : IsLimit c) : IsIso c.pt.hom := by
  let e := (isLimitEquivIsTerminalOfIsEmpty _ c hc).uniqueUpToIso mkIdTerminal
  have he : e.hom.left = c.pt.hom := by simpa using Over.w e.hom
  exact he ▸ inferInstance

end Over

end CategoryTheory
