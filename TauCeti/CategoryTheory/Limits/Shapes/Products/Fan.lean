/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Algebra.BigOperators.Pi

/-!
# Endomorphisms of a product, and splitting off one factor

Let `c` be a limit fan over a family `X i` of objects of a category, so that its point is a product
of the `X i`.

* `CategoryTheory.Limits.Fan.IsLimit.piEnd`: a family of endomorphisms of the factors acts on the
  product, through a monoid homomorphism `(∀ i, End (X i)) →* End c.pt`.
* `CategoryTheory.Limits.Fan.IsLimit.splitAt`: the product is the binary product of the factor
  `X i₀` and of a product of the other factors.

Both are stated for given limit fans, so that no products need to be chosen, or to exist, in the
category.

A family of commuting endomorphisms, such as those coming from one endomorphism of each factor, is
an action of the monoid of tuples of natural numbers. By
`CategoryTheory.End.asHom_comp_eq_comp_asHom_of_mulSingle`, a morphism commutes with two such
actions if it commutes with the endomorphisms of the family.
-/

public section

namespace CategoryTheory

/-- A morphism which commutes with the generators of two actions of the monoid of tuples of natural
numbers, for tuples indexed by a finite type, commutes with the actions of all tuples. -/
theorem End.asHom_comp_eq_comp_asHom_of_mulSingle {C : Type*} [Category* C] {ι : Type*} [Finite ι]
    [DecidableEq ι] {S T : C} (A : (ι → Multiplicative ℕ) →* End S)
    (B : (ι → Multiplicative ℕ) →* End T) (v : S ⟶ T)
    (h : ∀ i, (A (Pi.mulSingle i (.ofAdd 1))).asHom ≫ v =
      v ≫ (B (Pi.mulSingle i (.ofAdd 1))).asHom) (n : ι → Multiplicative ℕ) :
    (A n).asHom ≫ v = v ≫ (B n).asHom := by
  induction n using Pi.mulSingle_induction with
  | one => simp
  | mul m n hm hn => simp only [map_mul, End.mul_asHom, Category.assoc, hm, reassoc_of% hn]
  | mulSingle i m =>
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [ofAdd_add, Pi.mulSingle_mul, map_mul, End.mul_asHom, Category.assoc, ih,
        reassoc_of% h]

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

end Limits.Fan.IsLimit

end CategoryTheory
