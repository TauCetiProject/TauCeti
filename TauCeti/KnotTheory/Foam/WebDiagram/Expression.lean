/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebDiagram.Basic
public import TauCeti.KnotTheory.Foam.WebExpr.Basic
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Interpreting raw web expressions as monoidal diagrams

`WebDiagram Λ s t` is the space of morphisms between the ordered signed boundary words
`s` and `t` in `WebDiagramCat Λ`. `WebExpr.toDiagram` interprets the existing raw syntax in
this presented category. Stacking becomes composition, and side-by-side placement becomes
tensor product with the canonical ordered-list comparison maps. In particular independent
events interchange after interpretation, although they remain different raw expressions.

The interpretation retains the cup, cap, merge and split generators, without imposing
linear skein relations. Composing it with `WebDiagramCat.lift` interprets raw webs in any
monoidal category with the prescribed oriented strand dualities and vertex maps.

The generator conventions are those of Goertz–Marino–Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1, Construction 4.6.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace WebDiagramCat

variable {Λ : Type u} [Add Λ]

/-- The ordered tensor product of the strands in a signed boundary word. -/
abbrev boundary (s : WebBoundary Λ) : WebDiagramCat Λ :=
  listTensor (fun x : Λ × Bool ↦ strand x.1 x.2) s

/-- Remove the terminal tensor unit from a singleton boundary. -/
abbrev singletonIso (a : Λ) (b : Bool) : boundary [(a, b)] ≅ strand a b :=
  ρ_ (strand a b)

/-- Remove the terminal tensor unit from a two-strand boundary. -/
abbrev pairIso (a : Λ) (b : Bool) (c : Λ) (d : Bool) :
    boundary [(a, b), (c, d)] ≅ strand a b ⊗ strand c d :=
  whiskerLeftIso (strand a b) (ρ_ (strand c d))

/-- Split the tensor product of a concatenated boundary word. -/
abbrev appendIso (s t : WebBoundary Λ) : boundary (s ++ t) ≅ boundary s ⊗ boundary t :=
  listTensorAppendIso (fun x : Λ × Bool ↦ strand x.1 x.2) s t

end WebDiagramCat

/-- Monoidal web diagrams between ordered signed boundary words. These are morphisms in the
presented category, with its canonical ordered tensor products as boundary objects. -/
abbrev WebDiagram (Λ : Type u) [Add Λ] (s t : WebBoundary Λ) : Type u :=
  WebDiagramCat.boundary s ⟶ WebDiagramCat.boundary t

namespace WebExpr

variable {Λ : Type u} [Add Λ] {s t r : WebBoundary Λ}

open WebDiagramCat

/-- Interpret raw web expressions in the ordinary monoidal presentation of their generators.
Boundary comparison maps are inserted only at tensor products and at generator ports. -/
def toDiagram : {s t : WebBoundary Λ} → WebExpr Λ s t → WebDiagram Λ s t
  | _, _, .id _ => 𝟙 _
  | _, _, .cup a b => WebDiagramCat.cup a b ≫ (pairIso a b a (!b)).inv
  | _, _, .cap a b => (pairIso a b a (!b)).hom ≫ WebDiagramCat.cap a b
  | _, _, .merge (a := a) (b := b) (c := c) h =>
    (pairIso a true b true).hom ≫ WebDiagramCat.merge h ≫ (singletonIso c true).inv
  | _, _, .split (a := a) (b := b) (c := c) h =>
    (singletonIso c true).hom ≫ WebDiagramCat.split h ≫ (pairIso a true b true).inv
  | _, _, .comp f g => toDiagram f ≫ toDiagram g
  | _, _, @tensor _ _ s t s' t' f g =>
    (appendIso s s').hom ≫ (toDiagram f ⊗ₘ toDiagram g) ≫ (appendIso t t').inv

/-- Straight strands are interpreted as the identity. -/
@[simp] theorem toDiagram_id (s : WebBoundary Λ) : (id s : WebExpr Λ s s).toDiagram = 𝟙 _ :=
  (rfl)

/-- Stacking is interpreted as composition, in the same order. -/
@[simp] theorem toDiagram_comp (f : WebExpr Λ s t) (g : WebExpr Λ t r) :
    (comp f g).toDiagram = f.toDiagram ≫ g.toDiagram := (rfl)

/-- Tensor is interpreted using the canonical comparison for concatenated words. -/
@[simp] theorem toDiagram_tensor {s' t'} (f : WebExpr Λ s t) (g : WebExpr Λ s' t') :
    (tensor f g).toDiagram =
      (appendIso s s').hom ≫ (f.toDiagram ⊗ₘ g.toDiagram) ≫ (appendIso t t').inv := (rfl)

/-- The cup retains its orientation and is transported only at its two output ports. -/
@[simp] theorem toDiagram_cup (a : Λ) (b : Bool) :
    (cup a b).toDiagram = WebDiagramCat.cup a b ≫ (pairIso a b a (!b)).inv := (rfl)

/-- The cap retains its orientation and is transported only at its two input ports. -/
@[simp] theorem toDiagram_cap (a : Λ) (b : Bool) :
    (cap a b).toDiagram = (pairIso a b a (!b)).hom ≫ WebDiagramCat.cap a b := (rfl)

/-- An upward merge is the prescribed coupon with the canonical port comparisons. -/
@[simp] theorem toDiagram_merge {a b c : Λ} (h : a + b = c) :
    (merge h).toDiagram = (pairIso a true b true).hom ≫ WebDiagramCat.merge h ≫
      (singletonIso c true).inv := (rfl)

/-- An upward split is the prescribed coupon with the canonical port comparisons. -/
@[simp] theorem toDiagram_split {a b c : Λ} (h : a + b = c) :
    (split h).toDiagram = (singletonIso c true).hom ≫ WebDiagramCat.split h ≫
      (pairIso a true b true).inv := (rfl)

/-- Changing boundary identifications is interpreted as the corresponding equality maps. -/
theorem toDiagram_cast {s' t' : WebBoundary Λ} (hs : s = s') (ht : t = t')
    (f : WebExpr Λ s t) :
    (f.cast hs ht).toDiagram = eqToHom (congrArg boundary hs.symm) ≫ f.toDiagram ≫
      eqToHom (congrArg boundary ht) := by
  subst hs ht
  simp

/-- Closing a cup by a cap gives the presented oriented circle. -/
@[simp] theorem toDiagram_circle (a : Λ) (b : Bool) :
    (circle a b).toDiagram = WebDiagramCat.circle a b := by
  simp [circle_def, WebDiagramCat.circle_def]

/-- Two independent composable events interchange in the ordinary monoidal presentation. -/
theorem toDiagram_tensor_comp_tensor {s₁ t₁ r₁ s₂ t₂ r₂ : WebBoundary Λ}
    (f₁ : WebExpr Λ s₁ t₁) (f₂ : WebExpr Λ s₂ t₂)
    (g₁ : WebExpr Λ t₁ r₁) (g₂ : WebExpr Λ t₂ r₂) :
    (comp (tensor f₁ f₂) (tensor g₁ g₂)).toDiagram =
      (tensor (comp f₁ g₁) (comp f₂ g₂)).toDiagram := by
  simp [Category.assoc]

end WebExpr

end TauCeti
