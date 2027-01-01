/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# The tensor product of two coproducts

Let `c` be a coproduct of objects `X i` and `d` a coproduct of objects `Y j` in a monoidal category.
If tensoring with `d.pt` on the right preserves the coproduct of the `X i`, and tensoring with each
`X i` on the left preserves the coproduct of the `Y j`, then `c.pt ⊗ d.pt` is a coproduct of the
`X i ⊗ Y j` over all pairs `(i, j)`, with inclusions `c.inj i ⊗ₘ d.inj j`. The assumptions are on
these coproducts only, so they also hold in cases where tensoring preserves only some coproducts of
the given shape.

## Main definitions

* `CategoryTheory.Limits.Cofan.tensor`: the cofan `c.pt ⊗ d.pt` over the pairs.
* `CategoryTheory.Limits.Cofan.isColimitTensor`: it is a colimit cofan.

## Main results

* `CategoryTheory.Limits.Cofan.tensor_hom_ext` and `CategoryTheory.Limits.Cofan.tensor₃_hom_ext`:
  morphisms from a tensor product of two or three coproducts are determined by their restrictions to
  the tensor products of the summands.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Limits.Cofan

variable {C I J K : Type*} [Category* C] [MonoidalCategory C] {X : I → C} {Y : J → C} {Z : K → C}

/-- The tensor product of two cofans, as a cofan over the pairs of indices. -/
abbrev tensor (c : Cofan X) (d : Cofan Y) : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2 :=
  Cofan.mk (c.pt ⊗ d.pt) fun p ↦ c.inj p.1 ⊗ₘ d.inj p.2

variable {c : Cofan X} {d : Cofan Y} {e : Cofan Z}

/-- Morphisms from the tensor product of two coproducts are determined by their restrictions to the
tensor products of the summands, if tensoring preserves the two coproducts. -/
theorem tensor_hom_ext (hc : IsColimit c) (hd : IsColimit d)
    [PreservesColimit (Discrete.functor X) (tensorRight d.pt)]
    [∀ i, PreservesColimit (Discrete.functor Y) (tensorLeft (X i))] {W : C}
    {f g : c.pt ⊗ d.pt ⟶ W} (h : ∀ i j, (c.inj i ⊗ₘ d.inj j) ≫ f = (c.inj i ⊗ₘ d.inj j) ≫ g) :
    f = g :=
  hc.hom_ext_whiskerRight fun ⟨i⟩ ↦ hd.hom_ext_whiskerLeft (U := X i) fun ⟨j⟩ ↦ by
    -- The inclusions of the summands are by definition the components of the cofans.
    change X i ◁ d.inj j ≫ c.inj i ▷ d.pt ≫ f = X i ◁ d.inj j ≫ c.inj i ▷ d.pt ≫ g
    simpa only [tensorHom_def', Category.assoc] using h i j

/-- **The tensor product of two coproducts is the coproduct of the tensor products of the
summands**, if tensoring preserves the two coproducts. -/
noncomputable def isColimitTensor (hc : IsColimit c) (hd : IsColimit d)
    [PreservesColimit (Discrete.functor X) (tensorRight d.pt)]
    [∀ i, PreservesColimit (Discrete.functor Y) (tensorLeft (X i))] : IsColimit (c.tensor d) :=
  -- The morphisms `X i ⊗ d.pt ⟶ s.pt`, and the morphism `c.pt ⊗ d.pt ⟶ s.pt` that they define.
  let φ (s : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2) (i : I) : X i ⊗ d.pt ⟶ s.pt :=
    (isColimitOfPreserves (tensorLeft (X i)) hd).desc
      ⟨s.pt, Discrete.natTrans fun j ↦ s.inj (i, j.as)⟩
  let ψ (s : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2) : c.pt ⊗ d.pt ⟶ s.pt :=
    (isColimitOfPreserves (tensorRight d.pt) hc).desc ⟨s.pt, Discrete.natTrans fun i ↦ φ s i.as⟩
  have hφ (s : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2) (i : I) (j : J) :
      X i ◁ d.inj j ≫ φ s i = s.inj (i, j) :=
    (isColimitOfPreserves (tensorLeft (X i)) hd).fac _ ⟨j⟩
  have hψ (s : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2) (i : I) : c.inj i ▷ d.pt ≫ ψ s = φ s i :=
    (isColimitOfPreserves (tensorRight d.pt) hc).fac _ ⟨i⟩
  have hfac (s : Cofan fun p : I × J ↦ X p.1 ⊗ Y p.2) (i : I) (j : J) :
      (c.inj i ⊗ₘ d.inj j) ≫ ψ s = s.inj (i, j) := by
    rw [tensorHom_def', Category.assoc, hψ, hφ]
  Cofan.IsColimit.mk _ ψ (fun s p ↦ hfac s p.1 p.2) fun s _ hm ↦
    tensor_hom_ext hc hd fun i j ↦ (hm (i, j)).trans (hfac s i j).symm

/-- Morphisms from the tensor product of three coproducts are determined by their restrictions to
the tensor products of the summands, if tensoring preserves the coproducts. -/
theorem tensor₃_hom_ext (hc : IsColimit c) (hd : IsColimit d) (he : IsColimit e)
    [PreservesColimit (Discrete.functor Z) (tensorLeft (c.pt ⊗ d.pt))]
    [∀ k, PreservesColimit (Discrete.functor X) (tensorRight d.pt ⋙ tensorRight (Z k))]
    [∀ i k, PreservesColimit (Discrete.functor Y) (tensorLeft (X i) ⋙ tensorRight (Z k))] {W : C}
    {f g : (c.pt ⊗ d.pt) ⊗ e.pt ⟶ W}
    (h : ∀ i j k, ((c.inj i ⊗ₘ d.inj j) ⊗ₘ e.inj k) ≫ f =
      ((c.inj i ⊗ₘ d.inj j) ⊗ₘ e.inj k) ≫ g) : f = g := by
  refine he.hom_ext_whiskerLeft fun ⟨k⟩ ↦
    (isColimitOfPreserves (tensorRight d.pt ⋙ tensorRight (Z k)) hc).hom_ext fun ⟨i⟩ ↦
      (isColimitOfPreserves (tensorLeft (X i) ⋙ tensorRight (Z k)) hd).hom_ext fun ⟨j⟩ ↦ ?_
  -- The components of the image of a cocone are the images of its components.
  change (X i ◁ d.inj j) ▷ Z k ≫ (c.inj i ▷ d.pt) ▷ Z k ≫ (c.pt ⊗ d.pt) ◁ e.inj k ≫ f =
    (X i ◁ d.inj j) ▷ Z k ≫ (c.inj i ▷ d.pt) ▷ Z k ≫ (c.pt ⊗ d.pt) ◁ e.inj k ≫ g
  have h' := h i j k
  rwa [tensorHom_def, tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc] at h'

end CategoryTheory.Limits.Cofan
