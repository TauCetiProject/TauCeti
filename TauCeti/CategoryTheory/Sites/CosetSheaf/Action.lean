/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Monoidal
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic

/-!
# The left action of a group presheaf on its coset sheaves

Let `i : N ⟶ G` be a morphism of presheaves of groups on a site `(C, J)`. Left multiplication of
`G` on itself descends to an action morphism of presheaves

```text
G × G/N ⟶ G/N,    (x, gN) ↦ xgN,
```

where `G/N` is the coset sheaf `TauCeti.CategoryTheory.cosetSheaf J i`. On the presheaf of left
cosets this is the usual action of `G(X)` on `G(X)/N(X)`. Sheafification inverts
`G × (cosets) ⟶ G × G/N`, so the action on cosets extends uniquely to `G/N`. The sections of `G/N`
over `X` become a `G(X)`-set, naturally in `X`.

That sheafification is compatible with products is the hypothesis that the class `J.W` is
monoidal. Mathlib has it, for instance, when presheaves of types on `C` have internal homs.

## Main declarations

* `TauCeti.CategoryTheory.cosetPresheaf.action`: the action morphism on the coset presheaf.
* `TauCeti.CategoryTheory.cosetSheaf.action`: the action morphism on the coset sheaf.
* `TauCeti.CategoryTheory.cosetSheaf.instMulAction`: the action of `G(X)` on the sections of `G/N`
  over `X`, with `x • gN = xgN` (`cosetSheaf.smul_π_app`).
* `TauCeti.CategoryTheory.cosetSheaf.tensor_hom_ext`,
  `TauCeti.CategoryTheory.cosetSheaf.eq_of_natural`:
  two maps, or two natural families of operations, on `P × G/N` with values in a sheaf agree if they
  agree on the classes of sections of `G`.
* `TauCeti.CategoryTheory.cosetSheaf.map_smul`: the action is natural in `X`.
* `TauCeti.CategoryTheory.cosetSheaf.map_app_smul`: induced maps of coset sheaves are equivariant.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.CategoryTheory

universe w' w v u

noncomputable section

section Presheaf

variable {D : Type u} [Category.{v} D] {N G : D ⥤ GrpCat.{w}} (i : N ⟶ G)

/-- Left multiplication on the presheaf of left cosets, as a morphism of presheaves. -/
def cosetPresheaf.action :
    ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⊗ cosetPresheaf.{w'} i ⟶ cosetPresheaf i where
  app X := ↾fun p ↦ HSMul.hSMul (α := G.obj X) p.1.down p.2
  naturality {X Y} f := by
    ext ⟨⟨x⟩, q⟩
    exact (cosetPresheaf.map_smul i f x q).symm

/-- The components of the action morphism on cosets are the scalar actions. -/
@[simp]
theorem cosetPresheaf.action_app (X : D) (x : G.obj X) (q : (cosetPresheaf.{w'} i).obj X) :
    dsimp% (cosetPresheaf.action i).app X (ULift.up x, q) = x • q :=
  (rfl)

end Presheaf

namespace cosetSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {N G : Cᵒᵖ ⥤ GrpCat.{w}} (i : N ⟶ G) [HasWeakSheafify J (Type (max w w'))]
  [(J.W (A := Type (max w w'))).IsMonoidal]

/-- Taking the product with a presheaf preserves the sheafification of the coset presheaf. -/
theorem W_whiskerLeft_toSheafify (P : Cᵒᵖ ⥤ Type (max w w')) :
    J.W (P ◁ toSheafify J (cosetPresheaf.{w'} i)) :=
  MorphismProperty.IsMonoidal.whiskerLeft P _ (J.W_toSheafify _)

/-- Two maps from `P × G/N` to a sheaf are equal as soon as they agree on the classes of sections
of `G`. -/
theorem tensor_hom_ext {P : Cᵒᵖ ⥤ Type (max w w')} {F : Sheaf J (Type (max w w'))}
    {f f' : P ⊗ (cosetSheaf.{w'} J i).obj ⟶ F.obj}
    (h : ∀ (X : Cᵒᵖ) (p : P.obj X) (g : G.obj X),
      f.app X (p, (π J i).app X (ULift.up g)) = f'.app X (p, (π J i).app X (ULift.up g))) :
    f = f' := by
  refine ((W_whiskerLeft_toSheafify J i P).homEquiv _ F.property).injective ?_
  ext X ⟨p, q⟩
  induction q using cosetPresheaf.induction_on i with
  | h g =>
    have := h X p g
    rw [π_app_up] at this
    exact this

/-- Elementwise form of `tensor_hom_ext`: two natural families of operations of `P` on the
sections of the coset sheaf agree as soon as they agree on the classes of sections of `G`. -/
theorem eq_of_natural (P : Cᵒᵖ ⥤ Type (max w w')) (F : Sheaf J (Type (max w w')))
    (a b : ∀ X, P.obj X → (cosetSheaf.{w'} J i).obj.obj X → F.obj.obj X)
    (ha : ∀ ⦃X Y⦄ (f : X ⟶ Y) (p : P.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X),
      F.obj.map f (a X p z) = a Y (P.map f p) ((cosetSheaf J i).obj.map f z))
    (hb : ∀ ⦃X Y⦄ (f : X ⟶ Y) (p : P.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X),
      F.obj.map f (b X p z) = b Y (P.map f p) ((cosetSheaf J i).obj.map f z))
    (h : ∀ X (p : P.obj X) (g : G.obj X),
      a X p ((π J i).app X (ULift.up g)) = b X p ((π J i).app X (ULift.up g)))
    {X : Cᵒᵖ} (p : P.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X) : a X p z = b X p z := by
  let α : P ⊗ (cosetSheaf.{w'} J i).obj ⟶ F.obj :=
    { app Y := ↾fun q ↦ a Y q.1 q.2
      naturality _ _ f := by ext ⟨p, z⟩; exact (ha f p z).symm }
  let β : P ⊗ (cosetSheaf.{w'} J i).obj ⟶ F.obj :=
    { app Y := ↾fun q ↦ b Y q.1 q.2
      naturality _ _ f := by ext ⟨p, z⟩; exact (hb f p z).symm }
  have hαβ : α = β := tensor_hom_ext J i h
  exact congrArg (fun t ↦ t.app X (p, z)) hαβ

/-- The left action `G × G/N ⟶ G/N` on the coset sheaf. It is the unique extension of left
multiplication on cosets, `(x, gN) ↦ xgN`, along the sheafification of the coset presheaf. -/
def action :
    ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⊗ (cosetSheaf.{w'} J i).obj ⟶
      (cosetSheaf J i).obj :=
  ((W_whiskerLeft_toSheafify J i _).homEquiv _ (cosetSheaf J i).property).symm
    (cosetPresheaf.action i ≫ toSheafify J (cosetPresheaf i))

/-- The passage from cosets to the coset sheaf is equivariant. -/
@[reassoc]
theorem whiskerLeft_toSheafify_comp_action :
    ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ◁ toSheafify J (cosetPresheaf.{w'} i) ≫
        action J i =
      cosetPresheaf.action i ≫ toSheafify J (cosetPresheaf i) :=
  ((W_whiskerLeft_toSheafify J i _).homEquiv _ (cosetSheaf J i).property).apply_symm_apply _

/-- The action of a section of `G` on the sections of the coset sheaf. -/
instance instSMul (X : Cᵒᵖ) : SMul (G.obj X) ((cosetSheaf.{w'} J i).obj.obj X) where
  smul x z := (action J i).app X (ULift.up x, z)

/-- The components of the action morphism are the scalar actions on sections. -/
@[simp]
theorem action_app (X : Cᵒᵖ) (x : G.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X) :
    dsimp% (action J i).app X (ULift.up x, z) = x • z :=
  (rfl)

/-- **The action on cosets.** A section `x` of `G` sends the class of `g` to the class of `xg`. -/
@[simp]
theorem smul_π_app (X : Cᵒᵖ) (x g : G.obj X) :
    dsimp% x • (π.{w'} J i).app X (ULift.up g) = (π J i).app X (ULift.up (x * g)) := by
  rw [π_app_up, π_app_up, ← cosetPresheaf.smul_mk]
  exact congrArg (fun α ↦ α.app X (ULift.up x, cosetPresheaf.mk i X g))
    (whiskerLeft_toSheafify_comp_action J i)

/-- **Naturality of the action.** Restriction commutes with the action, the acting section being
restricted as well. -/
@[simp]
theorem map_smul {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : G.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X) :
    (cosetSheaf J i).obj.map f (x • z) = G.map f x • (cosetSheaf J i).obj.map f z :=
  (congrArg (fun t ↦ t (ULift.up x, z)) ((action J i).naturality f)).symm

/-- **The action laws.** The sections of `G` act on the sections of the coset sheaf. -/
instance instMulAction (X : Cᵒᵖ) : MulAction (G.obj X) ((cosetSheaf.{w'} J i).obj.obj X) where
  -- The final `rfl` of each naturality proof restricts a lifted section of `G`, or a pair of them,
  -- componentwise.
  one_smul z := by
    exact eq_of_natural J i ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) (cosetSheaf J i)
      (fun Y _ z ↦ (1 : G.obj Y) • z) (fun _ _ z ↦ z)
      (fun _ _ f _ z ↦ by rw [map_smul, map_one]) (fun _ _ _ _ _ ↦ rfl)
      (fun Y _ g ↦ by rw [smul_π_app, one_mul]) (ULift.up (1 : G.obj X)) z
  mul_smul x y z := by
    exact eq_of_natural J i (((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⊗
        ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'})) (cosetSheaf J i)
      (fun Y p z ↦ HMul.hMul (α := G.obj Y) (β := G.obj Y) p.1.down p.2.down • z)
      (fun Y p z ↦ HSMul.hSMul (α := G.obj Y) p.1.down
        (HSMul.hSMul (α := G.obj Y) p.2.down z))
      (fun _ _ f p z ↦ by rw [map_smul, map_mul]; rfl)
      (fun _ _ f p z ↦ by rw [map_smul, map_smul]; rfl)
      (fun Y p g ↦ by rw [smul_π_app, smul_π_app, smul_π_app, mul_assoc])
      (ULift.up x, ULift.up y) z

/-- Induced maps of coset sheaves are equivariant. -/
@[simp]
theorem map_app_smul {N' G' : Cᵒᵖ ⥤ GrpCat.{w}} {i : N ⟶ G} {i' : N' ⟶ G'} (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (X : Cᵒᵖ) (x : G.obj X) (z : (cosetSheaf.{w'} J i).obj.obj X) :
    (map J β h).hom.app X (x • z) = β.app X x • (map J β h).hom.app X z :=
  -- The final `rfl` of each naturality proof restricts a lifted section of `G`.
  eq_of_natural J i ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) (cosetSheaf J i')
    (fun Y x z ↦ (map J β h).hom.app Y (HSMul.hSMul (α := G.obj Y) x.down z))
    (fun Y x z ↦ HSMul.hSMul (α := G'.obj Y) (β.app Y x.down) ((map J β h).hom.app Y z))
    (fun _ _ f x z ↦ by rw [← NatTrans.naturality_apply, map_smul]; rfl)
    (fun _ _ f x z ↦ by
      rw [map_smul, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]; rfl)
    (fun Y x g ↦ by rw [smul_π_app, map_app_π_app, map_app_π_app, smul_π_app, map_mul])
    (ULift.up x) z

end cosetSheaf

end

end TauCeti.CategoryTheory
