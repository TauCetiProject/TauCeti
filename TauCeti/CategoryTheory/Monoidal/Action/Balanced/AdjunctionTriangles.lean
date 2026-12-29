/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# Pure comparisons for bimodule adjunction triangles

The two nontrivial zigzag comparisons in the bimodule adjunction of
Douglas--Schommer-Pries--Snyder are the lineators of the functor-dual objects.  This file first
records those comparisons, including their naturality in every pure variable.  They are the maps

* `F(z) ⊗ G(n) ≅ G(F(z) ⊙ₗ n)` for the left functor dual; and
* `G(n) ⊗ F(z) ≅ G(n ⊙ᵣ F(z))` for the right functor dual.

The relative-product descent and the four triangle transformations are developed below these
generator calculations.  In particular, none of the declarations in this section assumes a
triangle transformation.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *Dualizable tensor categories*,
  Proposition 3.2.1.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

universe w v₁ v₂ u₁ u₂

section LeftPureComparison

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The pure comparison in the triangle for the left functor dual.  It is the actual strong
left-module lineator of `G`; at `x = F(z)` this is the DSPS map
`F(z) ⊗ G(n) ≅ G(F(z) ⊙ₗ n)`. -/
@[expose] def leftTrianglePureIso (G : ModuleFunctor k C M C) (x : C) (n : M) :
    x ⊗ G.toFunctor.obj n ≅ G.toFunctor.obj (x ⊙ₗ n) :=
  Functor.LeftLinear.μₗIso G.toFunctor x n

/-- The forward pure comparison is the lax lineator. -/
@[simp]
theorem leftTrianglePureIso_hom (G : ModuleFunctor k C M C) (x : C) (n : M) :
    (leftTrianglePureIso G x n).hom = μₗ G.toFunctor x n :=
  rfl

/-- The inverse pure comparison is the oplax lineator. -/
@[simp]
theorem leftTrianglePureIso_inv (G : ModuleFunctor k C M C) (x : C) (n : M) :
    (leftTrianglePureIso G x n).inv = Functor.OplaxLeftLinear.δₗ G.toFunctor x n :=
  rfl

/-- Naturality of the pure comparison in its actor variable. -/
@[reassoc]
theorem leftTrianglePureIso_naturality_actor (G : ModuleFunctor k C M C)
    {x x' : C} (f : x ⟶ x') (n : M) :
    (f ▷ G.toFunctor.obj n) ≫ (leftTrianglePureIso G x' n).hom =
      (leftTrianglePureIso G x n).hom ≫ G.toFunctor.map (f ⊵ₗ n) :=
  μₗ_naturality_left G.toFunctor f n

/-- Naturality of the pure comparison in its acted-on variable. -/
@[reassoc]
theorem leftTrianglePureIso_naturality_object (G : ModuleFunctor k C M C)
    (x : C) {n n' : M} (f : n ⟶ n') :
    (x ◁ G.toFunctor.map f) ≫ (leftTrianglePureIso G x n').hom =
      (leftTrianglePureIso G x n).hom ≫ G.toFunctor.map (x ⊴ₗ f) :=
  μₗ_naturality_right G.toFunctor x f

/-- Naturality of the pure comparison in the module functor.  This is the comparison of the two
evaluation orders on an actual equivariant transformation. -/
@[reassoc]
theorem leftTrianglePureIso_naturality_functor
    {G G' : ModuleFunctor k C M C} (τ : G ⟶ G') (x : C) (n : M) :
    (leftTrianglePureIso G x n).hom ≫ τ.val.app (x ⊙ₗ n) =
      (x ◁ τ.val.app n) ≫ (leftTrianglePureIso G' x n).hom :=
  NatTrans.IsLeftLinear.μₗ_comp_app τ.val x n

/-- The balance equation for the left pure comparison.  It identifies evaluation after the
product actor `x ⊗ y` with the two successive evaluation orders, including the outer
associator. -/
@[reassoc]
theorem leftTrianglePureIso_balance (G : ModuleFunctor k C M C) (x y : C) (n : M) :
    (leftTrianglePureIso G (x ⊗ y) n).hom ≫
        G.toFunctor.map (αₗ x y n).hom =
      (α_ x y (G.toFunctor.obj n)).hom ≫
        (x ◁ (leftTrianglePureIso G y n).hom) ≫
        (leftTrianglePureIso G x (y ⊙ₗ n)).hom :=
  Functor.LaxLeftLinear.μₗ_associativity G.toFunctor x y n

/-- At the tensor unit, the left pure comparison reduces through the native action unitor. -/
theorem leftTrianglePureIso_unitality (G : ModuleFunctor k C M C) (n : M) :
    (λₗ[C] (G.toFunctor.obj n)).hom =
      (leftTrianglePureIso G (𝟙_ C) n).hom ≫ G.toFunctor.map (λₗ[C] n).hom :=
  Functor.LaxLeftLinear.μₗ_unitality G.toFunctor n

/-- The DSPS left-dual comparison specialized to the actor `F(z)`. -/
@[expose] def leftTriangleRankOneIso (F G : ModuleFunctor k C M C) (z n : M) :
    F.toFunctor.obj z ⊗ G.toFunctor.obj n ≅
      G.toFunctor.obj (F.toFunctor.obj z ⊙ₗ n) :=
  leftTrianglePureIso G (F.toFunctor.obj z) n

/-- Naturality of the rank-one comparison in the map evaluated by `F`. -/
@[reassoc]
theorem leftTriangleRankOneIso_naturality_evaluated
    (F G : ModuleFunctor k C M C) {z z' : M} (f : z ⟶ z') (n : M) :
    (F.toFunctor.map f ▷ G.toFunctor.obj n) ≫
        (leftTriangleRankOneIso F G z' n).hom =
      (leftTriangleRankOneIso F G z n).hom ≫
        G.toFunctor.map (F.toFunctor.map f ⊵ₗ n) :=
  leftTrianglePureIso_naturality_actor G (F.toFunctor.map f) n

end LeftPureComparison

/-! ### The left-dual comparison as an actual natural isomorphism in all pure variables -/

section LeftPureNatIso

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The source evaluation order `(F,n,G) ↦ F(z) ⊗ G(n)`. -/
@[expose] def leftAdjunctionDualTriangleSource (z : M) :
    ((ModuleFunctor k C M C × M) × ModuleFunctor k C M C) ⥤ C where
  obj X := X.1.1.toFunctor.obj z ⊗ X.2.toFunctor.obj X.1.2
  map {X Y} f :=
    f.1.1.val.app z ⊗ₘ
      (X.2.toFunctor.map f.1.2 ≫ f.2.val.app Y.1.2)
  map_id X := by simp
  map_comp f g := by simp [Category.assoc]

/-- The second evaluation order `(F,n,G) ↦ G(F(z) ⊙ₗ n)`. -/
@[expose] def leftAdjunctionDualTriangleTarget (z : M) :
    ((ModuleFunctor k C M C × M) × ModuleFunctor k C M C) ⥤ C where
  obj X := X.2.toFunctor.obj (X.1.1.toFunctor.obj z ⊙ₗ X.1.2)
  map {X Y} f :=
    X.2.toFunctor.map (f.1.1.val.app z ⊙ₗₘ f.1.2) ≫
      f.2.val.app (Y.1.1.toFunctor.obj z ⊙ₗ Y.1.2)
  map_id X := by simp
  map_comp f g := by simp [Category.assoc]

/-- The L-side DSPS triangle comparison on pure triples, natural simultaneously in `F`, `n`,
and `G`.  Its components are exactly the native left lineators of `G`. -/
@[expose] def leftAdjunctionDualTrianglePureNatIso (z : M) :
    leftAdjunctionDualTriangleSource (k := k) (C := C) z ≅
      leftAdjunctionDualTriangleTarget (k := k) (C := C) z :=
  NatIso.ofComponents
    (fun X ↦ leftTriangleRankOneIso X.1.1 X.2 z X.1.2)
    (fun {X Y} f ↦ by
      dsimp only [leftAdjunctionDualTriangleSource, leftAdjunctionDualTriangleTarget]
      simp only [MonoidalCategory.tensorHom_def,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
        leftTriangleRankOneIso, leftTrianglePureIso]
      have hσ := leftTrianglePureIso_naturality_functor f.2
        (Y.1.1.toFunctor.obj z) Y.1.2
      have hn := leftTrianglePureIso_naturality_object X.2
        (Y.1.1.toFunctor.obj z) f.1.2
      have hF := leftTrianglePureIso_naturality_actor X.2
        (f.1.1.val.app z) X.1.2
      simp only [leftTrianglePureIso_hom] at hσ hn hF
      rw [← hσ]
      slice_lhs 2 3 => rw [hn]
      slice_lhs 1 2 => rw [hF]
      simp only [MonoidalLeftAction.actionHom_def, Functor.map_comp, Category.assoc])

/-- Component formula for the L-side pure triangle. -/
@[simp]
theorem leftAdjunctionDualTrianglePureNatIso_hom_app (z : M)
    (X : (ModuleFunctor k C M C × M) × ModuleFunctor k C M C) :
    (leftAdjunctionDualTrianglePureNatIso (k := k) (C := C) z).hom.app X =
      (leftTriangleRankOneIso X.1.1 X.2 z X.1.2).hom :=
  rfl

end LeftPureNatIso

section RightPureComparison

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]

/-- The pure comparison in the triangle for the right functor dual.  It is the actual strong
right-module lineator of `G`; at `x = F(z)` this is the DSPS map
`G(n) ⊗ F(z) ≅ G(n ⊙ᵣ F(z))`. -/
@[expose] def rightTrianglePureIso (G : M ⥤ D) [G.RightLinear D] (n : M) (x : D) :
    G.obj n ⊗ x ≅ G.obj (n ⊙ᵣ x) :=
  Functor.RightLinear.μᵣIso G n x

/-- The forward right-dual pure comparison is the lax right lineator. -/
@[simp]
theorem rightTrianglePureIso_hom (G : M ⥤ D) [G.RightLinear D] (n : M) (x : D) :
    (rightTrianglePureIso G n x).hom = μᵣ G n x :=
  rfl

/-- The inverse right-dual pure comparison is the oplax right lineator. -/
@[simp]
theorem rightTrianglePureIso_inv (G : M ⥤ D) [G.RightLinear D] (n : M) (x : D) :
    (rightTrianglePureIso G n x).inv = Functor.OplaxRightLinear.δᵣ G n x :=
  rfl

/-- Naturality of the right-dual comparison in the acted-on variable. -/
@[reassoc]
theorem rightTrianglePureIso_naturality_object (G : M ⥤ D) [G.RightLinear D]
    {n n' : M} (f : n ⟶ n') (x : D) :
    (G.map f ▷ x) ≫ (rightTrianglePureIso G n' x).hom =
      (rightTrianglePureIso G n x).hom ≫ G.map (f ⊵ᵣ x) :=
  μᵣ_naturality_left G f x

/-- Naturality of the right-dual comparison in its actor variable. -/
@[reassoc]
theorem rightTrianglePureIso_naturality_actor (G : M ⥤ D) [G.RightLinear D]
    (n : M) {x x' : D} (f : x ⟶ x') :
    (G.obj n ◁ f) ≫ (rightTrianglePureIso G n x').hom =
      (rightTrianglePureIso G n x).hom ≫ G.map (n ⊴ᵣ f) :=
  μᵣ_naturality_right G n f

/-- Naturality of the right-dual comparison in a right-module transformation.  The hypothesis is
the right-linearity square, stated explicitly because Mathlib does not bundle right-linear
natural transformations. -/
@[reassoc]
theorem rightTrianglePureIso_naturality_functor
    {G G' : M ⥤ D} [G.RightLinear D] [G'.RightLinear D] (τ : G ⟶ G')
    (hτ : ∀ n x, μᵣ G n x ≫ τ.app (n ⊙ᵣ x) = (τ.app n ▷ x) ≫ μᵣ G' n x)
    (n : M) (x : D) :
    (rightTrianglePureIso G n x).hom ≫ τ.app (n ⊙ᵣ x) =
      (τ.app n ▷ x) ≫ (rightTrianglePureIso G' n x).hom :=
  hτ n x

/-- The mirrored balance equation for the right pure comparison, including its outer
associator. -/
@[reassoc]
theorem rightTrianglePureIso_balance (G : M ⥤ D) [G.RightLinear D]
    (n : M) (x y : D) :
    (rightTrianglePureIso G n (x ⊗ y)).hom ≫ G.map (αᵣ n x y).hom =
      (αᵣ (G.obj n) x y).hom ≫
        ((rightTrianglePureIso G n x).hom ▷ y) ≫
        (rightTrianglePureIso G (n ⊙ᵣ x) y).hom :=
  Functor.LaxRightLinear.μᵣ_associativity G n x y

/-- At the tensor unit, the right pure comparison reduces through the native action unitor. -/
theorem rightTrianglePureIso_unitality (G : M ⥤ D) [G.RightLinear D] (n : M) :
    (ρᵣ[D] (G.obj n)).hom =
      (rightTrianglePureIso G n (𝟙_ D)).hom ≫ G.map (ρᵣ[D] n).hom :=
  Functor.LaxRightLinear.μᵣ_unitality G n

/-- The DSPS right-dual comparison specialized to the actor `F(z)`. -/
@[expose] def rightTriangleRankOneIso (G F : M ⥤ D) [G.RightLinear D] (n z : M) :
    G.obj n ⊗ F.obj z ≅ G.obj (n ⊙ᵣ F.obj z) :=
  rightTrianglePureIso G n (F.obj z)

/-- Naturality of the right rank-one comparison in the map evaluated by `F`. -/
@[reassoc]
theorem rightTriangleRankOneIso_naturality_evaluated
    (G F : M ⥤ D) [G.RightLinear D] (n : M) {z z' : M} (f : z ⟶ z') :
    (G.obj n ◁ F.map f) ≫ (rightTriangleRankOneIso G F n z').hom =
      (rightTriangleRankOneIso G F n z).hom ≫ G.map (n ⊴ᵣ F.map f) :=
  rightTrianglePureIso_naturality_actor G n (F.map f)

end RightPureComparison

/-! ## Descent of a comparison through a fully faithful representing functor -/

section Descent

universe v₃ u₃ v₄ u₄ v₅ u₅

variable {A : Type u₃} [Category.{v₃} A]
  {P : Type u₄} [Category.{v₄} P]
  {Q : Type u₅} [Category.{v₅} Q]

/-- Data for descending a comparison known after a fully faithful representing functor.  For a
relative product, `represent` is the functor induced by its balanced universal map, while
`comparison` is assembled on pure generators after checking balance and exterior strengths. -/
structure TriangleDescentData where
  /-- The zigzag composite before descent. -/
  source : A ⥤ P
  /-- The identity-side functor before descent. -/
  target : A ⥤ P
  /-- The representing functor detecting balanced transformations. -/
  represent : P ⥤ Q
  /-- Full faithfulness on the actual balanced transformations. -/
  representFullyFaithful : represent.FullyFaithful
  /-- The comparison constructed on represented pure generators. -/
  comparison : source ⋙ represent ≅ target ⋙ represent

/-- The descended triangle 3-cell.  Its inverse is also lifted through full faithfulness, so
invertibility is not an extra assumption on the zigzag. -/
def descendedTriangleIso (X : TriangleDescentData (A := A) (P := P) (Q := Q)) :
    X.source ≅ X.target :=
  (X.representFullyFaithful.whiskeringRight A).preimageIso X.comparison

/-- Applying the representing functor recovers the comparison used for descent. -/
@[simp]
theorem descendedTriangleIso_mapIso
    (X : TriangleDescentData (A := A) (P := P) (Q := Q)) :
    ((CategoryTheory.Functor.whiskeringRight A P Q).obj X.represent).mapIso
      (descendedTriangleIso X) = X.comparison :=
  by
    ext
    simp [descendedTriangleIso]

end Descent

/-! ## The right-module functor category used by the second comparison -/

/-- A scalar-linear strong right-module functor.  This is the right-handed counterpart of
`ModuleFunctor`; it is local to the bimodule-adjunction construction because Mathlib does not
bundle right-linear transformations. -/
structure RightModuleFunctor (k : Type w) [Semiring k]
    (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
    (N : Type u₂) [Category.{v₂} N] [Preadditive N] [Linear k N]
    [MonoidalRightAction D N] where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The underlying functor preserves addition of morphisms. -/
  isAdditive : toFunctor.Additive
  /-- The underlying functor preserves scalar multiplication. -/
  isLinear : toFunctor.Linear k
  /-- The chosen coherent right-module lineators. -/
  rightLinear : toFunctor.RightLinear D

attribute [instance] RightModuleFunctor.isAdditive RightModuleFunctor.isLinear
  RightModuleFunctor.rightLinear

namespace RightModuleFunctor

variable {k : Type w} [Semiring k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction D N]

/-- A transformation of right-module functors commutes with the actual right lineators. -/
@[ext]
structure Hom (F G : RightModuleFunctor k D M N) where
  /-- The underlying natural transformation. -/
  val : F.toFunctor ⟶ G.toFunctor
  /-- Equivariance for the right actor. -/
  μᵣ_comp_app (m : M) (d : D) :
    μᵣ F.toFunctor m d ≫ val.app (m ⊙ᵣ d) =
      (val.app m ⊵ᵣ d) ≫ μᵣ G.toFunctor m d

attribute [reassoc (attr := simp)] Hom.μᵣ_comp_app

/-- Right-module functors and equivariant transformations form a category. -/
instance category : Category (RightModuleFunctor k D M N) where
  Hom := Hom
  id F := { val := 𝟙 F.toFunctor, μᵣ_comp_app := fun _ _ ↦ by simp }
  comp τ σ :=
    { val := τ.val ≫ σ.val
      μᵣ_comp_app := fun m d ↦ by
        simp only [NatTrans.comp_app, Category.assoc, τ.μᵣ_comp_app_assoc,
          σ.μᵣ_comp_app, MonoidalRightAction.comp_actionHomLeft] }
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- Equivariant transformations are determined by their underlying transformation. -/
@[ext]
theorem hom_ext {F G : RightModuleFunctor k D M N} {τ σ : F ⟶ G}
    (h : τ.val = σ.val) : τ = σ :=
  Hom.ext h

/-- The underlying transformation of an identity is the identity transformation. -/
@[simp]
theorem id_val (F : RightModuleFunctor k D M N) :
    (𝟙 F : F ⟶ F).val = 𝟙 F.toFunctor :=
  rfl

/-- The underlying transformation of a composite is vertical composition. -/
@[simp]
theorem comp_val {F G H : RightModuleFunctor k D M N} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).val = τ.val ≫ σ.val :=
  rfl

/-- The identity right-module functor. -/
@[expose] def id : RightModuleFunctor k D M M where
  toFunctor := 𝟭 M
  isAdditive := inferInstance
  isLinear := inferInstance
  rightLinear :=
    { μᵣ := fun _ _ ↦ 𝟙 _
      δᵣ := fun _ _ ↦ 𝟙 _
      μᵣ_comp_δᵣ := fun _ _ ↦ Category.id_comp _
      δᵣ_comp_μᵣ := fun _ _ ↦ Category.id_comp _ }

/-- The identity right-module functor has identity underlying functor. -/
@[simp]
theorem id_toFunctor : (id : RightModuleFunctor k D M M).toFunctor = 𝟭 M :=
  rfl

end RightModuleFunctor

/-! ### The right-dual comparison as an actual natural isomorphism in all pure variables -/

section RightPureNatIso

variable {k : Type w} [Semiring k]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction D M]

/-- The source evaluation order `(G,n,F) ↦ G(n) ⊗ F(z)`, with the DSPS source order retained. -/
@[expose] def rightAdjunctionDualTriangleSource (z : M) :
    ((RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D) ⥤ D where
  obj X := X.1.1.toFunctor.obj X.1.2 ⊗ X.2.toFunctor.obj z
  map {X Y} f :=
    (X.1.1.toFunctor.map f.1.2 ≫ f.1.1.val.app Y.1.2) ⊗ₘ
      f.2.val.app z
  map_id X := by simp
  map_comp f g := by simp [Category.assoc]

/-- The second evaluation order `(G,n,F) ↦ G(n ⊙ᵣ F(z))`. -/
@[expose] def rightAdjunctionDualTriangleTarget (z : M) :
    ((RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D) ⥤ D where
  obj X := X.1.1.toFunctor.obj (X.1.2 ⊙ᵣ X.2.toFunctor.obj z)
  map {X Y} f :=
    X.1.1.toFunctor.map (f.1.2 ⊙ᵣₘ f.2.val.app z) ≫
      f.1.1.val.app (Y.1.2 ⊙ᵣ Y.2.toFunctor.obj z)
  map_id X := by simp
  map_comp f g := by simp [Category.assoc]

/-- The R-side DSPS triangle comparison on pure triples, natural simultaneously in `G`, `n`,
and `F`.  Its components are exactly the native right lineators of `G`. -/
@[expose] def rightAdjunctionDualTrianglePureNatIso (z : M) :
    rightAdjunctionDualTriangleSource (k := k) (D := D) z ≅
      rightAdjunctionDualTriangleTarget (k := k) (D := D) z :=
  NatIso.ofComponents
    (fun X ↦ rightTriangleRankOneIso X.1.1.toFunctor X.2.toFunctor X.1.2 z)
    (fun {X Y} f ↦ by
      dsimp only [rightAdjunctionDualTriangleSource, rightAdjunctionDualTriangleTarget]
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
        Category.assoc, rightTriangleRankOneIso, rightTrianglePureIso]
      have hF := rightTrianglePureIso_naturality_actor Y.1.1.toFunctor Y.1.2
        (f.2.val.app z)
      have hG := f.1.1.μᵣ_comp_app Y.1.2 (X.2.toFunctor.obj z)
      have hG' :
          μᵣ X.1.1.toFunctor Y.1.2 (X.2.toFunctor.obj z) ≫
              f.1.1.val.app (Y.1.2 ⊙ᵣ X.2.toFunctor.obj z) =
            (f.1.1.val.app Y.1.2 ▷ X.2.toFunctor.obj z) ≫
              μᵣ Y.1.1.toFunctor Y.1.2 (X.2.toFunctor.obj z) :=
        hG
      have hn := rightTrianglePureIso_naturality_object X.1.1.toFunctor
        f.1.2 (X.2.toFunctor.obj z)
      simp only [rightTrianglePureIso_hom] at hF hn
      rw [hF]
      slice_lhs 2 3 => rw [← hG']
      slice_lhs 1 2 => rw [hn]
      slice_lhs 3 4 => rw [← f.1.1.val.naturality]
      simp only [MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc])

/-- Component formula for the R-side pure triangle. -/
@[simp]
theorem rightAdjunctionDualTrianglePureNatIso_hom_app (z : M)
    (X : (RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D) :
    (rightAdjunctionDualTrianglePureNatIso (k := k) (D := D) z).hom.app X =
      (rightTriangleRankOneIso X.1.1.toFunctor X.2.toFunctor X.1.2 z).hom :=
  rfl

end RightPureNatIso

/-! ## The two module-side evaluation comparisons -/

section ModuleSidePureNatIso

variable {k : Type w} [Semiring k]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The arguments `(F(m),n)` of the left action, functorial simultaneously in `(m,F,n)`. -/
@[expose] def leftAdjunctionModuleTriangleArguments :
    ((M × ModuleFunctor k C M C) × M) ⥤ C × M where
  obj X := (X.1.2.toFunctor.obj X.1.1, X.2)
  map {X Y} f :=
    (X.1.2.toFunctor.map f.1.1 ≫ f.1.2.val.app Y.1.1, f.2)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp [Category.assoc]

/-- Evaluation of the left rank-one formula on `(m,F,n)`, namely `F(m) ⊙ₗ n`, including its
actual map in all three variables.  Both evaluation orders in the M-side left triangle reduce to
this functor. -/
@[expose] def leftAdjunctionModuleTriangleEvaluation :
    ((M × ModuleFunctor k C M C) × M) ⥤ M :=
  leftAdjunctionModuleTriangleArguments (k := k) (C := C) (M := M) ⋙
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C M)

/-- The M-side triangle for `L ⊣ M` on pure triples.  The rank-one formula identifies both
evaluation orders definitionally, so the comparison is the identity isomorphism on the genuine
three-variable evaluation functor. -/
@[expose] def leftAdjunctionModuleTrianglePureNatIso :
    leftAdjunctionModuleTriangleEvaluation (k := k) (C := C) (M := M) ≅
      leftAdjunctionModuleTriangleEvaluation (k := k) (C := C) (M := M) :=
  Iso.refl _

/-- Component formula for the M-side left triangle. -/
@[simp]
theorem leftAdjunctionModuleTrianglePureNatIso_hom_app
    (X : (M × ModuleFunctor k C M C) × M) :
    leftAdjunctionModuleTrianglePureNatIso.hom.app X = 𝟙 _ :=
  rfl

/-- The arguments `(F(m),n)` of the right action, functorial simultaneously in `(n,F,m)`. -/
@[expose] def rightAdjunctionModuleTriangleArguments :
    ((M × RightModuleFunctor k D M D) × M) ⥤ D × M where
  obj X := (X.1.2.toFunctor.obj X.2, X.1.1)
  map {X Y} f :=
    (X.1.2.toFunctor.map f.2 ≫ f.1.2.val.app Y.2, f.1.1)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp [Category.assoc]

/-- Evaluation of the right rank-one formula on `(n,F,m)`, namely `n ⊙ᵣ F(m)`, including its
actual map in all three variables.  Both evaluation orders in the M-side right triangle reduce to
this functor. -/
@[expose] def rightAdjunctionModuleTriangleEvaluation :
    ((M × RightModuleFunctor k D M D) × M) ⥤ M :=
  rightAdjunctionModuleTriangleArguments (k := k) (D := D) (M := M) ⋙
    Functor.uncurry.obj (MonoidalRightAction.curriedAction D M)

/-- The M-side triangle for `M ⊣ R` on pure triples.  Its component is the identity on the
actual right rank-one evaluation functor. -/
@[expose] def rightAdjunctionModuleTrianglePureNatIso :
    rightAdjunctionModuleTriangleEvaluation (k := k) (D := D) (M := M) ≅
      rightAdjunctionModuleTriangleEvaluation (k := k) (D := D) (M := M) :=
  Iso.refl _

/-- Component formula for the M-side right triangle. -/
@[simp]
theorem rightAdjunctionModuleTrianglePureNatIso_hom_app
    (X : (M × RightModuleFunctor k D M D) × M) :
    rightAdjunctionModuleTrianglePureNatIso.hom.app X = 𝟙 _ :=
  rfl

end ModuleSidePureNatIso

/-! ## The four triangle 3-cells from their represented pure comparisons -/

section TriangleDescents

universe v₃ u₃

variable {k : Type w} [Semiring k]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  {P : Type u₃} [Category.{v₃} P]

/-- Descent data for the L-side triangle of `L ⊣ M`.  Its represented comparison is forced to
be the native left lineator comparison proved above; the caller supplies only the two
identifications obtained from the chosen balanced universal maps. -/
def leftAdjunctionDualTriangleDescentData (z : M)
    (source target : ((ModuleFunctor k C M C × M) × ModuleFunctor k C M C) ⥤ P)
    (represent : P ⥤ C) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ leftAdjunctionDualTriangleSource z)
    (targetOnPure : target ⋙ represent ≅ leftAdjunctionDualTriangleTarget z) :
    TriangleDescentData
      (A := ((ModuleFunctor k C M C × M) × ModuleFunctor k C M C)) (P := P) (Q := C) where
  source := source
  target := target
  represent := represent
  representFullyFaithful := representFullyFaithful
  comparison := sourceOnPure ≪≫ leftAdjunctionDualTrianglePureNatIso z ≪≫ targetOnPure.symm

/-- The descended L-side triangle 3-cell for `L ⊣ M`. -/
def leftAdjunctionDualTriangleIso (z : M)
    (source target : ((ModuleFunctor k C M C × M) × ModuleFunctor k C M C) ⥤ P)
    (represent : P ⥤ C) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ leftAdjunctionDualTriangleSource z)
    (targetOnPure : target ⋙ represent ≅ leftAdjunctionDualTriangleTarget z) :
    source ≅ target :=
  descendedTriangleIso
    (leftAdjunctionDualTriangleDescentData z source target represent representFullyFaithful
      sourceOnPure targetOnPure)

/-- Descent data for the R-side triangle of `M ⊣ R`, forced to use the native right lineator
comparison on represented pure triples. -/
def rightAdjunctionDualTriangleDescentData (z : M)
    (source target :
      ((RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D) ⥤ P)
    (represent : P ⥤ D) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ rightAdjunctionDualTriangleSource z)
    (targetOnPure : target ⋙ represent ≅ rightAdjunctionDualTriangleTarget z) :
    TriangleDescentData
      (A := ((RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D))
      (P := P) (Q := D) where
  source := source
  target := target
  represent := represent
  representFullyFaithful := representFullyFaithful
  comparison := sourceOnPure ≪≫ rightAdjunctionDualTrianglePureNatIso z ≪≫ targetOnPure.symm

/-- The descended R-side triangle 3-cell for `M ⊣ R`. -/
def rightAdjunctionDualTriangleIso (z : M)
    (source target :
      ((RightModuleFunctor k D M D × M) × RightModuleFunctor k D M D) ⥤ P)
    (represent : P ⥤ D) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ rightAdjunctionDualTriangleSource z)
    (targetOnPure : target ⋙ represent ≅ rightAdjunctionDualTriangleTarget z) :
    source ≅ target :=
  descendedTriangleIso
    (rightAdjunctionDualTriangleDescentData z source target represent representFullyFaithful
      sourceOnPure targetOnPure)

/-- Descent data for the M-side triangle of `L ⊣ M`.  Both represented evaluation orders are
identified with the actual three-variable evaluation functor, so their comparison is forced to
be its identity isomorphism. -/
def leftAdjunctionModuleTriangleDescentData
    (source target : ((M × ModuleFunctor k C M C) × M) ⥤ P)
    (represent : P ⥤ M) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ leftAdjunctionModuleTriangleEvaluation)
    (targetOnPure : target ⋙ represent ≅ leftAdjunctionModuleTriangleEvaluation) :
    TriangleDescentData
      (A := ((M × ModuleFunctor k C M C) × M)) (P := P) (Q := M) where
  source := source
  target := target
  represent := represent
  representFullyFaithful := representFullyFaithful
  comparison := sourceOnPure ≪≫ leftAdjunctionModuleTrianglePureNatIso ≪≫ targetOnPure.symm

/-- The descended M-side triangle 3-cell for `L ⊣ M`. -/
def leftAdjunctionModuleTriangleIso
    (source target : ((M × ModuleFunctor k C M C) × M) ⥤ P)
    (represent : P ⥤ M) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ leftAdjunctionModuleTriangleEvaluation)
    (targetOnPure : target ⋙ represent ≅ leftAdjunctionModuleTriangleEvaluation) :
    source ≅ target :=
  descendedTriangleIso
    (leftAdjunctionModuleTriangleDescentData source target represent representFullyFaithful
      sourceOnPure targetOnPure)

/-- Descent data for the M-side triangle of `M ⊣ R`, using the mirrored three-variable
evaluation functor on represented pure triples. -/
def rightAdjunctionModuleTriangleDescentData
    (source target : ((M × RightModuleFunctor k D M D) × M) ⥤ P)
    (represent : P ⥤ M) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ rightAdjunctionModuleTriangleEvaluation)
    (targetOnPure : target ⋙ represent ≅ rightAdjunctionModuleTriangleEvaluation) :
    TriangleDescentData
      (A := ((M × RightModuleFunctor k D M D) × M)) (P := P) (Q := M) where
  source := source
  target := target
  represent := represent
  representFullyFaithful := representFullyFaithful
  comparison := sourceOnPure ≪≫ rightAdjunctionModuleTrianglePureNatIso ≪≫ targetOnPure.symm

/-- The descended M-side triangle 3-cell for `M ⊣ R`. -/
def rightAdjunctionModuleTriangleIso
    (source target : ((M × RightModuleFunctor k D M D) × M) ⥤ P)
    (represent : P ⥤ M) (representFullyFaithful : represent.FullyFaithful)
    (sourceOnPure : source ⋙ represent ≅ rightAdjunctionModuleTriangleEvaluation)
    (targetOnPure : target ⋙ represent ≅ rightAdjunctionModuleTriangleEvaluation) :
    source ≅ target :=
  descendedTriangleIso
    (rightAdjunctionModuleTriangleDescentData source target represent representFullyFaithful
      sourceOnPure targetOnPure)

end TriangleDescents

/-! ## The two units from genuine rank-one equivalences -/

section Units

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  {LM : Type u₂} [Category.{v₂} LM]
  {MR : Type u₂} [Category.{v₂} MR]

/-- The genuine chosen rank-one equivalences and native action endofunctors needed to define the
two DSPS units.  The units themselves are not fields: they are constructed below by applying the
inverse rank-one equivalences to the action endofunctors. -/
structure BimoduleAdjunctionUnitData where
  /-- `L ⊛o_C M ≃ Fun_C(M,M)`. -/
  leftRankOne : LM ≌ ModuleFunctor k C M M
  /-- `M ⊛o_D R ≃ Fun_D(M,M)`. -/
  rightRankOne : MR ≌ RightModuleFunctor k D M M
  /-- The right action `d ↦ (m ↦ m ⊙ᵣ d)` with its actual maps and C-lineators. -/
  rightAction : D ⥤ ModuleFunctor k C M M
  /-- The left action `c ↦ (m ↦ c ⊙ₗ m)` with its actual maps and D-lineators. -/
  leftAction : C ⥤ RightModuleFunctor k D M M

variable (X : BimoduleAdjunctionUnitData (k := k) (C := C) (D := D)
  (M := M) (LM := LM) (MR := MR))

/-- The first adjunction unit, `D → L ⊛o_C M`, obtained from the right action followed by
the inverse of the chosen rank-one equivalence. -/
@[expose] def bimoduleAdjunctionUnitLeft : D ⥤ LM :=
  X.rightAction ⋙ X.leftRankOne.inverse

/-- The second adjunction unit, `C → M ⊛o_D R`, obtained from the left action followed by
the inverse of the chosen rank-one equivalence. -/
@[expose] def bimoduleAdjunctionUnitRight : C ⥤ MR :=
  X.leftAction ⋙ X.rightRankOne.inverse

/-- The first unit is right exact once the pointwise right-action functor is right exact.  The
inverse of an equivalence preserves finite colimits automatically. -/
instance [Limits.PreservesFiniteColimits X.rightAction] :
    Limits.PreservesFiniteColimits (bimoduleAdjunctionUnitLeft X) :=
  by
    let : Limits.PreservesFiniteColimits X.leftRankOne.inverse :=
      ⟨fun _ _ _ ↦ inferInstance⟩
    change Limits.PreservesFiniteColimits (X.rightAction ⋙ X.leftRankOne.inverse)
    exact Limits.comp_preservesFiniteColimits X.rightAction X.leftRankOne.inverse

/-- The second unit is right exact once the pointwise left-action functor is right exact. -/
instance [Limits.PreservesFiniteColimits X.leftAction] :
    Limits.PreservesFiniteColimits (bimoduleAdjunctionUnitRight X) :=
  by
    let : Limits.PreservesFiniteColimits X.rightRankOne.inverse :=
      ⟨fun _ _ _ ↦ inferInstance⟩
    change Limits.PreservesFiniteColimits (X.leftAction ⋙ X.rightRankOne.inverse)
    exact Limits.comp_preservesFiniteColimits X.leftAction X.rightRankOne.inverse

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The first unit sends `d` to the chosen inverse image of `m ↦ m ⊙ᵣ d`. -/
@[simp]
theorem bimoduleAdjunctionUnitLeft_obj (d : D) :
    (bimoduleAdjunctionUnitLeft X).obj d = X.leftRankOne.inverse.obj (X.rightAction.obj d) :=
  rfl

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The first unit acts on actor maps through the actual action map and the inverse equivalence. -/
@[simp]
theorem bimoduleAdjunctionUnitLeft_map {d d' : D} (f : d ⟶ d') :
    (bimoduleAdjunctionUnitLeft X).map f = X.leftRankOne.inverse.map (X.rightAction.map f) :=
  rfl

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The second unit sends `c` to the chosen inverse image of `m ↦ c ⊙ₗ m`. -/
@[simp]
theorem bimoduleAdjunctionUnitRight_obj (c : C) :
    (bimoduleAdjunctionUnitRight X).obj c = X.rightRankOne.inverse.obj (X.leftAction.obj c) :=
  rfl

omit [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] in
/-- The second unit acts on actor maps through the actual action map and the inverse equivalence. -/
@[simp]
theorem bimoduleAdjunctionUnitRight_map {c c' : C} (f : c ⟶ c') :
    (bimoduleAdjunctionUnitRight X).map f = X.rightRankOne.inverse.map (X.leftAction.map f) :=
  rfl

/-- At the tensor unit, the first unit is the inverse rank-one image of the identity whenever the
native right-action unitor identifies its action endofunctor with the identity. -/
def bimoduleAdjunctionUnitLeftAtUnitIso
    (h : X.rightAction.obj (𝟙_ D) ≅ ModuleFunctor.id) :
    (bimoduleAdjunctionUnitLeft X).obj (𝟙_ D) ≅
      X.leftRankOne.inverse.obj ModuleFunctor.id :=
  X.leftRankOne.inverse.mapIso h

/-- At the tensor unit, the second unit is the inverse rank-one image of the identity whenever the
native left-action unitor identifies its action endofunctor with the identity. -/
def bimoduleAdjunctionUnitRightAtUnitIso
    (h : X.leftAction.obj (𝟙_ C) ≅ RightModuleFunctor.id) :
    (bimoduleAdjunctionUnitRight X).obj (𝟙_ C) ≅
      X.rightRankOne.inverse.obj RightModuleFunctor.id :=
  X.rightRankOne.inverse.mapIso h

end Units

/-! ## Both exterior strengths and mixed coherence of the units -/

section StrongUnits

variable {k : Type w} [Semiring k]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  {LM : Type u₂} [Category.{v₂} LM] [Preadditive LM] [Linear k LM]
  {MR : Type u₂} [Category.{v₂} MR] [Preadditive MR] [Linear k MR]
  [Preadditive (ModuleFunctor k C M M)] [Linear k (ModuleFunctor k C M M)]
  [Preadditive (RightModuleFunctor k D M M)] [Linear k (RightModuleFunctor k D M M)]
  [MonoidalLeftAction (D × Dᴹᵒᵖ) D]
  [MonoidalLeftAction (D × Dᴹᵒᵖ) LM]
  [MonoidalLeftAction (D × Dᴹᵒᵖ) (ModuleFunctor k C M M)]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) C]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) MR]
  [MonoidalLeftAction (C × Cᴹᵒᵖ) (RightModuleFunctor k D M M)]

/-- Rank-one and action functors with their full product-actor strengths.  A single strong
`D × Dᵐᵒᵖ` (respectively `C × Cᵐᵒᵖ`) lineator contains both exterior strengths; its associativity
law is exactly their mixed coherence. -/
structure BimoduleAdjunctionStrongUnitData where
  /-- The strong rank-one comparison for `L ⊛o_C M`. -/
  leftRankOne :
    ModuleFunctor k (D × Dᴹᵒᵖ) LM (ModuleFunctor k C M M)
  /-- The rank-one comparison is a genuine equivalence. -/
  leftRankOneEquivalence : leftRankOne.toFunctor.IsEquivalence
  /-- The right action endofunctor assignment with both exterior strengths. -/
  rightAction :
    ModuleFunctor k (D × Dᴹᵒᵖ) D (ModuleFunctor k C M M)
  /-- At the tensor unit the right action endofunctor is the identity, through the native
  equivariant right unitor. -/
  rightActionUnitIso : rightAction.toFunctor.obj (𝟙_ D) ≅ ModuleFunctor.id
  /-- The strong rank-one comparison for `M ⊛o_D R`. -/
  rightRankOne :
    ModuleFunctor k (C × Cᴹᵒᵖ) MR (RightModuleFunctor k D M M)
  /-- The second rank-one comparison is a genuine equivalence. -/
  rightRankOneEquivalence : rightRankOne.toFunctor.IsEquivalence
  /-- The left action endofunctor assignment with both exterior strengths. -/
  leftAction :
    ModuleFunctor k (C × Cᴹᵒᵖ) C (RightModuleFunctor k D M M)
  /-- At the tensor unit the left action endofunctor is the identity, through the native
  equivariant left unitor. -/
  leftActionUnitIso : leftAction.toFunctor.obj (𝟙_ C) ≅ RightModuleFunctor.id

attribute [instance] BimoduleAdjunctionStrongUnitData.leftRankOneEquivalence
  BimoduleAdjunctionStrongUnitData.rightRankOneEquivalence

variable (X : BimoduleAdjunctionStrongUnitData (k := k) (C := C) (D := D)
  (M := M) (LM := LM) (MR := MR))

/-- The first unit as a strong `D`–`D` bimodule functor. -/
@[expose] def bimoduleAdjunctionUnitLeftStrong :
    ModuleFunctor k (D × Dᴹᵒᵖ) D LM :=
  letI := X.leftRankOneEquivalence
  ModuleFunctor.comp X.rightAction X.leftRankOne.inv

/-- The second unit as a strong `C`–`C` bimodule functor. -/
@[expose] def bimoduleAdjunctionUnitRightStrong :
    ModuleFunctor k (C × Cᴹᵒᵖ) C MR :=
  letI := X.rightRankOneEquivalence
  ModuleFunctor.comp X.leftAction X.rightRankOne.inv

/-- The first strong unit at the tensor unit is the inverse rank-one image of the identity
endofunctor, using the native equivariant right unitor. -/
def bimoduleAdjunctionUnitLeftStrongAtUnitIso :
    (bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj (𝟙_ D) ≅
      X.leftRankOne.inv.toFunctor.obj ModuleFunctor.id :=
  X.leftRankOne.inv.toFunctor.mapIso X.rightActionUnitIso

/-- The second strong unit at the tensor unit is the inverse rank-one image of the identity
endofunctor, using the native equivariant left unitor. -/
def bimoduleAdjunctionUnitRightStrongAtUnitIso :
    (bimoduleAdjunctionUnitRightStrong X).toFunctor.obj (𝟙_ C) ≅
      X.rightRankOne.inv.toFunctor.obj RightModuleFunctor.id :=
  X.rightRankOne.inv.toFunctor.mapIso X.leftActionUnitIso

/-- Right exactness of the first strong unit follows from pointwise right exactness of the right
action and preservation of colimits by the inverse rank-one equivalence. -/
instance [Limits.PreservesFiniteColimits X.rightAction.toFunctor] :
    Limits.PreservesFiniteColimits (bimoduleAdjunctionUnitLeftStrong X).toFunctor := by
  let : Limits.PreservesFiniteColimits X.leftRankOne.inv.toFunctor :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  change Limits.PreservesFiniteColimits
    (X.rightAction.toFunctor ⋙ X.leftRankOne.inv.toFunctor)
  exact Limits.comp_preservesFiniteColimits _ _

/-- Right exactness of the second strong unit follows from pointwise right exactness of the left
action and preservation of colimits by the inverse rank-one equivalence. -/
instance [Limits.PreservesFiniteColimits X.leftAction.toFunctor] :
    Limits.PreservesFiniteColimits (bimoduleAdjunctionUnitRightStrong X).toFunctor := by
  let : Limits.PreservesFiniteColimits X.rightRankOne.inv.toFunctor :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  change Limits.PreservesFiniteColimits
    (X.leftAction.toFunctor ⋙ X.rightRankOne.inv.toFunctor)
  exact Limits.comp_preservesFiniteColimits _ _

/-- The first exterior strength of `η₁`, obtained by restricting the product actor to `(d,𝟙)`. -/
def bimoduleAdjunctionUnitLeftExteriorLeftIso (d x : D) :
    (d, 𝟙_ Dᴹᵒᵖ) ⊙ₗ (bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj x ≅
      (bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj ((d, 𝟙_ Dᴹᵒᵖ) ⊙ₗ x) :=
  Functor.LeftLinear.μₗIso (bimoduleAdjunctionUnitLeftStrong X).toFunctor
    (d, 𝟙_ Dᴹᵒᵖ) x

/-- The second exterior strength of `η₁`, obtained from `(𝟙,mop d)`. -/
def bimoduleAdjunctionUnitLeftExteriorRightIso (d x : D) :
    (𝟙_ D, MonoidalOpposite.mop d) ⊙ₗ
        (bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj x ≅
      (bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj
        ((𝟙_ D, MonoidalOpposite.mop d) ⊙ₗ x) :=
  Functor.LeftLinear.μₗIso (bimoduleAdjunctionUnitLeftStrong X).toFunctor
    (𝟙_ D, MonoidalOpposite.mop d) x

/-- Mixed coherence of the two exterior strengths of `η₁`; specializing `a` and `b` to the two
product sections gives the required exterior-strength square. -/
theorem bimoduleAdjunctionUnitLeft_mixedCoherence (a b : D × Dᴹᵒᵖ) (x : D) :
    μₗ (bimoduleAdjunctionUnitLeftStrong X).toFunctor (a ⊗ b) x ≫
        (bimoduleAdjunctionUnitLeftStrong X).toFunctor.map (αₗ a b x).hom =
      (αₗ a b ((bimoduleAdjunctionUnitLeftStrong X).toFunctor.obj x)).hom ≫
        a ⊴ₗ μₗ (bimoduleAdjunctionUnitLeftStrong X).toFunctor b x ≫
        μₗ (bimoduleAdjunctionUnitLeftStrong X).toFunctor a (b ⊙ₗ x) :=
  Functor.LaxLeftLinear.μₗ_associativity _ a b x

/-- The first exterior strength of `η₂`. -/
def bimoduleAdjunctionUnitRightExteriorLeftIso (c x : C) :
    (c, 𝟙_ Cᴹᵒᵖ) ⊙ₗ (bimoduleAdjunctionUnitRightStrong X).toFunctor.obj x ≅
      (bimoduleAdjunctionUnitRightStrong X).toFunctor.obj ((c, 𝟙_ Cᴹᵒᵖ) ⊙ₗ x) :=
  Functor.LeftLinear.μₗIso (bimoduleAdjunctionUnitRightStrong X).toFunctor
    (c, 𝟙_ Cᴹᵒᵖ) x

/-- The second exterior strength of `η₂`. -/
def bimoduleAdjunctionUnitRightExteriorRightIso (c x : C) :
    (𝟙_ C, MonoidalOpposite.mop c) ⊙ₗ
        (bimoduleAdjunctionUnitRightStrong X).toFunctor.obj x ≅
      (bimoduleAdjunctionUnitRightStrong X).toFunctor.obj
        ((𝟙_ C, MonoidalOpposite.mop c) ⊙ₗ x) :=
  Functor.LeftLinear.μₗIso (bimoduleAdjunctionUnitRightStrong X).toFunctor
    (𝟙_ C, MonoidalOpposite.mop c) x

/-- Mixed coherence of the two exterior strengths of `η₂`. -/
theorem bimoduleAdjunctionUnitRight_mixedCoherence (a b : C × Cᴹᵒᵖ) (x : C) :
    μₗ (bimoduleAdjunctionUnitRightStrong X).toFunctor (a ⊗ b) x ≫
        (bimoduleAdjunctionUnitRightStrong X).toFunctor.map (αₗ a b x).hom =
      (αₗ a b ((bimoduleAdjunctionUnitRightStrong X).toFunctor.obj x)).hom ≫
        a ⊴ₗ μₗ (bimoduleAdjunctionUnitRightStrong X).toFunctor b x ≫
        μₗ (bimoduleAdjunctionUnitRightStrong X).toFunctor a (b ⊙ₗ x) :=
  Functor.LaxLeftLinear.μₗ_associativity _ a b x

end StrongUnits

end TauCeti
