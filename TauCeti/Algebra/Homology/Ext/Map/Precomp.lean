/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Basic
import Mathlib.Algebra.FiveLemma

/-!
# Maps on `Ext` from an exact functor and a morphism

Let `F : C ⥤ D` be an exact functor between abelian categories, and let `c : Q ⟶ F P` be a
morphism. Applying `F` and composing with `c` gives maps `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)`. This is how
cohomology groups defined as `Ext` groups out of a unit object are compared along a functor, for
instance the functor which forgets the module structure of a sheaf of modules.

If `C` has enough injectives, the map is bijective in degree `0` for all `Y`, and
`Extⁿ(Q, F I) = 0` for `I` injective and `n > 0`, then it is bijective in every degree. The functor
`F` need not preserve injective objects.

## Main declarations

* `CategoryTheory.Functor.mapExtPrecomp`: the map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)`.
* `CategoryTheory.Functor.mapExtPrecomp_comp`: naturality for `Ext` classes in the second variable.
* `CategoryTheory.Functor.mapExtPrecomp_bijective`: the criterion for bijectivity.
* `CategoryTheory.Functor.mapExtPrecompEquiv`: the resulting isomorphism.
-/

public section

open CategoryTheory Limits Abelian

universe w w' w₁ v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {P : C} {Q : D} (c : Q ⟶ F.obj P)

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` induced by an exact functor `F` and a morphism
`c : Q ⟶ F P`: apply `F`, then precompose with `c`. -/
noncomputable def mapExtPrecomp (Y : C) (n : ℕ) :
    Ext.{w} P Y n →+ Ext.{w'} Q (F.obj Y) n :=
  ((Ext.mk₀ c).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom P Y n)

/-- The formula for the map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)`. -/
lemma mapExtPrecomp_apply {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    F.mapExtPrecomp c Y n x = (Ext.mk₀ c).comp (x.mapExactFunctor F) (zero_add n) :=
  (rfl)

/-- In degree `0`, the map `Ext⁰(P, Y) ⟶ Ext⁰(Q, F Y)` sends `f : P ⟶ Y` to `c ≫ F f`. -/
@[simp]
lemma mapExtPrecomp_mk₀ {Y : C} (f : P ⟶ Y) :
    F.mapExtPrecomp c Y 0 (Ext.mk₀ f) = (Ext.mk₀ (c ≫ F.map f) : Ext.{w'} _ _ 0) := by
  rw [mapExtPrecomp_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is compatible with composition with a class in
`Extᵐ(Y, Z)`. -/
lemma mapExtPrecomp_comp {Y Z : C} {n m p : ℕ} (x : Ext.{w} P Y n) (y : Ext.{w} Y Z m)
    (h : n + m = p) :
    F.mapExtPrecomp c Z p (x.comp y h) =
      (F.mapExtPrecomp c Y n x).comp (y.mapExactFunctor F) h := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- The map which an exact functor induces on `Ext` does not depend on the universe of the source
groups. -/
@[simp]
lemma _root_.CategoryTheory.Abelian.Ext.mapExactFunctor_chgUniv [HasExt.{w₁} C] {X Y : C} {n : ℕ}
    (x : Ext.{w} X Y n) :
    ((Ext.chgUniv.{w₁} x).mapExactFunctor F : Ext.{w'} _ _ n) = x.mapExactFunctor F := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  ext
  rw [Ext.mapExactFunctor_hom, Ext.mapExactFunctor_hom, Ext.hom, Ext.homEquiv_chgUniv]

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` does not depend on the universe of the source group. -/
@[simp]
lemma mapExtPrecomp_chgUniv [HasExt.{w₁} C] {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    mapExtPrecomp.{w₁, w'} F c Y n (Ext.chgUniv.{w₁} x) = mapExtPrecomp.{w, w'} F c Y n x := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_chgUniv]

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is `R`-linear when `F` is. -/
@[simp]
lemma mapExtPrecomp_smul {R : Type*} [Ring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [F.Linear R] {Y : C} {n : ℕ} (r : R) (x : Ext.{w} P Y n) :
    F.mapExtPrecomp c Y n (r • x) = r • (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n) := by
  simp only [mapExtPrecomp_apply, mapExactFunctor_smul, Ext.comp_smul]

attribute [local instance] Ext.subsingleton_of_injective in
/-- **Dimension shifting for maps on `Ext`.** Suppose that `C` has enough injectives, that
`f ↦ c ≫ F f` is a bijection from `P ⟶ Y` to `Q ⟶ F Y` for all `Y`, and that
`Extⁿ⁺¹(Q, F I) = 0` for all injective objects `I`. Then `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is bijective
in every degree. -/
theorem mapExtPrecomp_bijective [EnoughInjectives C]
    (h₀ : ∀ Y : C, Function.Bijective fun f : P ⟶ Y ↦ c ≫ F.map f)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{w'} Q (F.obj I) (n + 1)))
    (Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtPrecomp c Y n : Ext.{w} P Y n →+ Ext.{w'} Q (F.obj Y) n) := by
  induction n generalizing Y with
  | zero =>
    have h : (F.mapExtPrecomp c Y 0 : Ext.{w} P Y 0 → Ext.{w'} Q (F.obj Y) 0) ∘ Ext.mk₀ =
        Ext.mk₀ ∘ fun f ↦ c ≫ F.map f :=
      funext fun f ↦ F.mapExtPrecomp_mk₀ c f
    refine (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective P Y)).1 ?_
    rw [h]
    exact (Ext.mk₀_bijective _ _).comp (h₀ Y)
  | succ n hn =>
    let S := TauCeti.injectiveCokernelSequence Y
    have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact Y
    have hS' : (S.map F).ShortExact := hS.map_of_exact F
    have := hI S.X₂ n
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (F.mapExtPrecomp c S.X₂ n) (F.mapExtPrecomp c S.X₃ n) (F.mapExtPrecomp c S.X₁ (n + 1))
      (AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddCommGrpCat.hom_ofHom,
          AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply, mapExtPrecomp_comp,
          Ext.mapExactFunctor_mk₀, ShortComplex.map_g])
      (AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddCommGrpCat.hom_ofHom,
          AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply, mapExtPrecomp_comp,
          Ext.mapExactFunctor_extClass _ hS])
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS' n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (Subsingleton.elim _ _) rfl)
      (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ hS' y₁ (Subsingleton.elim (α := Ext.{w'} Q
        (F.obj S.X₂) (n + 1)) _ _) rfl)

/-- The isomorphism `Extⁿ(P, Y) ≃+ Extⁿ(Q, F Y)` under the assumptions of
`CategoryTheory.Functor.mapExtPrecomp_bijective`. -/
noncomputable def mapExtPrecompEquiv [EnoughInjectives C]
    (h₀ : ∀ Y : C, Function.Bijective fun f : P ⟶ Y ↦ c ≫ F.map f)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{w'} Q (F.obj I) (n + 1)))
    (Y : C) (n : ℕ) :
    Ext.{w} P Y n ≃+ Ext.{w'} Q (F.obj Y) n :=
  AddEquiv.ofBijective _ (F.mapExtPrecomp_bijective c h₀ hI Y n)

@[simp]
lemma mapExtPrecompEquiv_apply [EnoughInjectives C]
    (h₀ : ∀ Y : C, Function.Bijective fun f : P ⟶ Y ↦ c ≫ F.map f)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{w'} Q (F.obj I) (n + 1)))
    {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    F.mapExtPrecompEquiv c h₀ hI Y n x = F.mapExtPrecomp c Y n x :=
  (rfl)

/-- The isomorphism `Extⁿ(P, Y) ≃+ Extⁿ(Q, F Y)` is compatible with composition with a class in
`Extᵐ(Y, Z)`. -/
lemma mapExtPrecompEquiv_comp [EnoughInjectives C]
    (h₀ : ∀ Y : C, Function.Bijective fun f : P ⟶ Y ↦ c ≫ F.map f)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{w'} Q (F.obj I) (n + 1)))
    {Y Z : C} {n m p : ℕ} (x : Ext.{w} P Y n) (y : Ext.{w} Y Z m) (h : n + m = p) :
    F.mapExtPrecompEquiv c h₀ hI Z p (x.comp y h) =
      (F.mapExtPrecompEquiv c h₀ hI Y n x).comp (y.mapExactFunctor F) h :=
  F.mapExtPrecomp_comp c x y h

end CategoryTheory.Functor
