/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.DerivedCategory.MapShiftedHomSingle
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
`F` need not preserve injective objects. The proof of this criterion adapts the one of Mathlib's
`CategoryTheory.Functor.mapExt_bijective_of_preservesInjectiveObjects` by Nailin Guan to a functor
that need not be fully faithful or preserve injective objects.

## Main declarations

* `CategoryTheory.Functor.mapExtPrecomp`: the map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)`.
* `CategoryTheory.Functor.mapExtPrecomp_hom`: its description in the derived categories.
* `CategoryTheory.Functor.mapExtPrecomp_id`: the identity functor and the identity morphism give
  the identity.
* `CategoryTheory.Functor.mapExtPrecomp_comp`: naturality for `Ext` classes in the second variable.
* `CategoryTheory.Functor.mapExtPrecomp_extClass_comp`: compatibility with the connecting maps in
  the first variable.
* `CategoryTheory.Functor.mapExtPrecomp_mk₀_comp`: compatibility with morphisms in the first
  variable.
* `CategoryTheory.Functor.mk₀_comp_mapExtPrecomp`: compatibility with precomposition in the target.
* `CategoryTheory.Functor.mapExtPrecomp_mapExtPrecomp`: compatibility with composition of functors.
* `CategoryTheory.Functor.mapExtPrecomp_comp_mk₀_natTransApp`: compatibility with natural
  transformations of functors.
* `CategoryTheory.Functor.mapExtPrecomp_bijective`: the criterion for bijectivity.
* `CategoryTheory.Functor.mapExtPrecompEquiv`: the resulting isomorphism.
-/

public section

open CategoryTheory Limits Abelian

universe w w' w₁ w₂ v v' v₂ u u' u₂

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

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is given in the derived categories by
`CategoryTheory.Functor.mapShiftedHomSingle`, up to the identification of the derived functor of `F`
on `Y` placed in degree `0` with `F Y`. -/
lemma mapExtPrecomp_hom [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] {Y : C} {n : ℕ}
    (x : Ext.{w} P Y n) :
    (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n).hom ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app Y)⟦(n : ℤ)⟧' =
      F.mapShiftedHomSingle c _ n x.hom := by
  rw [mapExtPrecomp_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.mapExactFunctor_hom,
    mapShiftedHomSingle_apply]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(P, Y)` given by the identity functor and the identity of `P` is the
identity. -/
@[simp]
lemma mapExtPrecomp_id (Y : C) (n : ℕ) :
    (𝟭 C).mapExtPrecomp (𝟙 P) Y n = AddMonoidHom.id (Ext.{w} P Y n) := by
  ext x : 1
  rw [mapExtPrecomp_apply, Ext.id_mapExactFunctor]
  exact Ext.mk₀_id_comp x

/-- In degree `0`, the map `Ext⁰(P, Y) ⟶ Ext⁰(Q, F Y)` sends `f : P ⟶ Y` to `c ≫ F f`. -/
@[simp]
lemma mapExtPrecomp_mk₀ {Y : C} (f : P ⟶ Y) :
    F.mapExtPrecomp c Y 0 (Ext.mk₀ f) = (Ext.mk₀ (c ≫ F.map f) : Ext.{w'} _ _ 0) := by
  rw [mapExtPrecomp_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- In degree `0`, under the identification of `Ext⁰` with morphisms, the map
`Ext⁰(P, Y) ⟶ Ext⁰(Q, F Y)` is `f ↦ c ≫ F f`. -/
@[simp]
lemma addEquiv₀_mapExtPrecomp {Y : C} (x : Ext.{w} P Y 0) :
    Ext.addEquiv₀ (F.mapExtPrecomp c Y 0 x : Ext.{w'} Q (F.obj Y) 0) =
      c ≫ F.map (Ext.addEquiv₀ x) := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [AddEquiv.apply_symm_apply, Ext.addEquiv₀_symm_apply, mapExtPrecomp_mk₀,
    ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is compatible with composition with a class in
`Extᵐ(Y, Z)`. -/
lemma mapExtPrecomp_comp {Y Z : C} {n m p : ℕ} (x : Ext.{w} P Y n) (y : Ext.{w} Y Z m)
    (h : n + m = p) :
    F.mapExtPrecomp c Z p (x.comp y h) =
      (F.mapExtPrecomp c Y n x).comp (y.mapExactFunctor F) h := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- Precomposing a class with `f : P ⟶ P'` before applying the map on `Ext` given by
`c : Q ⟶ F P` is the map given by the morphism `Q ⟶ F P ⟶ F P'`. -/
lemma mapExtPrecomp_mk₀_comp {P' Y : C} {n : ℕ} (f : P ⟶ P') (x : Ext.{w} P' Y n) :
    F.mapExtPrecomp c Y n ((Ext.mk₀ f).comp x (zero_add n)) =
      (F.mapExtPrecomp (c ≫ F.map f) Y n x : Ext.{w'} Q (F.obj Y) n) := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc]

/-- The map on `Ext` given by `c : Q ⟶ F P`, followed by precomposition with `g : Q' ⟶ Q`, is the
map given by the morphism `Q' ⟶ Q ⟶ F P`. -/
lemma mk₀_comp_mapExtPrecomp {Q' : D} (g : Q' ⟶ Q) {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    (Ext.mk₀ g).comp (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n) (zero_add n) =
      F.mapExtPrecomp (g ≫ c) Y n x := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mk₀_comp_mk₀_assoc]

/-- The maps on `Ext` given by an exact functor `F` commute with the connecting maps
`Extⁿ(X₁, Y) ⟶ Extⁿ⁺¹(X₃, Y)` in the first variable, for a morphism `φ : S' ⟶ F S` of short exact
sequences: the map given by `φ.τ₃` sends the product of the extension class of `S` with `x` to the
product of the extension class of `S'` with the image of `x` under the map given by `φ.τ₁`. -/
lemma mapExtPrecomp_extClass_comp {S : ShortComplex C} (hS : S.ShortExact) {S' : ShortComplex D}
    (hS' : S'.ShortExact) (φ : S' ⟶ S.map F) {Y : C} {n m : ℕ} (h : 1 + n = m)
    (x : Ext.{w} S.X₁ Y n) :
    F.mapExtPrecomp φ.τ₃ Y m (hS.extClass.comp x h) =
      hS'.extClass.comp (F.mapExtPrecomp φ.τ₁ Y n x : Ext.{w'} S'.X₁ (F.obj Y) n) h := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass]
  exact hS'.mk₀_τ₃_comp_extClass_comp (hS.map_of_exact F) φ h (x.mapExactFunctor F)

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)` is natural in `Y`. -/
lemma mapExtPrecomp_comp_mk₀ {Y Z : C} {n : ℕ} (x : Ext.{w} P Y n) (f : Y ⟶ Z) :
    F.mapExtPrecomp c Z n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n).comp (Ext.mk₀ (F.map f))
        (add_zero n) := by
  rw [mapExtPrecomp_comp, Ext.mapExactFunctor_mk₀]

/-- The map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F Y)`, followed by a natural transformation `τ : F ⟶ F'`, is the
map `Extⁿ(P, Y) ⟶ Extⁿ(Q, F' Y)` for the morphism `Q ⟶ F P ⟶ F' P`. -/
lemma mapExtPrecomp_comp_mk₀_natTransApp {F' : C ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (τ : F ⟶ F') {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n).comp (Ext.mk₀ (τ.app Y)) (add_zero n) =
      F'.mapExtPrecomp (c ≫ τ.app P) Y n x := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀]

/-- Applying the maps on `Ext` given by `(F, c)` and by `(G, d)` in succession is the map given by
the composite functor and the morphism `R ⟶ G Q ⟶ G (F P)`. -/
lemma mapExtPrecomp_mapExtPrecomp {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {R : E}
    (d : R ⟶ G.obj Q) {Y : C} {n : ℕ} (x : Ext.{w} P Y n) :
    G.mapExtPrecomp d (F.obj Y) n (F.mapExtPrecomp c Y n x : Ext.{w'} Q (F.obj Y) n) =
      ((F ⋙ G).mapExtPrecomp (d ≫ G.map c) Y n x : Ext.{w₂} R (G.obj (F.obj Y)) n) := by
  rw [mapExtPrecomp_apply, mapExtPrecomp_apply, mapExtPrecomp_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, Ext.comp_mapExactFunctor]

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
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.flip_apply,
          Ext.bilinearComp_apply_apply, mapExtPrecomp_comp,
          Ext.mapExactFunctor_mk₀, ShortComplex.map_g])
      (AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.flip_apply,
          Ext.bilinearComp_apply_apply, mapExtPrecomp_comp,
          Ext.mapExactFunctor_extClass _ hS])
      (TauCeti.exact_postcomp₃ hS P n (n + 1) rfl) (TauCeti.exact_postcomp₃ hS' Q n (n + 1) rfl)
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

end CategoryTheory.Functor
