/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CategoryTheory.Monoidal.DavydovYetter.Basic
public import TauCeti.CategoryTheory.Monoidal.Derivation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Davydov–Yetter cohomology in low degrees

Let `F : C ⥤ D` be a monoidal functor into an `R`-linear monoidal category with `R`-bilinear
tensor product. This file describes the Davydov–Yetter complex `C_DY(F)` of `F` with trivial
coefficients (both coefficients the tensor unit of the relative centre) in degrees `0` and `1`,
and computes its first cohomology.

* A `0`-cochain is a morphism `𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D`, that is an endomorphism of the tensor
  unit (`CategoryTheory.Functor.davydovYetterCochainZeroEquiv`).
* A `1`-cochain is a natural transformation `𝟙_ D ⊗ (F X ⊗ 𝟙_ D) ⟶ (F X ⊗ 𝟙_ D) ⊗ 𝟙_ D`, that is
  a natural endomorphism of `F` (`CategoryTheory.Functor.davydovYetterCochainOneEquiv`).
* The differential of the `0`-cochain of `f : 𝟙_ D ⟶ 𝟙_ D` is the `1`-cochain of the inner
  derivation of `f` (`CategoryTheory.Functor.davydovYetterComplex_d_zero_one`).
* The `1`-cochain of `θ : F ⟶ F` is a cocycle if and only if `θ` is a derivation, that is
  `μ X Y ≫ θ_{X ⊗ Y} = (θ_X ▷ F Y + F X ◁ θ_Y) ≫ μ X Y`
  (`CategoryTheory.Functor.davydovYetterComplex_d_one_two_eq_zero_iff`).

Hence `H_DY¹(F)` is the module of derivations of `F` modulo inner derivations
(`CategoryTheory.Functor.davydovYetterHomologyOneIso`). When every endomorphism of the tensor
unit of `D` is a scalar, for instance when `F` is the identity of a fusion category over an
algebraically closed field `R` (`TauCeti.bijective_algebraMap_end_of_simple`), the degree-`0`
differential vanishes
(`CategoryTheory.Functor.davydovYetterComplex_d_zero_one_eq_zero`) and `H_DY¹(F)` is the module
of derivations (`CategoryTheory.Functor.davydovYetterHomologyOneIsoOfSurjective`).

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Remark 3.7.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

/-!
### Unitor identities

The cochains below are conjugate to morphisms in `D` by unitors. The following identities are
stated for arbitrary objects standing for the values of `F` and of its tensor powers, so that
their proofs do not depend on the definitional unfolding of the tensor powers.
-/

section Coherence

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

private theorem zeroCochain_naturality_aux (c : 𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D) :
    𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ c = c ≫ 𝟙 (𝟙_ D) ▷ 𝟙_ D := by
  simp

private theorem oneCochain_naturality_aux {A A' : D} (a : A ⟶ A') (t : A ⟶ A) (t' : A' ⟶ A')
    (h : a ≫ t' = t ≫ a) :
    𝟙_ D ◁ (a ⊗ₘ 𝟙 (𝟙_ D)) ≫ (λ_ (A' ⊗ 𝟙_ D)).hom ≫ t' ▷ 𝟙_ D ≫ (ρ_ (A' ⊗ 𝟙_ D)).inv =
      ((λ_ (A ⊗ 𝟙_ D)).hom ≫ t ▷ 𝟙_ D ≫ (ρ_ (A ⊗ 𝟙_ D)).inv) ≫ (a ⊗ₘ 𝟙 (𝟙_ D)) ▷ 𝟙_ D := by
  rw [tensorHom_id, leftUnitor_naturality_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, Category.assoc, Category.assoc, rightUnitor_inv_naturality]

private theorem oneCochain_inv_naturality_aux {A A' : D} (a : A ⟶ A')
    (c : 𝟙_ D ⊗ (A ⊗ 𝟙_ D) ⟶ (A ⊗ 𝟙_ D) ⊗ 𝟙_ D) (c' : 𝟙_ D ⊗ (A' ⊗ 𝟙_ D) ⟶ (A' ⊗ 𝟙_ D) ⊗ 𝟙_ D)
    (h : 𝟙_ D ◁ (a ⊗ₘ 𝟙 (𝟙_ D)) ≫ c' = c ≫ (a ⊗ₘ 𝟙 (𝟙_ D)) ▷ 𝟙_ D) :
    a ≫ (ρ_ A').inv ≫ (λ_ (A' ⊗ 𝟙_ D)).inv ≫ c' ≫ (ρ_ (A' ⊗ 𝟙_ D)).hom ≫ (ρ_ A').hom =
      ((ρ_ A).inv ≫ (λ_ (A ⊗ 𝟙_ D)).inv ≫ c ≫ (ρ_ (A ⊗ 𝟙_ D)).hom ≫ (ρ_ A).hom) ≫ a := by
  rw [tensorHom_id] at h
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, reassoc_of% h,
    rightUnitor_naturality_assoc, rightUnitor_naturality, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc]

private theorem oneCochain_left_inv_aux {A : D} (t : A ⟶ A) :
    (ρ_ A).inv ≫ (λ_ (A ⊗ 𝟙_ D)).inv ≫ ((λ_ (A ⊗ 𝟙_ D)).hom ≫ t ▷ 𝟙_ D ≫ (ρ_ (A ⊗ 𝟙_ D)).inv) ≫
      (ρ_ (A ⊗ 𝟙_ D)).hom ≫ (ρ_ A).hom = t := by
  simp

private theorem oneCochain_right_inv_aux {A : D} (c : 𝟙_ D ⊗ (A ⊗ 𝟙_ D) ⟶ (A ⊗ 𝟙_ D) ⊗ 𝟙_ D) :
    (λ_ (A ⊗ 𝟙_ D)).hom ≫
      ((ρ_ A).inv ≫ (λ_ (A ⊗ 𝟙_ D)).inv ≫ c ≫ (ρ_ (A ⊗ 𝟙_ D)).hom ≫ (ρ_ A).hom) ▷ 𝟙_ D ≫
        (ρ_ (A ⊗ 𝟙_ D)).inv = c := by
  simp

private theorem zeroCochain_cofaceZero_aux (A : D) (f : 𝟙_ D ⟶ 𝟙_ D) :
    (α_ (𝟙_ D) A (𝟙_ D)).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ D ≫ (α_ A (𝟙_ D) (𝟙_ D)).hom ≫
      A ◁ ((λ_ (𝟙_ D)).hom ≫ f ≫ (ρ_ (𝟙_ D)).inv) ≫ (α_ A (𝟙_ D) (𝟙_ D)).inv =
    (λ_ (A ⊗ 𝟙_ D)).hom ≫ ((ρ_ A).inv ≫ A ◁ f ≫ (ρ_ A).hom) ▷ 𝟙_ D ≫ (ρ_ (A ⊗ 𝟙_ D)).inv := by
  monoidal

private theorem zeroCochain_cofaceLast_aux (A : D) (f : 𝟙_ D ⟶ 𝟙_ D) :
    𝟙_ D ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ (𝟙_ D) (𝟙_ D) A).inv ≫
      ((λ_ (𝟙_ D)).hom ≫ f ≫ (ρ_ (𝟙_ D)).inv) ▷ A ≫ (α_ (𝟙_ D) (𝟙_ D) A).hom ≫
      𝟙_ D ◁ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (α_ (𝟙_ D) A (𝟙_ D)).inv ≫
      ((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ D =
    (λ_ (A ⊗ 𝟙_ D)).hom ≫ ((λ_ A).inv ≫ f ▷ A ≫ (λ_ A).hom) ▷ 𝟙_ D ≫ (ρ_ (A ⊗ 𝟙_ D)).inv := by
  monoidal

private theorem oneCochain_cofaceZero_aux (A B : D) (t : B ⟶ B) :
    (α_ (𝟙_ D) A (B ⊗ 𝟙_ D)).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ▷ (B ⊗ 𝟙_ D) ≫
      (α_ A (𝟙_ D) (B ⊗ 𝟙_ D)).hom ≫
      A ◁ ((λ_ (B ⊗ 𝟙_ D)).hom ≫ t ▷ 𝟙_ D ≫ (ρ_ (B ⊗ 𝟙_ D)).inv) ≫
      (α_ A (B ⊗ 𝟙_ D) (𝟙_ D)).inv =
    ((λ_ (A ⊗ (B ⊗ 𝟙_ D))).hom ≫ A ◁ (ρ_ B).hom) ≫ A ◁ t ≫
      (A ◁ (ρ_ B).inv ≫ (ρ_ (A ⊗ (B ⊗ 𝟙_ D))).inv) := by
  monoidal

private theorem oneCochain_cofaceInner_aux (A B M : D) (m : A ⊗ B ⟶ M) (t : M ⟶ M)
    (d : M ⟶ A ⊗ B) :
    𝟙_ D ◁ ((α_ A B (𝟙_ D)).inv ≫ m ▷ 𝟙_ D) ≫
      ((λ_ (M ⊗ 𝟙_ D)).hom ≫ t ▷ 𝟙_ D ≫ (ρ_ (M ⊗ 𝟙_ D)).inv) ≫
      (d ▷ 𝟙_ D ≫ (α_ A B (𝟙_ D)).hom) ▷ 𝟙_ D =
    ((λ_ (A ⊗ (B ⊗ 𝟙_ D))).hom ≫ A ◁ (ρ_ B).hom) ≫ (m ≫ t ≫ d) ≫
      (A ◁ (ρ_ B).inv ≫ (ρ_ (A ⊗ (B ⊗ 𝟙_ D))).inv) := by
  monoidal

private theorem oneCochain_cofaceLast_aux (A B : D) (t : A ⟶ A) :
    𝟙_ D ◁ (A ◁ ((ρ_ B).hom ≫ (λ_ B).inv) ≫ (α_ A (𝟙_ D) B).inv) ≫
      (α_ (𝟙_ D) (A ⊗ 𝟙_ D) B).inv ≫
      ((λ_ (A ⊗ 𝟙_ D)).hom ≫ t ▷ 𝟙_ D ≫ (ρ_ (A ⊗ 𝟙_ D)).inv) ▷ B ≫
      (α_ (A ⊗ 𝟙_ D) (𝟙_ D) B).hom ≫ (A ⊗ 𝟙_ D) ◁ ((λ_ B).hom ≫ (ρ_ B).inv) ≫
      (α_ (A ⊗ 𝟙_ D) B (𝟙_ D)).inv ≫
      ((α_ A (𝟙_ D) B).hom ≫ A ◁ ((λ_ B).hom ≫ (ρ_ B).inv)) ▷ 𝟙_ D =
    ((λ_ (A ⊗ (B ⊗ 𝟙_ D))).hom ≫ A ◁ (ρ_ B).hom) ≫ t ▷ B ≫
      (A ◁ (ρ_ B).inv ≫ (ρ_ (A ⊗ (B ⊗ 𝟙_ D))).inv) := by
  monoidal

end Coherence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

section Ring

variable (R : Type*) [Ring R] [CategoryTheory.Linear R D] [MonoidalLinear R D] (F : C ⥤ D)
  [F.Monoidal]

/-- The Davydov–Yetter `0`-cochains with trivial coefficients are the endomorphisms of the tensor
unit: `f` corresponds to the morphism `𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D` conjugate to it by the
unitors. -/
noncomputable def davydovYetterCochainZeroEquiv :
    (𝟙_ D ⟶ 𝟙_ D) ≃ₗ[R] F.DavydovYetterCochain (𝟙_ F.RelativeCenter) (𝟙_ F.RelativeCenter) 0 where
  toFun f :=
    { app _ := (λ_ (𝟙_ D)).hom ≫ f ≫ (ρ_ (𝟙_ D)).inv
      naturality _ _ _ := zeroCochain_naturality_aux _ }
  invFun c := (λ_ (𝟙_ D)).inv ≫ c.app Fin.elim0 ≫ (ρ_ (𝟙_ D)).hom
  map_add' f g := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    simp only [NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    simp only [NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]
  left_inv f := by simp
  right_inv c := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
    simp

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
@[simp]
theorem davydovYetterCochainZeroEquiv_apply_app (f : 𝟙_ D ⟶ 𝟙_ D) (x : Fin 0 → C) :
    (davydovYetterCochainZeroEquiv R F f).app x = (λ_ (𝟙_ D)).hom ≫ f ≫ (ρ_ (𝟙_ D)).inv :=
  (rfl)

omit [MonoidalPreadditive D] [MonoidalLinear R D] in
@[simp]
theorem davydovYetterCochainZeroEquiv_symm_apply
    (c : F.DavydovYetterCochain (𝟙_ F.RelativeCenter) (𝟙_ F.RelativeCenter) 0) :
    (davydovYetterCochainZeroEquiv R F).symm c =
      (λ_ (𝟙_ D)).inv ≫ c.app Fin.elim0 ≫ (ρ_ (𝟙_ D)).hom :=
  (rfl)

/-- The Davydov–Yetter `1`-cochains with trivial coefficients are the natural endomorphisms of `F`:
`θ` corresponds to the family `𝟙_ D ⊗ (F X ⊗ 𝟙_ D) ⟶ (F X ⊗ 𝟙_ D) ⊗ 𝟙_ D` conjugate to `θ_X` by
the unitors. -/
noncomputable def davydovYetterCochainOneEquiv :
    (F ⟶ F) ≃ₗ[R] F.DavydovYetterCochain (𝟙_ F.RelativeCenter) (𝟙_ F.RelativeCenter) 1 where
  toFun θ :=
    { app x := (λ_ (F.obj (x 0) ⊗ 𝟙_ D)).hom ≫ θ.app (x 0) ▷ 𝟙_ D ≫ (ρ_ (F.obj (x 0) ⊗ 𝟙_ D)).inv
      naturality _ _ g := oneCochain_naturality_aux _ _ _ (θ.naturality (g 0)) }
  invFun c :=
    { app X := (ρ_ (F.obj X)).inv ≫ (λ_ (F.obj X ⊗ 𝟙_ D)).inv ≫ c.app (fun _ ↦ X) ≫
        (ρ_ (F.obj X ⊗ 𝟙_ D)).hom ≫ (ρ_ (F.obj X)).hom
      naturality _ _ g := oneCochain_inv_naturality_aux _ _ _ (c.naturality fun _ ↦ g) }
  map_add' θ θ' := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    simp only [NatTrans.app_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' r θ := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    simp only [NatTrans.app_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]
  left_inv θ := NatTrans.ext (funext fun _ ↦ oneCochain_left_inv_aux _)
  right_inv c := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    obtain ⟨X, rfl⟩ : ∃ X, x = fun _ ↦ X := ⟨x 0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
    exact oneCochain_right_inv_aux _

@[simp]
theorem davydovYetterCochainOneEquiv_apply_app (θ : F ⟶ F) (x : Fin 1 → C) :
    (davydovYetterCochainOneEquiv R F θ).app x =
      (λ_ (F.obj (x 0) ⊗ 𝟙_ D)).hom ≫ θ.app (x 0) ▷ 𝟙_ D ≫ (ρ_ (F.obj (x 0) ⊗ 𝟙_ D)).inv :=
  (rfl)

@[simp]
theorem davydovYetterCochainOneEquiv_symm_apply_app
    (c : F.DavydovYetterCochain (𝟙_ F.RelativeCenter) (𝟙_ F.RelativeCenter) 1) (X : C) :
    ((davydovYetterCochainOneEquiv R F).symm c).app X =
      (ρ_ (F.obj X)).inv ≫ (λ_ (F.obj X ⊗ 𝟙_ D)).inv ≫ c.app (fun _ ↦ X) ≫
        (ρ_ (F.obj X ⊗ 𝟙_ D)).hom ≫ (ρ_ (F.obj X)).hom :=
  (rfl)

open DavydovYetterCochain in
/-- The degree-`0` differential of the Davydov–Yetter complex with trivial coefficients sends an
endomorphism `f` of the tensor unit to its inner derivation. -/
theorem davydovYetterComplex_d_zero_one (f : 𝟙_ D ⟶ 𝟙_ D) :
    ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 0 1).hom (davydovYetterCochainZeroEquiv R F f) =
      davydovYetterCochainOneEquiv R F (innerDerivation R F f) := by
  rw [davydovYetterComplex_d_hom_apply, Fin.sum_univ_two]
  refine NatTrans.ext (funext fun x ↦ ?_)
  have h₀ : (cofaceZero (davydovYetterCochainZeroEquiv R F f)).app x =
      (λ_ (F.obj (x 0) ⊗ 𝟙_ D)).hom ≫
        ((ρ_ (F.obj (x 0))).inv ≫ F.obj (x 0) ◁ f ≫ (ρ_ (F.obj (x 0))).hom) ▷ 𝟙_ D ≫
        (ρ_ (F.obj (x 0) ⊗ 𝟙_ D)).inv := by
    simp only [cofaceZero_app, davydovYetterCochainZeroEquiv_apply_app,
      RelativeCenter.tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom]
    exact zeroCochain_cofaceZero_aux _ _
  have h₁ : (cofaceLast (davydovYetterCochainZeroEquiv R F f)).app x =
      (λ_ (F.obj (x 0) ⊗ 𝟙_ D)).hom ≫
        ((λ_ (F.obj (x 0))).inv ≫ f ▷ F.obj (x 0) ≫ (λ_ (F.obj (x 0))).hom) ▷ 𝟙_ D ≫
        (ρ_ (F.obj (x 0) ⊗ 𝟙_ D)).inv := by
    simp only [cofaceLast_app, davydovYetterCochainZeroEquiv_apply_app,
      RelativeCenter.tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom,
      tensorPowSuccIso_zero_inv_app, tensorPowSuccIso_zero_hom_app]
    exact zeroCochain_cofaceLast_aux _ _
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg, NatTrans.app_sub]
  rw [show (1 : Fin 2) = Fin.last 1 by decide, coface_last, coface_zero, h₀, h₁,
    davydovYetterCochainOneEquiv_apply_app, innerDerivation_apply_app, sub_whiskerRight,
    Preadditive.sub_comp, Preadditive.comp_sub]

open DavydovYetterCochain in
/-- The degree-`1` differential of the Davydov–Yetter complex with trivial coefficients, at the
`1`-cochain of a natural endomorphism `θ` of `F`: up to unitors, its component at `(X, Y)` is
`θ_X ▷ F Y + F X ◁ θ_Y - μ X Y ≫ θ_{X ⊗ Y} ≫ δ X Y`. -/
theorem davydovYetterComplex_d_one_two_app (θ : F ⟶ F) (x : Fin 2 → C) :
    (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 1 2).hom
        (davydovYetterCochainOneEquiv R F θ)).app x =
      ((λ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).hom ≫ F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).hom) ≫
        (θ.app (x 0) ▷ F.obj (x 1) + F.obj (x 0) ◁ θ.app (x 1) -
          μ F (x 0) (x 1) ≫ θ.app (x 0 ⊗ x 1) ≫ δ F (x 0) (x 1)) ≫
        (F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).inv ≫ (ρ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).inv) := by
  have h₀ : (cofaceZero (davydovYetterCochainOneEquiv R F θ)).app x =
      ((λ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).hom ≫ F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).hom) ≫
        F.obj (x 0) ◁ θ.app (x 1) ≫
        (F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).inv ≫ (ρ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).inv) := by
    simp only [cofaceZero_app, davydovYetterCochainOneEquiv_apply_app,
      RelativeCenter.tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom]
    exact oneCochain_cofaceZero_aux _ _ _
  have h₁ : (cofaceInner 0 (davydovYetterCochainOneEquiv R F θ)).app x =
      ((λ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).hom ≫ F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).hom) ≫
        (μ F (x 0) (x 1) ≫ θ.app (x 0 ⊗ x 1) ≫ δ F (x 0) (x 1)) ≫
        (F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).inv ≫ (ρ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).inv) := by
    simp only [cofaceInner_app, davydovYetterCochainOneEquiv_apply_app,
      tensorPowContractNthIso_zero_inv_app, tensorPowContractNthIso_zero_hom_app]
    exact oneCochain_cofaceInner_aux _ _ _ _ _ _
  have h₂ : (cofaceLast (davydovYetterCochainOneEquiv R F θ)).app x =
      ((λ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).hom ≫ F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).hom) ≫
        θ.app (x 0) ▷ F.obj (x 1) ≫
        (F.obj (x 0) ◁ (ρ_ (F.obj (x 1))).inv ≫ (ρ_ (F.obj (x 0) ⊗ (F.obj (x 1) ⊗ 𝟙_ D))).inv) := by
    simp only [cofaceLast_app, davydovYetterCochainOneEquiv_apply_app,
      RelativeCenter.tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom,
      tensorPowSuccIso_succ_inv_app, tensorPowSuccIso_succ_hom_app,
      tensorPowSuccIso_zero_inv_app, tensorPowSuccIso_zero_hom_app]
    exact oneCochain_cofaceLast_aux _ _ _
  rw [davydovYetterComplex_d_hom_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_one_sq, ← sub_eq_add_neg, NatTrans.app_add, NatTrans.app_sub]
  rw [show (1 : Fin 3) = (0 : Fin 1).castSucc.succ by decide, coface_castSucc_succ,
    show (2 : Fin 3) = Fin.last 2 by decide, coface_last, coface_zero, h₀, h₁, h₂]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
    Preadditive.comp_sub]
  abel

/-- The `1`-cochain of a natural endomorphism `θ` of `F` is a Davydov–Yetter cocycle if and only if
`θ` is a derivation of `F`. -/
theorem davydovYetterComplex_d_one_two_eq_zero_iff (θ : F ⟶ F) :
    ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 1 2).hom (davydovYetterCochainOneEquiv R F θ) = 0 ↔
      θ ∈ F.derivations R := by
  -- Both sides say that `θ_X ▷ F Y + F X ◁ θ_Y - μ X Y ≫ θ_{X ⊗ Y} ≫ δ X Y` vanishes.
  have key : ∀ X Y : C, θ.app X ▷ F.obj Y + F.obj X ◁ θ.app Y -
      μ F X Y ≫ θ.app (X ⊗ Y) ≫ δ F X Y = 0 ↔
        μ F X Y ≫ θ.app (X ⊗ Y) = (θ.app X ▷ F.obj Y + F.obj X ◁ θ.app Y) ≫ μ F X Y := by
    intro X Y
    rw [sub_eq_zero, ← Monoidal.μIso_hom, ← Monoidal.μIso_inv, ← Category.assoc,
      ← Iso.comp_inv_eq, eq_comm]
  rw [mem_derivations_iff]
  constructor
  · intro h X Y
    have hx : (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 1 2).hom
        (davydovYetterCochainOneEquiv R F θ)).app (Fin.cons X fun _ ↦ Y) = 0 := by
      rw [h]
      exact NatTrans.app_zero _
    rw [davydovYetterComplex_d_one_two_app, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at hx
    exact (key X Y).1 hx
  · intro h
    refine NatTrans.ext (funext fun x ↦ ?_)
    rw [davydovYetterComplex_d_one_two_app, (key (x 0) (x 1)).2 (h (x 0) (x 1)),
      Limits.zero_comp, Limits.comp_zero]
    exact (NatTrans.app_zero (F := F.tensorPow 2 ⋙ tensorLeft (𝟙_ D))
      (G := F.tensorPow 2 ⋙ tensorRight (𝟙_ D)) x).symm

/-- A `1`-cochain corresponds to a derivation of `F` if and only if it is a cocycle. -/
private theorem davydovYetterCochainOneEquiv_symm_mem_derivations_iff
    (c : F.DavydovYetterCochain (𝟙_ F.RelativeCenter) (𝟙_ F.RelativeCenter) 1) :
    (davydovYetterCochainOneEquiv R F).symm c ∈ F.derivations R ↔
      ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 1 2).hom c = 0 := by
  rw [← davydovYetterComplex_d_one_two_eq_zero_iff, LinearEquiv.apply_symm_apply]

/-- The degree-`1` Davydov–Yetter cocycles with trivial coefficients are the derivations of `F`. -/
private noncomputable def cyclesOneEquiv :
    LinearMap.ker ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).sc' 0 1 2).g.hom ≃ₗ[R]
      F.derivations R :=
  (davydovYetterCochainOneEquiv R F).symm.ofSubmodules _ _ <| Submodule.ext fun θ ↦ by
    refine ⟨?_, fun hθ ↦ ⟨davydovYetterCochainOneEquiv R F θ,
      (davydovYetterComplex_d_one_two_eq_zero_iff R F θ).2 hθ, LinearEquiv.symm_apply_apply _ _⟩⟩
    rintro ⟨c, hc, rfl⟩
    exact (davydovYetterCochainOneEquiv_symm_mem_derivations_iff R F c).2 hc

private theorem map_range_toCycles_cyclesOneEquiv :
    (LinearMap.range ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).sc' 0 1 2).moduleCatToCycles).map
      (cyclesOneEquiv R F).toLinearMap = LinearMap.range (innerDerivation R F) := by
  rw [← LinearMap.range_comp,
    ← LinearMap.range_comp_of_range_eq_top (innerDerivation R F)
      (LinearEquiv.range (davydovYetterCochainZeroEquiv R F).symm)]
  congr 1
  refine LinearMap.ext fun c ↦ Subtype.ext ?_
  obtain ⟨f, rfl⟩ := (davydovYetterCochainZeroEquiv R F).surjective c
  refine ((LinearEquiv.symm_apply_eq _).2 (davydovYetterComplex_d_zero_one R F f)).trans ?_
  exact congrArg (fun g ↦ (innerDerivation R F g : F ⟶ F))
    ((davydovYetterCochainZeroEquiv R F).symm_apply_apply f).symm

/-- The first Davydov–Yetter cohomology of a monoidal functor `F` with trivial coefficients is the
module of derivations of `F` modulo inner derivations. -/
noncomputable def davydovYetterHomologyOneIso :
    (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homology 1 ≅
      ModuleCat.of R (F.derivations R ⧸ LinearMap.range (innerDerivation R F)) :=
  (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).sc' 0 1 2).moduleCatHomologyIso ≪≫
    (Submodule.Quotient.equiv _ _ (cyclesOneEquiv R F)
      (map_range_toCycles_cyclesOneEquiv R F)).toModuleIso

/-- A degree-`1` Davydov–Yetter cocycle with trivial coefficients is the cochain of a derivation. -/
theorem davydovYetterCochainOneEquiv_symm_iCycles_mem_derivations
    (z : (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).cycles 1) :
    (davydovYetterCochainOneEquiv R F).symm
      (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).iCycles 1).hom z) ∈ F.derivations R := by
  refine (davydovYetterCochainOneEquiv_symm_mem_derivations_iff R F _).2 ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The isomorphism `davydovYetterHomologyOneIso` sends the cohomology class of a cocycle to the
class of the corresponding derivation. -/
theorem davydovYetterHomologyOneIso_hom_homologyπ_apply
    (z : (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).cycles 1) :
    (davydovYetterHomologyOneIso R F).hom
        (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homologyπ 1).hom z) =
      Submodule.Quotient.mk ⟨(davydovYetterCochainOneEquiv R F).symm
        (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).iCycles 1).hom z),
        davydovYetterCochainOneEquiv_symm_iCycles_mem_derivations R F z⟩ := by
  have h : (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homologyπ 1 ≫
      (davydovYetterHomologyOneIso R F).hom =
        ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom ≫
        ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).sc' 0 1 2).moduleCatCyclesIso.hom ≫
        ((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).sc' 0 1 2).moduleCatLeftHomologyData.π ≫
        (Submodule.Quotient.equiv _ _ (cyclesOneEquiv R F)
          (map_range_toCycles_cyclesOneEquiv R F)).toModuleIso.hom := by
    simp [davydovYetterHomologyOneIso]
  rw [← ModuleCat.comp_apply, h]
  simp only [ConcreteCategory.comp_apply]
  -- The quotient map and `cyclesOneEquiv` compute on representatives; it remains to identify the
  -- inclusion of the cycles.
  refine congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (davydovYetterCochainOneEquiv R F).symm ?_))
  refine (ShortComplex.moduleCatCyclesIso_hom_i_apply _ _).trans ?_
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesIsoSc'_hom_iCycles]

end Ring

section CommRing

variable (R : Type*) [CommRing R] [CategoryTheory.Linear R D] [MonoidalLinear R D] (F : C ⥤ D)
  [F.Monoidal]

/-- When every endomorphism of the tensor unit is a scalar, the degree-`0` differential of the
Davydov–Yetter complex with trivial coefficients vanishes. -/
theorem davydovYetterComplex_d_zero_one_eq_zero
    (h : Function.Surjective (algebraMap R (End (𝟙_ D)))) :
    (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).d 0 1 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨f, rfl⟩ := (davydovYetterCochainZeroEquiv R F).surjective c
  rw [davydovYetterComplex_d_zero_one,
    LinearMap.range_eq_bot.1 (range_innerDerivation_eq_bot R F h), LinearMap.zero_apply,
    ZeroMemClass.coe_zero, map_zero, ModuleCat.hom_zero]
  exact (LinearMap.zero_apply _).symm

/-- When every endomorphism of the tensor unit is a scalar, the first Davydov–Yetter cohomology of
`F` with trivial coefficients is the module of derivations of `F`. -/
noncomputable def davydovYetterHomologyOneIsoOfSurjective
    (h : Function.Surjective (algebraMap R (End (𝟙_ D)))) :
    (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homology 1 ≅ ModuleCat.of R (F.derivations R) :=
  davydovYetterHomologyOneIso R F ≪≫
    (Submodule.quotEquivOfEqBot _ (range_innerDerivation_eq_bot R F h)).toModuleIso

/-- The isomorphism `davydovYetterHomologyOneIsoOfSurjective` sends the cohomology class of a
cocycle to the corresponding derivation. -/
theorem davydovYetterHomologyOneIsoOfSurjective_hom_homologyπ_apply
    (h : Function.Surjective (algebraMap R (End (𝟙_ D))))
    (z : (F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).cycles 1) :
    (davydovYetterHomologyOneIsoOfSurjective R F h).hom
        (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).homologyπ 1).hom z) =
      ⟨(davydovYetterCochainOneEquiv R F).symm
        (((F.davydovYetterComplex R (𝟙_ _) (𝟙_ _)).iCycles 1).hom z),
        davydovYetterCochainOneEquiv_symm_iCycles_mem_derivations R F z⟩ := by
  rw [davydovYetterHomologyOneIsoOfSurjective, Iso.trans_hom, ConcreteCategory.comp_apply,
    davydovYetterHomologyOneIso_hom_homologyπ_apply]
  exact Submodule.quotEquivOfEqBot_apply_mk _ (range_innerDerivation_eq_bot R F h) _

end CommRing

end CategoryTheory.Functor
