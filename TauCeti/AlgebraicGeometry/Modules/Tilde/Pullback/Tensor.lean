/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Hom

/-!
# Sections of the pullback of a tensor product of modules

Let `f : X ⟶ Spec R` be a morphism and `M`, `N` modules over `R`. The functor `M ↦ f^* M~` is strong
monoidal. We show that its comparison `f^* (M ⊗ N)~ ⟶ f^* M~ ⊗ f^* N~` sends the section over an
open `U` given by `m ⊗ n` to the tensor of the sections given by `m` and `n`.

The pure tensor formulas and the comparison criterion are adapted from Richard Eager's
unpublished Lean formalization of Grassmannians.

## Main results

* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackTildeSections`: the statement for the pullback.
* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackTildeToSections_mul_tmul`: the formula for sections
  scaled by two local functions.
* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackTildeToSections_distribBaseChange_symm_tmul`:
  the formula for any two elements after extension of scalars to `Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTilde_comp_δ_eq_δ_comp_tensorHom`: a criterion on pure
  tensors for compatibility of a morphism with the comparisons.
-/

public section

universe u

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal Scheme.Modules

variable {R : CommRingCat.{u}}

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- The comparison `f^* (M ⊗ N)~ ⟶ f^* M~ ⊗ f^* N~` sends the section over `U` given by `m ⊗ₜ n` to
the tensor of the sections given by `m` and `n`. -/
@[simp↓]
theorem δ_app_pullbackTildeSections (M N : ModuleCat.{u} R) (U : X.Opens) (m : M) (n : N) :
    (δ (tilde.functor R ⋙ Modules.pullback f) M N).app U
        (f.pullbackTildeSections (M ⊗ N) U (m ⊗ₜ n)) =
      tmulRight ((Modules.pullback f).obj (tilde M)) (f.pullbackTildeSections N U n)
        (f.pullbackTildeSections M U m) := by
  have h := f.pullbackSectionsLE_naturality (tilde (M ⊗ N)) ⊤ U le_top (δ (tilde.functor R) M N)
    (tildeToTop (M ⊗ N) (m ⊗ₜ n))
  rw [comp_δ, Scheme.Modules.Hom.comp_app]
  -- The composite functor sends a module to the pullback of its tilde module.
  erw [ModuleCat.comp_apply,
    pullbackTildeSections_apply, pullbackTildeSections_apply, pullbackTildeSections_apply]
  refine (congrArg ((δ (Modules.pullback f) _ _).app U) h).trans ?_
  refine (congrArg
    (fun s ↦ (δ (Modules.pullback f) _ _).app U (f.pullbackSectionsLE _ ⊤ U le_top s))
    (show (δ (tilde.functor R) M N).app ⊤ (tildeToTop (M ⊗ N) (m ⊗ₜ n)) =
        tmulRight (tilde M) (tildeToTop N n) (tildeToTop M m) by
      -- `tildeToTop` abbreviates `tilde.toOpen` at the top open. The tensor map of sections
      -- evaluates the tensor map of the forgetful functor at this open.
      rw [tmulRight_apply]
      exact TauCeti.AlgebraicGeometry.tilde_δ_app_top_toOpen M N m n)).trans ?_
  exact f.δ_app_pullbackSectionsLE_tmulRight (tilde M) (tilde N) U le_top _ _

/-- The comparison sends `a * b` times the section given by `m ⊗ₜ n` to the tensor of the
sections given by `m` and `n` scaled by `a` and `b` respectively. -/
@[simp↓]
theorem δ_app_pullbackTildeToSections_mul_tmul (M N : ModuleCat.{u} R) (U : X.Opens)
    (a b : Γ(X, U)) (m : M) (n : N) :
    letI := f.sectionsAlgebra U
    (δ (tilde.functor R ⋙ Modules.pullback f) M N).app U
        (f.pullbackTildeToSections (M ⊗ N) U ((a * b) ⊗ₜ (m ⊗ₜ n))) =
      tmulRight ((Modules.pullback f).obj (tilde M)) (f.pullbackTildeToSections N U (b ⊗ₜ n))
        (f.pullbackTildeToSections M U (a ⊗ₜ m)) := by
  let := f.sectionsAlgebra U
  rw [pullbackTildeToSections_tmul, pullbackTildeToSections_tmul, pullbackTildeToSections_tmul]
  rw [tmulRight_smul, LinearMap.map_smul, smul_smul, mul_comm a b]
  exact (Scheme.Modules.Hom.app_smul _ _ _).trans
    (congrArg _ (f.δ_app_pullbackTildeSections M N U m n))

/-- Under the pullback comparison, the section given by the inverse base change comparison
on `x ⊗ₜ y` is the tensor of the sections given by `x` and `y`. -/
@[simp↓]
theorem δ_app_pullbackTildeToSections_distribBaseChange_symm_tmul (M N : ModuleCat.{u} R)
    (U : X.Opens) (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M)
    (y : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] N) :
    letI := f.sectionsAlgebra U
    (δ (tilde.functor R ⋙ Modules.pullback f) M N).app U
        (f.pullbackTildeToSections (M ⊗ N) U
          ((AlgebraTensorModule.distribBaseChange R Γ(X, U) M N).symm (x ⊗ₜ[Γ(X, U)] y))) =
      tmulRight ((Modules.pullback f).obj (tilde M)) (f.pullbackTildeToSections N U y)
        (f.pullbackTildeToSections M U x) := by
  let := f.sectionsAlgebra U
  refine (Modules.Hom.appₗ_apply _ _ _).symm.trans ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [add_tmul, map_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hx')
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [tmul_add, map_add, tmulRight_add]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) hy hy')
    | tmul b n =>
      rw [AlgebraTensorModule.distribBaseChange_symm_tmul]
      refine (Modules.Hom.appₗ_apply _ _ _).trans ?_
      exact f.δ_app_pullbackTildeToSections_mul_tmul M N U a b m n

/-- A morphism of pulled-back tensor products corresponds to the tensor of two morphisms
under the comparisons if it does so on the global sections given by pure tensors. -/
theorem pullbackTilde_comp_δ_eq_δ_comp_tensorHom {M N M' N' : ModuleCat.{u} R}
    {e : (Modules.pullback f).obj (tilde (M ⊗ N)) ⟶ (Modules.pullback f).obj (tilde (M' ⊗ N'))}
    {a : (Modules.pullback f).obj (tilde M) ⟶ (Modules.pullback f).obj (tilde M')}
    {b : (Modules.pullback f).obj (tilde N) ⟶ (Modules.pullback f).obj (tilde N')}
    (h : ∀ (m : M) (n : N), (δ (tilde.functor R ⋙ Modules.pullback f) M' N').app ⊤
        (e.app ⊤ (f.pullbackTildeSections (M ⊗ N) ⊤ (m ⊗ₜ n))) =
      tmulRight ((Modules.pullback f).obj (tilde M')) (b.app ⊤ (f.pullbackTildeSections N ⊤ n))
        (a.app ⊤ (f.pullbackTildeSections M ⊤ m))) :
    e ≫ δ (tilde.functor R ⋙ Modules.pullback f) M' N' =
      δ (tilde.functor R ⋙ Modules.pullback f) M N ≫ (a ⊗ₘ b) := by
  refine f.pullbackTilde_tensor_hom_ext fun m n ↦ ?_
  -- The source and target of the comparisons are written using the composite functor.
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  refine (h m n).trans ?_
  exact ((congrArg _ (f.δ_app_pullbackTildeSections M N ⊤ m n)).trans
    (tensorHom_app_tmulRight _ _ _ _ _)).symm

end AlgebraicGeometry.Scheme.Hom
