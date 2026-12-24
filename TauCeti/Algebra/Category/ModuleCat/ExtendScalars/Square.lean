/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp

/-!
# Extension of scalars around a commutative square of rings

Let `i : R₁ →+* R₂`, `f' : R₂ →+* R₄`, `f : R₁ →+* R₃` and `j : R₃ →+* R₄` be morphisms of
commutative rings forming a commutative square, `f' ∘ i = j ∘ f`. The two ways of extending the
scalars of an `R₁`-module `M` to `R₄` around the square agree:
`R₄ ⊗_{R₂,f'} (R₂ ⊗_{R₁,i} M) ≅ R₄ ⊗_{R₃,j} (R₃ ⊗_{R₁,f} M)`, both sides being `R₄ ⊗_{R₁} M`
(`ModuleCat.extendScalarsSquareIso`). The isomorphism sends `s ⊗ (1 ⊗ m)` to `s ⊗ (1 ⊗ m)`, and
`1 ⊗ (t ⊗ m)` to `f' t ⊗ (1 ⊗ m)`.

A typical use is base change of modules with extra structure along a map of pairs: a map of
algebras `L → L'` lying over a map of rings `A → B` gives `L' ⊗_L (L ⊗_A M) ≅ L' ⊗_B (B ⊗_A M)`.

## Main declarations

* `ModuleCat.extendScalarsSquareIso`: the isomorphism
  `extendScalars i ⋙ extendScalars f' ≅ extendScalars f ⋙ extendScalars j`.
* `ModuleCat.extendScalarsSquareIso_hom_app_tmul`,
  `ModuleCat.extendScalarsSquareIso_inv_app_tmul`: its value on `s ⊗ (1 ⊗ m)`.
* `ModuleCat.extendScalarsSquareIso_hom_app_one_tmul_tmul`,
  `ModuleCat.extendScalarsSquareIso_inv_app_one_tmul_tmul`: its value on `1 ⊗ (t ⊗ m)`.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace ModuleCat

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  (i : R₁ →+* R₂) (f' : R₂ →+* R₄) (f : R₁ →+* R₃) (j : R₃ →+* R₄) (hsq : f'.comp i = j.comp f)

/-- Extension of scalars around a commutative square of rings `f' ∘ i = j ∘ f`:
`R₄ ⊗_{R₂,f'} (R₂ ⊗_{R₁,i} M) ≅ R₄ ⊗_{R₃,j} (R₃ ⊗_{R₁,f} M)`, both being `R₄ ⊗_{R₁} M`. -/
noncomputable def extendScalarsSquareIso :
    extendScalars.{u, u, u} i ⋙ extendScalars.{u, u, u} f' ≅
      extendScalars.{u, u, u} f ⋙ extendScalars.{u, u, u} j :=
  (extendScalarsComp i f').symm ≪≫ extendScalarsComp' f j (f'.comp i) hsq

/-- Extension of scalars around a commutative square sends `s ⊗ (1 ⊗ m)` to `s ⊗ (1 ⊗ m)`. -/
theorem extendScalarsSquareIso_hom_app_tmul (M : ModuleCat.{u} R₁) (s : R₄) (m : M) :
    (extendScalarsSquareIso i f' f j hsq).hom.app M
        (TensorProduct.tmul R₂ (M := (restrictScalars f').obj (of R₄ R₄))
          (N := (extendScalars i).obj M) s ((1 : R₂) ⊗ₜ[R₁, i] m)) =
      TensorProduct.tmul R₃ (M := (restrictScalars j).obj (of R₄ R₄))
        (N := (extendScalars f).obj M) s ((1 : R₃) ⊗ₜ[R₁, f] m) := by
  have h₁ := extendScalarsComp'_hom_app_tmul i f' (f'.comp i) rfl M s m
  rw [extendScalarsComp'_rfl] at h₁
  -- The inverse of the composition isomorphism undoes `h₁`, and `extendScalarsComp'` then
  -- splits `s ⊗ m` along the other side of the square.
  refine (congrArg ((extendScalarsComp' f j (f'.comp i) hsq).hom.app M)
    ((congrArg ((extendScalarsComp i f').inv.app M) h₁.symm).trans
      (((extendScalarsComp i f').app M).hom_inv_id_apply _))).trans ?_
  exact extendScalarsComp'_hom_app_tmul f j (f'.comp i) hsq M s m

/-- The inverse of extension of scalars around a commutative square sends `s ⊗ (1 ⊗ m)` to
`s ⊗ (1 ⊗ m)`. -/
theorem extendScalarsSquareIso_inv_app_tmul (M : ModuleCat.{u} R₁) (s : R₄) (m : M) :
    (extendScalarsSquareIso i f' f j hsq).inv.app M
        (TensorProduct.tmul R₃ (M := (restrictScalars j).obj (of R₄ R₄))
          (N := (extendScalars f).obj M) s ((1 : R₃) ⊗ₜ[R₁, f] m)) =
      TensorProduct.tmul R₂ (M := (restrictScalars f').obj (of R₄ R₄))
        (N := (extendScalars i).obj M) s ((1 : R₂) ⊗ₜ[R₁, i] m) := by
  rw [← extendScalarsSquareIso_hom_app_tmul i f' f j hsq M s m]
  exact ((extendScalarsSquareIso i f' f j hsq).app M).hom_inv_id_apply _

/-- Extension of scalars around a commutative square sends `1 ⊗ (t ⊗ m)` to `f' t ⊗ (1 ⊗ m)`. -/
theorem extendScalarsSquareIso_hom_app_one_tmul_tmul (M : ModuleCat.{u} R₁) (t : R₂) (m : M) :
    (extendScalarsSquareIso i f' f j hsq).hom.app M
        (TensorProduct.tmul R₂ (M := (restrictScalars f').obj (of R₄ R₄))
          (N := (extendScalars i).obj M) (1 : R₄) (t ⊗ₜ[R₁, i] m)) =
      TensorProduct.tmul R₃ (M := (restrictScalars j).obj (of R₄ R₄))
        (N := (extendScalars f).obj M) (f' t) ((1 : R₃) ⊗ₜ[R₁, f] m) := by
  -- `1 ⊗ (t ⊗ m) = 1 ⊗ (t • (1 ⊗ m)) = f' t • (1 ⊗ (1 ⊗ m))`, and the isomorphism is linear. The
  -- pure tensors are not type-correct at reducible transparency, so the steps use `Eq.trans`.
  refine (congrArg ((extendScalarsSquareIso i f' f j hsq).hom.app M)
    ((congrArg (fun x : (extendScalars i).obj M ↦ (1 : R₄) ⊗ₜ[R₂, f'] x)
      (ExtendScalars.smul_one_tmul i t m).symm).trans
        ((ExtendScalars.one_tmul_smul f' _ t _).trans
          (ExtendScalars.smul_one_tmul f' (f' t) _).symm))).trans ?_
  refine (map_smul _ _ _).trans ?_
  refine (congrArg (f' t • ·) (extendScalarsSquareIso_hom_app_tmul i f' f j hsq M 1 m)).trans ?_
  exact ExtendScalars.smul_one_tmul j (M := (extendScalars f).obj M) (f' t) _

/-- The inverse of extension of scalars around a commutative square sends `1 ⊗ (t ⊗ m)` to
`j t ⊗ (1 ⊗ m)`. -/
theorem extendScalarsSquareIso_inv_app_one_tmul_tmul (M : ModuleCat.{u} R₁) (t : R₃) (m : M) :
    (extendScalarsSquareIso i f' f j hsq).inv.app M
        (TensorProduct.tmul R₃ (M := (restrictScalars j).obj (of R₄ R₄))
          (N := (extendScalars f).obj M) (1 : R₄) (t ⊗ₜ[R₁, f] m)) =
      TensorProduct.tmul R₂ (M := (restrictScalars f').obj (of R₄ R₄))
        (N := (extendScalars i).obj M) (j t) ((1 : R₂) ⊗ₜ[R₁, i] m) := by
  -- As in `extendScalarsSquareIso_hom_app_one_tmul_tmul`, with the roles of the sides swapped.
  refine (congrArg ((extendScalarsSquareIso i f' f j hsq).inv.app M)
    ((congrArg (fun x : (extendScalars f).obj M ↦ (1 : R₄) ⊗ₜ[R₃, j] x)
      (ExtendScalars.smul_one_tmul f t m).symm).trans
        ((ExtendScalars.one_tmul_smul j _ t _).trans
          (ExtendScalars.smul_one_tmul j (j t) _).symm))).trans ?_
  refine (map_smul _ _ _).trans ?_
  refine (congrArg (j t • ·) (extendScalarsSquareIso_inv_app_tmul i f' f j hsq M 1 m)).trans ?_
  exact ExtendScalars.smul_one_tmul f' (M := (extendScalars i).obj M) (j t) _

end ModuleCat
