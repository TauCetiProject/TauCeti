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
* `ModuleCat.extendScalarsSquareIso_id_inv_app` and
  `ModuleCat.extendScalarsSquareIso_comp_inv_app`: the comparison around an identity square, and
  around two squares pasted along a common side.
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

/-- The comparison around the identity square `a ∘ id = id ∘ a` is given by the identity
isomorphisms `ModuleCat.extendScalarsId` of extension of scalars. -/
@[reassoc]
theorem extendScalarsSquareIso_id_inv_app (a : R₁ →+* R₂) (M : ModuleCat.{u} R₁) :
    (extendScalarsSquareIso (RingHom.id R₁) a a (RingHom.id R₂)
        ((RingHom.comp_id a).trans (RingHom.id_comp a).symm)).inv.app M ≫
      (extendScalars a).map ((extendScalarsId R₁).hom.app M) =
        (extendScalarsId R₂).hom.app ((extendScalars a).obj M) := by
  -- It suffices to compare the two sides on the elements `1 ⊗ (1 ⊗ m)`, which both go to `1 ⊗ m`.
  rw [← cancel_epi ((extendScalarsComp a (RingHom.id R₂)).hom.app M)]
  refine ExtendScalars.hom_ext fun m ↦ ?_
  have h₀ := extendScalarsComp_hom_app_one_tmul a (RingHom.id R₂) M m
  refine (congrArg (fun x ↦ (extendScalars a).map ((extendScalarsId R₁).hom.app M)
    ((extendScalarsSquareIso (RingHom.id R₁) a a (RingHom.id R₂) _).inv.app M x)) h₀).trans ?_
  refine (congrArg ((extendScalars a).map ((extendScalarsId R₁).hom.app M))
    (extendScalarsSquareIso_inv_app_tmul (RingHom.id R₁) a a (RingHom.id R₂) _ M 1 m)).trans ?_
  refine (congrArg (fun x : M ↦ (1 : R₂) ⊗ₜ[R₁, a] x)
    (extendScalarsId_hom_app_one_tmul M m)).trans ?_
  exact ((congrArg ((extendScalarsId R₂).hom.app ((extendScalars a).obj M)) h₀).trans
    (extendScalarsId_hom_app_one_tmul ((extendScalars a).obj M) _)).symm

/-- **Pasting of squares**: for commutative squares `c ∘ f₂ = g₂ ∘ b` and `b ∘ f₁ = g₁ ∘ a`, the
comparison around the composite square `c ∘ (f₂ ∘ f₁) = (g₂ ∘ g₁) ∘ a` is the composite of the
comparisons around the two squares, through the composition isomorphisms
`ModuleCat.extendScalarsComp` of extension of scalars. -/
@[reassoc]
theorem extendScalarsSquareIso_comp_inv_app {S₁ S₂ S₃ : Type u} [CommRing S₁] [CommRing S₂]
    [CommRing S₃] (f₁ : R₁ →+* R₂) (f₂ : R₂ →+* R₃) (g₁ : S₁ →+* S₂) (g₂ : S₂ →+* S₃)
    (a : R₁ →+* S₁) (b : R₂ →+* S₂) (c : R₃ →+* S₃) (h₁ : b.comp f₁ = g₁.comp a)
    (h₂ : c.comp f₂ = g₂.comp b) (M : ModuleCat.{u} R₁) :
    (extendScalarsSquareIso (f₂.comp f₁) c a (g₂.comp g₁)
        (by rw [← RingHom.comp_assoc, h₂, RingHom.comp_assoc, h₁, RingHom.comp_assoc])).inv.app M ≫
      (extendScalars c).map ((extendScalarsComp f₁ f₂).hom.app M) =
        (extendScalarsComp g₁ g₂).hom.app ((extendScalars a).obj M) ≫
          (extendScalars g₂).map ((extendScalarsSquareIso f₁ b a g₁ h₁).inv.app M) ≫
            (extendScalarsSquareIso f₂ c b g₂ h₂).inv.app ((extendScalars f₁).obj M) := by
  -- It suffices to compare the two sides on the elements `1 ⊗ (1 ⊗ m)`, which both go to
  -- `1 ⊗ (1 ⊗ (1 ⊗ m))`.
  rw [← cancel_epi ((extendScalarsComp a (g₂.comp g₁)).hom.app M)]
  refine ExtendScalars.hom_ext fun m ↦ ?_
  have h₀ := extendScalarsComp_hom_app_one_tmul a (g₂.comp g₁) M m
  refine (congrArg (fun x ↦ (extendScalars c).map ((extendScalarsComp f₁ f₂).hom.app M)
    ((extendScalarsSquareIso (f₂.comp f₁) c a (g₂.comp g₁) _).inv.app M x)) h₀).trans ?_
  refine (congrArg ((extendScalars c).map ((extendScalarsComp f₁ f₂).hom.app M))
    (extendScalarsSquareIso_inv_app_tmul (f₂.comp f₁) c a (g₂.comp g₁) _ M 1 m)).trans ?_
  refine (congrArg (fun x : (extendScalars f₂).obj ((extendScalars f₁).obj M) ↦
    (1 : S₃) ⊗ₜ[R₃, c] x) (extendScalarsComp_hom_app_one_tmul f₁ f₂ M m)).trans ?_
  refine Eq.symm ((congrArg (fun x ↦ (extendScalarsSquareIso f₂ c b g₂ h₂).inv.app _
    ((extendScalars g₂).map ((extendScalarsSquareIso f₁ b a g₁ h₁).inv.app M)
      ((extendScalarsComp g₁ g₂).hom.app ((extendScalars a).obj M) x))) h₀).trans ?_)
  refine (congrArg (fun x ↦ (extendScalarsSquareIso f₂ c b g₂ h₂).inv.app _
    ((extendScalars g₂).map ((extendScalarsSquareIso f₁ b a g₁ h₁).inv.app M) x))
      (extendScalarsComp_hom_app_one_tmul g₁ g₂ ((extendScalars a).obj M) _)).trans ?_
  refine (congrArg (fun x : (extendScalars b).obj ((extendScalars f₁).obj M) ↦
    (extendScalarsSquareIso f₂ c b g₂ h₂).inv.app _ ((1 : S₃) ⊗ₜ[S₂, g₂] x))
      (extendScalarsSquareIso_inv_app_tmul f₁ b a g₁ h₁ M 1 m)).trans ?_
  exact extendScalarsSquareIso_inv_app_tmul f₂ c b g₂ h₂ ((extendScalars f₁).obj M) 1 _

end ModuleCat
