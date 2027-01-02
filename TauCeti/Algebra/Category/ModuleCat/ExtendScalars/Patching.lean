/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
import TauCeti.RingTheory.Patching.ExactSquare

/-!
# Patching morphisms of modules over a fibre product of commutative rings

Let `f' ∘ i = j ∘ f` be a commutative square of commutative rings which is a fibre product: every
pair `(a, b)` with `f' a = j b` is `(i r, f r)` for exactly one `r`. An `R₁`-module `M` gives the
modules `R₂ ⊗ M` and `R₃ ⊗ M` and the isomorphism of their extensions to `R₄` around the square
(`ModuleCat.extendScalarsSquareIso`). When `N` is flat, this loses no information about maps into
`N`:

* a pair of elements of `R₂ ⊗ N` and `R₃ ⊗ N` which agree over `R₄` comes from exactly one element
  of `N` (`ModuleCat.existsUnique_oneTmul_eq_and_oneTmul_eq`);
* a pair of linear maps `R₂ ⊗ M → R₂ ⊗ N` and `R₃ ⊗ M → R₃ ⊗ N` which agree over `R₄` comes from
  exactly one linear map `M → N` (`ModuleCat.existsUnique_extendScalars_map_eq_and_map_eq`).

Neither `R₂` nor `R₃` has to surject onto `R₄`. For possibly noncommutative rings, with a finitely
generated projective target instead of a flat one, the second statement is
`TauCeti.BalancedExtension.existsUnique_map_eq_and_map_eq`, and `RingHom.patchingFunctor` is the
resulting functor on finitely generated projective modules.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace ModuleCat

open ExtendScalars

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {i : R₁ →+* R₂} {f' : R₂ →+* R₄} {f : R₁ →+* R₃} {j : R₃ →+* R₄} (hsq : f'.comp i = j.comp f)

variable (hcart : ∀ (a : R₂) (b : R₃), f' a = j b → ∃! r : R₁, i r = a ∧ f r = b)
include hcart

/-- **Patching elements.** Over a fibre-product square of commutative rings, a pair of elements of
the two extensions of scalars of a flat module `N` which are identified over `R₄` comes from
exactly one element of `N`. -/
theorem existsUnique_oneTmul_eq_and_oneTmul_eq (N : ModuleCat.{u} R₁) [Module.Flat R₁ N]
    {x : (extendScalars i).obj N} {y : (extendScalars f).obj N}
    (hxy : ((extendScalarsSquareIso i f' f j hsq).hom.app N).hom (oneTmul f' _ x) =
      oneTmul j _ y) :
    ∃! n : N, oneTmul i N n = x ∧ oneTmul f N n = y := by
  let := i.toAlgebra
  let := f.toAlgebra
  let := f'.toAlgebra
  let := j.toAlgebra
  let := (f'.comp i).toAlgebra
  have : IsScalarTower R₁ R₂ R₄ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₁ R₃ R₄ := .of_algebraMap_eq fun r ↦ congr($hsq r)
  -- Read `x` in `R₂ ⊗[R₁] N`, read `y` in `R₃ ⊗[R₁] N`, and compare their images in `R₄ ⊗[R₁] N`.
  -- For these algebra structures the maps `algebraMap` are the given ring maps by definition, which
  -- is how the comparison for algebras applies to `i`, `f'`, `f` and `j` below.
  let e₂ := extendScalarsAlgebraMapIso (R := R₁) (S := R₂) N
  let e₃ := extendScalarsAlgebraMapIso (R := R₁) (S := R₃) N
  let e₄ := extendScalarsAlgebraMapIso (R := R₁) (S := R₄) N
  have hx : ((extendScalarsComp i f').hom.app N).hom (e₄.inv
      ((IsScalarTower.toAlgHom R₁ R₂ R₄).toLinearMap.rTensor N (e₂.hom x))) = oneTmul f' _ x := by
    have h := extendScalarsComp'_hom_app_extendScalarsAlgebraMapIso_inv_rTensor
      (IsScalarTower.toAlgHom R₁ R₂ R₄) N (e₂.hom x)
    rw [e₂.hom_inv_id_apply] at h
    rw [← extendScalarsComp'_rfl, oneTmul_apply]
    exact h
  have hy : ((extendScalarsComp' f j (f'.comp i) hsq).hom.app N).hom (e₄.inv
      ((IsScalarTower.toAlgHom R₁ R₃ R₄).toLinearMap.rTensor N (e₃.hom y))) = oneTmul j _ y := by
    have h := extendScalarsComp'_hom_app_extendScalarsAlgebraMapIso_inv_rTensor
      (IsScalarTower.toAlgHom R₁ R₃ R₄) N (e₃.hom y)
    rw [e₃.hom_inv_id_apply] at h
    rw [oneTmul_apply]
    exact h
  rw [extendScalarsSquareIso_hom_app, ← hx, ← hy] at hxy
  have hxy' := (ConcreteCategory.bijective_of_isIso
    ((extendScalarsComp' f j (f'.comp i) hsq).hom.app N)).1
      ((congrArg _ (((extendScalarsComp i f').app N).hom_inv_id_apply _).symm).trans hxy)
  have he (n : N) : (oneTmul i N n = x ∧ oneTmul f N n = y) ↔
      ((1 : R₂) ⊗ₜ[R₁] n = e₂.hom x ∧ (1 : R₃) ⊗ₜ[R₁] n = e₃.hom y) := by
    rw [← (ConcreteCategory.bijective_of_isIso e₂.hom).1.eq_iff,
      ← (ConcreteCategory.bijective_of_isIso e₃.hom).1.eq_iff, oneTmul_apply, oneTmul_apply]
    exact and_congr (Eq.congr_left (extendScalarsAlgebraMapIso_hom_tmul N 1 n))
      (Eq.congr_left (extendScalarsAlgebraMapIso_hom_tmul N 1 n))
  simp only [he]
  exact TauCeti.existsUnique_one_tmul_eq_and_one_tmul_eq hcart
    ((ConcreteCategory.bijective_of_isIso e₄.inv).1 hxy')

/-- **Patching linear maps.** Over a fibre-product square of commutative rings, a pair of linear
maps between the two extensions of scalars of `M` and of a flat module `N` which are identified
over `R₄` comes from exactly one linear map `M → N`. -/
theorem existsUnique_extendScalars_map_eq_and_map_eq {M N : ModuleCat.{u} R₁} [Module.Flat R₁ N]
    (u : (extendScalars i).obj M ⟶ (extendScalars i).obj N)
    (v : (extendScalars f).obj M ⟶ (extendScalars f).obj N)
    (huv : (extendScalars f').map u ≫ (extendScalarsSquareIso i f' f j hsq).hom.app N =
      (extendScalarsSquareIso i f' f j hsq).hom.app M ≫ (extendScalars j).map v) :
    ∃! g : M ⟶ N, (extendScalars i).map g = u ∧ (extendScalars f).map g = v := by
  have hm (m : M) : ((extendScalarsSquareIso i f' f j hsq).hom.app N).hom
      (oneTmul f' _ (u.hom (oneTmul i M m))) = oneTmul j _ (v.hom (oneTmul f M m)) := by
    have h := congr($(huv).hom (oneTmul f' _ (oneTmul i M m)))
    simp only [hom_comp, LinearMap.comp_apply, Functor.comp_obj, map_oneTmul] at h
    exact h.trans
      ((congrArg _ (extendScalarsSquareIso_hom_app_oneTmul_oneTmul _ _ _ _ hsq M m)).trans
        (map_oneTmul j v _))
  choose g hg huniq using fun m ↦ existsUnique_oneTmul_eq_and_oneTmul_eq hsq hcart N (hm m)
  let G : M →ₗ[R₁] N :=
    { toFun := g
      map_add' m n := (huniq _ _ ⟨by simp [(hg _).1], by simp [(hg _).2]⟩).symm
      map_smul' r m := (huniq _ _ ⟨by simp [(hg _).1], by simp [(hg _).2]⟩).symm }
  refine ⟨ofHom G, ⟨ExtendScalars.hom_ext fun m ↦ ?_, ExtendScalars.hom_ext fun m ↦ ?_⟩,
    fun g' hg' ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ huniq m _ ⟨?_, ?_⟩)⟩
  · exact (congrArg _ (oneTmul_apply i M m).symm).trans ((map_oneTmul i (ofHom G) m).trans
      ((hg m).1.trans (congrArg _ (oneTmul_apply i M m))))
  · exact (congrArg _ (oneTmul_apply f M m).symm).trans ((map_oneTmul f (ofHom G) m).trans
      ((hg m).2.trans (congrArg _ (oneTmul_apply f M m))))
  · rw [← map_oneTmul, hg'.1]
  · rw [← map_oneTmul, hg'.2]

end ModuleCat
