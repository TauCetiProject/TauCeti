/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
public import Mathlib.RingTheory.Flat.Basic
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

/-- Extension of scalars around a commutative square sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
-- Not `simp`: `Functor.comp_obj` rewrites the carriers in the type of the left-hand side.
theorem extendScalarsSquareIso_hom_app_oneTmul_oneTmul (M : ModuleCat.{u} R₁) (m : M) :
    ((extendScalarsSquareIso i f' f j hsq).hom.app M).hom (oneTmul f' _ (oneTmul i M m)) =
      oneTmul j _ (oneTmul f M m) := by
  -- The outer tensor factors are typed by `extendScalars`, so the equations for `oneTmul` are
  -- chained with `Eq.trans` rather than rewritten.
  refine (congrArg _ ((oneTmul_apply f' _ _).trans
    (congrArg (fun x : (extendScalars i).obj M ↦ (1 : R₄) ⊗ₜ[R₂, f'] x)
      (oneTmul_apply i M m)))).trans ?_
  refine (extendScalarsSquareIso_hom_app_tmul i f' f j hsq M 1 m).trans ?_
  exact ((oneTmul_apply j _ _).trans
    (congrArg (fun x : (extendScalars f).obj M ↦ (1 : R₄) ⊗ₜ[R₃, j] x)
      (oneTmul_apply f M m))).symm

/-- For ring maps `g`, `k` and their composite `l`, the element `1 ⊗ x` of `R₄ ⊗ (S ⊗ N)` is the
image of `x` in `R₄ ⊗_{R₁} N`. -/
private theorem oneTmul_eq_extendScalarsComp' {S : Type u} [CommRing S] (g : R₁ →+* S)
    (k : S →+* R₄) (l : R₁ →+* R₄) (hl : l = k.comp g) (N : ModuleCat.{u} R₁)
    (x : (extendScalars g).obj N) :
    letI := g.toAlgebra
    letI := k.toAlgebra
    letI := l.toAlgebra
    haveI : IsScalarTower R₁ S R₄ := .of_algebraMap_eq fun r ↦ congr($hl r)
    oneTmul k _ x = ((extendScalarsComp' g k l hl).hom.app N).hom
      ((IsScalarTower.toAlgHom R₁ S R₄).toLinearMap.rTensor N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t n =>
    exact (oneTmul_apply _ _ _).trans ((one_tmul_tmul g k N t n).trans
      (extendScalarsComp'_hom_app_tmul g k l hl N (k t) n).symm)
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm)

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
  -- Read both sides of `hxy` in `R₄ ⊗_{R₁} N`.
  rw [extendScalarsSquareIso_hom_app, oneTmul_eq_extendScalarsComp' i f' _ rfl,
    oneTmul_eq_extendScalarsComp' f j _ hsq, extendScalarsComp'_rfl] at hxy
  have hxy' := (ConcreteCategory.bijective_of_isIso
    ((extendScalarsComp' f j (f'.comp i) hsq).hom.app N)).1
      ((congrArg _ (((extendScalarsComp i f').app N).hom_inv_id_apply _).symm).trans hxy)
  simp only [oneTmul_apply]
  exact TauCeti.existsUnique_one_tmul_eq_and_one_tmul_eq hcart hxy'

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
    exact h.trans ((congrArg _ (extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M m)).trans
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
