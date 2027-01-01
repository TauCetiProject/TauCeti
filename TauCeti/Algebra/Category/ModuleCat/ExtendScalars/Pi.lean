/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Extension of scalars and products

## Products of modules

Let `S` be an `R`-algebra which is finitely presented as an `R`-module. Then `S ⊗[R] -` commutes
with arbitrary products, by `TensorProduct.piRightHom_bijective_of_finitePresentation`, so
extension of scalars along `R → S` preserves the products of any family of modules
(`ModuleCat.preservesLimitsOfShape_discrete_extendScalars_algebraMap`).

## Modules over a finite product of rings

Let `πᵢ : C →+* Bᵢ` be a finite family of maps of commutative rings exhibiting `C` as the product
`∏ Bᵢ`, that is with `RingHom.pi π : C →+* ∀ i, Bᵢ` bijective. Then a `C`-module `M` is the
product of its extensions of scalars: `m ↦ (1 ⊗ m)ᵢ` is a bijection `M → ∀ i, Bᵢ ⊗_C M`
(`ModuleCat.bijective_pi_extendScalars_one_tmul`). It is the splitting
`TensorProduct.equivPiOfBijective` along the isomorphism `C ≅ ∀ i, Bᵢ`, `c ↦ (c • 1)ᵢ`.

Consequently the functor `M ↦ (Bᵢ ⊗_C M)ᵢ` from `C`-modules to families of `Bᵢ`-modules is an
equivalence of categories (`ModuleCat.isEquivalence_pi'ExtendScalars`). A family `(Nᵢ)` comes
from the `C`-module `∀ i, Nᵢ`, on which `C` acts through the `πᵢ`. This is the algebraic form of
the statement that quasi-coherent modules on a finite disjoint union of affine schemes are
families of quasi-coherent modules on the pieces.

## Main declarations

* `ModuleCat.preservesLimitsOfShape_discrete_extendScalars_algebraMap`: extension of scalars to an
  algebra which is a finitely presented module preserves products.
* `ModuleCat.bijective_pi_extendScalars_one_tmul`: `m ↦ (1 ⊗ m)ᵢ` is bijective.
* `ModuleCat.fullyFaithfulPi'ExtendScalars`: `M ↦ (Bᵢ ⊗_C M)ᵢ` is fully faithful.
* `ModuleCat.isEquivalence_pi'ExtendScalars`: it is an equivalence of categories.
-/

public section

universe w u

open CategoryTheory Limits
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

section Products

universe v t

/-- If `S` is finitely presented as an `R`-module, extension of scalars from `R` to `S` preserves
the products of arbitrary families of modules. Flatness of `S` is not needed. -/
theorem preservesLimitsOfShape_discrete_extendScalars_algebraMap (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S] (ι : Type w) :
    PreservesLimitsOfShape (Discrete ι) (extendScalars.{u, v, max w t} (algebraMap R S)) := by
  let F := extendScalars.{u, v, max w t} (algebraMap R S)
  suffices ∀ M : ι → ModuleCat.{max w t} R, PreservesLimit (Discrete.functor M) F from
    preservesLimitsOfShape_of_discrete F
  intro M
  let P : ModuleCat.{max w t} R := of R (∀ i, M i)
  let p (i : ι) : P ⟶ M i := ofHom (LinearMap.proj i)
  -- `S ⊗[R] ∏ᵢ Mᵢ ≅ ∏ᵢ S ⊗[R] Mᵢ`, where the second product is that of the extensions of scalars.
  let e : of S (S ⊗[R] P) ≅ of S (∀ i, F.obj (M i)) :=
    (LinearEquiv.ofBijective _
      (TensorProduct.piRightHom_bijective_of_finitePresentation (N := S) S)).toModuleIso ≪≫
    (LinearEquiv.piCongrRight fun i ↦
      (extendScalarsAlgebraMapIso (S := S) (M i)).symm.toLinearEquiv).toModuleIso
  have he (i : ι) : e.hom ≫ ofHom (LinearMap.proj i) =
      ofHom ((p i).hom.baseChange S) ≫ (extendScalarsAlgebraMapIso (S := S) (M i)).inv := by
    refine hom_ext <| LinearMap.ext fun x ↦ ?_
    simp only [e, p, Iso.trans_hom, hom_comp, hom_ofHom, LinearEquiv.toModuleIso_hom,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply,
      LinearMap.proj_apply, LinearEquiv.piCongrRight_apply, LinearMap.baseChange_eq_lTensor]
    rw [TensorProduct.piRightHom_apply_eq_lTensor_proj, Iso.toLinearEquiv_apply, Iso.symm_hom]
  refine preservesLimit_of_preserves_limit_cone (productConeIsLimit.{u, w, t} M) <|
    (isLimitMapConeFanMkEquiv _ _ _).symm <|
      (productConeIsLimit.{v, w, max v t} fun i ↦ F.obj (M i)).ofIsoLimit <|
        Fan.ext (extendScalarsAlgebraMapIso P ≪≫ e).symm fun i ↦ (Iso.eq_inv_comp _).2 ?_
  have h : (extendScalarsAlgebraMapIso P ≪≫ e).hom ≫ ofHom (LinearMap.proj i) = F.map (p i) := by
    rw [Iso.trans_hom, Category.assoc, he, ← extendScalarsAlgebraMapIso_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  -- Mathlib has no lemma for the projections of `productCone`: they are the linear projections by
  -- definition
  have hπ : (productCone fun i ↦ F.obj (M i)).proj i = ofHom (LinearMap.proj i) := rfl
  rw [hπ, fan_mk_proj]
  exact h

end Products

variable {ι : Type w} {C : Type u} [CommRing C] {B : ι → Type u} [∀ i, CommRing (B i)]
  {π : ∀ i, C →+* B i}

/-- If `πᵢ : C →+* Bᵢ` is a finite family exhibiting `C` as the product of the `Bᵢ`, then every
`C`-module `M` is the product of its extensions of scalars along the `πᵢ`: the map
`m ↦ (1 ⊗ m)ᵢ` from `M` to `∀ i, Bᵢ ⊗_C M` is bijective. -/
theorem bijective_pi_extendScalars_one_tmul [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    Function.Bijective fun (m : M) (i : ι) ↦
      ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M) := by
  -- The unit of `Bᵢ`, viewed in the `C`-module `Bᵢ` on which `C` acts through `πᵢ`.
  let b (i : ι) : (restrictScalars (π i)).obj (of (B i) (B i)) := (1 : B i)
  -- `c • 1 = πᵢ c * 1`, so `c ↦ (c • 1)ᵢ` is `RingHom.pi π`.
  have h1 : ⇑(RingHom.pi π) = fun (c : C) (i : ι) ↦ c • b i :=
    funext fun c ↦ funext fun i ↦ (mul_one (π i c)).symm
  let u := TensorProduct.equivPiOfBijective M b (h1 ▸ hπ)
  have hu : ⇑u = fun (m : M) (i : ι) ↦ ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M) :=
    funext fun m ↦ funext fun i ↦ TensorProduct.equivPiOfBijective_apply _ _ m i
  exact hu ▸ u.bijective

/-- The bijection `m ↦ (1 ⊗ m)ᵢ` of `ModuleCat.bijective_pi_extendScalars_one_tmul`, as a linear
equivalence from `M` to the product of the restrictions of scalars of `Bᵢ ⊗_C M`. Its components
are the units of the adjunctions between extension and restriction of scalars. -/
noncomputable def piExtendScalarsLinearEquiv [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    M ≃ₗ[C] ∀ i, (restrictScalars (π i)).obj ((extendScalars (π i)).obj M) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).unit.app M).hom)
    (by
      have h : (fun (m : M) (i : ι) ↦ ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M)) =
          ⇑(LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).unit.app M).hom) :=
        funext fun m ↦ funext fun i ↦ (extendRestrictScalarsAdj_unit_app_apply (π i) M m).symm
      exact h ▸ bijective_pi_extendScalars_one_tmul hπ M)

@[simp]
lemma piExtendScalarsLinearEquiv_apply [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) (m : M) (i : ι) :
    piExtendScalarsLinearEquiv hπ M m i = (1 : B i) ⊗ₜ[C, π i] m :=
  extendRestrictScalarsAdj_unit_app_apply (π i) M m

variable (π) in
/-- The functor sending a `C`-module `M` to the family of its extensions of scalars
`Bᵢ ⊗_C M` along a family of ring maps `πᵢ : C →+* Bᵢ`. -/
noncomputable abbrev pi'ExtendScalars : ModuleCat.{max u w} C ⥤ ∀ i, ModuleCat.{max u w} (B i) :=
  Functor.pi' fun i ↦ extendScalars (π i)

/-- If `πᵢ : C →+* Bᵢ` is a finite family exhibiting `C` as the product of the `Bᵢ`, then
`M ↦ (Bᵢ ⊗_C M)ᵢ` is fully faithful: a family of `Bᵢ`-linear maps `Bᵢ ⊗_C M ⟶ Bᵢ ⊗_C M'` is
the family of extensions of scalars of a unique `C`-linear map `M ⟶ M'`. -/
noncomputable def fullyFaithfulPi'ExtendScalars [Finite ι]
    (hπ : Function.Bijective (RingHom.pi π)) : (pi'ExtendScalars π).FullyFaithful where
  preimage {M M'} g := ofHom ((piExtendScalarsLinearEquiv hπ M').symm.toLinearMap ∘ₗ
    LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).homEquiv _ _ (g i)).hom)
  map_preimage {M M'} g := by
    funext i
    refine ExtendScalars.hom_ext fun m ↦ ?_
    exact congrFun ((piExtendScalarsLinearEquiv hπ M').apply_symm_apply
      (fun i ↦ ((extendRestrictScalarsAdj (π i)).homEquiv _ _ (g i)).hom m)) i
  preimage_map {M M'} φ := by
    ext m
    refine (piExtendScalarsLinearEquiv hπ M').symm_apply_eq.2 (funext fun i ↦ ?_)
    -- Both sides are `1 ⊗ φ m`, by the definitions of the unit and of `homEquiv`.
    exact (ExtendScalars.map_tmul (π i) φ 1 m).symm

/-- If `πᵢ : C →+* Bᵢ` is a finite family exhibiting `C` as the product of the `Bᵢ`, then
extension of scalars along the `πᵢ` is an equivalence between `C`-modules and families of
`Bᵢ`-modules. -/
theorem isEquivalence_pi'ExtendScalars [Finite ι] (hπ : Function.Bijective (RingHom.pi π)) :
    (pi'ExtendScalars π).IsEquivalence := by
  have hff := fullyFaithfulPi'ExtendScalars hπ
  have := hff.full
  have := hff.faithful
  have : (pi'ExtendScalars π).EssSurj := ⟨fun N ↦ by
    -- The family `(Nᵢ)` comes from the `C`-module `∀ i, Nᵢ`.
    let P : ModuleCat.{max u w} C := of C (∀ i, (restrictScalars (π i)).obj (N i))
    -- The component at `i`: project to `Nᵢ`, then multiply out `Bᵢ ⊗_C Nᵢ → Nᵢ`.
    let v (i : ι) : (extendScalars (π i)).obj P ⟶ N i :=
      (extendScalars (π i)).map (ofHom (LinearMap.proj (R := C)
        (φ := fun j ↦ ↑((restrictScalars (π j)).obj (N j))) i)) ≫
        (extendRestrictScalarsAdj (π i)).counit.app (N i)
    have hv (x : P) (i : ι) : v i (piExtendScalarsLinearEquiv hπ P x i) = x i :=
      extendRestrictScalarsAdj_counit_app_apply_one_tmul (π i) (N i) (x i)
    -- `Pi.map v` inverts the bijection `P ≅ ∀ i, Bᵢ ⊗_C P`, so each `v i` is bijective.
    have hmap : Pi.map (fun i ↦ ⇑(v i)) = (piExtendScalarsLinearEquiv hπ P).symm := by
      funext t
      obtain ⟨x, rfl⟩ := (piExtendScalarsLinearEquiv hπ P).surjective t
      rw [LinearEquiv.symm_apply_apply]
      exact funext (hv x)
    have hbij (i : ι) : Function.Bijective (v i) := by
      classical
      refine ⟨Pi.map_injective.mp (hmap ▸ (piExtendScalarsLinearEquiv hπ P).symm.injective) i,
        fun n ↦ ⟨piExtendScalarsLinearEquiv hπ P (Pi.single i n) i, (hv (Pi.single i n) i).trans
        (Pi.single_eq_same (M := fun j ↦ ↑((restrictScalars (π j)).obj (N j))) i n)⟩⟩
    exact ⟨P, ⟨Pi.isoMk fun i ↦ (LinearEquiv.ofBijective (v i).hom (hbij i)).toModuleIso⟩⟩⟩
  exact { }

end ModuleCat
