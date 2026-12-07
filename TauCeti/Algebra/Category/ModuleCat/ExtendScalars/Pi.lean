/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Modules over a finite product of rings

Let `πᵢ : C →+* Bᵢ` be a finite family of maps of commutative rings exhibiting `C` as the product
`∏ Bᵢ`, that is with `RingHom.pi π : C →+* ∀ i, Bᵢ` bijective. Then a `C`-module `M` is the
product of its extensions of scalars: `m ↦ (1 ⊗ m)ᵢ` is a bijection `M → ∀ i, Bᵢ ⊗_C M`
(`ModuleCat.bijective_pi_extendScalars_one_tmul`). It is the composite of `M ≅ C ⊗_C M`, the
isomorphism `C ≅ ∀ i, Bᵢ` and the distributivity `(∀ i, Bᵢ) ⊗_C M ≅ ∀ i, Bᵢ ⊗_C M` of the tensor
product over finite products (`TensorProduct.piLeft`).

Consequently the functor `M ↦ (Bᵢ ⊗_C M)ᵢ` from `C`-modules to families of `Bᵢ`-modules is an
equivalence of categories (`ModuleCat.isEquivalence_pi'_extendScalars`). A family `(Nᵢ)` comes
from the `C`-module `∀ i, Nᵢ`, on which `C` acts through the `πᵢ`. This is the algebraic form of
the statement that quasi-coherent modules on a finite disjoint union of affine schemes are
families of quasi-coherent modules on the pieces.

## Main declarations

* `ModuleCat.bijective_pi_extendScalars_one_tmul`: `m ↦ (1 ⊗ m)ᵢ` is bijective.
* `ModuleCat.fullyFaithfulPi'ExtendScalars`: `M ↦ (Bᵢ ⊗_C M)ᵢ` is fully faithful.
* `ModuleCat.isEquivalence_pi'_extendScalars`: it is an equivalence of categories.
-/

public section

universe w u

open CategoryTheory
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

variable {ι : Type w} {C : Type u} [CommRing C] {B : ι → Type u} [∀ i, CommRing (B i)]
  {π : ∀ i, C →+* B i}

/-- If `πᵢ : C →+* Bᵢ` is a finite family exhibiting `C` as the product of the `Bᵢ`, then every
`C`-module `M` is the product of its extensions of scalars along the `πᵢ`: the map
`m ↦ (1 ⊗ m)ᵢ` from `M` to `∀ i, Bᵢ ⊗_C M` is bijective. -/
theorem bijective_pi_extendScalars_one_tmul [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    Function.Bijective fun (m : M) (i : ι) ↦
      ((1 : B i) ⊗ₜ[C, π i] m : (extendScalars (π i)).obj M) := by
  cases nonempty_fintype ι
  classical
  -- `C ≅ ∀ i, Bᵢ` as `C`-modules, where `C` acts on `Bᵢ` through `πᵢ`.
  let e : C ≃ₗ[C] ∀ i, (restrictScalars (π i)).obj (of (B i) (B i)) :=
    LinearEquiv.ofBijective (LinearMap.pi fun i ↦
      LinearMap.toSpanSingleton C ((restrictScalars (π i)).obj (of (B i) (B i))) (1 : B i))
      (by
        have h (c : C) : (LinearMap.pi fun i ↦ LinearMap.toSpanSingleton C
            ((restrictScalars (π i)).obj (of (B i) (B i))) (1 : B i)) c = RingHom.pi π c :=
          funext fun i ↦ mul_one (π i c)
        exact ⟨fun a b hab ↦ hπ.1 ((h a).symm.trans (hab.trans (h b))),
          fun t ↦ (hπ.2 t).imp fun c hc ↦ (h c).trans hc⟩)
  let u := (TensorProduct.lid C M).symm ≪≫ₗ e.rTensor M ≪≫ₗ
    TensorProduct.piLeft (R := C) (N := M)
      (M := fun i ↦ ↑((restrictScalars (π i)).obj (of (B i) (B i))))
  -- `e 1` is the unit of `∀ i, Bᵢ`: its components are `1 • 1 = πᵢ 1 * 1`.
  have he (i : ι) : e 1 i = (1 : B i) := (mul_one (π i 1)).trans (map_one (π i))
  have hu (m : M) : u m = fun i ↦ (1 : B i) ⊗ₜ[C, π i] m := by
    ext i
    simp only [u, TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
      LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
    exact congrArg (· ⊗ₜ[C] m) (he i)
  exact ⟨fun m m' h ↦ u.injective ((hu m).trans (h.trans (hu m').symm)), fun t ↦
    (u.surjective t).imp fun m hm ↦ (hu m).symm.trans hm⟩

/-- The bijection `m ↦ (1 ⊗ m)ᵢ` of `ModuleCat.bijective_pi_extendScalars_one_tmul`, as a linear
equivalence from `M` to the product of the restrictions of scalars of `Bᵢ ⊗_C M`. Its components
are the units of the adjunctions between extension and restriction of scalars. -/
noncomputable def piExtendScalarsLinearEquiv [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) :
    M ≃ₗ[C] ∀ i, (restrictScalars (π i)).obj ((extendScalars (π i)).obj M) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i ↦ ((extendRestrictScalarsAdj (π i)).unit.app M).hom)
    (bijective_pi_extendScalars_one_tmul hπ M)

@[simp]
lemma piExtendScalarsLinearEquiv_apply [Finite ι] (hπ : Function.Bijective (RingHom.pi π))
    (M : ModuleCat.{max u w} C) (m : M) (i : ι) :
    piExtendScalarsLinearEquiv hπ M m i = (1 : B i) ⊗ₜ[C, π i] m :=
  (rfl)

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
theorem isEquivalence_pi'_extendScalars [Finite ι] (hπ : Function.Bijective (RingHom.pi π)) :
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
