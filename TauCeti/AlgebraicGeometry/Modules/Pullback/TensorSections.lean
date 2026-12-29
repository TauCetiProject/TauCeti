/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Pull-back and push-forward of a product of sections

Let `g : Y ⟶ X` be a morphism of schemes and let `F`, `L` be sheaves of modules on `X`. For
sections `t` of `F` and `e` of `L` over an open `U` of `X`, the product `t ⊗ e` is the section
`AlgebraicGeometry.Scheme.Modules.tmulRight F e t` of `F ⊗ L` over `U`. Pull-back of sections along
`g` is multiplicative: under the tensor comparison `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` of the pull-back
of modules, the pull-back of `t ⊗ e` is the product of the pull-backs of `t` and of `e`.

Over `g ⁻¹ᵁ U` this is `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSections_μ`, stated with the
tensor map of the sections functor (`AlgebraicGeometry.Scheme.Modules.tmulRight_apply` passes
between the two forms). This file gives the statement in terms of `tmulRight` for the pull-back
of sections to an open contained in the inverse image of `U`
(`AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE`), in particular for global sections.

Push-forward of sections along `f : X ⟶ S` is multiplicative as well: the tensor comparison
`f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` sends the product `t ⊗ e` over an open `U` of `S` to the product
`t ⊗ e` over `f ⁻¹ᵁ U`. Consequently the projection morphism `M ⊗ g_* N ⟶ g_* (g^* M ⊗ N)` sends
`m ⊗ n` to `g^* m ⊗ n`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSectionsLE_tmulRight`: the comparison
  `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` sends the pull-back of `t ⊗ e` to an open `V ≤ g ⁻¹ᵁ U` to the
  product of the pull-backs of `t` and `e` to `V`.
* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSections_tmulRight`: the same over `g ⁻¹ᵁ U`.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection`:
  the comparison `g^* (L^{⊗m}) ≅ (g^* L)^{⊗m}` sends the pull-back of a product of `m` sections to
  the product of their pull-backs.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection`: the
  same for the powers `eⁿ` of one section.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_inv_app_tensorPowProdSection` and
  `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_inv_app_tensorPowSection`: the inverse comparison
  sends these products and powers of pull-backs back.
* `AlgebraicGeometry.Scheme.Modules.pushforward_μ_app_tmulRight`: the tensor comparison
  `f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` sends `t ⊗ e` over `U` to `t ⊗ e` over `f ⁻¹ᵁ U`.
* `AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_app_tmulRight`: on sections, the projection
  morphism `M ⊗ g_* N ⟶ g_* (g^* M ⊗ N)` sends `m ⊗ n` to `g^* m ⊗ n`.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F L : X.Modules) {U : X.Opens}

/-- **Pull-back of sections is multiplicative.** The comparison `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L`
sends the pull-back of the product `t ⊗ e` of two sections over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to the product of the pull-backs of `t` and `e` restricted to `V`. -/
theorem δ_app_pullbackSectionsLE_tmulRight (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U))
    (t : Γ(F, U)) :
    (Functor.OplaxMonoidal.δ (pullback g) F L).app V
        (g.pullbackSectionsLE (F ⊗ L) U V hV (tmulRight F e t)) =
      tmulRight ((pullback g).obj F) (g.pullbackSectionsLE L U V hV e)
        (g.pullbackSectionsLE F U V hV t) := by
  rw [pullbackSectionsLE_apply, pullbackSectionsLE_apply, pullbackSectionsLE_apply,
    ← map_tmulRight, tmulRight_apply, tmulRight_apply, ← δ_app_pullbackSections_μ]
  -- The comparison commutes with restriction of sections from `g ⁻¹ᵁ U` to `V`.
  exact PresheafOfModules.naturality_apply (Functor.OplaxMonoidal.δ (pullback g) F L).val
    (homOfLE hV).op _

/-- The comparison `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` sends the pull-back of the product `t ⊗ e` of two
sections over `U` to the product of the pull-backs of `t` and `e`. -/
@[simp]
theorem δ_app_pullbackSections_tmulRight (e : Γ(L, U)) (t : Γ(F, U)) :
    (Functor.OplaxMonoidal.δ (pullback g) F L).app (g ⁻¹ᵁ U)
        (g.pullbackSections (F ⊗ L) U (tmulRight F e t)) =
      tmulRight ((pullback g).obj F) (g.pullbackSections L U e) (g.pullbackSections F U t) := by
  have h := g.δ_app_pullbackSectionsLE_tmulRight F L (g ⁻¹ᵁ U) le_rfl e t
  rwa [pullbackSectionsLE_self, pullbackSectionsLE_self, pullbackSectionsLE_self] at h

/-- **Pull-back of sections commutes with products.** The comparison
`g^* (L^{⊗m}) ≅ (g^* L)^{⊗m}` sends the pull-back of the product of `m` sections of `L` over `U`,
restricted to an open `V ≤ g ⁻¹ᵁ U`, to the product of their pull-backs restricted to `V`. -/
@[simp]
theorem mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection (V : Y.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) {m : ℕ} (e : Fin m → Γ(L, U)) :
    ((pullback g).mapTensorPowIso L m).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L m) U V hV (tensorPowProdSection e)) =
      tensorPowProdSection fun a ↦ g.pullbackSectionsLE L U V hV (e a) := by
  induction m with
  | zero =>
    rw [Functor.mapTensorPowIso_zero, tensorPowProdSection_zero, tensorPowProdSection_zero]
    -- The zeroth power is the structure sheaf by definition, and its comparison is `g^* 𝒪 ≅ 𝒪`.
    have h : (Functor.Monoidal.εIso (pullback g)).symm.hom = (pullbackObjUnitIso g).hom :=
      pullback_η g
    rw [h]
    exact (g.pullbackObjUnitIso_hom_app_pullbackSectionsLE U V hV 1).trans
      (map_one (g.appLE U V hV).hom)
  | succ m ih =>
    -- The tail of the family of pull-backs is the family of pull-backs of the tail, by definition.
    have htail : Fin.tail (fun a ↦ g.pullbackSectionsLE L U V hV (e a)) =
        fun a ↦ g.pullbackSectionsLE L U V hV (Fin.tail e a) := rfl
    rw [Functor.mapTensorPowIso_succ_hom, tensorPowProdSection_succ, tensorPowProdSection_succ,
      htail, ← ih, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    -- `tensorPow L (m + 1)` is `L ⊗ tensorPow L m` by definition.
    exact (congrArg _ (δ_app_pullbackSectionsLE_tmulRight g L _ V hV _ (e 0))).trans
      (whiskerLeft_app_tmulRight _ _ _ _)

/-- **Pull-back of sections commutes with tensor powers**: the pull-back of `eⁿ` is sent to the
`n`-th power of the pull-back of `e`. This is the case of a constant family of
`mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection`. -/
@[simp]
theorem mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection (V : Y.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U)) (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).hom.app V
        (g.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV (tensorPowSection e n)) =
      tensorPowSection (g.pullbackSectionsLE L U V hV e) n := by
  simpa only [tensorPowProdSection_const] using
    mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection g L V hV fun _ : Fin n ↦ e

/-- The inverse of the comparison `g^* (L^{⊗m}) ≅ (g^* L)^{⊗m}` sends the product of the pull-backs
of `m` sections of `L` over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the pull-back of the
product of the sections, restricted to `V`. -/
@[simp↓]
theorem mapTensorPowIso_inv_app_tensorPowProdSection (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) {m : ℕ}
    (e : Fin m → Γ(L, U)) :
    ((pullback g).mapTensorPowIso L m).inv.app V
        (tensorPowProdSection fun a ↦ g.pullbackSectionsLE L U V hV (e a)) =
      g.pullbackSectionsLE (TauCeti.tensorPow L m) U V hV (tensorPowProdSection e) := by
  rw [← mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection,
    Iso.modules_hom_inv_id_app_apply]

/-- The inverse of the comparison `g^* (Lⁿ) ≅ (g^* L)ⁿ` sends the `n`-th power of the pull-back of a
section `e` of `L` over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the pull-back of `eⁿ`
restricted to `V`. -/
@[simp↓]
theorem mapTensorPowIso_inv_app_tensorPowSection (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U))
    (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).inv.app V
        (tensorPowSection (g.pullbackSectionsLE L U V hV e) n) =
      g.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV (tensorPowSection e n) := by
  simpa only [tensorPowProdSection_const] using
    mapTensorPowIso_inv_app_tensorPowProdSection g L V hV fun _ : Fin n ↦ e

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X S : Scheme.{u}}

/-- **Push-forward of sections is multiplicative.** The tensor comparison
`f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` of the push-forward along `f : X ⟶ S` sends the product `t ⊗ e` of
two sections over an open `U` of `S` to their product `t ⊗ e` over `f ⁻¹ᵁ U`. -/
theorem pushforward_μ_app_tmulRight (f : X ⟶ S) (F L : X.Modules) {U : S.Opens}
    (e : Γ((pushforward f).obj L, U)) (t : Γ((pushforward f).obj F, U)) :
    (Functor.LaxMonoidal.μ (pushforward f) F L).app U (tmulRight ((pushforward f).obj F) e t) =
      tmulRight F (U := f ⁻¹ᵁ U) e t := by
  rw [tmulRight_apply]
  exact (SheafOfModules.pushforward_μ_app_tmul f.toRingCatSheafHom F L (.op U) t e).trans
    (tmulRight_apply F (L := L) (U := f ⁻¹ᵁ U) e t).symm

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

/-- On sections over `U`, the projection morphism `M ⊗ g_* N ⟶ g_* (g^* M ⊗ N)` sends `m ⊗ n` to
`g^* m ⊗ n`. -/
theorem tensorPushforwardHom_app_tmulRight (g : Y ⟶ X) (M : X.Modules) (N : Y.Modules)
    {U : X.Opens} (n : Γ((pushforward g).obj N, U)) (m : Γ(M, U)) :
    (g.tensorPushforwardHom M N).app U (tmulRight M n m) =
      tmulRight ((pullback g).obj M) (L := N) (U := g ⁻¹ᵁ U) n (g.pullbackSections M U m) := by
  rw [tensorPushforwardHom_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    pullbackSections_apply]
  exact (congrArg _ (whiskerRight_app_tmulRight _ _ _ _)).trans
    (pushforward_μ_app_tmulRight g ((pullback g).obj M) N n _)

end AlgebraicGeometry.Scheme.Hom
