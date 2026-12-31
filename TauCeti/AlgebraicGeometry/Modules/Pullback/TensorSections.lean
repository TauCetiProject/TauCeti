/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Pairing
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
import TauCeti.AlgebraicGeometry.Modules.Tensor.Multiplication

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

For a pairing `φ : M ⊗ N ⟶ K` on `X` and a section `s` of `M` over `U`, the file also defines
multiplication by the pull-back of `s`, a map `g^* N ⟶ g^* K`, whenever `g ⁻¹ᵁ U = ⊤`.

Push-forward of sections along `f : X ⟶ S` is multiplicative as well: the tensor comparison
`f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` sends the product `t ⊗ e` over an open `U` of `S` to the product
`t ⊗ e` over `f ⁻¹ᵁ U`. Consequently the projection morphism `M ⊗ g_* N ⟶ g_* (g^* M ⊗ N)` sends
`m ⊗ n` to `g^* m ⊗ n`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSectionsLE_tmulRight`: the comparison
  `g^* (F ⊗ L) ⟶ g^* F ⊗ g^* L` sends the pull-back of `t ⊗ e` to an open `V ≤ g ⁻¹ᵁ U` to the
  product of the pull-backs of `t` and `e` to `V`.
* `AlgebraicGeometry.Scheme.Hom.δ_app_pullbackSections_tmulRight`: the same over `g ⁻¹ᵁ U`.
* `AlgebraicGeometry.Scheme.Hom.pullbackPairing_app_tmulRight` evaluates the pairing on two
  sections pulled back to an open in the inverse image.
* `AlgebraicGeometry.Scheme.Hom.sectionMulLE` gives a map `g^* N ⟶ g^* K` for a pairing
  `φ : M ⊗ N ⟶ K` and a section of `M` over `U` with `g ⁻¹ᵁ U = ⊤`.
* `AlgebraicGeometry.Scheme.Hom.sectionMulLE_app_apply` evaluates this map on any section of
  `g^* N`, and `AlgebraicGeometry.Scheme.Hom.sectionMulLE_app_pullbackSectionsLE_of_hom` on the
  pull-back of a section of `N` over an open contained in `U`.
* `AlgebraicGeometry.Scheme.Hom.pullback_map_sectionMulLE` compares this map with
  multiplication by the same section after a further pullback.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection`:
  the comparison `g^* (L^{⊗m}) ≅ (g^* L)^{⊗m}` sends the pull-back of a product of `m` sections to
  the product of their pull-backs.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection`: the
  same for the powers `eⁿ` of one section.
* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_inv_app_tensorPowProdSection` and
  `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_inv_app_tensorPowSection`: the inverse comparison
  sends these products and powers of pull-backs back.
* `AlgebraicGeometry.Scheme.Hom.surjective_sectionsFunctor_μ_pullback_of_le`: if the pull-backs of
  the sections of `F ⊗ L` over `U` generate over the functions on an open `V ≤ g ⁻¹ᵁ U`, then
  surjectivity of the multiplication of sections over `U` passes to `g^* F` and `g^* L` over `V`.
* `AlgebraicGeometry.Scheme.Modules.pushforward_μ_app_tmulRight`: the tensor comparison
  `f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` sends `t ⊗ e` over `U` to `t ⊗ e` over `f ⁻¹ᵁ U`.
* `AlgebraicGeometry.Scheme.Hom.surjective_pushforward_μ_app`: this comparison is surjective over
  `U` if the multiplication of the sections of `F` and `L` over `f ⁻¹ᵁ U` is.
* `AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_app_tmulRight`: on sections, the projection
  morphism `M ⊗ g_* N ⟶ g_* (g^* M ⊗ N)` sends `m ⊗ n` to `g^* m ⊗ n`.

The pairing formula, multiplication by a local section and its pullback laws are adapted
from Richard Eager's unpublished Lean formalization of Grassmannians.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5, for inverse images and tensor products of sheaves of
  modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F L : X.Modules) {M N K : X.Modules} {U : X.Opens}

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

/-- Pairing the pullbacks of `s` and `n` to `W ≤ g ⁻¹ᵁ U` gives the pullback of
`φ.app U (s ⊗ n)` to `W`. -/
@[simp]
lemma pullbackPairing_app_tmulRight (φ : M ⊗ N ⟶ K) (W : Y.Opens) (hW : W ≤ g ⁻¹ᵁ U)
    (s : Γ(M, U)) (n : Γ(N, U)) :
    (g.pullbackPairing φ).app W
        (tmulRight ((pullback g).obj M) (g.pullbackSectionsLE N U W hW n)
          (g.pullbackSectionsLE M U W hW s)) =
      g.pullbackSectionsLE K U W hW (φ.app U (tmulRight M n s)) := by
  rw [pullbackPairing_def, ← δ_app_pullbackSectionsLE_tmulRight g M N W hW n s]
  rw [← Modules.Hom.comp_app_apply, Functor.Monoidal.δ_μ_assoc, pullbackSectionsLE_naturality]

noncomputable section

open Modules.Hom

variable {Z : Scheme.{u}} {M' N' K' : X.Modules}

/-- The pullback of multiplication by `s` is multiplication by the pullback of `s`. -/
lemma pullback_map_sectionMul (φ : M ⊗ N ⟶ K) (s : Γ(M, ⊤)) :
    (pullback g).map (sectionMul φ s) =
      sectionMul (g.pullbackPairing φ)
        (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) := by
  rw [sectionMul_def, sectionMul_def, pullbackPairing_def,
    tensorWithSection_def, tensorWithSection_def, pullbackSectionsLE_top]
  rw [unitHomEquivTop_symm_pullbackSections, ← pullback_ε, whiskerLeft_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.LaxBraided.braided_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc (pullback g) (X := 𝟙_ X.Modules) N
      (M.unitHomEquivTop.symm s),
    Functor.LaxMonoidal.right_unitality_inv_assoc]

/-- Multiplication `g^* N ⟶ g^* K` under `φ` by a section over `U` with `g ⁻¹ᵁ U = ⊤`. -/
def sectionMulLE (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    (pullback g).obj N ⟶ (pullback g).obj K :=
  sectionMul (g.pullbackPairing φ) (g.pullbackSectionsLE M U ⊤ hU s)

/-- `sectionMulLE` is multiplication by the pulled back section under the pulled back pairing. -/
lemma sectionMulLE_def (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    g.sectionMulLE φ hU s =
      sectionMul (g.pullbackPairing φ) (g.pullbackSectionsLE M U ⊤ hU s) :=
  (rfl)

/-- For a global section, `sectionMulLE` is the pullback of `sectionMul`. -/
lemma sectionMulLE_top (φ : M ⊗ N ⟶ K) (s : Γ(M, ⊤)) :
    g.sectionMulLE φ g.preimage_top.ge s = (pullback g).map (sectionMul φ s) := by
  rw [sectionMulLE_def, pullback_map_sectionMul]

/-- Restricting to a smaller open `W` with `⊤ ≤ g ⁻¹ᵁ W` preserves multiplication. -/
lemma sectionMulLE_map (φ : M ⊗ N ⟶ K) {W : X.Opens} (i : W ⟶ U) (hW : ⊤ ≤ g ⁻¹ᵁ W)
    (s : Γ(M, U)) :
    g.sectionMulLE φ hW (M.presheaf.map i.op s) =
      g.sectionMulLE φ (hW.trans (g.preimage_mono i.le)) s := by
  rw [sectionMulLE_def, sectionMulLE_def, pullbackSectionsLE_map]

/-- Multiplication by the pullback of the zero section vanishes. -/
@[simp]
lemma sectionMulLE_zero (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) :
    g.sectionMulLE φ hU 0 = 0 := by
  rw [sectionMulLE_def, map_zero, sectionMul_zero]

/-- `sectionMulLE` is additive in the section. -/
lemma sectionMulLE_add (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s t : Γ(M, U)) :
    g.sectionMulLE φ hU (s + t) = g.sectionMulLE φ hU s + g.sectionMulLE φ hU t := by
  rw [sectionMulLE_def, map_add, sectionMul_add, sectionMulLE_def, sectionMulLE_def]

/-- Multiplication by `r • s` is multiplication by `s` followed by that by the pullback of `r`. -/
lemma sectionMulLE_smul (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (r : Γ(X, U)) (s : Γ(M, U)) :
    g.sectionMulLE φ hU (r • s) =
      g.sectionMulLE φ hU s ≫ globalSectionsSmul _ (g.appLE U ⊤ hU r) := by
  rw [sectionMulLE_def, map_smulₛₗ, sectionMul_smul, sectionMulLE_def]

/-- `sectionMulLE` is natural in the target of the pairing. -/
@[reassoc]
lemma sectionMulLE_comp (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) (k : K ⟶ K') :
    g.sectionMulLE φ hU s ≫ (pullback g).map k = g.sectionMulLE (φ ≫ k) hU s := by
  rw [sectionMulLE_def, sectionMulLE_def, sectionMul_comp, pullbackPairing_comp_map]

/-- `sectionMulLE` is natural in the second factor of the pairing. -/
@[reassoc]
lemma comp_sectionMulLE (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) (n : N' ⟶ N) :
    (pullback g).map n ≫ g.sectionMulLE φ hU s = g.sectionMulLE (M ◁ n ≫ φ) hU s := by
  rw [sectionMulLE_def, sectionMulLE_def, comp_sectionMul, whiskerLeft_map_comp_pullbackPairing]

/-- `sectionMulLE` is natural in the first factor of the pairing. -/
lemma sectionMulLE_hom_app (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (m : M' ⟶ M) (s : Γ(M', U)) :
    g.sectionMulLE φ hU (m.app U s) = g.sectionMulLE (m ▷ N ≫ φ) hU s := by
  rw [sectionMulLE_def, sectionMulLE_def, ← pullbackSectionsLE_naturality, sectionMul_hom_app,
    map_whiskerRight_comp_pullbackPairing]

/-- For `⊤ ≤ g ⁻¹ᵁ U` and any open `W` of `Y`, multiplication by `s` sends a section `t` of `g^* N`
over `W` to the pulled-back pairing of the pullback of `s` to `W` with `t`. -/
lemma sectionMulLE_app_apply (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) (W : Y.Opens)
    (t : Γ((pullback g).obj N, W)) :
    (g.sectionMulLE φ hU s).app W t =
      (g.pullbackPairing φ).app W
        (tmulRight ((pullback g).obj M) t (g.pullbackSectionsLE M U W (le_top.trans hU) s)) := by
  rw [sectionMulLE_def, sectionMul_app_apply, presheaf_map_pullbackSectionsLE]

/-- For `⊤ ≤ g ⁻¹ᵁ U`, an open `V` contained in `U` and `W ≤ g ⁻¹ᵁ V`, multiplication by `s` sends
the pullback to `W` of a section `n` of `N` over `V` to the pullback to `W` of `φ (s|_V ⊗ n)`. -/
lemma sectionMulLE_app_pullbackSectionsLE_of_hom (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U)
    {V : X.Opens} (i : V ⟶ U) (W : Y.Opens) (hW : W ≤ g ⁻¹ᵁ V) (s : Γ(M, U)) (n : Γ(N, V)) :
    (g.sectionMulLE φ hU s).app W (g.pullbackSectionsLE N V W hW n) =
      g.pullbackSectionsLE K V W hW (φ.app V (tmulRight M n (M.presheaf.map i.op s))) := by
  rw [sectionMulLE_app_apply, ← pullbackSectionsLE_map g M U W (le_top.trans hU) i hW,
    pullbackPairing_app_tmulRight]

/-- For `⊤ ≤ g ⁻¹ᵁ U` and any open `W` of `Y`, multiplication by `s` sends the pullback of `n`
to `W` to the pullback of `φ (s ⊗ n)` to `W`. -/
@[simp]
lemma sectionMulLE_app_pullbackSectionsLE (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (W : Y.Opens)
    (s : Γ(M, U)) (n : Γ(N, U)) :
    (g.sectionMulLE φ hU s).app W (g.pullbackSectionsLE N U W (le_top.trans hU) n) =
      g.pullbackSectionsLE K U W (le_top.trans hU) (φ.app U (tmulRight M n s)) := by
  simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using
    g.sectionMulLE_app_pullbackSectionsLE_of_hom φ hU (𝟙 U) W (le_top.trans hU) s n

/-- For `V ≤ g ⁻¹ᵁ U` and `⊤ ≤ k ⁻¹ᵁ V`, multiplication by the section pulled back to `V`
and then along `k` agrees with multiplication along the composite. -/
lemma sectionMulLE_pullbackSectionsLE_comp (k : Z ⟶ Y) (φ : M ⊗ N ⟶ K) {V : Y.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hk : ⊤ ≤ k ⁻¹ᵁ V) (s : Γ(M, U)) :
    k.sectionMulLE (g.pullbackPairing φ) hk (g.pullbackSectionsLE M U V hV s) ≫
        (pullbackComp k g).hom.app K =
      (pullbackComp k g).hom.app N ≫
        (k ≫ g).sectionMulLE φ (hk.trans (k.preimage_mono hV)) s := by
  rw [sectionMulLE_def, sectionMul_comp, pullbackPairing_comp_hom]
  rw [sectionMulLE_def, comp_sectionMul, ← pullbackSectionsLE_comp_hom g M U k V hV hk s,
    sectionMul_hom_app, tensorHom_def_assoc]

/-- The pullback along `k` of multiplication by `s` on `g^* N` is multiplication by `s` on
`(k ≫ g)^* N`. -/
lemma pullback_map_sectionMulLE (k : Z ⟶ Y) (φ : M ⊗ N ⟶ K) (hU : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    (pullback k).map (g.sectionMulLE φ hU s) ≫ (pullbackComp k g).hom.app K =
      (pullbackComp k g).hom.app N ≫
        (k ≫ g).sectionMulLE φ (k.preimage_top.ge.trans (k.preimage_mono hU)) s := by
  rw [sectionMulLE_def, ← sectionMulLE_top]
  exact sectionMulLE_pullbackSectionsLE_comp g k φ hU k.preimage_top.ge s

end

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

/-- **Surjective multiplication passes to a pull-back.** Let `U` be an open of `X` and
`V ≤ g ⁻¹ᵁ U`. If the multiplication of sections of `F` and `L` over `U` is surjective and the
pull-backs of the sections of `F ⊗ L` over `U`, restricted to `V`, generate the sections of
`g^* (F ⊗ L)` over `V` over the functions on `V`, then the multiplication of sections of `g^* F` and
`g^* L` over `V` is surjective. -/
theorem surjective_sectionsFunctor_μ_pullback_of_le {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (hs : Submodule.span Γ(Y, V) (Set.range (g.pullbackSectionsLE (F ⊗ L) U V hV)) = ⊤)
    (h : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F L)) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor V)
      ((pullback g).obj F) ((pullback g).obj L)) := by
  refine (surjective_sectionsFunctor_μ_iff_span_image2_eq_top Γ(Y, V) Submodule.span_univ
    Submodule.span_univ).mpr (top_le_iff.mp ?_)
  rw [← ((Functor.OplaxMonoidal.δ (pullback g) F L).span_image_app_eq_top_iff Γ(Y, V) _).mpr hs,
    Submodule.span_le]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨w, rfl⟩ := h c
  refine sectionsFunctor_μ_apply_mem (P := (Submodule.span Γ(Y, V) _).toAddSubmonoid.comap
    (((Functor.OplaxMonoidal.δ (pullback g) F L).app V).hom.comp
      (g.pullbackSectionsLE (F ⊗ L) U V hV).toAddMonoidHom)) (fun a b ↦ ?_) w
  exact Submodule.subset_span ⟨_, Set.mem_univ _, _, Set.mem_univ _,
    (g.δ_app_pullbackSectionsLE_tmulRight F L V hV b a).symm⟩

/-- **Surjective multiplication passes to a pull-back**, over the whole inverse image: the case
`V = g ⁻¹ᵁ U` of `AlgebraicGeometry.Scheme.Hom.surjective_sectionsFunctor_μ_pullback_of_le`. -/
theorem surjective_sectionsFunctor_μ_pullback
    (hs : Submodule.span Γ(Y, g ⁻¹ᵁ U) (Set.range (g.pullbackSections (F ⊗ L) U)) = ⊤)
    (h : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor U) F L)) :
    Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor (g ⁻¹ᵁ U))
      ((pullback g).obj F) ((pullback g).obj L)) :=
  g.surjective_sectionsFunctor_μ_pullback_of_le F L le_rfl
    (by simpa only [Set.range, pullbackSectionsLE_self] using hs) h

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

/-- **Multiplication of direct images.** If the multiplication of the sections of `F` and `L` over
`f ⁻¹ᵁ U` is surjective, then the tensor comparison `f_* F ⊗ f_* L ⟶ f_* (F ⊗ L)` is surjective on
sections over `U`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.surjective_pushforward_μ_app (f : X ⟶ S)
    {F L : X.Modules} {U : S.Opens}
    (h : Function.Surjective (Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ U)) F L)) :
    Function.Surjective ((Functor.LaxMonoidal.μ (pushforward f) F L).app U) := by
  intro z
  obtain ⟨w, rfl⟩ := h z
  let P : AddSubgroup Γ(F ⊗ L, f ⁻¹ᵁ U) :=
    ((Functor.LaxMonoidal.μ (pushforward f) F L).app U).hom.range
  have hP (a : Γ(F, f ⁻¹ᵁ U)) (b : Γ(L, f ⁻¹ᵁ U)) : tmulRight F b a ∈ P :=
    AddMonoidHom.mem_range.mpr
      ⟨tmulRight ((pushforward f).obj F) b a, pushforward_μ_app_tmulRight f F L b a⟩
  exact AddMonoidHom.mem_range.mp
    (TauCeti.AlgebraicGeometry.Scheme.Modules.sectionsFunctor_μ_apply_mem hP w)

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
