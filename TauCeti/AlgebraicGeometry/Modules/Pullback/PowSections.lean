/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections

/-!
# Pull-back of sections twisted by the powers of a sheaf of modules

Let `g : Y ⟶ X` be a morphism of schemes and `F` and `L` sheaves of modules on `X`. The pull-back
of modules is a strong monoidal functor, so it comes with comparisons `g^* (Lⁿ) ≅ (g^* L)ⁿ`
(`CategoryTheory.Functor.mapTensorPowIso`) and `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ`
(`CategoryTheory.Functor.mapTensorTensorPowIso`).
For sections `t` of `F` and `p` of `Lⁿ` over an open of `X`, the second sends the pull-back of
`t ⊗ p` to `t' ⊗ p'`, where `t'` is the pull-back of `t`, and `p'` is the image of the pull-back of
`p` under the first. If `p` is a product `e₁ ⊗ ⋯ ⊗ eₙ` of sections of `L`, or a power `eⁿ`, then
`p'` is the product of the pull-backs of the `eᵢ`, or the `n`-th power of the pull-back of `e`
(`TauCeti/AlgebraicGeometry/Modules/Pullback/TensorSections.lean`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.mapTensorTensorPowIso_hom_app_pullbackSectionsLE`: the comparison
  `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends the pull-back of `t ⊗ p` to `t' ⊗ p'`.
* `AlgebraicGeometry.Scheme.Hom.mapTensorTensorPowIso_inv_app_tmulRight_tensorPowProdSection`
  and `AlgebraicGeometry.Scheme.Hom.mapTensorTensorPowIso_inv_app_tmulRight`: its inverse
  sends `t' ⊗ p'` back, for `p` a product of sections of `L` and for `p` a power.
* `AlgebraicGeometry.Scheme.Hom.map_mapTensorTensorPowIso_hom_app_pullbackSectionsLE`: its
  value on the pull-back of a section of `F ⊗ Lⁿ` that restricts to `x ⊗ p` on a smaller open.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, II.5, for inverse images and tensor
  products of sheaves of modules.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

noncomputable section

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F L : X.Modules) {U : X.Opens}

variable {L}

/-- **Pull-back of twisted sections.** The comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends the
pull-back of `t ⊗ p`, for sections `t` of `F` and `p` of `Lⁿ` over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to `t' ⊗ p'`, where `t'` is the pull-back of `t` restricted to `V`, and `p'` is the
image of the pull-back of `p` restricted to `V` under the comparison `g^* (Lⁿ) ≅ (g^* L)ⁿ`. -/
@[simp↓]
theorem mapTensorTensorPowIso_hom_app_pullbackSectionsLE (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    {n : ℕ} (p : Γ(tensorPow L n, U)) (t : Γ(F, U)) :
    ((pullback g).mapTensorTensorPowIso F L n).hom.app V
        (g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (tmulRight F p t)) =
      tmulRight ((pullback g).obj F)
        (((pullback g).mapTensorPowIso L n).hom.app V (g.pullbackSectionsLE _ U V hV p))
        (g.pullbackSectionsLE F U V hV t) := by
  rw [Functor.mapTensorTensorPowIso_hom, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    δ_app_pullbackSectionsLE_tmulRight, whiskerLeft_app_tmulRight]

/-- The inverse of the comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends `t' ⊗ (e₁' ⊗ ⋯ ⊗ eₙ')`,
where `t'` and `eᵢ'` are the pull-backs of sections `t` of `F` and `eᵢ` of `L` over `U`, restricted
to an open `V ≤ g ⁻¹ᵁ U`, to the pull-back of `t ⊗ (e₁ ⊗ ⋯ ⊗ eₙ)` restricted to `V`. -/
@[simp↓]
theorem mapTensorTensorPowIso_inv_app_tmulRight_tensorPowProdSection (V : Y.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) {n : ℕ} (e : Fin n → Γ(L, U)) (t : Γ(F, U)) :
    ((pullback g).mapTensorTensorPowIso F L n).inv.app V (tmulRight ((pullback g).obj F)
        (tensorPowProdSection fun i ↦ g.pullbackSectionsLE L U V hV (e i))
        (g.pullbackSectionsLE F U V hV t)) =
      g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (tmulRight F (tensorPowProdSection e) t) := by
  rw [← mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowProdSection,
    ← mapTensorTensorPowIso_hom_app_pullbackSectionsLE, Iso.modules_hom_inv_id_app_apply]

/-- The inverse of the comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends `t' ⊗ e'ⁿ`, where `t'` and
`e'` are the pull-backs of sections `t` of `F` and `e` of `L` over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to the pull-back of `t ⊗ eⁿ` restricted to `V`. -/
@[simp↓]
theorem mapTensorTensorPowIso_inv_app_tmulRight (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (e : Γ(L, U)) (n : ℕ) (t : Γ(F, U)) :
    ((pullback g).mapTensorTensorPowIso F L n).inv.app V
        (tmulRight ((pullback g).obj F) (tensorPowSection (g.pullbackSectionsLE L U V hV e) n)
          (g.pullbackSectionsLE F U V hV t)) =
      g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (tmulRight F (tensorPowSection e n) t) := by
  simpa only [tensorPowProdSection_const] using
    g.mapTensorTensorPowIso_inv_app_tmulRight_tensorPowProdSection F V hV (fun _ : Fin n ↦ e) t

/-- Let `W ⊆ U` be opens of `X`, and let `V ⊆ g⁻¹ U` and `V' ⊆ V ∩ g⁻¹ W` be opens of `Y`. If a
section `y` of `F ⊗ Lⁿ` over `U` restricts to `x ⊗ p` on `W`, then the pull-back of `y` to `V`, as a
section of `g^* F ⊗ (g^* L)ⁿ`, restricts on `V'` to `x' ⊗ p'`, where `x'` is the pull-back of `x` to
`V'`, and `p'` is the image of the pull-back of `p` to `V'` under `g^* (Lⁿ) ≅ (g^* L)ⁿ`. -/
theorem map_mapTensorTensorPowIso_hom_app_pullbackSectionsLE {W : X.Opens} {V V' : Y.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hWU : W ≤ U) (hV' : V' ≤ V) (hW : V' ≤ g ⁻¹ᵁ W) {n : ℕ}
    {y : Γ(F ⊗ tensorPow L n, U)} {p : Γ(tensorPow L n, W)} {x : Γ(F, W)}
    (h : (F ⊗ tensorPow L n).presheaf.map (homOfLE hWU).op y = tmulRight F p x) :
    ((pullback g).obj F ⊗ tensorPow ((pullback g).obj L) n).presheaf.map (homOfLE hV').op
        (((pullback g).mapTensorTensorPowIso F L n).hom.app V
          (g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV y)) =
      tmulRight ((pullback g).obj F)
        (((pullback g).mapTensorPowIso L n).hom.app V' (g.pullbackSectionsLE _ W V' hW p))
        (g.pullbackSectionsLE F W V' hW x) := by
  refine (((pullback g).mapTensorTensorPowIso F L n).hom.naturality_apply
    (homOfLE hV') _).symm.trans ?_
  rw [presheaf_map_pullbackSectionsLE, ← g.pullbackSectionsLE_map _ U _ _ (homOfLE hWU) hW, h,
    mapTensorTensorPowIso_hom_app_pullbackSectionsLE]

end

end AlgebraicGeometry.Scheme.Hom
