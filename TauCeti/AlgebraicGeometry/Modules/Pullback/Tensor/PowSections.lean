/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Tensor.Sections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Pull-back of the powers of a section

Let `g : Y ⟶ X` be a morphism of schemes, `F` and `L` sheaves of modules on `X`, and `e` a section
of `L` over an open `U` of `X`. The pull-back of modules is a strong monoidal functor, so it comes
with comparisons `g^* (Lⁿ) ≅ (g^* L)ⁿ` (`CategoryTheory.Functor.mapTensorPowIso`) and
`g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` (`AlgebraicGeometry.Scheme.Hom.pullbackTensorTensorPowIso`). Under
these, the pull-back of `eⁿ` is the `n`-th power of the pull-back of `e`, and the pull-back of
`t ⊗ eⁿ`, for a section `t` of `F` over `U`, is the pull-back of `t` tensored with that power.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE` and
  `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_inv_app_tensorPowSection`: the comparison
  `g^* (Lⁿ) ≅ (g^* L)ⁿ` sends the pull-back of `eⁿ` to the `n`-th power of the pull-back of `e`, and
  its inverse sends that power back.
* `AlgebraicGeometry.Scheme.Hom.pullbackTensorTensorPowIso`: the comparison
  `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTensorTensorPowIso_hom_app_pullbackSectionsLE` and
  `AlgebraicGeometry.Scheme.Hom.pullbackTensorTensorPowIso_inv_app_tmulRight`: it sends the
  pull-back of `t ⊗ eⁿ` to the pull-back of `t` tensored with the `n`-th power of the pull-back
  of `e`, and its inverse sends that product back.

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

/-- **Pull-back of sections commutes with powers.** The comparison `g^* (Lⁿ) ≅ (g^* L)ⁿ` sends the
pull-back of the power `eⁿ` of a section `e` of `L` over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`,
to the `n`-th power of the pull-back of `e` restricted to `V`. -/
@[simp↓]
theorem mapTensorPowIso_hom_app_pullbackSectionsLE (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U))
    (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).hom.app V
        (g.pullbackSectionsLE (tensorPow L n) U V hV (tensorPowSection e n)) =
      tensorPowSection (g.pullbackSectionsLE L U V hV e) n := by
  induction n with
  | zero =>
    -- The comparison is the identification `g^* 𝒪_X ≅ 𝒪_Y`, which sends the pull-back of the
    -- function `1` to the function `1`.
    rw [Functor.mapTensorPowIso_zero, Iso.symm_hom, Functor.Monoidal.εIso_inv, pullback_η,
      tensorPowSection_zero, tensorPowSection_zero]
    exact (g.pullbackObjUnitIso_hom_app_pullbackSectionsLE V hV 1).trans
      (map_one (g.appLE U V hV).hom)
  | succ n ih =>
    rw [Functor.mapTensorPowIso_succ_hom, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      tensorPowSection_succ, tensorPowSection_succ, ← ih]
    refine (congrArg _ (g.δ_app_pullbackSectionsLE_tmulRight L (tensorPow L n) V hV _ e)).trans ?_
    exact whiskerLeft_app_tmulRight _ _ _ _

/-- The inverse of the comparison `g^* (Lⁿ) ≅ (g^* L)ⁿ` sends the `n`-th power of the pull-back of a
section `e` of `L` over `U`, restricted to an open `V ≤ g ⁻¹ᵁ U`, to the pull-back of `eⁿ`
restricted to `V`. -/
@[simp↓]
theorem mapTensorPowIso_inv_app_tensorPowSection (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) (e : Γ(L, U))
    (n : ℕ) :
    ((pullback g).mapTensorPowIso L n).inv.app V
        (tensorPowSection (g.pullbackSectionsLE L U V hV e) n) =
      g.pullbackSectionsLE (tensorPow L n) U V hV (tensorPowSection e n) := by
  rw [← mapTensorPowIso_hom_app_pullbackSectionsLE, Iso.modules_hom_inv_id_app_apply]

/-- The comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ`: the tensor comparison of the pull-back of
modules followed by the comparison `g^* (Lⁿ) ≅ (g^* L)ⁿ` on the second factor. -/
def pullbackTensorTensorPowIso (n : ℕ) :
    (pullback g).obj (F ⊗ tensorPow L n) ≅
      (pullback g).obj F ⊗ tensorPow ((pullback g).obj L) n :=
  (Functor.Monoidal.μIso (pullback g) F (tensorPow L n)).symm ≪≫
    whiskerLeftIso _ ((pullback g).mapTensorPowIso L n)

/-- The comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` is the tensor comparison of the pull-back of
modules followed by the comparison of powers. -/
theorem pullbackTensorTensorPowIso_hom (n : ℕ) :
    (g.pullbackTensorTensorPowIso F L n).hom =
      Functor.OplaxMonoidal.δ (pullback g) F (tensorPow L n) ≫
        (pullback g).obj F ◁ ((pullback g).mapTensorPowIso L n).hom :=
  (rfl)

/-- The inverse of the comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` is the inverse of the comparison
of powers followed by the multiplication `g^* F ⊗ g^* (Lⁿ) ⟶ g^* (F ⊗ Lⁿ)` of the pull-back of
modules. -/
theorem pullbackTensorTensorPowIso_inv (n : ℕ) :
    (g.pullbackTensorTensorPowIso F L n).inv =
      (pullback g).obj F ◁ ((pullback g).mapTensorPowIso L n).inv ≫
        Functor.LaxMonoidal.μ (pullback g) F (tensorPow L n) :=
  (rfl)

variable {L} in
/-- **Pull-back of twisted sections.** The comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends the
pull-back of `t ⊗ eⁿ`, for sections `t` of `F` and `e` of `L` over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to `t' ⊗ e'ⁿ`, where `t'` and `e'` are the pull-backs of `t` and `e` restricted
to `V`. -/
@[simp↓]
theorem pullbackTensorTensorPowIso_hom_app_pullbackSectionsLE (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (e : Γ(L, U)) (n : ℕ) (t : Γ(F, U)) :
    (g.pullbackTensorTensorPowIso F L n).hom.app V
        (g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (tmulRight F (tensorPowSection e n) t)) =
      tmulRight ((pullback g).obj F) (tensorPowSection (g.pullbackSectionsLE L U V hV e) n)
        (g.pullbackSectionsLE F U V hV t) := by
  rw [pullbackTensorTensorPowIso_hom, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    δ_app_pullbackSectionsLE_tmulRight, whiskerLeft_app_tmulRight,
    mapTensorPowIso_hom_app_pullbackSectionsLE]

variable {L} in
/-- The inverse of the comparison `g^* (F ⊗ Lⁿ) ≅ g^* F ⊗ (g^* L)ⁿ` sends `t' ⊗ e'ⁿ`, where `t'` and
`e'` are the pull-backs of sections `t` of `F` and `e` of `L` over `U`, restricted to an open
`V ≤ g ⁻¹ᵁ U`, to the pull-back of `t ⊗ eⁿ` restricted to `V`. -/
@[simp↓]
theorem pullbackTensorTensorPowIso_inv_app_tmulRight (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (e : Γ(L, U)) (n : ℕ) (t : Γ(F, U)) :
    (g.pullbackTensorTensorPowIso F L n).inv.app V
        (tmulRight ((pullback g).obj F) (tensorPowSection (g.pullbackSectionsLE L U V hV e) n)
          (g.pullbackSectionsLE F U V hV t)) =
      g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV (tmulRight F (tensorPowSection e n) t) := by
  rw [← pullbackTensorTensorPowIso_hom_app_pullbackSectionsLE, Iso.modules_hom_inv_id_app_apply]

end

end AlgebraicGeometry.Scheme.Hom
