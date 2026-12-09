/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
public import TauCeti.AlgebraicGeometry.ModularCurve.HomLevel
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Change of generator of a point of exact order `N`

An automorphism `σ` of `ℤ/Nℤ`, for instance multiplication by a unit `u`, acts on points of exact
order `N` by replacing the point `P` with `σ(1)P` (`ModuliProblem.gammaOneIndexAction`). For a unit
this is the diamond action `P ↦ uP` on `[Γ₁(N)]`.

A `[Γ₁(N)]`-structure is the same as a homomorphism `φ : ℤ/Nℤ → E(S)` for which `φ(1)` has exact
order `N`, through `a ↦ aP` (`ModuliProblem.gammaOneGenerator`). Precomposition with automorphisms
of `ℤ/Nℤ` acts on such homomorphisms (`ModuliProblem.homLevelAction`): `φ(σ(1))` again has exact
order `N`, because it generates the same divisor `[P] + [2P] + ⋯ + [NP]`
(`EllipticCurveGeom.multiplesDivisor_indexAut`), including at residue characteristics dividing the
level. The change-of-generator action is that action, transported to `[Γ₁(N)]`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneIndexAction`: the right action of the
  automorphisms of `ℤ/Nℤ` on `[Γ₁(N)]` by change of generator.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneGenerator_indexAction`: the action precomposes
  the homomorphism `ℤ/Nℤ → E(S)` of a structure with the automorphism.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_gammaOneIndexAction`: the action by `σ`
  replaces the point `P` of a structure by `σ(1)P`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §3.2 (`[Γ₁(N)]`-structures) and 7.4.2 (the action
  `P ↦ uP` of `(ℤ/Nℤ)ˣ` on `[Γ₁(N)]`).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- The image of one under a homomorphism `ℤ/Nℤ → E(S)` keeps exact order `N` under base
change. -/
private theorem isOfExactOrder_ofAdd_one_pointsPullback {X Y : EllObj B}
    {φ : Multiplicative (ZMod N) →* (𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap)} (f : X ⟶ Y)
    (h : Y.curve.IsOfExactOrder (φ (.ofAdd 1)) N) :
    X.curve.IsOfExactOrder
      (((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ) (.ofAdd 1)) N :=
  h.pointsPullback f.isPullback f.zero_total

variable (B N) in
/-- The homomorphisms `ℤ/Nℤ → E(S)` sending one to a point of exact order `N`. -/
private noncomputable abbrev gammaOneHomLevel : ModuliProblem B :=
  homLevel B (Multiplicative (ZMod N)) (fun X φ ↦ X.curve.IsOfExactOrder (φ (.ofAdd 1)) N)
    isOfExactOrder_ofAdd_one_pointsPullback

/-- The level structures of `gammaOneHomLevel` are the homomorphisms `ℤ/Nℤ → E(S)` sending one to
a point of exact order `N`. -/
private noncomputable abbrev gammaOneHomLevelEquiv (X : EllObj B) :
    (gammaOneHomLevel B N).obj (op X) ≃
      {φ : Multiplicative (ZMod N) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) //
        X.curve.IsOfExactOrder (φ (.ofAdd 1)) N} :=
  homLevelEquiv (hp := isOfExactOrder_ofAdd_one_pointsPullback) X

/-- Precomposing with an automorphism of `ℤ/Nℤ` keeps the image of one of exact order `N`: the new
image generates the same divisor of multiples. -/
private theorem isOfExactOrder_comp_indexAut {X : EllObj B}
    {φ : Multiplicative (ZMod N) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap)}
    (σ : MulAut (Multiplicative (ZMod N))) (h : X.curve.IsOfExactOrder (φ (.ofAdd 1)) N) :
    X.curve.IsOfExactOrder ((φ.comp σ.toMonoidHom) (.ofAdd 1)) N :=
  EllipticCurveGeom.isOfExactOrder_of_multiplesDivisor_eq_of_isSubgroup
    (X.curve.multiplesDivisor_indexAut φ σ) (EllipticCurveGeom.isOfExactOrder_def.mp h)

variable [NeZero N]

/-- A `[Γ₁(N)]`-structure with point `P` is the homomorphism `a ↦ aP` from `ℤ/Nℤ`. -/
private noncomputable def gammaOneEquivHomLevel (X : EllObj B) :
    (gammaOne B N).obj (op X) ≃ (gammaOneHomLevel B N).obj (op X) where
  toFun c := (gammaOneHomLevelEquiv X).symm ⟨gammaOneGenerator c, by
    rw [gammaOneGenerator_one]
    exact (gammaOneEquiv X c).property⟩
  invFun α := (gammaOneEquiv X).symm
    ⟨(gammaOneHomLevelEquiv X α).val (.ofAdd 1), (gammaOneHomLevelEquiv X α).property⟩
  left_inv c := by
    apply (gammaOneEquiv X).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, gammaOneGenerator_one]
  right_inv α := by
    apply (gammaOneHomLevelEquiv X).injective
    apply Subtype.ext
    apply MonoidHom.ext_mzmod
    rw [Equiv.apply_symm_apply, gammaOneGenerator_one, Equiv.apply_symm_apply]

private theorem gammaOneHomLevelEquiv_gammaOneEquivHomLevel (X : EllObj B)
    (c : (gammaOne B N).obj (op X)) :
    (gammaOneHomLevelEquiv X (gammaOneEquivHomLevel X c)).val = gammaOneGenerator c :=
  congrArg Subtype.val ((gammaOneHomLevelEquiv X).apply_symm_apply _)

private theorem gammaOneGenerator_gammaOneEquivHomLevel_symm (X : EllObj B)
    (α : (gammaOneHomLevel B N).obj (op X)) :
    gammaOneGenerator ((gammaOneEquivHomLevel X).symm α) = (gammaOneHomLevelEquiv X α).val := by
  rw [← gammaOneHomLevelEquiv_gammaOneEquivHomLevel, Equiv.apply_symm_apply]

variable (B N) in
/-- `[Γ₁(N)]` is the moduli problem of homomorphisms `ℤ/Nℤ → E(S)` sending one to a point of
exact order `N`. -/
private noncomputable def gammaOneIsoHomLevel : gammaOne B N ≅ gammaOneHomLevel B N :=
  NatIso.ofComponents (fun X ↦ (gammaOneEquivHomLevel X.unop).toIso) fun {X Y} f ↦ by
    ext c
    apply (gammaOneHomLevelEquiv Y.unop).injective
    apply Subtype.ext
    rw [← Quiver.Hom.op_unop f]
    simp only [TypeCat.Fun.toFun_apply, comp_apply, Equiv.toIso_hom_hom_apply]
    rw [gammaOneHomLevelEquiv_gammaOneEquivHomLevel, gammaOneGenerator_map, homLevelEquiv_map,
      gammaOneHomLevelEquiv_gammaOneEquivHomLevel]

private theorem gammaOneIsoHomLevel_hom_app (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    (gammaOneIsoHomLevel B N).hom.app (op X) c = gammaOneEquivHomLevel X c :=
  (rfl)

private theorem gammaOneIsoHomLevel_inv_app (X : EllObj B)
    (α : (gammaOneHomLevel B N).obj (op X)) :
    (gammaOneIsoHomLevel B N).inv.app (op X) α = (gammaOneEquivHomLevel X).symm α :=
  (rfl)

variable (B N) in
/-- **Change of generator** by an automorphism `σ` of `ℤ/Nℤ`: the point `P` of a
`[Γ₁(N)]`-structure becomes `σ(1)P` (`gammaOneEquiv_gammaOneIndexAction`). This is the action
`ModuliProblem.homLevelAction` of automorphisms of `ℤ/Nℤ` on homomorphisms `φ : ℤ/Nℤ → E(S)`
sending one to a point of exact order `N`, transported to `[Γ₁(N)]` along `a ↦ aP`. A point is
not a homomorphism, so the condition of `homLevelAction` is placed on the image of one, and its
invariance is that `σ(1)P` generates the same divisor `[P] + ⋯ + [NP]`. -/
noncomputable def gammaOneIndexAction :
    (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ →* Aut (gammaOne B N) :=
  (Aut.autMulEquivOfIso (gammaOneIsoHomLevel B N).symm).toMonoidHom.comp
    (homLevelAction B _ fun _ _ σ h ↦ isOfExactOrder_comp_indexAut σ h)

/-- The change-of-generator action on the homomorphism sending one to the marked point. -/
@[simp]
theorem gammaOneGenerator_indexAction
    (σ : (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ) (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator ((gammaOneIndexAction B N σ).asIso.hom.app (op X) c) =
      (gammaOneGenerator c).comp σ.unop.toMonoidHom := by
  rw [gammaOneIndexAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_symm_eq,
    Iso.symm_hom, NatTrans.comp_app_apply, NatTrans.comp_app_apply, gammaOneIsoHomLevel_inv_app,
    gammaOneGenerator_gammaOneEquivHomLevel_symm, homLevelEquiv_homLevelAction_hom_app,
    gammaOneIsoHomLevel_hom_app, gammaOneHomLevelEquiv_gammaOneEquivHomLevel]

/-- The change-of-generator action by `σ` replaces the point `P` of a structure by `σ(1)P`. -/
@[simp]
theorem gammaOneEquiv_gammaOneIndexAction
    (σ : (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ) (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneIndexAction B N σ).asIso.hom.app (op X) c)).val =
      gammaOneGenerator c (σ.unop (.ofAdd 1)) := by
  rw [← gammaOneGenerator_one, gammaOneGenerator_indexAction, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]

end TauCeti.AlgebraicGeometry.ModuliProblem
