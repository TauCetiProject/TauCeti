/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Change of generator of a cyclic subgroup

An automorphism `σ` of `ℤ/Nℤ`, for instance multiplication by a unit `u`, acts on points of exact
order `N` by replacing the point `P` with `σ(1)P` (`ModuliProblem.gammaOneIndexAction`). For a unit
this is the diamond action `P ↦ uP` on `[Γ₁(N)]`. The new point generates the same subgroup as a
relative effective Cartier divisor, including at residue characteristics dividing the level, so
the action commutes with the map `[Γ₁(N)] ⟶ [Γ₀(N)]`
(`ModuliProblem.gammaOneIndexAction_hom_comp_gammaOneToGammaZero`). Katz and Mazur identify
`[Γ₀(N)]` with the quotient of `[Γ₁(N)]` by this action of `(ℤ/Nℤ)ˣ` where `N` is invertible; this
file proves only that the action preserves the subgroup.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneIndexAction`: the right action of the
  automorphisms of `ℤ/Nℤ` on `[Γ₁(N)]` by change of generator.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneGenerator_indexAction`: the action precomposes
  the homomorphism `ℤ/Nℤ → E(S)` of a structure with the automorphism.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneIndexAction_hom_comp_gammaOneToGammaZero`:
  changing the generator does not change the cyclic subgroup.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §3.2 (`[Γ₁(N)]`-structures) and 7.4.2 (`[Γ₀(N)]` as the
  quotient of `[Γ₁(N)]` by the action `P ↦ uP` of `(ℤ/Nℤ)ˣ`).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

private noncomputable def reindexPoint (σ : MulAut (Multiplicative (ZMod N)))
    {X : EllObj B} (c : (gammaOne B N).obj (op X)) : (gammaOne B N).obj (op X) :=
  (gammaOneEquiv X).symm ⟨gammaOneGenerator c (σ (.ofAdd 1)),
    EllipticCurveGeom.isOfExactOrder_of_multiplesDivisor_eq
      ((X.curve.multiplesDivisor_indexAut (gammaOneGenerator c) σ).trans
        (by rw [gammaOneGenerator_one]))
      (EllipticCurveGeom.isOfExactOrder_def.mp (gammaOneEquiv X c).property)⟩

private theorem gammaOneGenerator_reindexPoint (σ : MulAut (Multiplicative (ZMod N)))
    {X : EllObj B} (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator (reindexPoint σ c) = (gammaOneGenerator c).comp σ.toMonoidHom := by
  apply MonoidHom.ext_mzmod
  rw [gammaOneGenerator_one, reindexPoint, Equiv.apply_symm_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]

private noncomputable def reindexPointHom (σ : MulAut (Multiplicative (ZMod N))) :
    gammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom (reindexPoint σ (X := X.unop))
  naturality X Y f := by
    ext c
    apply gammaOneGenerator_injective
    rw [← Quiver.Hom.op_unop f]
    simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [gammaOneGenerator_reindexPoint, gammaOneGenerator_map, gammaOneGenerator_map,
      gammaOneGenerator_reindexPoint, MonoidHom.comp_assoc]

private theorem reindexPointHom_app (σ : MulAut (Multiplicative (ZMod N))) (X : EllObj B)
    (c : (gammaOne B N).obj (op X)) : (reindexPointHom σ).app (op X) c = reindexPoint σ c :=
  (rfl)

private theorem gammaOneHom_ext {P : ModuliProblem B} {f g : P ⟶ gammaOne B N}
    (h : ∀ (X : EllObj B) (c : P.obj (op X)),
      gammaOneGenerator (f.app (op X) c) = gammaOneGenerator (g.app (op X) c)) : f = g := by
  ext X c
  exact gammaOneGenerator_injective X.unop (h X.unop c)

private theorem gammaOneGenerator_reindexPointHom (σ : MulAut (Multiplicative (ZMod N)))
    (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator ((reindexPointHom σ).app (op X) c) =
      (gammaOneGenerator c).comp σ.toMonoidHom := by
  rw [reindexPointHom_app, gammaOneGenerator_reindexPoint]

private theorem reindexPointHom_comp (σ τ : MulAut (Multiplicative (ZMod N))) :
    reindexPointHom (B := B) σ ≫ reindexPointHom τ = reindexPointHom (σ * τ) :=
  gammaOneHom_ext fun _ _ ↦ MonoidHom.ext fun _ ↦ by simp [gammaOneGenerator_reindexPointHom]

private theorem reindexPointHom_one : reindexPointHom (B := B) (N := N) 1 = 𝟙 _ :=
  gammaOneHom_ext fun _ _ ↦ MonoidHom.ext fun _ ↦ by simp [gammaOneGenerator_reindexPointHom]

variable (B N) in
/-- Change of generator by an automorphism of the cyclic indexing group. -/
noncomputable def gammaOneIndexAction :
    (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ →* Aut (gammaOne B N) where
  toFun σ := Aut.of
    { hom := reindexPointHom σ.unop
      inv := reindexPointHom σ.unop.symm
      hom_inv_id := by
        rw [reindexPointHom_comp, ← MulAut.inv_def, mul_inv_cancel, reindexPointHom_one]
      inv_hom_id := by
        rw [reindexPointHom_comp, ← MulAut.inv_def, inv_mul_cancel, reindexPointHom_one] }
  map_one' := by
    apply Aut.ext
    rw [Aut.one_asIso]
    exact Iso.ext reindexPointHom_one
  map_mul' σ τ := by
    apply Aut.ext
    rw [Aut.mul_asIso]
    exact Iso.ext (reindexPointHom_comp _ _).symm

/-- The change-of-generator action on the homomorphism sending one to the marked point. -/
@[simp]
theorem gammaOneGenerator_indexAction
    (σ : (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ) (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator ((gammaOneIndexAction B N σ).asIso.hom.app (op X) c) =
      (gammaOneGenerator c).comp σ.unop.toMonoidHom :=
  gammaOneGenerator_reindexPointHom σ.unop X c

/-- Changing the generator preserves the associated cyclic subgroup scheme. -/
theorem gammaOneIndexAction_hom_comp_gammaOneToGammaZero
    (σ : (MulAut (Multiplicative (ZMod N)))ᵐᵒᵖ) :
    (gammaOneIndexAction B N σ).asIso.hom ≫ gammaOneToGammaZero B N = gammaOneToGammaZero B N := by
  ext ⟨X⟩ c
  apply (gammaZeroEquiv X).injective
  apply Subtype.ext
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply, NatTrans.comp_app_apply]
  simp only [gammaZeroEquiv_gammaOneToGammaZero_app, ← gammaOneGenerator_one,
    gammaOneGenerator_indexAction, MonoidHom.comp_apply]
  exact X.curve.multiplesDivisor_indexAut _ _

end ModuliProblem

end TauCeti.AlgebraicGeometry
