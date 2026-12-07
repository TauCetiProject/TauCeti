/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero
public import TauCeti.Data.ZMod.MonoidHomEquiv
import Mathlib.Data.ZMod.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison

/-!
# Change of generator of a cyclic subgroup

A unit modulo the level acts on points of exact order by replacing the generator.
This preserves the subgroup as a relative effective Cartier divisor, including at
residue characteristics dividing the level.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry

/-- The units modulo `N` are the automorphisms of its cyclic indexing group. This is Mathlib's
`ZMod.AddAutEquivUnits` read through `MulAutMultiplicative`, as in `IsCyclic.mulAutMulEquiv`. -/
noncomputable def zmodUnitsIndexAut (N : ℕ) :
    (ZMod N)ˣ ≃* MulAut (Multiplicative (ZMod N)) :=
  ((MulAutMultiplicative (ZMod N)).trans (ZMod.AddAutEquivUnits N).toMultiplicative).symm

/-- A unit operates on indices by multiplication modulo the level. -/
@[simp]
theorem zmodUnitsIndexAut_apply {N : ℕ} (u : (ZMod N)ˣ) (i : ZMod N) :
    zmodUnitsIndexAut N u (.ofAdd i) = .ofAdd ((u : ZMod N) * i) := by
  simp only [zmodUnitsIndexAut]
  rfl

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

/-- The cyclic homomorphism sending one to a given point of exact order. -/
noncomputable def gammaOneGenerator {X : EllObj B} (c : (gammaOne B N).obj (op X)) :
    Multiplicative (ZMod N) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) :=
  (zmodMonoidHomEquiv N _).symm
    ⟨(gammaOneEquiv X c).val, (gammaOneEquiv X c).property.pow_eq_one⟩

@[simp]
theorem gammaOneGenerator_one {X : EllObj B} (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator c (.ofAdd 1) = (gammaOneEquiv X c).val :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

/-- A marked point is determined by its homomorphism from the cyclic group. -/
theorem gammaOneGenerator_injective (X : EllObj B) :
    Function.Injective (gammaOneGenerator (B := B) (N := N) (X := X)) := by
  intro c d h
  apply (gammaOneEquiv X).injective
  apply Subtype.ext
  simpa only [gammaOneGenerator_one] using DFunLike.congr_fun h (.ofAdd 1)

@[simp]
theorem gammaOneGenerator_map {X Y : EllObj B} (f : X ⟶ Y) (c : (gammaOne B N).obj (op Y)) :
    gammaOneGenerator ((gammaOne B N).map f.op c) =
      (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp (gammaOneGenerator c) := by
  apply MonoidHom.ext_mzmod
  rw [gammaOneGenerator_one, MonoidHom.comp_apply, gammaOneGenerator_one, gammaOneEquiv_map]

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
  rw [gammaOneGenerator_one, reindexPoint, Equiv.apply_symm_apply]
  rfl

private noncomputable def reindexPointHom (σ : MulAut (Multiplicative (ZMod N))) :
    gammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom (reindexPoint σ (X := X.unop))
  naturality X Y f := by
    ext c
    apply gammaOneGenerator_injective
    rw [← Quiver.Hom.op_unop f]
    change gammaOneGenerator (reindexPoint σ ((gammaOne B N).map f.unop.op c)) =
      gammaOneGenerator ((gammaOne B N).map f.unop.op (reindexPoint σ c))
    rw [gammaOneGenerator_reindexPoint, gammaOneGenerator_map, gammaOneGenerator_map,
      gammaOneGenerator_reindexPoint]
    rfl

private theorem gammaOneHom_ext {P : ModuliProblem B} {f g : P ⟶ gammaOne B N}
    (h : ∀ (X : EllObj B) (c : P.obj (op X)),
      gammaOneGenerator (f.app (op X) c) = gammaOneGenerator (g.app (op X) c)) : f = g := by
  ext X c
  exact gammaOneGenerator_injective X.unop (h X.unop c)

private theorem gammaOneGenerator_reindexPointHom (σ : MulAut (Multiplicative (ZMod N)))
    (X : EllObj B) (c : (gammaOne B N).obj (op X)) :
    gammaOneGenerator ((reindexPointHom σ).app (op X) c) =
      (gammaOneGenerator c).comp σ.toMonoidHom :=
  gammaOneGenerator_reindexPoint σ c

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
  change (gammaZeroEquiv X ((gammaOneToGammaZero B N).app _
    ((gammaOneIndexAction B N σ).asIso.hom.app _ c))).val =
      (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X) c)).val
  simp only [gammaZeroEquiv_gammaOneToGammaZero_app, ← gammaOneGenerator_one,
    gammaOneGenerator_indexAction, MonoidHom.comp_apply]
  exact X.curve.multiplesDivisor_indexAut _ _

end ModuliProblem

end TauCeti.AlgebraicGeometry
