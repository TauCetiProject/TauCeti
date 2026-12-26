/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fppf.SheafLift
import TauCeti.Algebra.Group.ULift
import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# The multiplicative group on the big fppf site

Evaluation at the identity of a scheme identifies degree-zero cohomology of
the lifted multiplicative group on its big fppf site with its global units.
The lifted `n`-th power map acts by multiplication by `n` and kills the image of `μ_n`.

The lifted power identities and the degree-zero equivalence are adapted from Tau Ceti PR #64801.
-/

public noncomputable section

open CategoryTheory Sheaf

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u})

/-- The lifted fppf power map is multiplication by the exponent in additive notation. -/
lemma fppfSheafLift_map_powHom_eq_nsmul_id (n : ℕ) :
    (fppfSheafLift X).map (powHom X n) = n • 𝟙 ((fppfSheafLift X).obj (Gm X)) := by
  rw [powHom_eq_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]

/-- Multiplication by `n` kills the lifted inclusion of `μ_n` into the units. -/
@[simp↓]
lemma fppfSheafLift_map_muToGm_comp_nsmul_id (n : ℕ) :
    (fppfSheafLift X).map (muToGm X n) ≫ (n • 𝟙 ((fppfSheafLift X).obj (Gm X))) = 0 := by
  rw [← fppfSheafLift_map_powHom_eq_nsmul_id, ← Functor.map_comp, muToGm_comp_powHom,
    Functor.map_zero]

/-- Global units compute degree zero of the fppf multiplicative group. -/
def unitsMulEquivFppfH0 :
    Γ(X, ⊤)ˣ ≃* Multiplicative (H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 0) :=
  AddEquiv.toMultiplicativeRight
    ((AddEquiv.ulift.symm.trans (fppfSheafLiftGmObjEquiv X (.mk (𝟙 X)))).trans
      (H.equiv₀ _ Over.mkIdTerminal).symm)

-- Cancel before either evaluation rule expands the composite.
@[simp↓ high]
lemma unitsMulEquivFppfH0_apply_symm_apply
    (a : Multiplicative (H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 0)) :
    unitsMulEquivFppfH0 X ((unitsMulEquivFppfH0 X).symm a) = a :=
  MulEquiv.apply_symm_apply _ a

@[simp↓]
lemma unitsMulEquivFppfH0_eq_one_iff (a : Γ(X, ⊤)ˣ) :
    unitsMulEquivFppfH0 X a = 1 ↔ a = 1 :=
  (unitsMulEquivFppfH0 X).map_eq_one_iff

@[simp↓]
lemma unitsMulEquivFppfH0_symm_eq_one_iff
    (a : Multiplicative (H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 0)) :
    (unitsMulEquivFppfH0 X).symm a = 1 ↔ a = 1 :=
  (unitsMulEquivFppfH0 X).symm.map_eq_one_iff

-- Let the usual map laws simplify products, powers and inverses before evaluation.
@[simp low]
lemma unitsMulEquivFppfH0_apply (a : Γ(X, ⊤)ˣ) :
    (dsimp% only [Functor.comp_obj] (unitsMulEquivFppfH0 X a)) =
      .ofAdd ((H.equiv₀ ((fppfSheafLift X).obj (Gm X)) Over.mkIdTerminal).symm
        (fppfSheafLiftGmObjEquiv X (.mk (𝟙 X)) (ULift.up (Additive.ofMul a)))) := by
  simp [unitsMulEquivFppfH0]

@[simp↓]
lemma unitsMulEquivFppfH0_symm_apply
    (a : Multiplicative (H.{u + 1} ((fppfSheafLift X).obj (Gm X)) 0)) :
    (unitsMulEquivFppfH0 X).symm a =
      ((fppfSheafLiftGmObjEquiv X (.mk (𝟙 X))).symm
        (H.equiv₀ _ Over.mkIdTerminal a.toAdd)).down.toMul := by
  simp [unitsMulEquivFppfH0]

end AlgebraicGeometry.Scheme
