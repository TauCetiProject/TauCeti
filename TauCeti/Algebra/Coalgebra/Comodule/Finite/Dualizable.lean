/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory

/-!
# Finite projective comodules are dualizable among all comodules

Let `H` be a commutative Hopf algebra over a commutative semiring `R`, and let `V` be a comodule
that is finite and projective over `R`. In the category `FGComoduleCat R H` of finite comodules,
`V` has the right dual `FGComoduleCat.dual R H V`, and by the braiding this is a left dual as well.
The inclusion into the category `ComoduleCat R H` of all comodules is monoidal, so the dual of `V`
is also a left dual there. The evaluation is `v ⊗ φ ↦ φ v`.

Commutativity of `H` gives the braiding, and with it the exact pairing on
`FGComoduleCat.dual R H V`. For any Hopf algebra with bijective antipode,
`FGComoduleCat.leftExactPairing` gives a left dual of `V` among the finite comodules, and
`CategoryTheory.Functor.mapExactPairing` transports it in the same way.

The objects of `ComoduleCat R H` need not be finite: the regular one is not when `H` is not a finite
`R`-module. They can be tensored with `V` and its dual. So if `F` is a monoidal functor on
`ComoduleCat R H` and `F.obj V.obj` is closed, the internal hom from `F.obj V.obj` to `F.obj W` is
isomorphic to `F.obj ((dual R H V).obj ⊗ W)` for every comodule `W`, by
`CategoryTheory.Functor.mapTensorLeftIsoIhom`.

## Main definitions

* `TauCeti.FGComoduleCat.instExactPairingDualObj`: the dual of a finite projective comodule `V` is
  a left dual of `V` in `ComoduleCat R H`.

## Main results

* `TauCeti.FGComoduleCat.evaluation_dual_obj_apply`: the evaluation is `v ⊗ φ ↦ φ v`.
* `TauCeti.FGComoduleCat.coevaluation_dual_obj_apply`: the coevaluation is `r ↦ r • t`, where `t`
  is the canonical element of `V ⊗ dual V` with its factors swapped.
* `TauCeti.FGComoduleCat.leftMate_dual_obj`: the mate of a morphism of finite projective comodules
  is its transpose.
-/

public noncomputable section

universe u v

open CategoryTheory MonoidalCategory

namespace TauCeti.FGComoduleCat

variable {R : Type u} [CommSemiring R] {H : Type v} [CommSemiring H] [HopfAlgebra R H]
  (V : FGComoduleCat.{u, v, u} R H) [Module.Projective R V]

/-- The dual of a finite projective comodule `V` over a commutative Hopf algebra is a left dual of
`V` in the category of all comodules. -/
instance instExactPairingDualObj : ExactPairing (dual R H V).obj V.obj :=
  letI := BraidedCategory.exactPairing_swap V (dual R H V)
  incl.mapExactPairing (dual R H V) V

-- The next two lemmas are not `simp` lemmas: they would rewrite the left sides of the `simp` lemmas
-- `ExactPairing.coevaluation_evaluation` and `ExactPairing.evaluation_coevaluation`.
/-- In the category of all comodules, the evaluation `V ⊗ dual V ⟶ 𝟙_` of a finite projective
comodule `V` is the braiding followed by `dualEvaluation`. -/
theorem evaluation_dual_obj :
    ε_ (dual R H V).obj V.obj = ((β_ V (dual R H V)).hom ≫ dualEvaluation R H V).hom := by
  let := isMonoidal_isFG R H
  let := BraidedCategory.exactPairing_swap V (dual R H V)
  -- By definition, this pairing is the image of the swapped pairing under the inclusion `incl`, and
  -- the monoidal structure on finite comodules is that of a full monoidal subcategory.
  refine (ObjectProperty.ι_mapExactPairing_evaluation _ (dual R H V) V).trans ?_
  rw [exactPairing_swap_evaluation, evaluation_dual]

/-- In the category of all comodules, the coevaluation `𝟙_ ⟶ dual V ⊗ V` of a finite projective
comodule `V` is `dualCoevaluation` followed by the inverse braiding. -/
theorem coevaluation_dual_obj :
    η_ (dual R H V).obj V.obj = (dualCoevaluation R H V ≫ (β_ (dual R H V) V).inv).hom := by
  let := isMonoidal_isFG R H
  let := BraidedCategory.exactPairing_swap V (dual R H V)
  -- As above, this pairing is by definition the image of the swapped pairing under `incl`.
  refine (ObjectProperty.ι_mapExactPairing_coevaluation _ (dual R H V) V).trans ?_
  rw [exactPairing_swap_coevaluation, coevaluation_dual]

-- This lemma and the next are `simp↓`, because `dual_obj` rewrites the subterm `(dual R H V).obj`
-- of their left sides.
/-- In the category of all comodules, the evaluation `V ⊗ dual V ⟶ 𝟙_` of a finite projective
comodule `V` sends `v ⊗ φ` to `φ v`. -/
@[simp↓]
theorem evaluation_dual_obj_apply (v : V) (φ : dual R H V) :
    ε_ (dual R H V).obj V.obj (v ⊗ₜ[R] φ) = φ v := by
  rw [evaluation_dual_obj]
  -- A morphism of finite comodules acts on elements through its underlying morphism `.hom`.
  change ((β_ V (dual R H V)).hom ≫ dualEvaluation R H V) (v ⊗ₜ[R] φ) = φ v
  rw [ConcreteCategory.comp_apply, braiding_hom_apply, dualEvaluation_apply]

/-- In the category of all comodules, the coevaluation `𝟙_ ⟶ dual V ⊗ V` of a finite projective
comodule `V` sends `r` to `r` times the canonical element `coevaluationTensor R V` of `V ⊗ dual V`
with its factors swapped. -/
@[simp↓]
theorem coevaluation_dual_obj_apply (r : R) :
    η_ (dual R H V).obj V.obj r = r • TensorProduct.comm R _ _ (coevaluationTensor R V) := by
  rw [coevaluation_dual_obj]
  -- As above, a morphism of finite comodules acts on elements through `.hom`.
  change (dualCoevaluation R H V ≫ (β_ (dual R H V) V).inv) r = _
  -- The underlying linear map of the inverse braiding is `TensorProduct.comm`.
  have h : (β_ (dual R H V) V).inv.hom.toLinearMap =
      (TensorProduct.comm R V (dual R H V)).toLinearMap :=
    TensorProduct.ext' fun v φ ↦ braiding_inv_apply v φ
  rw [ConcreteCategory.comp_apply, dualCoevaluation_apply, map_smul,
    ← hom_toLinearMap_apply, h, LinearEquiv.coe_toLinearMap]

-- Not `simp`, for the same reason as `rightMate_dual`. Use it to rewrite.
variable {V} in
/-- In the category of all comodules, the left mate of a morphism `f` of finite projective
comodules is its transpose `dualMap f`. -/
theorem leftMate_dual_obj {W : FGComoduleCat.{u, v, u} R H} [Module.Projective R W] (f : V ⟶ W) :
    ExactPairing.leftMate (instExactPairingDualObj V) (instExactPairingDualObj W) f.hom =
      (dualMap f).hom := by
  rw [← rightMate_dual, ← ExactPairing.leftMate_swap]
  -- By definition, the pairings are the images of the swapped pairings under the inclusion `incl`.
  exact (incl.map_leftMate (BraidedCategory.exactPairing_swap V (dual R H V))
    (BraidedCategory.exactPairing_swap W (dual R H W)) f).symm

end TauCeti.FGComoduleCat
