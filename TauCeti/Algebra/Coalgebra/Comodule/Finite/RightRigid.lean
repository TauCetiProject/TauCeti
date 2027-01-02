/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Coevaluation
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Contraction
import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Right rigidity of finite projective comodules

Let `H` be a Hopf algebra over a commutative semiring `k`. In the monoidal category
`FGComoduleCat.{u,v,u} k H`, a comodule whose underlying module is projective has a right dual,
its antipode-twisted linear dual (`TauCeti.FGComoduleCat.instExactPairingDual`). Evaluation and
coevaluation are the linear ones, `TauCeti.Comodule.Hom.contractLeft` and
`TauCeti.Comodule.Hom.coevaluation`. If `k` is a field, this applies to every finite-dimensional
comodule, so the category is right rigid. Conversely, every comodule with a right dual is projective
over `k`, since a coevaluation is a finite dual basis.

No commutativity or finiteness hypothesis is imposed on `H`, and the
antipode need not be bijective.

## Main declarations

* `TauCeti.FGComoduleCat.dualEvaluation`: evaluation as a finite-comodule morphism.
* `TauCeti.FGComoduleCat.dualCoevaluation`: coevaluation as a finite-comodule morphism.
* `TauCeti.FGComoduleCat.instExactPairingDual`: the exact pairing of a finite projective comodule
  with its dual.
* `TauCeti.FGComoduleCat.rightMate_dual`: for these pairings, the right mate of a morphism is its
  transpose.
* `TauCeti.FGComoduleCat.instHasRightDual`: a finite projective comodule has a right dual.
* `TauCeti.FGComoduleCat.instRightRigidCategory`: finite-dimensional comodules form a
  right rigid monoidal category.
* `TauCeti.FGComoduleCat.projective_of_exactPairing`: a comodule with a right dual is projective.

## References

The exact-pairing packaging adapts the finite-dimensional module construction in
`Mathlib/Algebra/Category/FGModuleCat/Basic.lean`.

See Etingof--Gelaki--Nikshych--Ostrik, *Tensor Categories*, Definition 2.10.1 and
Remark 5.3.8; Milne, *Algebraic Groups* (2017), Section 9.26; and Humphreys,
*Linear Algebraic Groups*, Section 8.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

attribute [local instance] Comodule.dual Comodule.tensor

/-- A comodule which has a right dual, for any exact pairing, is projective over the coefficient
ring: the coevaluation is a finite dual basis. -/
theorem projective_of_exactPairing {k : Type u} [CommSemiring k] {C : Type v} [Semiring C]
    [Bialgebra k C] {X Y : FGComoduleCat.{u, v, u} k C} (p : ExactPairing X Y) :
    Module.Projective k X := by
  refine .of_zigzag (N := Y) (t := (η_ X Y).hom.toLinearMap (1 : k))
    (e := (ε_ X Y).hom.toLinearMap) fun x ↦ ?_
  have h := congrArg (fun f ↦ f.hom.toLinearMap) (ExactPairing.evaluation_coevaluation X Y)
  simp only [toLinearMap_comp, whiskerLeft_toLinearMap, whiskerRight_toLinearMap,
    associator_hom_toLinearMap, leftUnitor_hom_toLinearMap, rightUnitor_inv_toLinearMap] at h
  -- The module underlying `𝟙_` is `k` by definition, so `1 ⊗ₜ x` is an element of `𝟙_ ⊗ X`, and
  -- `TensorProduct.map_tmul` evaluates the coevaluation on it.
  have hx : TensorProduct.map LinearMap.id (ε_ X Y).hom.toLinearMap
      (TensorProduct.assoc k X Y X ((η_ X Y).hom.toLinearMap (1 : k) ⊗ₜ[k] x)) =
        (TensorProduct.rid k X).symm (TensorProduct.lid k X ((1 : k) ⊗ₜ[k] x)) :=
    (congrArg _ (congrArg _ (TensorProduct.map_tmul _ _ (1 : k) x))).symm.trans <|
      LinearMap.congr_fun h ((1 : k) ⊗ₜ[k] x)
  rw [LinearMap.lTensor_def, hx, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]

section Projective

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [Semiring H] [HopfAlgebra k H]

/-- Evaluation of the antipode-twisted dual against a finite projective comodule, as a
finite-comodule morphism. -/
noncomputable def dualEvaluation (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    dual k H M ⊗ M ⟶ 𝟙_ (FGComoduleCat.{u, v, u} k H) :=
  letI : Comodule k H k := Comodule.trivial (R := k) (C := H) (M := k)
  ofHom (R := k) (C := H) (Comodule.Hom.contractLeft k H M)

/-- Evaluation applies the underlying functional to the vector. -/
@[simp]
theorem dualEvaluation_apply (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M]
    (φ : dual k H M) (m : M) :
    dualEvaluation k H M (φ ⊗ₜ[k] m) = φ m :=
  Comodule.Hom.contractLeft_tmul (R := k) (H := H) φ m

/-- The underlying linear map of evaluation is ordinary contraction. -/
@[simp]
theorem dualEvaluation_toLinearMap (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    (dualEvaluation k H M).hom.toLinearMap = contractLeft k M :=
  Comodule.Hom.contractLeft_toLinearMap (R := k) (H := H)

/-- The coevaluation of a finite projective comodule, as a finite-comodule morphism into the
tensor product with the antipode-twisted dual. -/
noncomputable def dualCoevaluation (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    𝟙_ (FGComoduleCat.{u, v, u} k H) ⟶ M ⊗ dual k H M :=
  letI : Comodule k H k := Comodule.trivial (R := k) (C := H) (M := k)
  ofHom (R := k) (C := H) (Comodule.Hom.coevaluation k H M)

/-- The underlying linear map of coevaluation sends `1` to the coevaluation tensor. Over a field,
the `simp` normal form is Mathlib's `coevaluation` (`dualCoevaluation_toLinearMap`), so this lemma
is not a `simp` lemma. -/
theorem dualCoevaluation_toLinearMap_eq_toSpanSingleton (M : FGComoduleCat.{u, v, u} k H)
    [Module.Projective k M] :
    (dualCoevaluation k H M).hom.toLinearMap =
      LinearMap.toSpanSingleton k _ (coevaluationTensor k M) :=
  Comodule.Hom.coevaluation_toLinearMap (R := k) (H := H)

/-- Coevaluation sends `r` to `r • coevaluationTensor k M`. -/
@[simp]
theorem dualCoevaluation_apply (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] (r : k) :
    dualCoevaluation k H M r = r • coevaluationTensor k M :=
  Comodule.Hom.coevaluation_apply (R := k) (H := H) r

/-- The antipode-twisted linear dual is an exact right dual of a finite projective
comodule. -/
noncomputable instance instExactPairingDual
    (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    ExactPairing M (dual k H M) where
  coevaluation' := dualCoevaluation k H M
  evaluation' := dualEvaluation k H M
  coevaluation_evaluation' := by
    have h :
        ((dual k H M ◁ dualCoevaluation k H M ≫
            (α_ (dual k H M) M (dual k H M)).inv ≫
              dualEvaluation k H M ▷ dual k H M).hom).toLinearMap =
          (((ρ_ (dual k H M)).hom ≫ (λ_ (dual k H M)).inv).hom).toLinearMap := by
      rw [← id_tensorHom, ← tensorHom_id]
      simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
        dualCoevaluation_toLinearMap_eq_toSpanSingleton, dualEvaluation_toLinearMap,
        associator_inv_toLinearMap,
        rightUnitor_hom_toLinearMap, leftUnitor_inv_toLinearMap,
        dual_coe, LinearMap.comp_assoc]
      exact contractLeft_assoc_coevaluationTensor k M
    exact hom_ext_toLinearMap h
  evaluation_coevaluation' := by
    have h :
        ((dualCoevaluation k H M ▷ M ≫
            (α_ M (dual k H M) M).hom ≫
              M ◁ dualEvaluation k H M).hom).toLinearMap =
          (((λ_ M).hom ≫ (ρ_ M).inv).hom).toLinearMap := by
      rw [← tensorHom_id, ← id_tensorHom]
      simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
        dualCoevaluation_toLinearMap_eq_toSpanSingleton, dualEvaluation_toLinearMap,
        associator_hom_toLinearMap,
        leftUnitor_hom_toLinearMap, rightUnitor_inv_toLinearMap,
        dual_coe, LinearMap.comp_assoc]
      exact contractLeft_assoc_coevaluationTensor' k M
    exact hom_ext_toLinearMap h

-- The next two lemmas are not `simp` lemmas: they would rewrite the left sides of the `simp` lemmas
-- `ExactPairing.coevaluation_evaluation` and `ExactPairing.evaluation_coevaluation`.
/-- The evaluation of the exact pairing of `M` with its dual is `dualEvaluation`. -/
theorem evaluation_dual (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    ε_ M (dual k H M) = dualEvaluation k H M :=
  (rfl)

/-- The coevaluation of the exact pairing of `M` with its dual is `dualCoevaluation`. -/
theorem coevaluation_dual (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    η_ M (dual k H M) = dualCoevaluation k H M :=
  (rfl)

variable {k H} in
open ExactPairing in
/-- The mate of a map of antipode-twisted duals acts by transposition. -/
@[simp]
theorem apply_leftMate_dual {M N : FGComoduleCat.{u, v, u} k H}
    [Module.Projective k M] [Module.Projective k N]
    (f : dual k H N ⟶ dual k H M) (φ : dual k H N) (m : M) :
    φ (leftMate (instExactPairingDual k H N) (instExactPairingDual k H M) f m) = f φ m := by
  have h := leftMate_comp_evaluation (instExactPairingDual k H N)
    (instExactPairingDual k H M) f
  rw [evaluation_dual, evaluation_dual] at h
  have he := ConcreteCategory.congr_hom h (φ ⊗ₜ[k] m)
  simp only [ConcreteCategory.comp_apply, whiskerLeft_tmul, whiskerRight_tmul] at he
  exact (dualEvaluation_apply k H N φ _).symm.trans
    (he.trans (dualEvaluation_apply k H M (f φ) m))

-- Not `simp`: it turns a mate into a transpose, and then the `simp` lemmas that cancel two mates no
-- longer apply. Use it to rewrite.
variable {k H} in
open ExactPairing in
/-- The right mate of a morphism of finite projective comodules is its transpose `dualMap f`. -/
theorem rightMate_dual {M N : FGComoduleCat.{u, v, u} k H}
    [Module.Projective k M] [Module.Projective k N] (f : M ⟶ N) :
    rightMate (instExactPairingDual k H M) (instExactPairingDual k H N) f = dualMap f := by
  have h := leftMate_rightMate (instExactPairingDual k H M) (instExactPairingDual k H N) f
  ext φ m
  exact (apply_leftMate_dual _ φ m).symm.trans
    ((congrArg (fun g : M ⟶ N ↦ φ (g m)) h).trans (dualMap_apply f φ m).symm)

/-- Every finite projective comodule has the antipode-twisted linear dual as a right dual. -/
noncomputable instance instHasRightDual (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    HasRightDual M :=
  ⟨dual k H M⟩

/-- The chosen right dual of a finite projective comodule is its antipode-twisted linear dual. -/
@[simp]
theorem rightDual_eq_dual (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    Mᘁ = dual k H M :=
  (rfl)

end Projective

section Field

variable (k : Type u) [Field k]
variable (H : Type v) [Semiring H] [HopfAlgebra k H]

/-- The underlying linear map of coevaluation is ordinary finite-dimensional coevaluation. -/
@[simp]
theorem dualCoevaluation_toLinearMap (M : FGComoduleCat.{u, v, u} k H) :
    (dualCoevaluation k H M).hom.toLinearMap = coevaluation k M := by
  rw [dualCoevaluation_toLinearMap_eq_toSpanSingleton]
  apply LinearMap.ext_ring
  rw [LinearMap.toSpanSingleton_apply, one_smul, coevaluation_apply_one_eq_coevaluationTensor]

/-- Coevaluation at one is the canonical basis-independent tensor. -/
theorem dualCoevaluation_apply_one (M : FGComoduleCat.{u, v, u} k H) :
    dualCoevaluation k H M (1 : k) =
      ∑ i : Module.Basis.ofVectorSpaceIndex k M,
        (Module.Basis.ofVectorSpace k M) i ⊗ₜ[k]
          (Module.Basis.ofVectorSpace k M).coord i :=
  (LinearMap.congr_fun (dualCoevaluation_toLinearMap k H M) 1).trans (coevaluation_apply_one k M)

/-- Finite-dimensional comodules over a Hopf algebra form a right rigid monoidal category. -/
noncomputable instance instRightRigidCategory :
    RightRigidCategory (FGComoduleCat.{u, v, u} k H) where

end Field

end TauCeti.FGComoduleCat
