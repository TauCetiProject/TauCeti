/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.ExactPairing
public import TauCeti.CategoryTheory.Monoidal.TensorPow.ExactPairing
public import TauCeti.CategoryTheory.Monoidal.TensorPow.ZPow

/-!
# Duals of integer tensor powers in a pivotal category

In a pivotal category the integer tensor powers `V^m` and `V^(-m)` are dual to each other. This file
constructs the exact pairing with evaluation `V^(-m) ⊗ V^m ⟶ 𝟙_ C` and coevaluation
`𝟙_ C ⟶ V^m ⊗ V^(-m)`, the resulting comparison `V^(-m) ≅ (V^m)ᘁ`, and the comparison
`(Vᘁ)^m ≅ V^(-m)`. For `m ≥ 0` the pairing consists of nested copies of the evaluation and
coevaluation of `V`, and does not use the pivotal structure. For `m < 0` it is that pairing,
swapped with the pivotal structure.

## Main declarations

* `TauCeti.tensorPowIntExactPairing`: the exact pairing of `V^m` and `V^(-m)`;
* `TauCeti.tensorPowIntNegIso`: the comparison `t_m : V^(-m) ≅ (V^m)ᘁ`, with
  `TauCeti.tensorPowIntNegIso_negSucc_hom`: for `m = -n < 0` it is the pivotal isomorphism of `V^n`
  followed by the dual of `t_n`;
* `TauCeti.rightDualTensorPowIntIso`: the comparison `(Vᘁ)^m ≅ V^(-m)`.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493), §2,
  where `t_m` and the evaluation and coevaluation are introduced
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (V : C)

/-- The exact pairing of `V^m` and `V^(-m)`: nested copies of the pairing of `V` and `Vᘁ` for
`m ≥ 0`, and the swapped pairing for `m < 0`. -/
@[instance_reducible]
def tensorPowIntExactPairing : (m : ℤ) → ExactPairing (tensorPowInt V m) (tensorPowInt V (-m))
  -- The cases `0` and `n + 1` are separate, although their bodies agree, so that the exponent `-m`
  -- reduces to a constructor of `ℤ` and `tensorPowInt V (-m)` to a tensor power.
  | (0 : ℕ) => (HasRightDual.exact : ExactPairing V Vᘁ).tensorPow 0
  | (n + 1 : ℕ) => (HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1)
  | Int.negSucc n =>
    ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1)).pivotalSwap

/-- For exponent zero, the pairing is the pairing of the unit with itself. -/
@[simp]
theorem tensorPowIntExactPairing_zero : tensorPowIntExactPairing V 0 = exactPairingUnit :=
  -- The exponent `0 : ℤ` reduces to the cast of `0 : ℕ`, the first case of the definition.
  ExactPairing.tensorPow_zero _

/-- For a positive exponent, the pairing consists of nested copies of the pairing of `V` and
`Vᘁ`. -/
theorem tensorPowIntExactPairing_natCast_succ (n : ℕ) :
    tensorPowIntExactPairing V (n + 1 : ℕ) =
      (HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1) := (rfl)

/-- For the exponent `-(n + 1)`, the pairing is the swapped pairing of `V^(n+1)` and
`V^(-(n+1))`. -/
theorem tensorPowIntExactPairing_negSucc (n : ℕ) :
    tensorPowIntExactPairing V (Int.negSucc n) =
      (tensorPowIntExactPairing V (n + 1 : ℕ)).pivotalSwap := (rfl)

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` of right duals of `V^m`. -/
def tensorPowIntNegIso (m : ℤ) : tensorPowInt V (-m) ≅ (tensorPowInt V m)ᘁ :=
  rightDualIso (tensorPowIntExactPairing V m) HasRightDual.exact

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` carries the evaluation of `(V^m)ᘁ` to that of `V^(-m)`. -/
@[reassoc]
theorem tensorPowIntNegIso_hom_whiskerRight_evaluation (m : ℤ) :
    (tensorPowIntNegIso V m).hom ▷ tensorPowInt V m ≫ ε_ (tensorPowInt V m) (tensorPowInt V m)ᘁ =
      @evaluation C _ _ _ _ (tensorPowIntExactPairing V m) :=
  rightDualIso_hom_whiskerRight_evaluation _ _

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` carries the coevaluation of `V^(-m)` to that of `(V^m)ᘁ`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_tensorPowIntNegIso_hom (m : ℤ) :
    @coevaluation C _ _ _ _ (tensorPowIntExactPairing V m) ≫
        tensorPowInt V m ◁ (tensorPowIntNegIso V m).hom =
      η_ (tensorPowInt V m) (tensorPowInt V m)ᘁ :=
  coevaluation_comp_whiskerLeft_rightDualIso_hom _ _

/-- For a negative exponent `-(n+1)`, the comparison `V^(n+1) ≅ (V^(-(n+1)))ᘁ` is the pivotal
isomorphism of `V^(n+1)`, followed by the dual of the comparison `V^(-(n+1)) ≅ (V^(n+1))ᘁ`. -/
theorem tensorPowIntNegIso_negSucc_hom (n : ℕ) :
    (tensorPowIntNegIso V (Int.negSucc n)).hom =
      (pivotalIsoApp (tensorPow V (n + 1))).hom ≫ ((tensorPowIntNegIso V (n + 1 : ℕ)).hom)ᘁ := by
  rw [tensorPowIntNegIso, tensorPowIntExactPairing_negSucc]
  exact rightDualIso_pivotalSwap_hom _

/-- The comparison `(Vᘁ)^m ≅ V^(-m)`. For `m ≥ 0` the two objects are equal, and for `m < 0` it is a
tensor power of the inverse of the pivotal isomorphism of `V`. -/
def rightDualTensorPowIntIso : (m : ℤ) → tensorPowInt Vᘁ m ≅ tensorPowInt V (-m)
  -- As in `tensorPowIntExactPairing`, the cases `0` and `n + 1` are separate so that `-m` reduces
  -- to a constructor of `ℤ`. Only then are the two sides the same tensor power.
  | (0 : ℕ) => Iso.refl (𝟙_ C)
  | (n + 1 : ℕ) => Iso.refl (tensorPow Vᘁ (n + 1))
  | Int.negSucc n => tensorPowMapIso (pivotalIsoApp V).symm (n + 1)

/-- For exponent zero, `rightDualTensorPowIntIso` is the identity of the unit. -/
@[simp]
theorem rightDualTensorPowIntIso_zero : rightDualTensorPowIntIso V 0 = Iso.refl (𝟙_ C) := (rfl)

/-- For a positive exponent, `rightDualTensorPowIntIso` is the identity. -/
-- Not a simp lemma: `simp` first rewrites the exponent `((n + 1 : ℕ) : ℤ)` to `(n : ℤ) + 1`.
theorem rightDualTensorPowIntIso_natCast_succ (n : ℕ) :
    rightDualTensorPowIntIso V (n + 1 : ℕ) = Iso.refl (tensorPow Vᘁ (n + 1)) := (rfl)

/-- For a negative exponent, `rightDualTensorPowIntIso` is a tensor power of the inverse of the
pivotal isomorphism. -/
@[simp]
theorem rightDualTensorPowIntIso_negSucc (n : ℕ) :
    rightDualTensorPowIntIso V (Int.negSucc n) =
      tensorPowMapIso (pivotalIsoApp V).symm (n + 1) := (rfl)

end TauCeti
