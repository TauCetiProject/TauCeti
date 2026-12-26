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
reversed with the pivotal structure.

## Main declarations

* `TauCeti.tensorZPowExactPairing`: the exact pairing of `V^m` and `V^(-m)`;
* `TauCeti.tensorZPowNegIso`: the comparison `t_m : V^(-m) ≅ (V^m)ᘁ`, with
  `TauCeti.tensorZPowNegIso_negSucc_hom`: for `m = -n < 0` it is the pivotal isomorphism of `V^n`
  followed by the dual of `t_n`;
* `TauCeti.rightDualTensorZPowIso`: the comparison `(Vᘁ)^m ≅ V^(-m)`.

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
`m ≥ 0`, and the reversed pairing for `m < 0`. -/
@[instance_reducible]
def tensorZPowExactPairing : (m : ℤ) → ExactPairing (tensorZPow V m) (tensorZPow V (-m))
  -- The cases `0` and `n + 1` are separate, although their bodies agree, so that the exponent `-m`
  -- reduces to a constructor of `ℤ` and `tensorZPow V (-m)` to a tensor power.
  | (0 : ℕ) => tensorPowExactPairing (HasRightDual.exact : ExactPairing V Vᘁ) 0
  | (n + 1 : ℕ) => tensorPowExactPairing (HasRightDual.exact : ExactPairing V Vᘁ) (n + 1)
  | Int.negSucc n =>
    pivotalFlip (tensorPowExactPairing (HasRightDual.exact : ExactPairing V Vᘁ) (n + 1))

/-- For exponent zero, the pairing is the pairing of the unit with itself. -/
@[simp]
theorem tensorZPowExactPairing_zero : tensorZPowExactPairing V 0 = exactPairingUnit :=
  tensorPowExactPairing_zero _

/-- For a positive exponent, the pairing consists of nested copies of the pairing of `V` and
`Vᘁ`. -/
theorem tensorZPowExactPairing_natCast_succ (n : ℕ) :
    tensorZPowExactPairing V (n + 1 : ℕ) =
      tensorPowExactPairing (HasRightDual.exact : ExactPairing V Vᘁ) (n + 1) := (rfl)

/-- For the exponent `-(n + 1)`, the pairing is the reversed pairing of `V^(n+1)` and
`V^(-(n+1))`. -/
theorem tensorZPowExactPairing_negSucc (n : ℕ) :
    tensorZPowExactPairing V (Int.negSucc n) =
      pivotalFlip (tensorZPowExactPairing V (n + 1 : ℕ)) := (rfl)

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` of right duals of `V^m`. -/
def tensorZPowNegIso (m : ℤ) : tensorZPow V (-m) ≅ (tensorZPow V m)ᘁ :=
  rightDualIso (tensorZPowExactPairing V m) HasRightDual.exact

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` carries the evaluation of `(V^m)ᘁ` to that of `V^(-m)`. -/
theorem tensorZPowNegIso_hom_whiskerRight_evaluation (m : ℤ) :
    (tensorZPowNegIso V m).hom ▷ tensorZPow V m ≫ ε_ (tensorZPow V m) (tensorZPow V m)ᘁ =
      @evaluation C _ _ _ _ (tensorZPowExactPairing V m) :=
  rightDualIso_hom_whiskerRight_evaluation _ _

/-- The comparison `V^(-m) ≅ (V^m)ᘁ` carries the coevaluation of `V^(-m)` to that of `(V^m)ᘁ`. -/
theorem coevaluation_comp_whiskerLeft_tensorZPowNegIso_hom (m : ℤ) :
    @coevaluation C _ _ _ _ (tensorZPowExactPairing V m) ≫
        tensorZPow V m ◁ (tensorZPowNegIso V m).hom =
      η_ (tensorZPow V m) (tensorZPow V m)ᘁ :=
  coevaluation_comp_whiskerLeft_rightDualIso_hom _ _

/-- For a negative exponent `-(n+1)`, the comparison `V^(n+1) ≅ (V^(-(n+1)))ᘁ` is the pivotal
isomorphism of `V^(n+1)`, followed by the dual of the comparison `V^(-(n+1)) ≅ (V^(n+1))ᘁ`. -/
theorem tensorZPowNegIso_negSucc_hom (n : ℕ) :
    (tensorZPowNegIso V (Int.negSucc n)).hom =
      (pivotalIsoApp (tensorPow V (n + 1))).hom ≫ ((tensorZPowNegIso V (n + 1 : ℕ)).hom)ᘁ :=
  rightDualIso_pivotalFlip_hom _

/-- The comparison `(Vᘁ)^m ≅ V^(-m)`. For `m ≥ 0` the two objects are equal, and for `m < 0` it is a
tensor power of the inverse of the pivotal isomorphism of `V`. -/
def rightDualTensorZPowIso : (m : ℤ) → tensorZPow Vᘁ m ≅ tensorZPow V (-m)
  -- As in `tensorZPowExactPairing`, the cases `0` and `n + 1` are separate so that `-m` reduces to
  -- a constructor of `ℤ`. Only then are the two sides the same tensor power.
  | (0 : ℕ) => Iso.refl (𝟙_ C)
  | (n + 1 : ℕ) => Iso.refl (tensorPow Vᘁ (n + 1))
  | Int.negSucc n => tensorPowMapIso (pivotalIsoApp V).symm (n + 1)

/-- For exponent zero, `rightDualTensorZPowIso` is the identity of the unit. -/
@[simp]
theorem rightDualTensorZPowIso_zero : rightDualTensorZPowIso V 0 = Iso.refl (𝟙_ C) := (rfl)

/-- For a positive exponent, `rightDualTensorZPowIso` is the identity. -/
-- Not a simp lemma: `simp` first rewrites the exponent `((n + 1 : ℕ) : ℤ)` to `(n : ℤ) + 1`.
theorem rightDualTensorZPowIso_natCast_succ (n : ℕ) :
    rightDualTensorZPowIso V (n + 1 : ℕ) = Iso.refl (tensorPow Vᘁ (n + 1)) := (rfl)

/-- For a negative exponent, `rightDualTensorZPowIso` is a tensor power of the inverse of the
pivotal isomorphism. -/
@[simp]
theorem rightDualTensorZPowIso_negSucc (n : ℕ) :
    rightDualTensorZPowIso V (Int.negSucc n) =
      tensorPowMapIso (pivotalIsoApp V).symm (n + 1) := (rfl)

end TauCeti
