/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Left
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Middle
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Right

/-! # Complete fourfold recoupling coordinates

The normalized channel equivalences turn the two-step associator path into an
invertible map on the complete channel spaces. Its entries are exactly the
existing `quadRecouplingHom`, and its factorization passes through the two-pair
middle coordinates.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapters VII and XII.
* A. N. Kirillov and N. Yu. Reshetikhin, *Representations of the algebra `U_q(sl(2))`,
  `q`-orthogonal polynomials and invariants of links*, World Scientific, 1989, pp. 285--339
  (for the quantum recoupling pentagon relation, up to basis rescaling).

-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

/-- The complete fourfold recoupling map along the two-step tensor associator path. -/
def clebschGordanQuadRecouplingEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadRight q m n p r ε δ ζ θ :=
  (clebschGordanQuadLeftEquiv hq).trans
    (((assoc ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ) (LadderModule q r θ)).trans
        (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
          (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)))).trans
            (clebschGordanQuadRightEquiv hq).symm)

/-- Complete recoupling followed by right decomposition is the actual two-step associator. -/
@[simp] theorem clebschGordanQuadRightEquiv_recoupling (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadLeft q m n p r ε δ ζ θ) :
    clebschGordanQuadRightEquiv hq (clebschGordanQuadRecouplingEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))
        (assoc ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
          (LadderModule q p ζ) (LadderModule q r θ) (clebschGordanQuadLeftEquiv hq x)) := by
  simp [clebschGordanQuadRecouplingEquiv]

/-- The first associator, expressed between the left and two-pair channel spaces. -/
def clebschGordanQuadLeftMiddleEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadMiddle q m n p r ε δ ζ θ :=
  (clebschGordanQuadLeftEquiv hq).trans
    ((assoc ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ) (LadderModule q r θ)).trans
        (clebschGordanQuadMiddleEquiv hq).symm)

/-- Left-to-middle recoupling followed by middle decomposition is the first associator. -/
@[simp] theorem clebschGordanQuadMiddleEquiv_leftMiddle (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadLeft q m n p r ε δ ζ θ) :
    clebschGordanQuadMiddleEquiv hq (clebschGordanQuadLeftMiddleEquiv hq x) =
      assoc ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ) (LadderModule q r θ) (clebschGordanQuadLeftEquiv hq x) := by
  simp [clebschGordanQuadLeftMiddleEquiv]

/-- The second associator, expressed between the two-pair and right channel spaces. -/
def clebschGordanQuadMiddleRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadMiddle q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadRight q m n p r ε δ ζ θ :=
  (clebschGordanQuadMiddleEquiv hq).trans
    ((assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))).trans
        (clebschGordanQuadRightEquiv hq).symm)

/-- Middle-to-right recoupling followed by right decomposition is the second associator. -/
@[simp] theorem clebschGordanQuadRightEquiv_middleRight (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadMiddle q m n p r ε δ ζ θ) :
    clebschGordanQuadRightEquiv hq (clebschGordanQuadMiddleRightEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))
        (clebschGordanQuadMiddleEquiv hq x) := by
  simp [clebschGordanQuadMiddleRightEquiv]

/-- Complete recoupling factors through the normalized two-pair coordinates. -/
theorem clebschGordanQuadRecouplingEquiv_factorization (hq : IsGenericQuantumParameter q) :
    (clebschGordanQuadLeftMiddleEquiv
      (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).trans
      (clebschGordanQuadMiddleRightEquiv hq) = clebschGordanQuadRecouplingEquiv hq := by
  ext x
  simp [clebschGordanQuadLeftMiddleEquiv, clebschGordanQuadMiddleRightEquiv,
    clebschGordanQuadRecouplingEquiv]

/-- The entries of complete fourfold recoupling are the existing normalized intertwiners. -/
theorem clebschGordanQuadRecouplingEquiv_single_apply (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (a : Fin (min p r + 1)) (b : Fin (min n (p + r - 2 * (a : ℕ)) + 1))
    (c : Fin (min m (n + (p + r - 2 * (a : ℕ)) - 2 * (b : ℕ)) + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanQuadRecouplingEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      quadRecouplingHom hq i j k a b c x := by
  simp only [clebschGordanQuadRecouplingEquiv, LinearEquiv.trans_apply,
    clebschGordanQuadLeftEquiv_single, clebschGordanQuadRightEquiv_symm_apply,
    quadRecouplingHom_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

end TauCeti.UqSl2
