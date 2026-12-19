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
middle coordinates. The existing coefficient pentagon is retained.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

/-- The complete fourfold recoupling map along the two-step tensor associator path. -/
def clebschGordanFourRecouplingEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourRight q m n p r ε δ ζ θ :=
  (clebschGordanFourLeftEquiv hq).trans
    (((assoc ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ) (LadderModule q r θ)).trans
        (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
          (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)))).trans
            (clebschGordanFourRightEquiv hq).symm)

/-- Complete recoupling followed by right decomposition is the actual two-step associator. -/
@[simp] theorem clebschGordanFourRightEquiv_recoupling (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanFourLeft q m n p r ε δ ζ θ) :
    clebschGordanFourRightEquiv hq (clebschGordanFourRecouplingEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))
        (assoc ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
          (LadderModule q p ζ) (LadderModule q r θ) (clebschGordanFourLeftEquiv hq x)) := by
  simp [clebschGordanFourRecouplingEquiv]

/-- The first associator, expressed between the left and two-pair channel spaces. -/
def clebschGordanFourLeftMiddleEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourMiddle q m n p r ε δ ζ θ :=
  (clebschGordanFourLeftEquiv hq).trans
    ((assoc ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ) (LadderModule q r θ)).trans
        (clebschGordanFourMiddleEquiv hq).symm)

/-- Left-to-middle recoupling followed by middle decomposition is the first associator. -/
@[simp] theorem clebschGordanFourMiddleEquiv_leftMiddle (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanFourLeft q m n p r ε δ ζ θ) :
    clebschGordanFourMiddleEquiv hq (clebschGordanFourLeftMiddleEquiv hq x) =
      assoc ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ) (LadderModule q r θ) (clebschGordanFourLeftEquiv hq x) := by
  simp [clebschGordanFourLeftMiddleEquiv]

/-- The second associator, expressed between the two-pair and right channel spaces. -/
def clebschGordanFourMiddleRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourMiddle q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourRight q m n p r ε δ ζ θ :=
  (clebschGordanFourMiddleEquiv hq).trans
    ((assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))).trans
        (clebschGordanFourRightEquiv hq).symm)

/-- Middle-to-right recoupling followed by right decomposition is the second associator. -/
@[simp] theorem clebschGordanFourRightEquiv_middleRight (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanFourMiddle q m n p r ε δ ζ θ) :
    clebschGordanFourRightEquiv hq (clebschGordanFourMiddleRightEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))
        (clebschGordanFourMiddleEquiv hq x) := by
  simp [clebschGordanFourMiddleRightEquiv]

/-- Complete recoupling factors through the normalized two-pair coordinates. -/
theorem clebschGordanFourRecouplingEquiv_factorization (hq : IsGenericQuantumParameter q) :
    (clebschGordanFourLeftMiddleEquiv
      (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).trans
      (clebschGordanFourMiddleRightEquiv hq) = clebschGordanFourRecouplingEquiv hq := by
  ext x
  simp [clebschGordanFourLeftMiddleEquiv, clebschGordanFourMiddleRightEquiv,
    clebschGordanFourRecouplingEquiv]

/-- The entries of complete fourfold recoupling are the existing normalized intertwiners. -/
theorem clebschGordanFourRecouplingEquiv_single_apply (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (a : Fin (min p r + 1)) (b : Fin (min n (p + r - 2 * (a : ℕ)) + 1))
    (c : Fin (min m (n + (p + r - 2 * (a : ℕ)) - 2 * (b : ℕ)) + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanFourRecouplingEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      quadRecouplingHom hq i j k a b c x := by
  simp only [clebschGordanFourRecouplingEquiv, LinearEquiv.trans_apply,
    clebschGordanFourLeftEquiv_single, clebschGordanFourRightEquiv_symm_apply,
    quadRecouplingHom_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

end TauCeti.UqSl2
