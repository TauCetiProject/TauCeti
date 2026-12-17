/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Dual.Channels
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Recoupling

/-!
# Contragredient duality and recoupling

Reversing three signed ladder factors exchanges left and right Clebsch–Gordan
coordinates. Their rigid pairings are obtained from the normalized ladder
contragredients and the canonical reversed tensor-dual comparison. In these
pairings, the transpose of recoupling is recoupling on the reversed factors.
Thus the two recouplings preserve evaluation and coevaluation, with no change
to the normalization of the binary inclusions.

The coordinate dual equivalences below retain the full rigid pairings, including
the nonzero channel factors of `clebschGordanDualChannel`. They do not identify
contragredient transpose with matrix transpose in an unweighted channel basis.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapters VII
  and XIV, for recoupling and contragredient duality.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n p : ℕ} {ε δ ζ : ℤˣ}

/-- The right dual of a left-associated triple, expressed as the right-associated
triple of reversed signed ladders. -/
def ladderTripleLeftDualEquiv (hq : IsGenericQuantumParameter q) :
    Tensor ℂ (UqSl2 q) (LadderModule q p ζ)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q m ε)) ≃ₗ[UqSl2 q]
    Dual ℂ (UqSl2 q) (Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ)) :=
  (tensorCongr ℂ (UqSl2 q) (hopfDualEquiv hq) (ladderTensorDualEquiv hq)).trans
    (tensorDualEquiv ℂ (UqSl2 q) _ _)

/-- The right dual of a right-associated triple, expressed as the left-associated
triple of reversed signed ladders. -/
def ladderTripleRightDualEquiv (hq : IsGenericQuantumParameter q) :
    Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q n δ))
      (LadderModule q m ε) ≃ₗ[UqSl2 q]
    Dual ℂ (UqSl2 q) (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) :=
  (tensorCongr ℂ (UqSl2 q) (ladderTensorDualEquiv hq) (hopfDualEquiv hq)).trans
    (tensorDualEquiv ℂ (UqSl2 q) _ _)

/-- The left triple pairing is the product of the three normalized ladder pairings. -/
@[simp]
theorem dualEquiv_ladderTripleLeftDualEquiv_tmul (hq : IsGenericQuantumParameter q)
    (z : LadderModule q p ζ) (y : LadderModule q n δ) (x : LadderModule q m ε)
    (a : LadderModule q m ε) (b : LadderModule q n δ) (c : LadderModule q p ζ) :
    dualEquiv ℂ (UqSl2 q) _
      (ladderTripleLeftDualEquiv hq (tmul ℂ (UqSl2 q) z (tmul ℂ (UqSl2 q) y x)))
      (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) a b) c) =
      (contragredientEquiv hq x a * contragredientEquiv hq y b) *
        contragredientEquiv hq z c := by
  simp [ladderTripleLeftDualEquiv]

/-- The right triple pairing is the same product, with right-associated multiplication. -/
@[simp]
theorem dualEquiv_ladderTripleRightDualEquiv_tmul (hq : IsGenericQuantumParameter q)
    (z : LadderModule q p ζ) (y : LadderModule q n δ) (x : LadderModule q m ε)
    (a : LadderModule q m ε) (b : LadderModule q n δ) (c : LadderModule q p ζ) :
    dualEquiv ℂ (UqSl2 q) _
      (ladderTripleRightDualEquiv hq (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) z y) x))
      (tmul ℂ (UqSl2 q) a (tmul ℂ (UqSl2 q) b c)) =
      contragredientEquiv hq x a *
        (contragredientEquiv hq y b * contragredientEquiv hq z c) := by
  simp [ladderTripleRightDualEquiv]

/-- Reassociating the vectors and reassociating the reversed dual factors preserve
contraction. This uses the actual tensor associator on both sides. -/
theorem dualEquiv_ladderTripleRightDualEquiv_assoc (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q n δ))
      (LadderModule q m ε))
    (y : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ)) :
    dualEquiv ℂ (UqSl2 q) _ (ladderTripleRightDualEquiv hq x)
        (assoc ℂ (UqSl2 q) _ _ _ y) =
      dualEquiv ℂ (UqSl2 q) _
        (ladderTripleLeftDualEquiv hq (assoc ℂ (UqSl2 q) _ _ _ x)) y := by
  induction x using Tensor.inductionOn with
  | hadd x x' hx hx' => simp_all
  | htmul z x =>
    induction z using Tensor.inductionOn with
    | hadd z z' hz hz' => simp_all
    | htmul z w =>
      induction y using Tensor.inductionOn with
      | hadd y y' hy hy' => simp_all
      | htmul y c =>
        induction y using Tensor.inductionOn with
        | hadd y y' hy hy' => simp_all
        | htmul a b => simp [mul_assoc]

/-- The nondegenerate pairing between reversed right-channel coordinates and
forward left-channel coordinates, using their normalized triple inclusions. -/
def clebschGordanLeftDualEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanRight q p n m ζ δ ε ≃ₗ[UqSl2 q]
      Dual ℂ (UqSl2 q) (ClebschGordanLeft q m n p ε δ ζ) :=
  (clebschGordanRightEquiv hq).trans
    ((ladderTripleLeftDualEquiv hq).trans
      (dualCongr ℂ (UqSl2 q) (clebschGordanLeftEquiv hq)))

/-- The nondegenerate pairing between reversed left-channel coordinates and
forward right-channel coordinates, using their normalized triple inclusions. -/
def clebschGordanRightDualEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanLeft q p n m ζ δ ε ≃ₗ[UqSl2 q]
      Dual ℂ (UqSl2 q) (ClebschGordanRight q m n p ε δ ζ) :=
  (clebschGordanLeftEquiv hq).trans
    ((ladderTripleRightDualEquiv hq).trans
      (dualCongr ℂ (UqSl2 q) (clebschGordanRightEquiv hq)))

/-- Left-coordinate contraction is the native reversed triple pairing after the
Clebsch–Gordan decompositions. -/
@[simp]
theorem dualEquiv_clebschGordanLeftDualEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanRight q p n m ζ δ ε) (y : ClebschGordanLeft q m n p ε δ ζ) :
    dualEquiv ℂ (UqSl2 q) _ (clebschGordanLeftDualEquiv hq x) y =
      dualEquiv ℂ (UqSl2 q) _
        (ladderTripleLeftDualEquiv hq (clebschGordanRightEquiv hq x))
        (clebschGordanLeftEquiv hq y) := by
  simp [clebschGordanLeftDualEquiv]

/-- Right-coordinate contraction is the native reversed triple pairing after the
Clebsch–Gordan decompositions. -/
@[simp]
theorem dualEquiv_clebschGordanRightDualEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanLeft q p n m ζ δ ε) (y : ClebschGordanRight q m n p ε δ ζ) :
    dualEquiv ℂ (UqSl2 q) _ (clebschGordanRightDualEquiv hq x) y =
      dualEquiv ℂ (UqSl2 q) _
        (ladderTripleRightDualEquiv hq (clebschGordanLeftEquiv hq x))
        (clebschGordanRightEquiv hq y) := by
  simp [clebschGordanRightDualEquiv]

/-- The transpose of recoupling is recoupling on the reversed factors, with the
nondegenerate rigid channel pairings as dual identifications. -/
theorem dualTranspose_clebschGordanRecouplingEquiv (hq : IsGenericQuantumParameter q) :
    (dualTranspose ℂ (UqSl2 q)
      (clebschGordanRecouplingEquiv (m := m) (n := n) (p := p)
        (ε := ε) (δ := δ) (ζ := ζ) hq).toLinearMap).comp
      (clebschGordanRightDualEquiv hq).toLinearMap =
    (clebschGordanLeftDualEquiv hq).toLinearMap.comp
      (clebschGordanRecouplingEquiv hq).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (dualEquiv ℂ (UqSl2 q) _).injective
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply, dualEquiv_clebschGordanRightDualEquiv,
    dualEquiv_clebschGordanLeftDualEquiv, clebschGordanRightEquiv_recoupling]
  exact dualEquiv_ladderTripleRightDualEquiv_assoc hq _ _

/-- Recoupling preserves rigid evaluation when the dual coordinates are recoupled
in reversed tensor order. -/
theorem dualEval_clebschGordanRecouplingEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanLeft q p n m ζ δ ε) (y : ClebschGordanLeft q m n p ε δ ζ) :
    dualEval ℂ (UqSl2 q) (ClebschGordanRight q m n p ε δ ζ)
      (tmul ℂ (UqSl2 q) (clebschGordanRightDualEquiv hq x)
        (clebschGordanRecouplingEquiv hq y)) =
    dualEval ℂ (UqSl2 q) (ClebschGordanLeft q m n p ε δ ζ)
      (tmul ℂ (UqSl2 q)
        (clebschGordanLeftDualEquiv hq (clebschGordanRecouplingEquiv hq x)) y) := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  simp only [dualEval_tmul, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (dualTranspose_clebschGordanRecouplingEquiv
    (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ) hq) x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply] using
    congrArg (fun φ => dualEquiv ℂ (UqSl2 q) _ φ y) h

/-- Recoupling preserves coevaluation: the vector coordinates recouple forwards
and their reversed dual coordinates recouple backwards. The cups are the native
contragredient coevaluations, expressed in the rigid channel pairings. -/
theorem tensorMap_clebschGordanRecouplingEquiv_comp_dualCoeval
    (hq : IsGenericQuantumParameter q) :
    (tensorMap ℂ (UqSl2 q)
      (clebschGordanRecouplingEquiv (m := m) (n := n) (p := p)
        (ε := ε) (δ := δ) (ζ := ζ) hq).toLinearMap
      (clebschGordanRecouplingEquiv hq).symm.toLinearMap).comp
      ((tensorMap ℂ (UqSl2 q) LinearMap.id
        (clebschGordanLeftDualEquiv hq).symm.toLinearMap).comp
        (dualCoeval ℂ (UqSl2 q) (ClebschGordanLeft q m n p ε δ ζ))) =
    (tensorMap ℂ (UqSl2 q) LinearMap.id
      (clebschGordanRightDualEquiv hq).symm.toLinearMap).comp
      (dualCoeval ℂ (UqSl2 q) (ClebschGordanRight q m n p ε δ ζ)) := by
  let e := clebschGordanRecouplingEquiv (m := m) (n := n) (p := p)
    (ε := ε) (δ := δ) (ζ := ζ) hq
  let r := clebschGordanRecouplingEquiv (m := p) (n := n) (p := m)
    (ε := ζ) (δ := δ) (ζ := ε) hq
  have hd : r.symm.toLinearMap.comp (clebschGordanLeftDualEquiv hq).symm.toLinearMap =
      (clebschGordanRightDualEquiv hq).symm.toLinearMap.comp
        (dualTranspose ℂ (UqSl2 q) e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply (clebschGordanRightDualEquiv hq).injective
    apply (dualCongr ℂ (UqSl2 q) e).injective
    have h := LinearMap.congr_fun (dualTranspose_clebschGordanRecouplingEquiv
      (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ) hq)
      (r.symm ((clebschGordanLeftDualEquiv hq).symm φ))
    simpa [e, r, ← toLinearMap_dualCongr, ← dualCongr_symm] using h
  rw [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.comp_id, hd]
  simpa only [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.id_comp] using congrArg
    (fun f => (tensorMap ℂ (UqSl2 q) LinearMap.id
      (clebschGordanRightDualEquiv hq).symm.toLinearMap).comp f)
    (tensorMap_comp_dualCoeval ℂ (UqSl2 q) _ e)

end TauCeti.UqSl2
