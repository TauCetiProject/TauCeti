/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Dual.Recoupling
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Recoupling

/-!
# Rigid duality of complete fourfold recoupling

The dual of a fourfold signed ladder tensor reverses all four factors. The
normalized ladder Hopf duals and native reversed tensor-dual equivalences give
nondegenerate pairings on the full left and right channel spaces. Their
contragredient transpose intertwines complete recoupling with recoupling on
the reversed factors, and preserves native evaluation and coevaluation.
The coordinate dualities retain the normalized channel pairings, so their
coordinate transpose includes the weights supplied by these pairings.

## References

* C. Kassel, *Quantum Groups*, Chapters VII and XIV, for recoupling and contragredient duality.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

/-- The normalized right dual of a left-associated fourfold tensor reverses its four factors. -/
def ladderQuadLeftDualEquiv (hq : IsGenericQuantumParameter q) :
    Tensor ℂ (UqSl2 q) (LadderModule q r θ)
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q m ε))) ≃ₗ[UqSl2 q]
    Dual ℂ (UqSl2 q) (Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ)) (LadderModule q r θ)) :=
  (tensorCongr ℂ (UqSl2 q) (hopfDualEquiv hq) (ladderTripleLeftDualEquiv hq)).trans
    (tensorDualEquiv ℂ (UqSl2 q) _ _)

/-- The normalized right dual of a right-associated fourfold tensor is the reversed left tensor. -/
def ladderQuadRightDualEquiv (hq : IsGenericQuantumParameter q) :
    Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q r θ) (LadderModule q p ζ))
        (LadderModule q n δ)) (LadderModule q m ε) ≃ₗ[UqSl2 q]
    Dual ℂ (UqSl2 q) (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)))) :=
  (tensorCongr ℂ (UqSl2 q) (ladderTripleRightDualEquiv hq) (hopfDualEquiv hq)).trans
    (tensorDualEquiv ℂ (UqSl2 q) _ _)

/-- The left fourfold pairing is the product of the four normalized ladder pairings. -/
@[simp] theorem dualEquiv_ladderQuadLeftDualEquiv_tmul (hq : IsGenericQuantumParameter q)
    (d : LadderModule q r θ) (c : LadderModule q p ζ)
    (b : LadderModule q n δ) (a : LadderModule q m ε)
    (x : LadderModule q m ε) (y : LadderModule q n δ)
    (z : LadderModule q p ζ) (w : LadderModule q r θ) :
    dualEquiv ℂ (UqSl2 q) _
      (ladderQuadLeftDualEquiv hq
        (tmul ℂ (UqSl2 q) d (tmul ℂ (UqSl2 q) c (tmul ℂ (UqSl2 q) b a))))
      (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) x y) z) w) =
      ((contragredientEquiv hq a x * contragredientEquiv hq b y) *
        contragredientEquiv hq c z) * contragredientEquiv hq d w := by
  simp [ladderQuadLeftDualEquiv]

/-- The right fourfold pairing uses the same normalized factors with right-associated product. -/
@[simp] theorem dualEquiv_ladderQuadRightDualEquiv_tmul (hq : IsGenericQuantumParameter q)
    (d : LadderModule q r θ) (c : LadderModule q p ζ)
    (b : LadderModule q n δ) (a : LadderModule q m ε)
    (x : LadderModule q m ε) (y : LadderModule q n δ)
    (z : LadderModule q p ζ) (w : LadderModule q r θ) :
    dualEquiv ℂ (UqSl2 q) _
      (ladderQuadRightDualEquiv hq
        (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) (tmul ℂ (UqSl2 q) d c) b) a))
      (tmul ℂ (UqSl2 q) x (tmul ℂ (UqSl2 q) y (tmul ℂ (UqSl2 q) z w))) =
      contragredientEquiv hq a x * (contragredientEquiv hq b y *
        (contragredientEquiv hq c z * contragredientEquiv hq d w)) := by
  simp [ladderQuadRightDualEquiv]

/-- The actual two-step associator and its reversed-factor path preserve contraction. -/
theorem dualEquiv_ladderQuadRightDualEquiv_twoStep (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q r θ) (LadderModule q p ζ))
        (LadderModule q n δ)) (LadderModule q m ε))
    (y : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ)) (LadderModule q r θ)) :
    dualEquiv ℂ (UqSl2 q) _ (ladderQuadRightDualEquiv hq x)
      (((assoc ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ) (LadderModule q r θ)).trans
          (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
            (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)))) y) =
    dualEquiv ℂ (UqSl2 q) _
      (ladderQuadLeftDualEquiv hq
        (((assoc ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q r θ) (LadderModule q p ζ))
          (LadderModule q n δ) (LadderModule q m ε)).trans
            (assoc ℂ (UqSl2 q) (LadderModule q r θ) (LadderModule q p ζ)
              (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q m ε)))) x)) y := by
  induction x using Tensor.inductionOn with
  | hadd x x' hx hx' => simp_all
  | htmul u a =>
    induction u using Tensor.inductionOn with
    | hadd u u' hu hu' => simp_all
    | htmul v b =>
      induction v using Tensor.inductionOn with
      | hadd v v' hv hv' => simp_all
      | htmul d c =>
        induction y using Tensor.inductionOn with
        | hadd y y' hy hy' => simp_all
        | htmul u' w =>
          induction u' using Tensor.inductionOn with
          | hadd u' u'' hu' hu'' => simp_all
          | htmul v' z =>
            induction v' using Tensor.inductionOn with
            | hadd v' v'' hv' hv'' => simp_all
            | htmul x y => simp [mul_assoc]

/-- The full left-coordinate rigid pairing uses reversed right coordinates. -/
def clebschGordanQuadLeftDualEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadRight q r p n m θ ζ δ ε ≃ₗ[UqSl2 q]
      Dual ℂ (UqSl2 q) (ClebschGordanQuadLeft q m n p r ε δ ζ θ) :=
  (clebschGordanQuadRightEquiv hq).trans
    ((ladderQuadLeftDualEquiv hq).trans
      (dualCongr ℂ (UqSl2 q) (clebschGordanQuadLeftEquiv hq)))

/-- The full right-coordinate rigid pairing uses reversed left coordinates. -/
def clebschGordanQuadRightDualEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadLeft q r p n m θ ζ δ ε ≃ₗ[UqSl2 q]
      Dual ℂ (UqSl2 q) (ClebschGordanQuadRight q m n p r ε δ ζ θ) :=
  (clebschGordanQuadLeftEquiv hq).trans
    ((ladderQuadRightDualEquiv hq).trans
      (dualCongr ℂ (UqSl2 q) (clebschGordanQuadRightEquiv hq)))

/-- Full left coordinates contract through their normalized fourfold decomposition. -/
@[simp] theorem dualEquiv_clebschGordanQuadLeftDualEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadRight q r p n m θ ζ δ ε)
    (y : ClebschGordanQuadLeft q m n p r ε δ ζ θ) :
    dualEquiv ℂ (UqSl2 q) _ (clebschGordanQuadLeftDualEquiv hq x) y =
      dualEquiv ℂ (UqSl2 q) _
        (ladderQuadLeftDualEquiv hq (clebschGordanQuadRightEquiv hq x))
        (clebschGordanQuadLeftEquiv hq y) := by
  simp [clebschGordanQuadLeftDualEquiv]

/-- Full right coordinates contract through their normalized fourfold decomposition. -/
@[simp] theorem dualEquiv_clebschGordanQuadRightDualEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadLeft q r p n m θ ζ δ ε)
    (y : ClebschGordanQuadRight q m n p r ε δ ζ θ) :
    dualEquiv ℂ (UqSl2 q) _ (clebschGordanQuadRightDualEquiv hq x) y =
      dualEquiv ℂ (UqSl2 q) _
        (ladderQuadRightDualEquiv hq (clebschGordanQuadLeftEquiv hq x))
        (clebschGordanQuadRightEquiv hq y) := by
  simp [clebschGordanQuadRightDualEquiv]

/-- Full recoupling transposes to reversed recoupling in the normalized Hopf dual pairings. -/
theorem dualTranspose_clebschGordanQuadRecouplingEquiv (hq : IsGenericQuantumParameter q) :
    (dualTranspose ℂ (UqSl2 q)
      (clebschGordanQuadRecouplingEquiv (m := m) (n := n) (p := p) (r := r)
        (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).toLinearMap).comp
      (clebschGordanQuadRightDualEquiv hq).toLinearMap =
    (clebschGordanQuadLeftDualEquiv hq).toLinearMap.comp
      (clebschGordanQuadRecouplingEquiv hq).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (dualEquiv ℂ (UqSl2 q) _).injective
  ext y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply, dualEquiv_clebschGordanQuadRightDualEquiv,
    dualEquiv_clebschGordanQuadLeftDualEquiv, clebschGordanQuadRightEquiv_recoupling]
  exact dualEquiv_ladderQuadRightDualEquiv_twoStep hq _ _

/-- Full recoupling preserves native rigid evaluation with reversed dual channel coordinates. -/
theorem dualEval_clebschGordanQuadRecouplingEquiv (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanQuadLeft q r p n m θ ζ δ ε)
    (y : ClebschGordanQuadLeft q m n p r ε δ ζ θ) :
    dualEval ℂ (UqSl2 q) (ClebschGordanQuadRight q m n p r ε δ ζ θ)
      (tmul ℂ (UqSl2 q) (clebschGordanQuadRightDualEquiv hq x)
        (clebschGordanQuadRecouplingEquiv hq y)) =
    dualEval ℂ (UqSl2 q) (ClebschGordanQuadLeft q m n p r ε δ ζ θ)
      (tmul ℂ (UqSl2 q)
        (clebschGordanQuadLeftDualEquiv hq (clebschGordanQuadRecouplingEquiv hq x)) y) := by
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  simp only [dualEval_tmul, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (dualTranspose_clebschGordanQuadRecouplingEquiv
    (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq) x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualEquiv_dualTranspose_apply] using
      congrArg (fun φ => dualEquiv ℂ (UqSl2 q) _ φ y) h

/-- Native coevaluation is preserved with forward and backward reversed recoupling. -/
theorem tensorMap_clebschGordanQuadRecouplingEquiv_comp_dualCoeval
    (hq : IsGenericQuantumParameter q) :
    (tensorMap ℂ (UqSl2 q)
      (clebschGordanQuadRecouplingEquiv (m := m) (n := n) (p := p) (r := r)
        (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).toLinearMap
      (clebschGordanQuadRecouplingEquiv hq).symm.toLinearMap).comp
      ((tensorMap ℂ (UqSl2 q) LinearMap.id
        (clebschGordanQuadLeftDualEquiv hq).symm.toLinearMap).comp
          (dualCoeval ℂ (UqSl2 q) (ClebschGordanQuadLeft q m n p r ε δ ζ θ))) =
    (tensorMap ℂ (UqSl2 q) LinearMap.id
      (clebschGordanQuadRightDualEquiv hq).symm.toLinearMap).comp
        (dualCoeval ℂ (UqSl2 q) (ClebschGordanQuadRight q m n p r ε δ ζ θ)) := by
  let e := clebschGordanQuadRecouplingEquiv (m := m) (n := n) (p := p) (r := r)
    (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq
  let s := clebschGordanQuadRecouplingEquiv (m := r) (n := p) (p := n) (r := m)
    (ε := θ) (δ := ζ) (ζ := δ) (θ := ε) hq
  have hd : s.symm.toLinearMap.comp (clebschGordanQuadLeftDualEquiv hq).symm.toLinearMap =
      (clebschGordanQuadRightDualEquiv hq).symm.toLinearMap.comp
        (dualTranspose ℂ (UqSl2 q) e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply (clebschGordanQuadRightDualEquiv hq).injective
    apply (dualCongr ℂ (UqSl2 q) e).injective
    have h := LinearMap.congr_fun (dualTranspose_clebschGordanQuadRecouplingEquiv
      (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq)
      (s.symm ((clebschGordanQuadLeftDualEquiv hq).symm φ))
    simpa [e, s, ← toLinearMap_dualCongr, ← dualCongr_symm] using h
  rw [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.comp_id, hd]
  simpa only [← LinearMap.comp_assoc, ← tensorMap_comp, LinearMap.id_comp] using congrArg
    (fun f => (tensorMap ℂ (UqSl2 q) LinearMap.id
      (clebschGordanQuadRightDualEquiv hq).symm.toLinearMap).comp f)
      (tensorMap_comp_dualCoeval ℂ (UqSl2 q) _ e)

end TauCeti.UqSl2
