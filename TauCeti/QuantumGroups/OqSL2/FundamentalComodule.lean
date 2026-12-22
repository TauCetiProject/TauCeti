/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
public import TauCeti.QuantumGroups.OqSL2.PairedAction
public import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The fundamental right comodule of `O_q(SL₂)`

The fundamental matrix defines a right coaction on column vectors in `ℂ²`. Contracting this
coaction with the Hopf pairing gives the fundamental `U_q(sl₂)` representation as an algebra map.

## Main declarations

* `TauCeti.OqSL2.fundamentalComodule`: the right comodule with fundamental coefficient matrix.
* `TauCeti.UqSl2.pairedAction_fundamentalComodule_eq_mulVecLin`: its paired action is the
  fundamental representation on column vectors.
* `TauCeti.UqSl2.pairedAction_fundamentalComodule_normalizedBasis_equivFun`: normalized coordinates
  intertwine the positive fundamental ladder action and the paired action.
-/

public section

namespace TauCeti.OqSL2

/-- The fundamental right comodule, whose coaction sends a basis vector to its matrix column. -/
@[instance_reducible]
noncomputable def fundamentalComodule (q : ℂ) [Fact (q ≠ 0)] :
    TauCeti.Comodule ℂ (OqSL2 q) (Fin 2 → ℂ) :=
  Comodule.matrixComodule ℂ (fundamentalMatrix q)
    ((Comodule.map_comul_iff ℂ (fundamentalMatrix q)).2 (comul_fundamentalMatrix q))
    (Comodule.counit_basisFun_of_map_counit ℂ (fundamentalMatrix q)
      ((Comodule.map_counit_iff ℂ (fundamentalMatrix q)).2 (by
        intro i j
        simpa only [Matrix.one_apply] using counit_fundamentalMatrix q i j)))


end TauCeti.OqSL2

namespace TauCeti.UqSl2

/-- Contracting the fundamental coaction gives exactly the fundamental representation on columns. -/
@[simp] theorem pairedAction_fundamentalComodule_eq_mulVecLin {q : ℂ}
    (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (x : UqSl2 q) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    pairedAction hq β (OqSL2.fundamentalComodule q) x =
      (fundamentalRep q hq β x).mulVecLin := by
  classical
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let := OqSL2.fundamentalComodule q
  apply (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2))).injective
  rw [pairedAction_eq_convolutionAction, Module.Basis.toMatrix_convolutionAction,
    Comodule.coefficientMatrix_matrixComodule, LinearMap.toMatrix_eq_toMatrix',
    Matrix.toMatrix'_mulVecLin]
  ext i j
  rw [Matrix.map_apply, WithConv.ofConv_toConv, hopfPairing_fundamentalMatrix]

/-- For positive real `q`, normalized coordinates intertwine the positive fundamental ladder
action with the action obtained from the fundamental right comodule by the Hopf pairing. -/
theorem pairedAction_fundamentalComodule_normalizedBasis_equivFun {q : ℝ} (hq : 0 < q)
    (hd : q - q⁻¹ ≠ 0) (x : UqSl2 (q : ℂ)) (v : LadderModule (q : ℂ) 1 1) :
    letI : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
    pairedAction (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')))
        (OqSL2.fundamentalComodule (q : ℂ)) x
        ((LadderModule.normalizedBasis hq hd 1).equivFun v) =
      (LadderModule.normalizedBasis hq hd 1).equivFun (x • v) := by
  let : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
  rw [pairedAction_fundamentalComodule_eq_mulVecLin, Matrix.mulVecLin_apply,
    fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis hq hd]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [LinearMap.toMatrixAlgEquiv_eq_toMatrix]
  simpa only [Module.Basis.equivFun_apply, LadderModule.smul_def] using
    LinearMap.toMatrix_mulVec_repr (LadderModule.normalizedBasis hq hd 1)
      (LadderModule.normalizedBasis hq hd 1) (LadderModule.rep (q : ℂ) 1 1 x) v

end TauCeti.UqSl2
