/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import TauCeti.QuantumGroups.OqSL2.Pairing

/-!
# The fundamental right comodule of `O_q(SL₂)`

The fundamental matrix defines a right coaction on column vectors in `ℂ²`. Contracting this
coaction with the Hopf pairing gives the fundamental `U_q(sl₂)` representation as a linear map.

## Main declarations

* `TauCeti.OqSL2.fundamentalComodule`: the right comodule with fundamental coefficient matrix.
* `TauCeti.UqSl2.pairedFundamentalAction_eq_mulVecLin`: its paired action is the fundamental
  representation on column vectors.
* `TauCeti.UqSl2.pairedFundamentalAction_normalizedBasis_equivFun`: normalized coordinates
  intertwine the positive fundamental ladder action and the paired action.
-/

public section

namespace TauCeti.OqSL2

/-- The fundamental matrix satisfies the multiplicative matrix coproduct identity. -/
theorem fundamentalMatrix_map_comul (q : ℂ) [Fact (q ≠ 0)] :
    (fundamentalMatrix q).map (Bialgebra.comulAlgHom ℂ (OqSL2 q)) =
      (fundamentalMatrix q).map
          (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)) *
        (fundamentalMatrix q).map
          (Algebra.TensorProduct.includeRight (R := ℂ)) :=
  (Comodule.map_comul_iff ℂ (fundamentalMatrix q)).2
    (comul_fundamentalMatrix q)

/-- The fundamental matrix satisfies the multiplicative matrix counit identity. -/
theorem fundamentalMatrix_map_counit (q : ℂ) [Fact (q ≠ 0)] :
    (fundamentalMatrix q).map (Bialgebra.counitAlgHom ℂ (OqSL2 q)) = 1 :=
  (Comodule.map_counit_iff ℂ (fundamentalMatrix q)).2 (by
    intro i j
    simpa only [Matrix.one_apply] using counit_fundamentalMatrix q i j)

/-- The fundamental right comodule, whose coaction sends a basis vector to its matrix column. -/
@[instance_reducible]
noncomputable def fundamentalComodule (q : ℂ) [Fact (q ≠ 0)] :
    TauCeti.Comodule ℂ (OqSL2 q) (Fin 2 → ℂ) :=
  Comodule.matrixComodule ℂ (fundamentalMatrix q)
    (fundamentalMatrix_map_comul q)
    (Comodule.counit_basisFun_of_map_counit ℂ (fundamentalMatrix q)
      (fundamentalMatrix_map_counit q))

/-- The coefficient matrix of the fundamental right comodule is the fundamental matrix. -/
theorem coefficientMatrix_fundamentalComodule (q : ℂ) [Fact (q ≠ 0)] :
    letI := fundamentalComodule q
    Comodule.coefficientMatrix (C := OqSL2 q) (Pi.basisFun ℂ (Fin 2)) =
      fundamentalMatrix q :=
  Comodule.coefficientMatrix_matrixComodule ℂ (fundamentalMatrix q) _ _

end TauCeti.OqSL2

namespace TauCeti.UqSl2

/-- The action obtained by contracting the fundamental right coaction with the Hopf pairing. -/
noncomputable def pairedFundamentalAction {q : ℂ}
    (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (x : UqSl2 q) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := by
  letI : Fact (q ≠ 0) := ⟨by intro h; subst q; simp at hq⟩
  letI := OqSL2.fundamentalComodule q
  exact Comodule.coactComponent (R := ℂ) (C := OqSL2 q) (M := Fin 2 → ℂ)
    (hopfPairing hq β x)

/-- Contracting the fundamental coaction gives exactly the fundamental representation on columns. -/
theorem pairedFundamentalAction_eq_mulVecLin {q : ℂ}
    (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (x : UqSl2 q) :
    pairedFundamentalAction hq β x = (fundamentalRep q hq β x).mulVecLin := by
  classical
  let : Fact (q ≠ 0) := ⟨by intro h; subst q; simp at hq⟩
  apply (Pi.basisFun ℂ (Fin 2)).ext
  intro j
  simp only [pairedFundamentalAction, Comodule.coactComponent_apply,
    Comodule.matrixComodule_coact]
  rw [Comodule.matrixCoact_apply_basisFun, map_sum]
  simp only [LinearMap.tensorComponent_tmul, hopfPairing_fundamentalMatrix]
  rw [Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  simpa only [Matrix.col_apply, Pi.basisFun_repr] using
    (Pi.basisFun ℂ (Fin 2)).sum_repr ((fundamentalRep q hq β x).col j)

/-- For positive real `q`, normalized coordinates intertwine the positive fundamental ladder
action with the action obtained from the fundamental right comodule by the Hopf pairing. -/
theorem pairedFundamentalAction_normalizedBasis_equivFun {q : ℝ} (hq : 0 < q)
    (hd : q - q⁻¹ ≠ 0) (x : UqSl2 (q : ℂ)) (v : LadderModule (q : ℂ) 1 1) :
    letI : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
    pairedFundamentalAction (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) x
        ((LadderModule.normalizedBasis hq hd 1).equivFun v) =
      (LadderModule.normalizedBasis hq hd 1).equivFun (x • v) := by
  let : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
  rw [pairedFundamentalAction_eq_mulVecLin, Matrix.mulVecLin_apply,
    fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis hq hd]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearMap.toMatrixAlgEquiv,
    AlgEquiv.ofLinearEquiv_apply, Module.Basis.equivFun_apply, LadderModule.smul_def] using
    LinearMap.toMatrix_mulVec_repr (LadderModule.normalizedBasis hq hd 1)
      (LadderModule.normalizedBasis hq hd 1) (LadderModule.rep (q : ℂ) 1 1 x) v

end TauCeti.UqSl2
