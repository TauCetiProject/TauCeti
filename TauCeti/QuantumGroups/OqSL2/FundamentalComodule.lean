/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import TauCeti.QuantumGroups.OqSL2.PairedAction
public import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The fundamental right comodule of `O_q(SL₂)`

The fundamental matrix defines a right coaction on column vectors in `ℂ²`. Contracting this
coaction with the Hopf pairing (`TauCeti.UqSl2.pairedAction`) gives the fundamental
`U_q(sl₂)` representation.

## Main declarations

* `TauCeti.OqSL2.fundamentalComodule`: the right comodule with fundamental coefficient matrix.
* `TauCeti.OqSL2.fundamentalComodule_coact_single`: its coaction on a standard basis vector.
* `TauCeti.UqSl2.pairedAction_fundamentalComodule`: its paired action is the fundamental
  representation on column vectors.
* `TauCeti.UqSl2.pairedAction_fundamentalComodule_normalizedBasis_equivFun`: normalized
  coordinates intertwine the positive fundamental ladder action and the paired action.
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

/-- The fundamental coaction on a standard basis vector is its matrix column:
`e_j ↦ ∑ᵢ eᵢ ⊗ u_ij`. -/
theorem fundamentalComodule_coact_single (q : ℂ) [Fact (q ≠ 0)] (j : Fin 2) :
    letI := fundamentalComodule q
    Comodule.coact (R := ℂ) (C := OqSL2 q) (M := Fin 2 → ℂ) (Pi.single j 1) =
      ∑ i : Fin 2, Pi.single i 1 ⊗ₜ[ℂ] fundamentalMatrix q i j := by
  let := fundamentalComodule q
  simpa only [Comodule.matrixComodule_coact] using
    Comodule.matrixCoact_apply_single ℂ (fundamentalMatrix q) j

end TauCeti.OqSL2

namespace TauCeti.UqSl2

/-- The paired action on the fundamental comodule is the fundamental representation on
columns. -/
@[simp]
theorem pairedAction_fundamentalComodule {q : ℂ}
    (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (x : UqSl2 q) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    letI := OqSL2.fundamentalComodule q
    pairedAction hq β x = (fundamentalRep q hq β x).mulVecLin := by
  classical
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let := OqSL2.fundamentalComodule q
  apply (Pi.basisFun ℂ (Fin 2)).ext
  intro j
  simp only [pairedAction_apply, Comodule.matrixComodule_coact]
  rw [Comodule.matrixCoact_apply_basisFun, map_sum]
  simp only [LinearMap.tensorComponent_tmul, hopfPairing_fundamentalMatrix]
  rw [Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  simpa only [Matrix.col_apply, Pi.basisFun_repr] using
    (Pi.basisFun ℂ (Fin 2)).sum_repr ((fundamentalRep q hq β x).col j)

section BasisVectors

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]
attribute [local instance] OqSL2.fundamentalComodule

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_e_single_zero :
    pairedAction hq β (e q) (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_e_mulVec_single_zero]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_e_single_one :
    pairedAction hq β (e q) (Pi.single 1 1 : Fin 2 → ℂ) = (β : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) :=
      by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_e_mulVec_single_one]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_f_single_zero :
    pairedAction hq β (f q) (Pi.single 0 1 : Fin 2 → ℂ) = ((β⁻¹ : ℂˣ) : ℂ) • (Pi.single 1 1 : Fin 2
      → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_f_mulVec_single_zero]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_f_single_one :
    pairedAction hq β (f q) (Pi.single 1 1 : Fin 2 → ℂ) = 0 := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_f_mulVec_single_one]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_k_single_zero :
    pairedAction hq β (k q) (Pi.single 0 1 : Fin 2 → ℂ) = q • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_k_mulVec_single_zero]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_k_single_one :
    pairedAction hq β (k q) (Pi.single 1 1 : Fin 2 → ℂ) = q⁻¹ • (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_k_mulVec_single_one]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_kInv_single_zero :
    pairedAction hq β (kInv q) (Pi.single 0 1 : Fin 2 → ℂ) = q⁻¹ • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_kInv_mulVec_single_zero]

/-- The paired fundamental generator action on a standard coordinate vector. -/
@[simp]
theorem pairedAction_kInv_single_one :
    pairedAction hq β (kInv q) (Pi.single 1 1 : Fin 2 → ℂ) = q • (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_kInv_mulVec_single_one]

/-- Powers of `K⁻¹` act on the highest fundamental vector by powers of `q⁻¹`. -/
theorem pairedAction_kInv_pow_single_zero (t : ℕ) :
    pairedAction hq β (kInv q ^ t) (Pi.single 0 1 : Fin 2 → ℂ) =
      q⁻¹ ^ t • (Pi.single 0 1 : Fin 2 → ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, pairedAction_fundamentalComodule (x := kInv q),
      Matrix.mulVecLin_apply, fundamentalRep_kInv_mulVec_single_zero, map_smul, ih, smul_smul,
        pow_succ, mul_comm]

/-- Powers of `F` of degree at least two kill the highest fundamental vector. -/
theorem pairedAction_f_pow_single_zero {s : ℕ} (hs : 2 ≤ s) :
    pairedAction hq β (f q ^ s) (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [add_comm, pow_add, map_mul, mul_apply_eq_comp, sq, map_mul, mul_apply_eq_comp,
    pairedAction_fundamentalComodule (x := f q)]
  simp only [Matrix.mulVecLin_apply, fundamentalRep_f_mulVec_single_zero, Matrix.mulVec_smul,
    fundamentalRep_f_mulVec_single_one, smul_zero, map_zero]

end BasisVectors

/-- For positive real `q`, normalized coordinates intertwine the positive fundamental ladder
action with the paired action on the fundamental comodule. -/
theorem pairedAction_fundamentalComodule_normalizedBasis_equivFun {q : ℝ} (hq : 0 < q)
    (hd : q - q⁻¹ ≠ 0) (x : UqSl2 (q : ℂ)) (v : LadderModule (q : ℂ) 1 1) :
    letI : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
    letI := OqSL2.fundamentalComodule (q : ℂ)
    pairedAction (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) x
        ((LadderModule.normalizedBasis hq hd 1).equivFun v) =
      (LadderModule.normalizedBasis hq hd 1).equivFun (x • v) := by
  let : Fact ((q : ℂ) ≠ 0) := ⟨by exact_mod_cast hq.ne'⟩
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply,
    fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis hq hd]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [LinearMap.toMatrixAlgEquiv_eq_toMatrix]
  simpa only [Module.Basis.equivFun_apply, LadderModule.smul_def] using
    LinearMap.toMatrix_mulVec_repr (LadderModule.normalizedBasis hq hd 1)
      (LadderModule.normalizedBasis hq hd 1) (LadderModule.rep (q : ℂ) 1 1 x) v

end TauCeti.UqSl2
