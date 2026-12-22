/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Rat
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

/-!
# Cartan matrices of finite root pairings are of finite type

The Cartan matrix of a base of a finite crystallographic root pairing is of finite type
(`TauCeti.IsFiniteType`). The roots and coroots need not span, so the root datum of a reductive
group with a positive-dimensional centre is covered. For root systems, where they do span, this is
`TauCeti.isFiniteType_cartanMatrix`.

## Main results

* `RootPairing.Base.isFiniteType_cartanMatrix`: the Cartan matrix of a base of a finite
  crystallographic root pairing is of finite type.
* `RootPairing.Base.cartanMatrix_eq_pairing`: over `ℤ`, the entries of the Cartan matrix are the
  pairings of the simple roots with the simple coroots.
-/

public section

namespace RootPairing.Base

open TauCeti

/-- For a root pairing over `ℤ`, such as a root datum, the Cartan matrix of a base has entries
`⟨αᵢ, αⱼ^∨⟩`. -/
theorem cartanMatrix_eq_pairing {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} [P.IsCrystallographic] (b : P.Base) (i j : b.support) :
    b.cartanMatrix i j = P.pairing i j := by
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- **The Cartan matrix of a base of a finite crystallographic root pairing is of finite type.**
The roots need not span: for a root system this is `TauCeti.isFiniteType_cartanMatrix`. -/
theorem isFiniteType_cartanMatrix (b : P.Base) : IsFiniteType b.cartanMatrix := by
  classical
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  -- Scaling the columns by the root lengths of the canonical form gives twice its Gram matrix in
  -- the basis of simple roots of the span of the roots, where the form is positive definite.
  have hgram : b.cartanMatrix * Matrix.diagonal (fun i : b.support ↦ B.rootLength i) =
      (2 : ℤ) • B.posForm.toMatrix b.toWeightBasisInt := by
    ext i j
    apply FaithfulSMul.algebraMap_injective ℤ R
    rw [Matrix.mul_diagonal, map_mul, B.algebraMap_rootLength, cartanMatrix,
      algebraMap_cartanMatrixIn_apply, ← B.two_mul_apply_root_root, Matrix.smul_apply,
      LinearMap.BilinForm.toMatrix_apply, smul_eq_mul, map_mul, B.algebraMap_posForm,
      coe_toWeightBasisInt_apply, coe_toWeightBasisInt_apply, map_ofNat]
  have hpos : (b.cartanMatrix * Matrix.diagonal (fun i : b.support ↦ B.rootLength i)).PosDef := by
    rw [hgram]
    refine Matrix.PosDef.smul ?_ two_pos
    rw [← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix _ _
      (LinearMap.BilinForm.isSymm_iff.2 B.isSymm_posForm)]
    simpa [B] using P.posRootForm_rootFormIn_posDef ℤ
  -- `IsFiniteType` scales rows, so the condition is checked on the transpose.
  suffices h : IsFiniteType b.cartanMatrix.transpose by simpa using h.transpose
  refine isFiniteType_of (fun i ↦ b.cartanMatrix_apply_same i)
    (fun i j hij ↦ b.cartanMatrix_le_zero_of_ne j i hij.symm)
    (d := fun i ↦ (B.rootLength i : ℚ)) (fun i ↦ by exact_mod_cast B.rootLength_pos i) ?_
  convert Matrix.posDef_map_intCast_iff (K := ℚ).2 hpos.transpose using 1
  ext i j
  simp [mul_comm]

end RootPairing.Base
