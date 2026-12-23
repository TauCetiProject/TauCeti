/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Conjugation of the Bessel unipotent group by a diagonal isometry

Let `D` be an isometry of the split form whose matrix and whose inverse's matrix are diagonal.
Conjugation by `D` scales the entry `(f_a, f_{a+1})` of an isometry `v` by the two diagonal
entries (`TauCeti.besselSimpleRootSum_conj_diagonal`), and it maps the Bessel unipotent group
`besselU ϱ T` into itself (`TauCeti.conj_mem_besselU_of_diagonal`). The quotients `w_q⁻¹ w_p` of two
split Weyl elements of the same length are such isometries
(`TauCeti.coe_inv_splitWeylElement_mul_splitWeylElement`).
-/

@[expose] public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- Let `D` be an isometry whose matrix and whose inverse's matrix are diagonal, with diagonals `d`
and `d'`. Then the simple root sum of `D v D⁻¹` is `∑_a d(f_a) v(f_a, f_{a+1}) d'(f_{a+1})`. -/
theorem besselSimpleRootSum_conj_diagonal {D : unitaryGroupOf (splitGram ϱ T)}
    {d d' : BesselIndex ϱ κ → R}
    (hD : ((D : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      diagonal d)
    (hD' : (((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = diagonal d')
    (v : unitaryGroupOf (splitGram ϱ T)) :
    besselSimpleRootSum (D * v * D⁻¹) = ∑ a : Fin ϱ, d (besselFrame a.castSucc) *
      ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (besselFrame a.castSucc) (besselFrame a.succ) * d' (besselFrame a.succ) := by
  rw [besselSimpleRootSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hD, hD',
    mul_diagonal, diagonal_mul]

/-- An isometry whose inverse has a diagonal matrix normalises `besselU ϱ T`. -/
theorem conj_mem_besselU_of_diagonal {D u : unitaryGroupOf (splitGram ϱ T)}
    {d' : BesselIndex ϱ κ → R}
    (hD' : (((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = diagonal d')
    (hu : u ∈ besselU ϱ T) : D * u * D⁻¹ ∈ besselU ϱ T := by
  have h_tri : ((D⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) ∈
      blockTriangularGroup R (splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit)) := by
    rw [mem_blockTriangularGroup_iff, hD']
    exact blockTriangular_diagonal d'
  have h := conj_mem_unitriangularSubgroup h_tri
    ((mem_unitriangularSubgroup _).2 ((mem_besselU ϱ T).1 hu))
  rw [mem_unitriangularSubgroup] at h
  rw [mem_besselU]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using h

end TauCeti
