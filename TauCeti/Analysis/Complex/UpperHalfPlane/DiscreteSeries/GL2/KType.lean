/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced.IndexTwo
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# The `SO(2)`-types of the discrete series of `GL(2, ℝ)`

Let `D_n(μ)` be the representation `TauCeti.gl2DiscreteSeries n μ` of `GL(2, ℝ)`, `n ≥ 2`, and let
`r_θ = !![cos θ, sin θ; -sin θ, cos θ]`. This file proves that the weights of `D_n(μ)` under the
rotations, that is, the integers `ℓ` for which `r_θ` has a common eigenvector with eigenvalues
`e^{iℓθ}`, are the integers with `|ℓ| ≥ n` and `ℓ ≡ n mod 2`, each of multiplicity one
(`TauCeti.finrank_rotationWeightSpace_gl2DiscreteSeries`). The reflection `J = diag(-1, 1)`
exchanges the weight spaces of `ℓ` and `-ℓ` (`TauCeti.gl2DiscreteSeries_J_mem_iff`).

A vector of `D_n(μ)` is given by its values at `1` and at `J` in the function model of the induced
representation, two arbitrary elements of `A²_n`. Since `J⁻¹ r_θ J = r_{-θ}`, a vector of weight `ℓ`
is a pair of a vector of weight `ℓ` and a vector of weight `-ℓ` of the holomorphic discrete series
(`TauCeti.mem_rotationWeightSpace_gl2DiscreteSeries_iff`), whose weights are `-(n + 2 j)`.

## References

* The TauCetiRoadmap roadmap *Automorphic forms on reductive groups*, §2.6.
-/

public noncomputable section

open Matrix ContRepresentation
open Matrix.SpecialLinearGroup (rotation rotation_inv coe_rotation mapGL toGLPos)
open UpperHalfPlane (J)
open scoped MatrixGroups

namespace TauCeti

variable {n : ℕ} {μ : ℂ}

/-- The matrix `J = diag(-1, 1)` has negative determinant. -/
theorem J_notMem_glPos : J ∉ GL(2, ℝ)⁺ := by
  rw [mem_glpos, UpperHalfPlane.det_J]
  norm_num

/-- Conjugation by `J = diag(-1, 1)` inverts the rotations: `J⁻¹ r_θ J = r_{-θ}`. -/
theorem inv_J_mul_rotation_mul_J (θ : ℝ) :
    J⁻¹ * ((toGLPos (rotation θ) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) * J =
      ((toGLPos (rotation (-θ)) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The value at `1` of `D_n(μ)(r_θ) f`. -/
theorem inducedEval_one_gl2DiscreteSeries_rotation (θ : ℝ) (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) 1 (gl2DiscreteSeries n μ (mapGL ℝ (rotation θ)) f) =
      holomorphicDiscreteSeries n (rotation θ) (inducedEval (gl2PosDiscreteSeries n) 1 f) := by
  have h : mapGL ℝ (rotation θ) = ((toGLPos (rotation θ) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) := by
    ext i j
    simp
  rw [gl2DiscreteSeries_apply, SpecialLinearGroup.det_mapGL, h, Units.val_one, abs_one,
    Complex.ofReal_one, Complex.one_cpow, one_smul, inducedEval_one_induced,
    gl2PosDiscreteSeries_coe]

/-- The value at `J = diag(-1, 1)` of `D_n(μ)(r_θ) f`. -/
theorem inducedEval_J_gl2DiscreteSeries_rotation (θ : ℝ) (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) J (gl2DiscreteSeries n μ (mapGL ℝ (rotation θ)) f) =
      holomorphicDiscreteSeries n (rotation (-θ)) (inducedEval (gl2PosDiscreteSeries n) J f) := by
  have h : mapGL ℝ (rotation θ) = ((toGLPos (rotation θ) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) := by
    ext i j
    simp
  rw [gl2DiscreteSeries_apply, SpecialLinearGroup.det_mapGL, h, Units.val_one, abs_one,
    Complex.ofReal_one, Complex.one_cpow, one_smul,
    inducedEval_induced_of_conj_eq _ (inv_J_mul_rotation_mul_J θ), gl2PosDiscreteSeries_coe]

/-- A vector of `D_n(μ)` has weight `ℓ` exactly when its values at `1` and `J = diag(-1, 1)` have
weights `ℓ` and `-ℓ` in the holomorphic discrete series. -/
theorem mem_rotationWeightSpace_gl2DiscreteSeries_iff {ℓ : ℤ} {f : gl2DiscreteSeriesSpace n} :
    f ∈ rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) ℓ ↔
      inducedEval (gl2PosDiscreteSeries n) 1 f ∈
          rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) ℓ ∧
        inducedEval (gl2PosDiscreteSeries n) J f ∈
          rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) (-ℓ) := by
  simp only [mem_rotationWeightSpace, holomorphicDiscreteSeriesContRepresentation_apply]
  have hneg (θ : ℝ) : Complex.exp ((-ℓ : ℤ) * (-θ : ℝ) * Complex.I) =
      Complex.exp (ℓ * θ * Complex.I) := by
    push_cast
    ring_nf
  constructor
  · intro h
    refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
    · rw [← inducedEval_one_gl2DiscreteSeries_rotation (μ := μ), ← map_smul]
      exact congrArg _ (h θ)
    · have h' := congrArg (inducedEval (gl2PosDiscreteSeries n) J) (h (-θ))
      rw [map_smul, ← hneg, neg_neg] at h'
      rw [← h']
      simpa using (inducedEval_J_gl2DiscreteSeries_rotation (μ := μ) (-θ) f).symm
  · rintro ⟨h1, h2⟩ θ
    refine ext_inducedEval_of_index_two (gl2PosDiscreteSeries n)
      (GLPos.index_eq_two (Fin 2) ℝ) J_notMem_glPos ?_ ?_
    · rw [map_smul, ← h1 θ]
      exact inducedEval_one_gl2DiscreteSeries_rotation θ f
    · rw [map_smul, ← hneg, ← h2 (-θ)]
      exact inducedEval_J_gl2DiscreteSeries_rotation θ f

/-- **The reflection `J = diag(-1, 1)` exchanges the weights `ℓ` and `-ℓ`** of `D_n(μ)`. -/
theorem gl2DiscreteSeries_J_mem_iff {ℓ : ℤ} {f : gl2DiscreteSeriesSpace n} :
    gl2DiscreteSeries n μ J f ∈
        rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) ℓ ↔
      f ∈ rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) (-ℓ) := by
  have hJ : J⁻¹ = J := inv_eq_of_mul_eq_one_left (by rw [← sq, UpperHalfPlane.J_sq])
  have hJJ : J * J = 1 := by rw [← sq, UpperHalfPlane.J_sq]
  rw [mem_rotationWeightSpace_gl2DiscreteSeries_iff, mem_rotationWeightSpace_gl2DiscreteSeries_iff,
    inducedEval_gl2DiscreteSeries, inducedEval_gl2DiscreteSeries, hJ, hJJ, mul_one, neg_neg,
    and_comm]
  simp

/-- Through the values at `1` and `J = diag(-1, 1)`, the weight space of `ℓ` in `D_n(μ)` is the
product of the weight spaces of `ℓ` and `-ℓ` in the holomorphic discrete series. -/
theorem rotationWeightSpace_gl2DiscreteSeries_eq_comap (ℓ : ℤ) :
    rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) ℓ =
      ((rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) ℓ).prod
        (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) (-ℓ))).comap
        (inducedEquivProd (gl2PosDiscreteSeries n) (GLPos.index_eq_two (Fin 2) ℝ)
          J_notMem_glPos).toLinearMap :=
  Submodule.ext fun f ↦ by
    rw [mem_rotationWeightSpace_gl2DiscreteSeries_iff, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap, inducedEquivProd_apply, Submodule.mem_prod]

/-- **The `SO(2)`-types of the discrete series of `GL(2, ℝ)`**: for `n ≥ 2` the weights of `D_n(μ)`
under the rotations are the integers `ℓ` with `|ℓ| ≥ n` and `ℓ ≡ n mod 2`, each with multiplicity
one. -/
theorem finrank_rotationWeightSpace_gl2DiscreteSeries (hn : 2 ≤ n) (ℓ : ℤ) :
    Module.finrank ℂ (rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) ℓ) =
      if (n : ℤ) ≤ |ℓ| ∧ ℓ ≡ n [ZMOD 2] then 1 else 0 := by
  classical
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries hn ℓ
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries hn (-ℓ)
  have := Module.Free.of_divisionRing ℂ
    (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) ℓ)
  have := Module.Free.of_divisionRing ℂ
    (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) (-ℓ))
  have hfin : Module.finrank ℂ
      (rotationWeightSpace ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)) ℓ) =
        Module.finrank ℂ
            (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) ℓ) +
          Module.finrank ℂ
            (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) (-ℓ)) := by
    rw [rotationWeightSpace_gl2DiscreteSeries_eq_comap,
      (LinearEquiv.ofSubmodule' _ _).finrank_eq, Submodule.finrank_prod]
  rw [hfin, finrank_rotationWeightSpace_holomorphicDiscreteSeries hn,
    finrank_rotationWeightSpace_holomorphicDiscreteSeries hn]
  -- a weight `ℓ` comes from the first component if `ℓ ≤ -n`, and from the second if `ℓ ≥ n`
  have h1 : (∃ j : ℕ, ℓ = -(n + 2 * j)) ↔ ℓ ≤ -n ∧ ℓ ≡ n [ZMOD 2] := by
    refine ⟨by rintro ⟨j, hj⟩; unfold Int.ModEq; omega, fun ⟨h, h'⟩ ↦
      ⟨((-ℓ - n) / 2).toNat, ?_⟩⟩
    unfold Int.ModEq at h'
    omega
  have h2 : (∃ j : ℕ, -ℓ = -(n + 2 * j)) ↔ n ≤ ℓ ∧ ℓ ≡ n [ZMOD 2] := by
    refine ⟨by rintro ⟨j, hj⟩; unfold Int.ModEq; omega, fun ⟨h, h'⟩ ↦
      ⟨((ℓ - n) / 2).toNat, ?_⟩⟩
    unfold Int.ModEq at h'
    omega
  simp only [h1, h2, le_abs, Int.ModEq]
  split_ifs <;> first | rfl | omega

end TauCeti
