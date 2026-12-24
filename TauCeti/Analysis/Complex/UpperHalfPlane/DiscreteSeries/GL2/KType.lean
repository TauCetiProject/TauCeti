/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced.IndexTwo
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# The `SO(2)`-types of the discrete series of `GL(2, ℝ)`

Let `D_n(μ)` be the representation `TauCeti.gl2DiscreteSeries n μ` of `GL(2, ℝ)`, `n ≥ 2`, and let
`r_θ = !![cos θ, sin θ; -sin θ, cos θ]`. This file proves that the weights of `D_n(μ)` under the
rotations, that is, the integers `ℓ` for which `r_θ` has a common eigenvector with eigenvalues
`e^{iℓθ}`, are the integers with `|ℓ| ≥ n` and `ℓ ≡ n mod 2`, each of multiplicity one
(`TauCeti.finite_rotationWeightSpace_gl2DiscreteSeries` and
`TauCeti.finrank_rotationWeightSpace_gl2DiscreteSeries`). As in every representation of `GL(2, ℝ)`,
the reflection `J = diag(-1, 1)` exchanges the weight spaces of `ℓ` and `-ℓ`
(`ContRepresentation.apply_J_mem_rotationWeightSpace_iff`).

A vector of `D_n(μ)` is given by its values at `1` and at `J` in the function model of the induced
representation, two arbitrary elements of `A²_n`. Since `J⁻¹ r_θ J = r_{-θ}`, a vector of weight `ℓ`
is a pair of a vector of weight `ℓ` and a vector of weight `-ℓ` of the holomorphic discrete series
(`TauCeti.mem_rotationWeightSpace_gl2DiscreteSeries_iff`), whose weights are `-(n + 2 j)`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 399–400 (the representations
  `D_n(μ)`, there written `D_l ⊗ |det| ^ t` with `l = n - 1` and `t = μ / 2`).
-/

public noncomputable section

open Matrix ContRepresentation
open Matrix.SpecialLinearGroup (rotation mapGL toGLPos)
open UpperHalfPlane (J J_notMem_glPos)
open TauCeti.UpperHalfPlane (inv_J_mul_rotation_mul_J)
open scoped MatrixGroups

namespace TauCeti

variable {n : ℕ} {μ : ℂ}

/-- The value at `1` of `D_n(μ)(r_θ) f`. -/
theorem inducedEval_one_gl2DiscreteSeries_rotation (θ : ℝ) (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) 1 (gl2DiscreteSeries n μ (mapGL ℝ (rotation θ)) f) =
      holomorphicDiscreteSeries n (rotation θ) (inducedEval (gl2PosDiscreteSeries n) 1 f) := by
  rw [gl2DiscreteSeries_mapGL, inducedEval_one_induced, gl2PosDiscreteSeries_toGLPos]

/-- The value at `J = diag(-1, 1)` of `D_n(μ)(r_θ) f`. -/
theorem inducedEval_J_gl2DiscreteSeries_rotation (θ : ℝ) (f : gl2DiscreteSeriesSpace n) :
    inducedEval (gl2PosDiscreteSeries n) J (gl2DiscreteSeries n μ (mapGL ℝ (rotation θ)) f) =
      holomorphicDiscreteSeries n (rotation (-θ)) (inducedEval (gl2PosDiscreteSeries n) J f) := by
  have h : UpperHalfPlane.J⁻¹ * ((toGLPos (rotation θ) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) *
      UpperHalfPlane.J = (toGLPos (rotation (-θ)) : GL(2, ℝ)⁺) := by
    simpa only [SpecialLinearGroup.coe_toGLPos] using inv_J_mul_rotation_mul_J θ
  rw [gl2DiscreteSeries_mapGL, inducedEval_induced_of_conj_eq _ h, gl2PosDiscreteSeries_toGLPos]

/-- A vector of `D_n(μ)` has weight `ℓ` exactly when its values at `1` and `J = diag(-1, 1)` have
weights `ℓ` and `-ℓ` in the holomorphic discrete series. -/
theorem mem_rotationWeightSpace_gl2DiscreteSeries_iff {ℓ : ℤ} {f : gl2DiscreteSeriesSpace n} :
    f ∈ ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ ↔
      inducedEval (gl2PosDiscreteSeries n) 1 f ∈
          (holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace ℓ ∧
        inducedEval (gl2PosDiscreteSeries n) J f ∈
          (holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-ℓ) := by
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

/-- Through the values at `1` and `J = diag(-1, 1)`, the weight space of `ℓ` in `D_n(μ)` is the
product of the weight spaces of `ℓ` and `-ℓ` in the holomorphic discrete series. -/
theorem rotationWeightSpace_gl2DiscreteSeries_eq_comap (ℓ : ℤ) :
    ((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ =
      (((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace ℓ).prod
        ((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-ℓ))).comap
        (inducedEquivProd (gl2PosDiscreteSeries n) (GLPos.index_eq_two (Fin 2) ℝ)
          J_notMem_glPos).toLinearMap :=
  Submodule.ext fun f ↦ by
    rw [mem_rotationWeightSpace_gl2DiscreteSeries_iff, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap, inducedEquivProd_apply, Submodule.mem_prod]

/-- The weight spaces of `D_n(μ)` under the rotations are finite-dimensional. -/
theorem finite_rotationWeightSpace_gl2DiscreteSeries (ℓ : ℤ) :
    Module.Finite ℂ (((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ) := by
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries (n := n) ℓ
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries (n := n) (-ℓ)
  rw [rotationWeightSpace_gl2DiscreteSeries_eq_comap]
  have : Module.Finite ℂ
      (((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace ℓ).prod
        ((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-ℓ))) :=
    .equiv (Submodule.prodEquiv _ _).symm
  exact .equiv (LinearEquiv.ofSubmodule' _ _).symm

open scoped Classical in
/-- **The `SO(2)`-types of the discrete series of `GL(2, ℝ)`**: for `n ≥ 2` the weight space of `ℓ`
in `D_n(μ)` under the rotations has dimension one if `|ℓ| ≥ n` and `ℓ ≡ n mod 2`, and dimension zero
otherwise. In the second case it is zero, since it is finite-dimensional by
`TauCeti.finite_rotationWeightSpace_gl2DiscreteSeries`. -/
theorem finrank_rotationWeightSpace_gl2DiscreteSeries (hn : 2 ≤ n) (ℓ : ℤ) :
    Module.finrank ℂ (((gl2DiscreteSeries n μ).restrict (mapGL ℝ)).rotationWeightSpace ℓ) =
      if ℓ ∈ discreteSeriesWeights n then 1 else 0 := by
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries (n := n) ℓ
  have := finite_rotationWeightSpace_holomorphicDiscreteSeries (n := n) (-ℓ)
  have := Module.Free.of_divisionRing ℂ
    ((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace ℓ)
  have := Module.Free.of_divisionRing ℂ
    ((holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-ℓ))
  rw [rotationWeightSpace_gl2DiscreteSeries_eq_comap, (LinearEquiv.ofSubmodule' _ _).finrank_eq,
    Submodule.finrank_prod, finrank_rotationWeightSpace_holomorphicDiscreteSeries hn,
    finrank_rotationWeightSpace_holomorphicDiscreteSeries hn]
  -- the first component contributes the negative ray of weights, the second the positive ray
  simp only [← mem_negativeDiscreteSeriesWeights_iff_exists,
    neg_mem_negativeDiscreteSeriesWeights_iff, discreteSeriesWeights_eq_union, Set.mem_union]
  have hdisj : ¬(ℓ ∈ negativeDiscreteSeriesWeights n ∧ ℓ ∈ positiveDiscreteSeriesWeights n) := by
    simp only [mem_negativeDiscreteSeriesWeights, mem_positiveDiscreteSeriesWeights]
    omega
  split_ifs <;> first | rfl | (exfalso; tauto)

end TauCeti
