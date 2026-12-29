/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Additive Haar measure under linear automorphisms

`LinearEquiv.map_addHaar_eq_smul` computes the pushforward of additive Haar measure under
a linear automorphism of a finite-dimensional vector space over a locally compact second
countable field, with the module topology and its Borel measurable structure: the scaling
factor is the Haar character of the inverse determinant.
`LinearEquiv.measurePreserving_addHaar_of_distribHaarChar_det_eq_one` gives invariance when the
determinant has Haar character one, in particular when it squares to one by
`LinearEquiv.measurePreserving_addHaar_of_det_sq_eq_one`.
The theorem `LinearMap.BilinForm.measurePreserving_isometryGroup`
applies this to left-separating forms using `TauCeti.BilinForm.IsIsometry.det_sq_eq_one`.

For right multiplication by `g ∈ GLₙ(K)` on `m × n` matrices, whose determinant is `(det g) ^ m`,
the pushforward is `Matrix.GeneralLinearGroup.map_mul_right_addHaar` and the change of variables in
an integral is `Matrix.GeneralLinearGroup.integral_comp_mul_right_addHaar`.

## References

* A. Weil, *Basic Number Theory*, Chapter I, §2.
-/

public section

open Matrix MeasureTheory

variable {K V : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [SecondCountableTopology K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [TopologicalSpace V]
  [IsModuleTopology K V] [MeasurableSpace V] [BorelSpace V]

namespace LinearEquiv

/-- The pushforward of additive Haar measure under a linear automorphism of a finite-dimensional
vector space over a locally compact second countable field, with the module topology and its
Borel measurable structure, scales by the Haar character of its inverse determinant. See Weil,
*Basic Number Theory*, Chapter I, §2. -/
theorem map_addHaar_eq_smul (e : V ≃ₗ[K] V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    μ.map e = distribHaarChar K e.det⁻¹ • μ := by
  classical
  -- Pass to coordinates as in Mathlib’s real-case `Measure.map_linearMap_addHaar_eq_smul_addHaar`.
  let b := Module.finBasis K V
  let g := b.toGL e
  let c := b.equivFun.toContinuousLinearEquivOfIsModuleTopology
  borelize (Fin (Module.finrank K V) → K)
  let μc := μ.map c
  have := IsModuleTopology.isTopologicalAddGroup K V
  have : μc.IsAddHaarMeasure := c.isAddHaarMeasure_map μ
  have hg : μc.map (g • ·) = distribHaarChar K e.det⁻¹ • μc := by
    rw [μc.map_smul_eq_inv_distribHaarChar_smul g, distribHaarChar_eq_distribHaarChar_det,
      Module.Basis.det_toGL b e, map_inv]
  have hcoord : c ∘ e = (g • ·) ∘ c := by
    funext v
    simp only [Function.comp_apply, c, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
      Module.Basis.equivFun_apply, g, Module.Basis.toGL_smul_repr]
  have hmeas : Measurable e :=
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap).measurable
  -- Compare the two measures after pushing both to the same basis coordinates.
  apply MeasurableEquiv.map_measurableEquiv_injective c.toHomeomorph.toMeasurableEquiv
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
  rw [Measure.map_smul _ c.continuous.measurable.aemeasurable,
    Measure.map_map c.continuous.measurable hmeas, hcoord,
    ← Measure.map_map (measurable_const_smul g) c.continuous.measurable]
  exact hg

/-- A linear automorphism whose determinant has Haar character one preserves additive Haar
measure on a finite-dimensional vector space over a locally compact second countable field,
with the module topology and its Borel measurable structure. -/
theorem measurePreserving_addHaar_of_distribHaarChar_det_eq_one (e : V ≃ₗ[K] V) (μ : Measure V)
    [μ.IsAddHaarMeasure] (hchar : distribHaarChar K e.det = 1) : MeasurePreserving e μ μ := by
  have := IsModuleTopology.isTopologicalAddGroup K V
  refine ⟨(IsModuleTopology.continuous_of_linearMap e.toLinearMap).measurable, ?_⟩
  simp only [e.map_addHaar_eq_smul μ, map_inv, hchar, inv_one, one_smul]

/-- A linear automorphism whose determinant squares to one preserves additive Haar measure
on a finite-dimensional vector space over a locally compact second countable field, with
the module topology and its Borel measurable structure. -/
theorem measurePreserving_addHaar_of_det_sq_eq_one (e : V ≃ₗ[K] V) (μ : Measure V)
    [μ.IsAddHaarMeasure] (hdet : e.det ^ 2 = 1) : MeasurePreserving e μ μ := by
  have hchar : distribHaarChar K e.det = 1 := by
    apply (pow_eq_one_iff_of_nonneg (by positivity : 0 ≤ distribHaarChar K e.det) two_ne_zero).mp
    rw [← map_pow, hdet, map_one]
  exact measurePreserving_addHaar_of_distribHaarChar_det_eq_one e μ hchar

end LinearEquiv

namespace Matrix.GeneralLinearGroup

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Right multiplication by `g` on `m × n` matrices acts by `g` on each of the `m` rows, so its
determinant is `(det g) ^ m`. -/
private theorem det_mulRightMatrixLinearEquiv {R : Type*} [CommRing R] (g : GL n R) :
    LinearEquiv.det (mulRightMatrixLinearEquiv m R g) = det g ^ Fintype.card m := by
  let e := Matrix.ofLinearEquiv (m := m) (n := n) (α := R) R
  have h : (mulRightMatrixLinearEquiv m R g : Matrix m n R →ₗ[R] Matrix m n R) =
      e.toLinearMap ∘ₗ (LinearMap.pi fun i ↦
        Matrix.vecMulLinear (g : Matrix n n R) ∘ₗ LinearMap.proj i) ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by
      simp [e, Matrix.mul_apply_eq_vecMul, Matrix.row_def]
  refine Units.ext ?_
  rw [LinearEquiv.coe_det, h, LinearMap.det_conj, LinearMap.det_pi, Finset.prod_const,
    Finset.card_univ, ← Matrix.mulVecLin_transpose, Matrix.det_mulVecLin, Matrix.det_transpose,
    Units.val_pow_eq_pow_val, val_det_apply]

variable [MeasurableSpace (Matrix m n K)] [BorelSpace (Matrix m n K)]

/-- Right multiplication by `g ∈ GLₙ(K)` pushes an additive Haar measure on the `m × n` matrices
forward to its multiple by `|det g|⁻ᵐ`, where `|·|` is the Haar character of `K`. -/
theorem map_mul_right_addHaar (g : GL n K) (μ : Measure (Matrix m n K)) [μ.IsAddHaarMeasure] :
    μ.map (· * (g : Matrix n n K)) =
      (distribHaarChar K (det g) ^ Fintype.card m)⁻¹ • μ := by
  have h : ⇑(mulRightMatrixLinearEquiv m K g) = (· * (g : Matrix n n K)) :=
    funext (mulRightMatrixLinearEquiv_apply m K g)
  rw [← h, LinearEquiv.map_addHaar_eq_smul, det_mulRightMatrixLinearEquiv, map_inv, map_pow]

/-- **Change of variables for right multiplication**: substituting `x g` for `x` in the integral of
a function on `m × n` matrices divides it by `|det g|ᵐ`. -/
theorem integral_comp_mul_right_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : GL n K) (μ : Measure (Matrix m n K)) [μ.IsAddHaarMeasure] (f : Matrix m n K → E) :
    ∫ x, f (x * (g : Matrix n n K)) ∂μ =
      (distribHaarChar K (det g) ^ Fintype.card m)⁻¹ • ∫ x, f x ∂μ := by
  let e : Matrix m n K ≃ₜ Matrix m n K :=
    { toFun x := x * (g : Matrix n n K)
      invFun x := x * ((g⁻¹ : GL n K) : Matrix n n K)
      left_inv x := by simp [Matrix.mul_assoc]
      right_inv x := by simp [Matrix.mul_assoc]
      continuous_toFun := continuous_id.matrix_mul continuous_const
      continuous_invFun := continuous_id.matrix_mul continuous_const }
  rw [← integral_smul_nnreal_measure, ← map_mul_right_addHaar]
  exact (e.toMeasurableEquiv.measurableEmbedding.integral_map f).symm

end Matrix.GeneralLinearGroup

namespace LinearMap.BilinForm

/-- Every linear isometry of a left-separating bilinear form on a finite-dimensional vector
space over a locally compact second countable field, with the module topology and its Borel
measurable structure, preserves additive Haar measure. -/
theorem measurePreserving_isometryGroup (B : LinearMap.BilinForm K V)
    (g : LinearMap.isometryGroup B) (hB : B.SeparatingLeft) (ν : Measure V) [ν.IsAddHaarMeasure] :
    MeasurePreserving (g : V ≃ₗ[K] V) ν ν := by
  apply LinearEquiv.measurePreserving_addHaar_of_det_sq_eq_one
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one, LinearEquiv.coe_det]
  exact TauCeti.BilinForm.IsIsometry.det_sq_eq_one (Module.finBasis K V)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).mp hB))
    (mem_isometryGroup.mp g.property)

end LinearMap.BilinForm
