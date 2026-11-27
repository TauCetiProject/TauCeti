/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.Algebra.Quaternion.NormForm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# A continuous section of the unitary group over the unit sphere

Let `V` be a real inner product space of dimension four with an orthogonal complex structure `J₀`
and a unitary frame `e`, `J₀ e₀ = e₁` and `J₀ e₂ = e₃`. The unitary group `U(V, J₀)`, the
orthogonal transformations commuting with `J₀`, acts transitively on the unit sphere of `V`, and
the orbit map `g ↦ g e₀` has a continuous section on the whole sphere: in the complex coordinates
`(a, b)` of a unit vector `u` (`OrthonormalBasis.complexCoords`), the matrix

`!![a, -conj b; b, conj a]`

is unitary, of determinant one, with first column `(a, b)`. The transformation acting by this
matrix in the complex coordinates of `e` is `OrthonormalBasis.sphereCentralizer e u`. It commutes
with `J₀`, which acts in these coordinates by `i`, sends `e₀` to `u`
(`OrthonormalBasis.sphereCentralizer_apply_zero`), and depends continuously on `u`
(`OrthonormalBasis.continuous_sphereCentralizer`).

This is the identification of the unit sphere `S³ ⊆ ℂ²` with `SU(2)`, read in a unitary frame.
Composed with a continuous family of unit vectors, it corrects a continuous family of unitary
frames into one whose first vector is prescribed; this reduces the unitary frames of a
rank-four bundle with a complex structure and a unit section to the circle of unitary
transformations fixing `e₀`.

## Main definitions

* `OrthonormalBasis.sphereCentralizer e u`: the element of `U(V, J₀)` acting in the complex
  coordinates of `e` by the matrix `!![a, -conj b; b, conj a]` of the coordinates `(a, b)` of `u`.

## Main results

* `OrthonormalBasis.complexCoords_sphereCentralizer_apply`: its action in complex coordinates.
* `OrthonormalBasis.sphereCentralizer_apply_zero`: it sends `e₀` to `u`.
* `OrthonormalBasis.continuous_sphereCentralizer`: it depends continuously on `u`.

## References

* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in Mathematics
  98, Springer, 1985, Chapter I (the identification of `SU(2)` with the unit quaternions and the
  unit sphere of `ℂ²`).
-/

public section

noncomputable section

open Metric

open scoped Matrix ComplexConjugate

namespace OrthonormalBasis

/-- The matrix `!![a, -conj b; b, conj a]` with first column `z = (a, b)`. -/
private def firstColumnMatrix (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0, -conj (z 1); z 1, conj (z 0)]

/-- The matrix with first column `z` is the matrix of the quaternion with first column `z`. -/
private theorem firstColumnMatrix_eq_toComplexMatrix (z : Fin 2 → ℂ) :
    firstColumnMatrix z = Quaternion.toComplexMatrix (Quaternion.ofFirstColumn z) := by
  rw [Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [firstColumnMatrix]

/-- The matrix with first column `z` is unitary when `z` is a unit vector: it is the matrix of a
unit quaternion. -/
private theorem firstColumnMatrix_mem_unitaryGroup {z : Fin 2 → ℂ}
    (hz : ‖WithLp.toLp 2 z‖ = 1) : firstColumnMatrix z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [firstColumnMatrix_eq_toComplexMatrix]
  refine Matrix.specialUnitaryGroup_le_unitaryGroup
    (Quaternion.mem_specialUnitaryGroup_toComplexMatrix
      ((Quaternion.mem_unitary_iff_normSq_eq_one _).2 ?_))
  have h2 := congrArg (· ^ 2) hz
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at h2
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_ofFirstColumn, Quaternion.imI_ofFirstColumn,
    Quaternion.imJ_ofFirstColumn, Quaternion.imK_ofFirstColumn]
  simp only [Complex.sq_norm, Complex.normSq_apply] at h2
  linear_combination h2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)

/-- The unitary matrix `firstColumnMatrix (e.complexCoords 2 u)` of a unit vector `u`, whose first
column is the vector of complex coordinates of `u`. -/
private def sphereMatrix (u : sphere (0 : V) 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨firstColumnMatrix (e.complexCoords 2 u), firstColumnMatrix_mem_unitaryGroup (by
    rw [norm_toLp_complexCoords, mem_sphere_zero_iff_norm.1 u.property])⟩

/-- The real linear equivalence of `V` acting in the complex coordinates of `e` by the unitary
matrix `sphereMatrix e u`. -/
private def sphereLinearEquiv (u : sphere (0 : V) 1) : V ≃ₗ[ℝ] V :=
  ((e.complexCoords 2).trans ((Matrix.UnitaryGroup.toLinearEquiv
    (e.sphereMatrix u)).restrictScalars ℝ)).trans (e.complexCoords 2).symm

omit [CompleteSpace V] in
private theorem complexCoords_sphereLinearEquiv_apply (u : sphere (0 : V) 1) (v : V) :
    e.complexCoords 2 (e.sphereLinearEquiv u v) =
      firstColumnMatrix (e.complexCoords 2 u) *ᵥ e.complexCoords 2 v := by
  simp only [sphereLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.restrictScalars_apply]
  exact Matrix.toLin'_apply _ _

/-- `sphereLinearEquiv` preserves norms, since unitary matrices do and the complex coordinates
of `e` are isometric. -/
private def sphereIsometry (u : sphere (0 : V) 1) : V ≃ₗᵢ[ℝ] V where
  toLinearEquiv := e.sphereLinearEquiv u
  norm_map' v := by
    have hM := (Matrix.UnitaryGroup.toLinearIsometryEquiv (e.sphereMatrix u)).norm_map
      (WithLp.toLp 2 (e.complexCoords 2 v))
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp] at hM
    rw [← norm_toLp_complexCoords (n := 2) e, complexCoords_sphereLinearEquiv_apply,
      ← norm_toLp_complexCoords (n := 2) e v]
    exact hM

omit [CompleteSpace V] in
private theorem complexCoords_sphereIsometry_apply (u : sphere (0 : V) 1) (v : V) :
    e.complexCoords 2 (e.sphereIsometry u v) =
      firstColumnMatrix (e.complexCoords 2 u) *ᵥ e.complexCoords 2 v :=
  e.complexCoords_sphereLinearEquiv_apply u v

include hJ₀ h₀ h₂ in
private theorem sphereIsometry_mem_centralizer (u : sphere (0 : V) 1) :
    Unitary.linearIsometryEquiv.symm (e.sphereIsometry u) ∈ Subgroup.centralizer {J₀} := by
  have hg (x : V) : (e.sphereIsometry u : V →L[ℝ] V) x = e.sphereIsometry u x := (rfl)
  refine Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (ContinuousLinearMap.ext fun v ↦
    (e.complexCoords 2).injective ?_))
  simp only [Submonoid.coe_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    Unitary.coe_symm_linearIsometryEquiv_apply, hg, e.complexCoords_two_unitary_apply hJ₀ h₀ h₂,
    complexCoords_sphereIsometry_apply, Matrix.mulVec_smul]

/-- **The unitary transformation sending `e₀` to a unit vector `u`.** For a unitary frame `e` of
an orthogonal complex structure `J₀` on a four-dimensional space, `J₀ e₀ = e₁` and
`J₀ e₂ = e₃`, the element of `U(V, J₀)` acting in the complex coordinates of `e` by the unitary
matrix `!![a, -conj b; b, conj a]`, where `(a, b)` are the complex coordinates of `u`
(`OrthonormalBasis.complexCoords_sphereCentralizer_apply`). It sends `e₀` to `u`
(`OrthonormalBasis.sphereCentralizer_apply_zero`) and depends continuously on `u`
(`OrthonormalBasis.continuous_sphereCentralizer`). -/
def sphereCentralizer (u : sphere (0 : V) 1) : Subgroup.centralizer {J₀} :=
  ⟨Unitary.linearIsometryEquiv.symm (e.sphereIsometry u),
    e.sphereIsometry_mem_centralizer hJ₀ h₀ h₂ u⟩

/-- In the complex coordinates of `e`, `sphereCentralizer e u` acts by the matrix
`!![a, -conj b; b, conj a]` of the complex coordinates `(a, b)` of `u`. -/
theorem complexCoords_sphereCentralizer_apply (u : sphere (0 : V) 1) (v : V) :
    e.complexCoords 2 (((e.sphereCentralizer hJ₀ h₀ h₂ u : unitary (V →L[ℝ] V)) :
        V →L[ℝ] V) v) =
      !![e.complexCoords 2 u 0, -conj (e.complexCoords 2 u 1);
        e.complexCoords 2 u 1, conj (e.complexCoords 2 u 0)] *ᵥ e.complexCoords 2 v :=
  e.complexCoords_sphereIsometry_apply u v

/-- **`sphereCentralizer e u` sends `e₀` to `u`.** -/
@[simp]
theorem sphereCentralizer_apply_zero (u : sphere (0 : V) 1) :
    ((e.sphereCentralizer hJ₀ h₀ h₂ u : unitary (V →L[ℝ] V)) : V →L[ℝ] V) (e 0) = u := by
  refine (e.complexCoords 2).injective ?_
  rw [complexCoords_sphereCentralizer_apply]
  simp only [complexCoords_two_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e.inner_eq_ite]

/-- **`sphereCentralizer e u` depends continuously on `u`**, for the operator norm. -/
@[fun_prop]
theorem continuous_sphereCentralizer : Continuous (e.sphereCentralizer hJ₀ h₀ h₂) := by
  have : FiniteDimensional ℝ V := e.toBasis.finiteDimensional_of_finite
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_clm_apply.2 fun v ↦ ?_))
  have hcc : Continuous (e.complexCoords 2) :=
    (e.complexCoords 2).toLinearMap.continuous_of_finiteDimensional
  have hcc' : Continuous (e.complexCoords 2).symm :=
    (e.complexCoords 2).symm.toLinearMap.continuous_of_finiteDimensional
  have hu : Continuous fun u : sphere (0 : V) 1 ↦ e.complexCoords 2 (u : V) :=
    hcc.comp continuous_subtypeVal
  have hM : Continuous fun u : sphere (0 : V) 1 ↦
      !![e.complexCoords 2 u 0, -conj (e.complexCoords 2 u 1);
        e.complexCoords 2 u 1, conj (e.complexCoords 2 u 0)] *ᵥ e.complexCoords 2 v := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one] <;>
      fun_prop
  refine (hcc'.comp hM).congr fun u ↦ ?_
  simp only [Function.comp_apply]
  rw [LinearEquiv.symm_apply_eq, complexCoords_sphereCentralizer_apply]

end OrthonormalBasis
