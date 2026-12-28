/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The `L²` pairing of spherical harmonics

Let `σ` be the uniform probability measure on the unit sphere of `EuclideanSpace ℝ ι`
(`TauCeti.Probability.uniformSphereMeasure`). On the harmonic homogeneous polynomials `H_d` of
degree `d`, the bilinear form `B(p, q) = ∫ p q dσ` is the inner product of `L²(σ)` pulled back
along the restriction of polynomials to the sphere followed by the inclusion of continuous
functions into `L²(σ)`.

## Main definitions

* `TauCeti.sphereForm ι d`: the bilinear form `B(p, q) = ∫ p q dσ` on `H_d`.

## Main results

* `TauCeti.sphereForm_apply`: the integral formula for `B`.
* `TauCeti.sphereForm_isSymm`, `TauCeti.sphereForm_self_nonneg`: `B` is symmetric and positive
  semidefinite, and for nonempty `ι` positive definite (`TauCeti.sphereForm_self_pos_iff`).
* `TauCeti.sphereForm_self_eq_zero_iff`, `TauCeti.sphereForm_nondegenerate`: for nonempty `ι`,
  `B` is anisotropic, hence nondegenerate: a harmonic homogeneous polynomial vanishing on the
  sphere is zero, and the uniform law charges every open set.
* `TauCeti.sphereForm_harmonicRep`: `B` is invariant under the orthogonal group acting on `H_d`
  by `MvPolynomial.harmonicRep`, since rotations preserve the uniform law.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The `L²` pairing `B(p, q) = ∫ p q dσ` of the uniform law `σ` on the unit sphere, on the
harmonic homogeneous polynomials of degree `d`: the inner product of `L²(σ)` pulled back along
restriction to the sphere. -/
def sphereForm (ι : Type*) [Fintype ι] (d : ℕ) :
    LinearMap.BilinForm ℝ (harmonicSubmodule ι ℝ d) :=
  (innerₗ (Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ ι)))).compl₁₂
    ((ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ ι)) ℝ).toLinearMap ∘ₗ
      harmonicSphereRestriction ι d)
    ((ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ ι)) ℝ).toLinearMap ∘ₗ
      harmonicSphereRestriction ι d)

/-- The pairing `sphereForm` is the inner product in `L²(σ)` of the restrictions to the
sphere. -/
theorem sphereForm_eq_inner (p q : harmonicSubmodule ι ℝ d) :
    sphereForm ι d p q =
      ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ ι)) ℝ
          (harmonicSphereRestriction ι d p),
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ ι)) ℝ
          (harmonicSphereRestriction ι d q)⟫ :=
  (rfl)

/-- The integral formula `B(p, q) = ∫ p q dσ` for `sphereForm`. -/
theorem sphereForm_apply (p q : harmonicSubmodule ι ℝ d) :
    sphereForm ι d p q = ∫ x, sphereEval (p : MvPolynomial ι ℝ) x *
      sphereEval (q : MvPolynomial ι ℝ) x ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rw [sphereForm_eq_inner, ContinuousMap.inner_toLp]
  simp only [harmonicSphereRestriction_coe, conj_trivial, mul_comm]

/-- The pairing `∫ p q dσ` is symmetric. -/
theorem sphereForm_comm (p q : harmonicSubmodule ι ℝ d) :
    sphereForm ι d p q = sphereForm ι d q p := by
  rw [sphereForm_eq_inner, sphereForm_eq_inner, real_inner_comm]

/-- The pairing `∫ p q dσ` is a symmetric bilinear form. -/
theorem sphereForm_isSymm : (sphereForm ι d).IsSymm :=
  ⟨sphereForm_comm⟩

/-- The pairing `∫ p q dσ` is positive semidefinite: `0 ≤ ∫ p² dσ`. -/
theorem sphereForm_self_nonneg (p : harmonicSubmodule ι ℝ d) : 0 ≤ sphereForm ι d p p := by
  rw [sphereForm_eq_inner]
  exact real_inner_self_nonneg

/-- The pairing `∫ p q dσ` is anisotropic on `H_d`: `∫ p² dσ = 0` only for `p = 0`. -/
theorem sphereForm_self_eq_zero_iff [Nonempty ι] {p : harmonicSubmodule ι ℝ d} :
    sphereForm ι d p p = 0 ↔ p = 0 := by
  rw [sphereForm_eq_inner, inner_self_eq_zero]
  -- restriction to the sphere and the inclusion of continuous functions into `L²` are injective
  exact ((ContinuousMap.toLp_injective _).comp
    (harmonicSphereRestriction_injective (R := ℝ) d)).eq_iff' (by simp)

/-- The pairing `∫ p q dσ` is positive definite on `H_d`: `0 < ∫ p² dσ` exactly for `p ≠ 0`. -/
theorem sphereForm_self_pos_iff [Nonempty ι] {p : harmonicSubmodule ι ℝ d} :
    0 < sphereForm ι d p p ↔ p ≠ 0 := by
  rw [(sphereForm_self_nonneg p).lt_iff_ne', Ne, Ne, sphereForm_self_eq_zero_iff]

/-- The pairing `∫ p q dσ` is nondegenerate on `H_d`. -/
theorem sphereForm_nondegenerate [Nonempty ι] : (sphereForm ι d).Nondegenerate :=
  (sphereForm ι d).nondegenerate_of_anisotropic
    ((sphereForm ι d).anisotropic_toQuadraticMap_iff.2 fun _ ↦ sphereForm_self_eq_zero_iff.1)

/-- The pairing `∫ p q dσ` is invariant under the orthogonal group acting on `H_d` by
`MvPolynomial.harmonicRep`: `B(g • p, g • q) = B(p, q)`. -/
@[simp]
theorem sphereForm_harmonicRep [DecidableEq ι] (g : Matrix.orthogonalGroup ι ℝ)
    (p q : harmonicSubmodule ι ℝ d) :
    sphereForm ι d (harmonicRep ι ℝ d g p) (harmonicRep ι ℝ d g q) = sphereForm ι d p q := by
  set e := Matrix.UnitaryGroup.toLinearIsometryEquiv g⁻¹
  simp only [sphereForm_apply, ← harmonicSphereRestriction_coe,
    harmonicSphereRestriction_harmonicRep_apply]
  simp only [harmonicSphereRestriction_coe, sphereEval_apply, Algebra.algebraMap_self,
    RingHom.id_apply, LinearIsometryEquiv.coe_smul_unitSphere]
  -- the rotation `e` preserves the uniform law on the sphere
  exact e.integral_comp_uniformSphereMeasure fun y ↦
    eval (fun i ↦ y i) (p : MvPolynomial ι ℝ) * eval (fun i ↦ y i) (q : MvPolynomial ι ℝ)

/-- For nonempty `ι`, the degree-`d` harmonic polynomials admit a family of size
`dim H_d` orthonormal for the uniform probability measure on the sphere. -/
theorem exists_orthonormal_sphereEval (ι : Type*) [Fintype ι] [Nonempty ι] (d : ℕ) :
    ∃ Y : Fin (Module.finrank ℝ (harmonicSubmodule ι ℝ d)) → harmonicSubmodule ι ℝ d,
      ∀ i j, ∫ x, sphereEval (Y i : MvPolynomial ι ℝ) x * sphereEval (Y j : MvPolynomial ι ℝ) x
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (sphereForm_isSymm (ι := ι) (d := d)))
  have hpos (i) : 0 < sphereForm ι d (v i) (v i) := sphereForm_self_pos_iff.mpr (v.ne_zero i)
  refine ⟨fun i ↦ (√(sphereForm ι d (v i) (v i)))⁻¹ • v i, fun i j ↦ ?_⟩
  rw [← sphereForm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  · rw [hv h, mul_zero, mul_zero]

end TauCeti
