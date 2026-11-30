/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Density

/-!
# Checks for the Riemannian density

DifferentialGeometry roadmap §12.4. On flat `ℝⁿ` the volume density, which the Riemannian density
is at each tangent space, has value `1` on the standard basis, and on the plane it has value
`|ad - bc|` on the pair `(a, b), (c, d)`. On any Riemannian manifold the Riemannian density has
value `|det T|` on the image `T ∘ e` of an orthonormal basis `e` of a tangent space, and in
dimension two it vanishes on a dependent pair `(v, 2v)`.
-/

open Bundle Module
open scoped Manifold

namespace TauCeti.Examples.RiemannianDensity

/-- On flat `ℝⁿ` the volume density of the standard basis is `1`. -/
example {n : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)] :
    volumeDensity (EuclideanSpace ℝ (Fin n)) n (EuclideanSpace.basisFun (Fin n) ℝ) = 1 :=
  volumeDensity_apply_orthonormal _

/-- On the plane the volume density of `(a, b), (c, d)` is `|ad - bc|`. -/
example [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] (a b c d : ℝ) :
    volumeDensity (EuclideanSpace ℝ (Fin 2)) 2 ![!₂[a, b], !₂[c, d]] = |a * d - b * c| := by
  rw [Density.apply_eq_abs_det_mul _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    OrthonormalBasis.coe_toBasis, volumeDensity_apply_orthonormal, mul_one,
    Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, mul_comm b c]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian density of the image `T ∘ e` of an orthonormal basis is `|det T|`. -/
example {m : ℕ} [Fact (finrank ℝ F = m)] (x : M)
    (e : OrthonormalBasis (Fin m) ℝ (TangentSpace I x))
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    riemannianDensity I M m x (T ∘ e) = |LinearMap.det T| := by
  rw [Density.comp_apply, riemannianDensity_apply_orthonormal, mul_one]

/-- In dimension two the Riemannian density vanishes on a dependent pair `(v, 2v)`. -/
example [Fact (finrank ℝ F = 2)] (x : M) (v : TangentSpace I x) :
    riemannianDensity I M 2 x ![v, (2 : ℝ) • v] = 0 := by
  rw [riemannianDensity_apply, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
    real_inner_smul_right]
  ring_nf
  exact Real.sqrt_zero

end TauCeti.Examples.RiemannianDensity
