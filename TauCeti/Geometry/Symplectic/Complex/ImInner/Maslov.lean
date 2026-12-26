/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.NormalizedDeterminant
public import TauCeti.Analysis.Normed.Operator.Rotation.Loop
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange

/-!
# The Maslov index of a loop of unitary maps

Let `G` be a finite-dimensional complex inner product space, regarded as a real symplectic vector
space with the form `ω₀ = Im ⟪·, ·⟫_ℂ` (`TauCeti.imInnerSymplecticForm`). A real-linear map of `G`
which is complex linear and preserves `ω₀` is unitary, so a loop `g` of such maps is a loop in the
unitary group of `G`. This file computes its Maslov index
(`TauCeti.SymplecticForm.maslovIndex`) from the complex determinants of the maps: for every
continuous lift `θ` of the normalized complex determinant `t ↦ det_ℂ (g t) / |det_ℂ (g t)|`
through `Circle.exp`,

`2π μ(g) = θ 1 - θ 0`

(`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`). So the Maslov index
is the winding number of the complex determinant around the circle, the normalization of the
references: multiplication by `i` is compatible with `ω₀`, as `ω₀ (v, i v) = ‖v‖ ^ 2`, and the loop
`t ↦ e^(2πit)` on a complex line has Maslov index `1`
(`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_windingRotationLoop`).

The minus sign in the definition of the Maslov index comes from the bases it is read in. In a
symplectic basis `ω₀` has the matrix `Matrix.J = !![0, -1; 1, 0]`, and for an orthonormal basis `e`
of `G` the real basis `(i e, e)` (`OrthonormalBasis.imInnerSymplecticBasis`) is one. There
multiplication by `i` sends `i e_j` to `-e_j`, so in this basis the matrix of a complex-linear map
with complex matrix `U` is the realification of the conjugate matrix `Ū`, not of `U`. On realified
unitary matrices the Maslov index of matrices is the winding number of the complex determinant
(`TauCeti.GLSymplectic.maslovIndex_map_ofUnitary`), and the determinant of `Ū` is the complex
conjugate of that of `U`, which winds the other way around the circle.

This is the form in which the Maslov index enters the change of trivialization along a capped
periodic orbit: trivializations over two caps that are unitary for a compatible almost complex
structure differ along the orbit by a loop of unitary maps, and the winding number of its
determinant is a clutching number, the first Chern number of the sphere glued from the two caps.

## Main results

* `TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`: the Maslov index of a
  loop of complex-linear maps preserving `Im ⟪·, ·⟫_ℂ` is the winding number of their
  complex determinants.
* `TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_windingRotationLoop`: the
  normalization, that the loop `t ↦ e^(2πikt)` has Maslov index `k * dim_ℂ G`.
* `TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_eq_degree`: the Maslov index of a
  loop of unitary matrices acting on `ℂⁿ` is the degree of its determinant loop.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Theorem 2.2.12 (the normalization of the Maslov index of loops of symplectic matrices on the
  unitary group).
-/

public section

noncomputable section

open Module Matrix
open scoped InnerProductSpace unitInterval

namespace TauCeti.SymplecticForm

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-! ### The Maslov index of a loop of unitary maps -/

/-- On a complex-linear map preserving `Im ⟪·, ·⟫_ℂ`, read in the symplectic basis `(i e, e)`, the
map `ρ` of the Maslov index of matrices is the inverse of the normalized complex determinant. -/
private theorem maslovPhase_toGLSymplectic_imInnerSymplecticBasis {m : ℕ}
    (e : OrthonormalBasis (Fin m) ℂ G) (k : G ≃L[ℂ] G)
    (hk : ∀ u v, imInnerSymplecticForm G
      (((k.toLinearEquiv : G →ₗ[ℂ] G).restrictScalars ℝ) u)
      (((k.toLinearEquiv : G →ₗ[ℂ] G).restrictScalars ℝ) v) = imInnerSymplecticForm G u v) :
    GLSymplectic.maslovPhase ((imInnerSymplecticForm G).toGLSymplectic
      e.toMatrix_imInnerSymplecticForm ((k.toLinearEquiv : G →ₗ[ℂ] G).restrictScalars ℝ) hk) =
      k.normalizedDet⁻¹ := by
  set U := LinearMap.toMatrix e.toBasis e.toBasis (k.toLinearEquiv : G →ₗ[ℂ] G)
  -- The conjugate matrix `Ū` is unitary, since its realification is symplectic.
  have hV : U.map (starRingEnd ℂ) ∈ unitaryGroup (Fin m) ℂ := by
    rw [← realify_mem_symplecticGroup_iff, ← e.toMatrix_imInnerSymplecticBasis_restrictScalars]
    exact (imInnerSymplecticForm G).toMatrix_mem_symplecticGroup
      e.toMatrix_imInnerSymplecticForm hk
  have hA : (imInnerSymplecticForm G).toGLSymplectic e.toMatrix_imInnerSymplecticForm
      ((k.toLinearEquiv : G →ₗ[ℂ] G).restrictScalars ℝ) hk = GLSymplectic.ofUnitary ⟨_, hV⟩ :=
    Subtype.ext (Units.ext (by
      rw [coe_toGLSymplectic, GLSymplectic.coe_ofUnitary,
        e.toMatrix_imInnerSymplecticBasis_restrictScalars]))
  -- The determinant of `Ū` is the conjugate of `det U = det_ℂ k`, a point of the circle.
  have hdet : (U.map (starRingEnd ℂ)).det =
      starRingEnd ℂ (LinearMap.det (k.toLinearEquiv : G →ₗ[ℂ] G)) := by
    rw [← LinearMap.det_toMatrix e.toBasis, RingHom.map_det, RingHom.mapMatrix_apply]
  have hnorm : ‖LinearMap.det (k.toLinearEquiv : G →ₗ[ℂ] G)‖ = 1 := by
    have h := Circle.norm_coe (Matrix.UnitaryGroup.detCircle (⟨_, hV⟩ : unitaryGroup (Fin m) ℂ))
    rwa [Matrix.UnitaryGroup.coe_detCircle, hdet, Complex.norm_conj] at h
  rw [hA, GLSymplectic.maslovPhase_ofUnitary]
  refine Circle.ext ?_
  rw [Matrix.UnitaryGroup.coe_detCircle, Circle.coe_inv_eq_conj,
    ContinuousLinearEquiv.coe_normalizedDet, hnorm, Complex.ofReal_one, div_one]
  exact hdet

/-- **The Maslov index of a loop of unitary maps.** Let `G` be a finite-dimensional complex inner
product space with the symplectic form `Im ⟪·, ·⟫_ℂ`, and `g` a loop of real-linear maps of `G`
preserving it which are complex linear, `g t = k t` for complex-linear automorphisms `k t`. Then
for every continuous lift `θ` of the normalized complex determinant
`t ↦ det_ℂ (k t) / |det_ℂ (k t)|` through `Circle.exp`, `2π` times the Maslov index of `g` is
`θ 1 - θ 0`: the Maslov index is the winding number of the complex determinant. -/
theorem maslovIndex_imInnerSymplecticForm_mul_two_pi_eq [FiniteDimensional ℂ G] {A : G →L[ℝ] G}
    (g : Path A A)
    (hg : ∀ t u v, imInnerSymplecticForm G (g t u) (g t v) = imInnerSymplecticForm G u v)
    {k : I → G ≃L[ℂ] G} (hgk : ∀ t v, g t v = k t v) {θ : I → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    ((imInnerSymplecticForm G).maslovIndex g hg : ℝ) * (2 * Real.pi) = θ 1 - θ 0 := by
  set e := stdOrthonormalBasis ℂ G
  have hb := e.toMatrix_imInnerSymplecticForm
  have hgk' (t : I) : (g t : G →ₗ[ℝ] G) = (((k t).toLinearEquiv : G →ₗ[ℂ] G).restrictScalars ℝ) :=
    LinearMap.ext (hgk t)
  -- In the basis `(i e, e)` the map `ρ` along the loop is the inverse of the determinant, which
  -- `-θ` lifts.
  have hlift (t : I) : Circle.exp (-θ t) =
      ((imInnerSymplecticForm G).matrixPath hb g hg).map GLSymplectic.continuous_maslovPhase t := by
    rw [Path.map_coe, Function.comp_apply, matrixPath_apply,
      (imInnerSymplecticForm G).toGLSymplectic_congr hb (hgk' t) _ fun u v ↦ hgk' t ▸ hg t u v,
      maslovPhase_toGLSymplectic_imInnerSymplecticBasis, Circle.exp_neg, hθk]
  rw [(imInnerSymplecticForm G).maslovIndex_eq hb, GLSymplectic.maslovIndex_def,
    Int.cast_neg, neg_mul, ← Circle.sub_eq_degree_mul _ hθ.neg hlift, Pi.neg_apply, Pi.neg_apply]
  ring

/-- **Normalization.** On a finite-dimensional complex inner product space `G` with the symplectic
form `Im ⟪·, ·⟫_ℂ`, the loop of rotations `t ↦ e^(2πikt)` of winding number `k`
(`TauCeti.windingRotationLoop`) has Maslov index `k * dim_ℂ G`. In particular the full
counter-clockwise turn `t ↦ e^(2πit)` of a complex line has Maslov index `1`. -/
theorem maslovIndex_imInnerSymplecticForm_windingRotationLoop [FiniteDimensional ℂ G]
    {A : G →L[ℝ] G} (g : Path A A)
    (hg : ∀ t u v, imInnerSymplecticForm G (g t u) (g t v) = imInnerSymplecticForm G u v) (k : ℤ)
    (hgk : ∀ t, g t = windingRotationLoop G k t) :
    (imInnerSymplecticForm G).maslovIndex g hg = k * finrank ℂ G := by
  -- The determinant of multiplication by `e^(2πikt)` is `e^(2πikt dim G)`.
  have h := maslovIndex_imInnerSymplecticForm_mul_two_pi_eq g hg
    (k := fun t ↦ ContinuousLinearEquiv.smulLeft (Circle.exp (t * (k * (2 * Real.pi)))))
    (θ := fun t ↦ finrank ℂ G * (t * (k * (2 * Real.pi))))
    (fun t v ↦ by simp [hgk, Circle.smul_def, mul_assoc]) (by fun_prop) fun t ↦ by
      rw [ContinuousLinearEquiv.normalizedDet_eq_pow_finrank_of_apply_eq_smul
        (z := Circle.exp (t * (k * (2 * Real.pi)))) fun v ↦ by simp [Circle.smul_def],
        ← Circle.exp_natCast_mul]
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Set.Icc.coe_one, Set.Icc.coe_zero] at h
  have hμ : ((imInnerSymplecticForm G).maslovIndex g hg : ℝ) = k * finrank ℂ G :=
    mul_right_cancel₀ h2π (by linear_combination h)
  exact_mod_cast hμ

/-- **The Maslov index of a loop of unitary matrices.** A loop `g` of real-linear maps of `ℂⁿ`
preserving `Im ⟪·, ·⟫_ℂ` which acts by a loop `W` of unitary matrices, `g t v = W t v`, has Maslov
index the winding number (`Circle.degree`) of the loop `t ↦ det (W t)` in the circle. This
is the degree form of
`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`. -/
theorem maslovIndex_imInnerSymplecticForm_eq_degree {n : Type*} [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n} (g : Path A A)
    (hg : ∀ t u v, imInnerSymplecticForm _ (g t u) (g t v) = imInnerSymplecticForm _ u v)
    {U : unitaryGroup n ℂ} {W : Path U U}
    (hgW : ∀ t v, g t v = WithLp.toLp 2 ((W t : Matrix n n ℂ) *ᵥ WithLp.ofLp v)) :
    (imInnerSymplecticForm _).maslovIndex g hg =
      Circle.degree (W.map UnitaryGroup.continuous_detCircle) := by
  -- The normalized determinant of `W t`, acting on `ℂⁿ`, is `det (W t)`.
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (W.map UnitaryGroup.continuous_detCircle)
  have h := maslovIndex_imInnerSymplecticForm_mul_two_pi_eq g hg
    (k := fun t ↦ (UnitaryGroup.toLinearIsometryEquiv (W t)).toContinuousLinearEquiv)
    (fun t v ↦ by rw [hgW]; simp) θ.continuous fun t ↦ ?_
  · have hd := Circle.sub_eq_degree_mul _ θ.continuous hθ
    have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : ((imInnerSymplecticForm (EuclideanSpace ℂ n)).maslovIndex g hg : ℝ) =
        (Circle.degree (W.map UnitaryGroup.continuous_detCircle) : ℝ) :=
      mul_right_cancel₀ h2π (by linarith)
    exact_mod_cast this
  · refine Circle.ext ?_
    rw [hθ, ContinuousLinearEquiv.coe_normalizedDet]
    -- The underlying complex-linear map of `W t` is that of the linear isometry.
    have hlin : ((UnitaryGroup.toLinearIsometryEquiv (W t)).toContinuousLinearEquiv.toLinearEquiv :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) =
        (UnitaryGroup.toLinearIsometryEquiv (W t)).toLinearIsometry.toLinearMap :=
      LinearMap.ext fun v ↦ by simp
    rw [hlin, UnitaryGroup.det_toLinearIsometryEquiv, ← UnitaryGroup.coe_detCircle, Circle.norm_coe,
      Complex.ofReal_one, div_one, Path.map_coe, Function.comp_apply]

end TauCeti.SymplecticForm
