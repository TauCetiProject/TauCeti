/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Boost
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.SphereIntegral

/-!
# The spherical functions of real hyperbolic space

For `λ ∈ ℂ` the spherical function of `ℍⁿ ⊆ Fin (n + 1) → ℝ` is the radial function

`φ_λ(x) = φ_λ^{(n/2 - 1, -1/2)}(arcosh x₀)`,

the Jacobi function of the distance `arcosh x₀` from the base point `o`
(`TauCeti.RealHyperbolic.sphericalFunction`). With `ρ = (n - 1) / 2`, it satisfies `φ_λ(o) = 1`,
`φ_{-λ} = φ_λ` and `φ_{±iρ} = 1`, and it is invariant under the stabilizer `K` of `o`.

The main result is **Harish-Chandra's integral**
(`TauCeti.RealHyperbolic.sphericalFunction_eq_average`): for `x ∈ ℍⁿ`,

`φ_λ(x) = ∫ [x, (1, b)]^{-(iλ + ρ)} dσ(b)`,

with `σ` the normalized rotation-invariant measure on the sphere `S^{n-1}` and `(1, b)` the point
of the light cone over `b`. It writes `φ_λ` as an average of plane waves of `ℍⁿ`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel, 1984, §11.1, p. 392,
  and §18.1, Example 1, pp. 611–613.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2 (5)–(7), pp. 47–48.
-/

public section

open Complex MeasureTheory Metric Module TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.RealHyperbolic

/-- The spherical function `φ_λ(x) = φ_λ^{(n/2 - 1, -1/2)}(arcosh x₀)` of `ℍⁿ`, a function of the
distance `arcosh x₀` of `x ∈ ℍⁿ` from the base point. -/
noncomputable def sphericalFunction (n : ℕ) (lam : ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  jacobiFunction ((n : ℂ) / 2 - 1) (-1 / 2) lam (Real.arcosh (x 0))

/-- The defining formula of `sphericalFunction`. -/
theorem sphericalFunction_def (n : ℕ) (lam : ℂ) (x : Fin (n + 1) → ℝ) :
    sphericalFunction n lam x =
      jacobiFunction ((n : ℂ) / 2 - 1) (-1 / 2) lam (Real.arcosh (x 0)) := by
  rw [sphericalFunction]

/-- The first Jacobi parameter `α = n / 2 - 1` of `ℍⁿ` has `α + 1 ∉ {0, -1, -2, …}` for `n ≠ 0`. -/
private theorem natCast_div_two_sub_one_add_one_ne_neg {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (n : ℂ) / 2 - 1 + 1 ≠ -k := by
  intro h
  have h' : ((n + 2 * k : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination 2 * h
  have := Nat.cast_eq_zero.mp h'
  omega

/-- The spherical functions take the value `1` at the base point. For `n = 0` the definition gives
the junk value `0`. -/
@[simp]
theorem sphericalFunction_basePoint {n : ℕ} (hn : n ≠ 0) (lam : ℂ) :
    sphericalFunction n lam (basePoint n) = 1 := by
  rw [sphericalFunction_def, basePoint_zero, Real.arcosh_zero,
    jacobiFunction_zero _ _ _ (natCast_div_two_sub_one_add_one_ne_neg hn)]

/-- `φ_{-λ} = φ_λ`. -/
@[simp]
theorem sphericalFunction_neg_spectral (n : ℕ) (lam : ℂ) (x : Fin (n + 1) → ℝ) :
    sphericalFunction n (-lam) x = sphericalFunction n lam x := by
  simp [sphericalFunction_def]

/-- `φ_{iρ} = 1` for `ρ = (n - 1) / 2`. -/
theorem sphericalFunction_I_mul_rho {n : ℕ} (hn : n ≠ 0) (x : Fin (n + 1) → ℝ) :
    sphericalFunction n (I * (((n : ℂ) - 1) / 2)) x = 1 := by
  rw [sphericalFunction_def,
    show ((n : ℂ) - 1) / 2 = (n : ℂ) / 2 - 1 + -1 / 2 + 1 by ring,
    jacobiFunction_I_mul_rho _ _ (natCast_div_two_sub_one_add_one_ne_neg hn)]

/-- `λ ↦ φ_λ(x)` is entire. -/
theorem differentiable_sphericalFunction (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Differentiable ℂ fun lam ↦ sphericalFunction n lam x := by
  simpa only [sphericalFunction_def] using differentiable_jacobiFunction _ _ _

/-- The spherical functions are invariant under the stabilizer `K` of the base point. -/
theorem sphericalFunction_smul_of_mem_rotationSubgroup {n : ℕ} {k : lorentzGroup n}
    (hk : k ∈ rotationSubgroup n) (lam : ℂ) (x : Fin (n + 1) → ℝ) :
    sphericalFunction n lam (k • x) = sphericalFunction n lam x := by
  have hk' : k • basePoint n = basePoint n := by
    rw [lorentzGroup_smul_eq_mulVec, mem_rotationSubgroup_iff.mp hk]
  have h : (k • x) 0 = x 0 := by
    simpa [hk'] using lorentz_smul k (basePoint n) x
  rw [sphericalFunction_def, h, sphericalFunction_def]

/-- On the geodesic `t ↦ a_t o` the spherical function is the Jacobi function of `t`, for every
real `t`. -/
@[simp]
theorem sphericalFunction_orbitMap_boost (n : ℕ) (lam : ℂ) (t : ℝ) :
    sphericalFunction (n + 1) lam (orbitMap (n + 1) (boost n t)) =
      jacobiFunction (((n + 1 : ℕ) : ℂ) / 2 - 1) (-1 / 2) lam t := by
  rw [sphericalFunction_def, orbitMap_boost, Fin.cons_zero, ← Real.cosh_abs,
    Real.arcosh_cosh (abs_nonneg t)]
  rcases abs_choice t with h | h <;> simp [h]

/-- The time coordinate of a point of `ℍⁿ` is at least `1`. -/
private theorem one_le_apply_zero {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    1 ≤ x 0 := by
  simpa using one_le_lorentz (basePoint_mem_hyperboloid n) hx

/-- The spherical functions are continuous on `ℍⁿ`. -/
theorem continuousOn_sphericalFunction (n : ℕ) (lam : ℂ) :
    ContinuousOn (sphericalFunction n lam) (hyperboloid n) := by
  have h : ContinuousOn (fun x : Fin (n + 1) → ℝ ↦ Real.arcosh (x 0)) (hyperboloid n) :=
    Real.continuousOn_arcosh.comp (continuous_apply 0).continuousOn
      fun x hx ↦ one_le_apply_zero hx
  rw [funext (sphericalFunction_def n lam)]
  exact (contDiff_jacobiFunction (n := 0) _ _ lam).continuous.comp_continuousOn h

/-- In dimension `n ≠ 0`, a point `x = (cosh t, sinh t η)` of `ℍⁿ` in polar coordinates, with
`t = arcosh x₀` and a unit vector `η`, pairs with `(1, b)` to `cosh t - sinh t ⟪η, b⟫`. -/
private theorem exists_lorentz_cons_one_eq {n : ℕ} (hn : n ≠ 0) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    ∃ η : EuclideanSpace ℝ (Fin n), ‖η‖ = 1 ∧ ∀ b : EuclideanSpace ℝ (Fin n),
      lorentz x (Fin.cons 1 b.ofLp) =
        Real.cosh (Real.arcosh (x 0)) - Real.sinh (Real.arcosh (x 0)) * ⟪η, b⟫ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  set t := Real.arcosh (x 0)
  have hcosh : Real.cosh t = x 0 := Real.cosh_arcosh (one_le_apply_zero hx)
  set v : EuclideanSpace ℝ (Fin n) := (coordEquiv n x).2 with hv
  have hnorm : ‖v‖ = Real.sinh t := by
    have h := (mem_hyperboloid.mp hx).1
    rw [lorentz_eq_fst_mul_fst_sub_inner, real_inner_self_eq_norm_sq, ← hv] at h
    have h0 : (coordEquiv n x).1 = x 0 := by simp
    rw [← sq_eq_sq₀ (norm_nonneg _)
      (Real.sinh_nonneg_iff.mpr (Real.arcosh_nonneg (one_le_apply_zero hx))), Real.sinh_sq, hcosh]
    rw [h0] at h
    linarith
  obtain ⟨η, hη, hvη⟩ : ∃ η : EuclideanSpace ℝ (Fin n), ‖η‖ = 1 ∧ v = Real.sinh t • η := by
    rcases eq_or_ne v 0 with h0 | h0
    · obtain ⟨η, hη⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
      exact ⟨η, hη, by rw [← hnorm, h0, norm_zero, zero_smul]⟩
    · exact ⟨‖v‖⁻¹ • v, norm_smul_inv_norm h0, by
        rw [← hnorm, smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)]⟩
  refine ⟨η, hη, fun b ↦ ?_⟩
  rw [lorentz_eq_fst_mul_fst_sub_inner, ← hv, hvη, real_inner_smul_left, hcosh]
  simp

/-- **Harish-Chandra's integral** for `ℍⁿ`: for `x ∈ ℍⁿ` and `ρ = (n - 1) / 2`,
`φ_λ(x) = ∫ [x, (1, b)]^{-(iλ + ρ)} dσ(b)`, the average over the unit sphere `S^{n-1}` of `ℝⁿ` for
its surface measure. For `n = 1` it is `cos (λ arcosh x₀)`; for `n = 0` both sides are `0`. -/
theorem sphericalFunction_eq_average (n : ℕ) (lam : ℂ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    sphericalFunction n lam x =
      ⨍ b : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (lorentz x (Fin.cons 1 (b : EuclideanSpace ℝ (Fin n)).ofLp) : ℂ) ^
          (-(I * lam + ((n : ℂ) - 1) / 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sphericalFunction_def, jacobiFunction_def, average_eq]
  obtain ⟨η, hη, h⟩ := exists_lorentz_cons_one_eq hn hx
  have hint := integral_cosh_sub_sinh_mul_inner_cpow_uniformSphereMeasure hη lam
    (Real.arcosh (x 0))
  rw [finrank_euclideanSpace_fin] at hint
  rw [sphericalFunction_def, ← hint, average_eq', uniformSphereMeasure_def]
  simp only [h]

end TauCeti.RealHyperbolic
