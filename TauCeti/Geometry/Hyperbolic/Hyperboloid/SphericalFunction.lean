/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Boost
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.SphereIntegral

/-!
# The spherical functions of real hyperbolic space

For `λ ∈ ℂ` the spherical function of `ℍⁿ ⊆ Fin (n + 1) → ℝ` is the radial function

`φ_λ(x) = φ_λ^{(n/2 - 1, -1/2)}(arcosh x₀)`,

the Jacobi function of the distance `arcosh x₀` from the base point `o`
(`TauCeti.RealHyperbolic.sphericalFunction`). It satisfies `φ_{-λ} = φ_λ` and is invariant under
the stabilizer `K` of `o`. For `n ≠ 0` and `ρ = (n - 1) / 2` it is normalized by `φ_λ(o) = 1`, and
`φ_{±iρ} = 1`. For `n = 0`, where `ℍ⁰ = {o}`, the definition gives the junk value `φ_λ = 0`.

The main result is **Harish-Chandra's integral**
(`TauCeti.RealHyperbolic.sphericalFunction_eq_average`): for `x ∈ ℍⁿ`,

`φ_λ(x) = ∫ [x, (1, b)]^{-(iλ + ρ)} dσ(b)`,

with `(1, b)` the point of the light cone over `b` and, for `n ≠ 0`, `σ` the normalized
rotation-invariant measure on the sphere `S^{n-1}`. It writes `φ_λ` as an average of plane waves of
`ℍⁿ`. For `n = 0` the sphere is empty and both sides are `0`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel, 1984, §11.1, p. 392,
  and §18.1, Example 1, pp. 611–613.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2 (5)–(7), pp. 47–48.

The definition and the statements of the normalization and of Harish-Chandra's integral are adapted
from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVK/RankOne/Spherical.lean`. There the integral is stated for `n ≥ 2` and left unproved; its
proof here is new.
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
  rw [sub_add_cancel]
  exact ne_neg_natCast_of_re_pos (by simpa using Nat.pos_of_ne_zero hn) k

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

/-- `φ_{iρ} = 1` for `n ≠ 0` and `ρ = (n - 1) / 2`. -/
@[simp]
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
@[simp]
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
  rw [sphericalFunction_def, ← hyperbolicDist_basePoint_left,
    hyperbolicDist_basePoint_orbitMap_boost]
  rcases abs_choice t with h | h <;> simp [h]

/-- The spherical functions are continuous on `ℍⁿ`. -/
theorem continuousOn_sphericalFunction (n : ℕ) (lam : ℂ) :
    ContinuousOn (sphericalFunction n lam) (hyperboloid n) := by
  have h : ContinuousOn (fun x : Fin (n + 1) → ℝ ↦ Real.arcosh (x 0)) (hyperboloid n) :=
    Real.continuousOn_arcosh.comp (continuous_apply 0).continuousOn
      fun x hx ↦ one_le_apply_zero hx
  rw [funext (sphericalFunction_def n lam)]
  exact (contDiff_jacobiFunction (n := 0) _ _ lam).continuous.comp_continuousOn h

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
  obtain ⟨u, hu⟩ := exists_eq_cons_cosh_arcosh_sinh_arcosh_smul hn hx
  have h (b : EuclideanSpace ℝ (Fin n)) : lorentz x (Fin.cons 1 b.ofLp) =
      Real.cosh (Real.arcosh (x 0)) - Real.sinh (Real.arcosh (x 0)) *
        ⟪(u : EuclideanSpace ℝ (Fin n)), b⟫ := by
    conv_lhs => rw [hu, lorentz_cons_cons, real_inner_smul_left, mul_one]
  have hint := integral_cosh_sub_sinh_mul_inner_cpow_uniformSphereMeasure (norm_eq_of_mem_sphere u)
    lam (Real.arcosh (x 0))
  rw [finrank_euclideanSpace_fin] at hint
  rw [sphericalFunction_def, ← hint, average_eq', uniformSphereMeasure_def]
  simp only [h]

end TauCeti.RealHyperbolic
