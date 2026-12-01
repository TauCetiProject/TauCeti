/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Morse.MinCriticalCount
public import TauCeti.Geometry.Manifold.Morse.Sphere.Hessian
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# The Hamiltonian flows of the heights of the two-sphere

Let `S² ⊂ ℝ³` be the unit sphere with its area form `σ_x(v, w) = x ⬝ (v × w)`
(`TauCeti.sphereAreaForm`), and for a point `v ∈ S²` and `a ∈ ℝ` let `H = a h_v` be the rescaled
height `H(y) = a ⟪y, v⟫` (`TauCeti.sphereHeight`). Its Hamiltonian vector field, for the
convention `ι_{X_H} σ = dH`, is the rotation field `x ↦ a v × x`
(`TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm`). This file integrates it: the
Hamiltonian flow of `H` turns the sphere about the axis `v` at angular speed `a`, and its time-`t`
map is the rotation of angle `a t` given by Rodrigues' formula

`φₜ(x) = x + sin (a t) (v × x) + (1 - cos (a t)) (v × (v × x))`

(`TauCeti.coe_flowOf_hamiltonianVectorField_mul_sphereHeight`). As the Hamiltonian does not
depend on time, its time-dependent flow from time `s` to time `t` is the same rotation, of angle
`a (t - s)` (`TauCeti.timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight`).

So the fixed points of `φₜ` are read off the angle. A point is fixed by `φₜ` exactly when
`cos (a t) = 1` or the point is one of the poles `±v`
(`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff`): a rotation of angle
`a t ∉ 2πℤ` fixes the two poles and nothing else
(`TauCeti.fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`), while a rotation of angle
in `2πℤ` is the identity (`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id`).

These flows test the two sides of the comparison between the fixed points of Hamiltonian
diffeomorphisms and the critical points of functions on `S²`, whose least number `c(S²)`
(`TauCeti.minCriticalCount`) is `2` (`TauCeti.minCriticalCount_sphere`).

* Every time map of an autonomous Hamiltonian flow has at least `c(M)` fixed points, since the
  critical points of the Hamiltonian are rest points
  (`minCriticalCount_le_encard_fixedPoints_timeDependentFlowOf` in
  `TauCeti.SmoothTwoForm.IsNondegenerate`).
  On `S²` the bound is attained: a rotation that is not the identity has exactly `c(S²) = 2` fixed
  points
  (`TauCeti.encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`).
* Conversely, fixed points of a time map need not be critical points of the Hamiltonian. For
  `a t ∈ 2πℤ`, `a ≠ 0`, the flow makes full turns, every point of `S²` is fixed, and only the two
  poles are critical points of `H`
  (`TauCeti.criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`).
  So a lower bound for the fixed points of a general Hamiltonian diffeomorphism is not a count of
  equilibria.

## Main results

* `TauCeti.coe_flowOf_hamiltonianVectorField_mul_sphereHeight`: the Hamiltonian flow of `a h_v`
  is the rotation about `v` of angle `a t`, by Rodrigues' formula.
* `TauCeti.timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight`: its time-dependent flow
  is the same rotation.
* `TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff`: its fixed points are the
  poles `±v`, and every point when `cos (a t) = 1`.
* `TauCeti.fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`: for `cos (a t) ≠ 1` the
  fixed points are exactly `±v`.
* `TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id`: for `cos (a t) = 1` the time-`t`
  map is the identity.
* `TauCeti.encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`: a rotation that is
  not the identity has exactly `c(S²)` fixed points.
* `TauCeti.criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`: for
  a full turn, the critical points of `a h_v` are a proper subset of the fixed points.

## References

* O. Rodrigues, *Des lois géométriques qui régissent les déplacements d'un système solide dans
  l'espace*, J. Math. Pures Appl. 5 (1840), 380–440 (the rotation formula).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Section 14.6 (the rotations of the sphere as Hamiltonian flows of the heights).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9 (fixed points of symplectic diffeomorphisms and
  critical points of functions).
-/

public section

noncomputable section

open Function Metric Module Matrix Set WithLp Real
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The inclusion of the unit sphere into `ℝ³`. -/
local notation "ι" => ((↑) : S² → ℝ³)

/-! ### Rodrigues' formula -/

section Rodrigues

variable {u x : Fin 3 → ℝ}

/-- The rotation of `x` by the angle `θ` about the unit vector `u`, by Rodrigues' formula. -/
private def rodrigues (u x : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  x + sin θ • (u ⨯₃ x) + (1 - cos θ) • (u ⨯₃ (u ⨯₃ x))

private theorem rodrigues_zero (u x : Fin 3 → ℝ) : rodrigues u x 0 = x := by
  simp [rodrigues]

/-- Crossing three times with a unit vector `u` is crossing once with `-u`. -/
private theorem cross_cross_cross (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) :
    u ⨯₃ (u ⨯₃ (u ⨯₃ x)) = -(u ⨯₃ x) := by
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, hu, zero_smul, one_smul, zero_sub]

/-- Crossing the rotated vector with the axis. -/
private theorem cross_rodrigues (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) (θ : ℝ) :
    u ⨯₃ rodrigues u x θ = cos θ • (u ⨯₃ x) + sin θ • (u ⨯₃ (u ⨯₃ x)) := by
  simp only [rodrigues, map_add, map_smul, cross_cross_cross hu]
  module

/-- The rotation about `u` at angular speed `a` solves `x' = (a u) × x`. -/
private theorem hasDerivAt_rodrigues (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) (a t : ℝ) :
    HasDerivAt (fun s ↦ rodrigues u x (a * s)) ((a • u) ⨯₃ rodrigues u x (a * t)) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h := ((hasDerivAt_const t x).add ((hθ.sin).smul_const (u ⨯₃ x))).add
    ((hθ.cos.const_sub 1).smul_const (u ⨯₃ (u ⨯₃ x)))
  convert h using 1
  · funext s
    rfl
  · rw [map_smul, LinearMap.smul_apply, cross_rodrigues hu]
    module

/-- The rotation preserves the dot product of a vector with itself. -/
private theorem rodrigues_dotProduct_self (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues u x θ ⬝ᵥ rodrigues u x θ = x ⬝ᵥ x := by
  -- Put `w = u × x`, `N = w ⬝ w`; then `x ⬝ (u × w) = -N` and `(u × w) ⬝ (u × w) = N`.
  have hxw : x ⬝ᵥ u ⨯₃ x = 0 := dot_cross_self u x
  have hww : u ⨯₃ x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = 0 := dot_cross_self u _
  have hN : u ⨯₃ x ⬝ᵥ u ⨯₃ x = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
    rw [cross_dot_cross, hu, dotProduct_comm x u]; ring
  have hxv : x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = (u ⬝ᵥ x) ^ 2 - x ⬝ᵥ x := by
    rw [cross_cross_eq_smul_sub_smul', hu, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_comm x u, smul_eq_mul, smul_eq_mul]; ring
  have hvv : u ⨯₃ (u ⨯₃ x) ⬝ᵥ u ⨯₃ (u ⨯₃ x) = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
    rw [cross_dot_cross, hu, dot_self_cross, hN]; ring
  simp only [rodrigues, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (u ⨯₃ x) x, dotProduct_comm (u ⨯₃ (u ⨯₃ x)) x,
    dotProduct_comm (u ⨯₃ (u ⨯₃ x)) (u ⨯₃ x), hxw, hww, hN, hxv, hvv]
  linear_combination (x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2) * sin_sq_add_cos_sq θ

/-- A vector is fixed by the rotation of angle `θ` about `u` exactly when `cos θ = 1` or the
vector lies on the axis. -/
private theorem rodrigues_eq_self_iff (hu : u ⬝ᵥ u = 1) (x : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues u x θ = x ↔ cos θ = 1 ∨ u ⨯₃ x = 0 := by
  have hww : u ⨯₃ x ⬝ᵥ u ⨯₃ (u ⨯₃ x) = 0 := dot_cross_self u _
  have hvv : u ⨯₃ (u ⨯₃ x) ⬝ᵥ u ⨯₃ (u ⨯₃ x) = u ⨯₃ x ⬝ᵥ u ⨯₃ x := by
    rw [cross_dot_cross, hu, dot_self_cross]; ring
  have hfix : rodrigues u x θ = x ↔
      sin θ • (u ⨯₃ x) + (1 - cos θ) • (u ⨯₃ (u ⨯₃ x)) = 0 := by
    rw [rodrigues, add_assoc, add_eq_left]
  rw [hfix]
  constructor
  · intro h
    by_cases hw : u ⨯₃ x = 0
    · exact Or.inr hw
    left
    have hN : u ⨯₃ x ⬝ᵥ u ⨯₃ x ≠ 0 := fun h0 ↦ hw (dotProduct_self_eq_zero.1 h0)
    -- Dotting the equation with `u × (u × x)` leaves `(1 - cos θ) N = 0`.
    have h2 := congrArg (fun y ↦ u ⨯₃ (u ⨯₃ x) ⬝ᵥ y) h
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      dotProduct_comm (u ⨯₃ (u ⨯₃ x)) (u ⨯₃ x), hww, hvv] at h2
    have h3 : (1 - cos θ) * (u ⨯₃ x ⬝ᵥ u ⨯₃ x) = 0 := by linarith
    linarith [(mul_eq_zero.1 h3).resolve_right hN]
  · rintro (h | h)
    · have hs : sin θ = 0 := by nlinarith [sin_sq_add_cos_sq θ]
      simp [hs, h]
    · simp [h]

/-- A unit vector is crossed to zero by the unit vector `u` exactly when it is `±u`. -/
private theorem cross_eq_zero_iff (hu : u ⬝ᵥ u = 1) (hx : x ⬝ᵥ x = 1) :
    u ⨯₃ x = 0 ↔ x = u ∨ x = -u := by
  constructor
  · intro h
    -- `0 = u × (u × x) = (u ⬝ x) u - x`, so `x = (u ⬝ x) u` with `(u ⬝ x)² = 1`.
    have hx' : x = (u ⬝ᵥ x) • u := by
      have h' := cross_cross_eq_smul_sub_smul' u u x
      rw [h, map_zero, hu, one_smul] at h'
      exact (sub_eq_zero.1 h'.symm).symm
    have hsq : (u ⬝ᵥ x) ^ 2 = 1 := by
      rw [← hx, hx', smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul]; ring
    rcases mul_self_eq_one_iff.1 (show u ⬝ᵥ x * u ⬝ᵥ x = 1 by rwa [← sq]) with h1 | h1 <;>
      rw [hx', h1]
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (neg_one_smul _ _)
  · rintro (rfl | rfl) <;> simp [cross_self]

end Rodrigues

/-! ### The flow on the sphere -/

section Sphere

/-- The dot product of a point of `S²` with itself is `1`. -/
private theorem dotProduct_ofLp_self_eq_one (x : S²) : ofLp (x : ℝ³) ⬝ᵥ ofLp (x : ℝ³) = 1 := by
  rw [EuclideanSpace.dotProduct_ofLp_self, norm_eq_of_mem_sphere x, one_pow]

/-- The rescaled height `a h_v` is the dot product with `a v`. -/
private theorem mul_sphereHeight_eq (a : ℝ) (v : S²) :
    (fun y : S² ↦ a * sphereHeight v y) = fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ (a • ofLp (v : ℝ³)) := by
  funext y
  simp [sphereHeight_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The Hamiltonian vector field of `a h_v` is a smooth vector field. -/
private theorem contMDiff_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v : S²) :
    ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (T% (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)) :=
  isSymplectic_sphereAreaForm.isNondegenerate.contMDiff_hamiltonianVectorField (by simp)
    (contMDiff_const.mul (contMDiff_sphereHeight v))

/-- The curve of rotated points `t ↦ x + sin (a t) (v × x) + (1 - cos (a t)) (v × (v × x))` in
`ℝ³`. -/
private def rotationCurve (a : ℝ) (v x : S²) (t : ℝ) : ℝ³ :=
  (x : ℝ³) + sin (a * t) • toLp 2 (ofLp (v : ℝ³) ⨯₃ ofLp (x : ℝ³)) +
    (1 - cos (a * t)) • toLp 2 (ofLp (v : ℝ³) ⨯₃ (ofLp (v : ℝ³) ⨯₃ ofLp (x : ℝ³)))

private theorem ofLp_rotationCurve (a : ℝ) (v x : S²) (t : ℝ) :
    ofLp (rotationCurve a v x t) = rodrigues (ofLp (v : ℝ³)) (ofLp (x : ℝ³)) (a * t) := by
  simp [rotationCurve, rodrigues]

private theorem rotationCurve_mem_sphere (a : ℝ) (v x : S²) (t : ℝ) :
    rotationCurve a v x t ∈ S² := by
  rw [← toLp_ofLp 2 (rotationCurve a v x t), EuclideanSpace.toLp_mem_sphere_zero_one_iff,
    ofLp_rotationCurve, rodrigues_dotProduct_self (dotProduct_ofLp_self_eq_one v),
    dotProduct_ofLp_self_eq_one x]

/-- The rotation of `x` about `v` at angular speed `a` is an integral curve of the Hamiltonian
vector field of `a h_v`. -/
private theorem isMIntegralCurve_rotationCurve (a : ℝ) (v x : S²) :
    IsMIntegralCurve (codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x))
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) := by
  intro t
  set γ := codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x)
  have hc : ContDiff ℝ 1 (rotationCurve a v x) := by
    unfold rotationCurve
    fun_prop
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t :=
    (hc.contMDiff.codRestrict_sphere (rotationCurve_mem_sphere a v x)).mdifferentiableAt
      one_ne_zero
  -- In `ℝ³` the curve solves `c' = (a v) × c`.
  have hderiv : HasDerivAt (rotationCurve a v x)
      (toLp 2 ((a • ofLp (v : ℝ³)) ⨯₃ ofLp (rotationCurve a v x t))) t := by
    have h := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_rodrigues (dotProduct_ofLp_self_eq_one v) (ofLp (x : ℝ³)) a t)
    convert h using 1
    · funext s
      simp [← ofLp_rotationCurve]
    · simp [ofLp_rotationCurve]
  have hcoe : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ³) ι (γ t) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) ι (γ t)) :=
    ((contMDiff_coe_sphere (γ t)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  -- The velocity of `γ`, read in `ℝ³`, is `(a v) × γ`.
  have hv : mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) ι (γ t) (mfderiv 𝓘(ℝ) (𝓡 2) γ t (1 : ℝ)) =
      toLp 2 ((a • ofLp (v : ℝ³)) ⨯₃ ofLp (rotationCurve a v x t)) := by
    have h1 := hcoe.comp t hγd.hasMFDerivAt
    rw [show ι ∘ γ = rotationCurve a v x from funext (val_codRestrict_apply _ _ _)] at h1
    have h := DFunLike.congr_fun (h1.mfderiv.symm.trans hderiv.hasFDerivAt.hasMFDerivAt.mfderiv)
      (1 : ℝ)
    -- `change` unfolds the `TangentSpace` synonyms to evaluate the derivative at `1`.
    change _ = (1 : ℝ) • toLp 2 ((a • ofLp (v : ℝ³)) ⨯₃ ofLp (rotationCurve a v x t)) at h
    rwa [one_smul] at h
  refine hγd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine Eq.trans ?_ (one_smul ℝ _).symm
  -- Compare the velocities after pushing them forward along the injective inclusion.
  refine injective_mvfderiv_subtypeVal_sphere (n := 2) (γ t) ?_
  rw [mvfderiv_apply_eq_mfderiv_apply]
  refine hv.trans ?_
  rw [mul_sphereHeight_eq, mvfderiv_hamiltonianVectorField_sphereAreaForm]
  -- The two sides agree up to `γ t = rotationCurve a v x t` and the `TangentSpace` synonym of
  -- `ℝ³`, which only `rfl` sees through.
  rfl

/-- **The Hamiltonian flow of a height of `S²` is a rotation.** For the area form of `S²`, the
time-`t` map of the Hamiltonian flow of `a h_v`, `h_v(y) = ⟪y, v⟫`, is the rotation of angle `a t`
about the axis `v`, given by Rodrigues' formula. -/
theorem coe_flowOf_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v x : S²) (t : ℝ) :
    ((flowOf (I := 𝓡 2)
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) t x : S²) : ℝ³) =
      x + sin (a * t) • toLp 2 (ofLp (v : ℝ³) ⨯₃ ofLp (x : ℝ³)) +
        (1 - cos (a * t)) • toLp 2 (ofLp (v : ℝ³) ⨯₃ (ofLp (v : ℝ³) ⨯₃ ofLp (x : ℝ³))) := by
  have h0 : codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x) 0 = x :=
    Subtype.ext (by simp [rotationCurve])
  conv_lhs => rw [← h0]
  rw [flowOf_eq_of_isMIntegralCurve (I := 𝓡 2)
    (contMDiff_hamiltonianVectorField_mul_sphereHeight a v)
    (isMIntegralCurve_rotationCurve a v x) t,
    val_codRestrict_apply, rotationCurve]

/-- The flow of `a h_v` is the time-independent case of its time-dependent Hamiltonian flow: the
evolution from time `s` to time `t` is the time-`(t - s)` map, the rotation of angle
`a (t - s)`. -/
theorem timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v : S²) (s t : ℝ) :
    timeDependentFlowOf (I := 𝓡 2)
        (fun _ ↦ sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) s t =
      flowOf (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) (t - s) := by
  funext x
  have h0 : codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x) 0 = x :=
    Subtype.ext (by simp [rotationCurve])
  -- The rotation through `x` is defined for all time, so the flow is defined at `(t - s, x)`.
  have hmem : (t - s, x) ∈ flowDomain
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) :=
    mem_flowDomain.2 ((isMIntegralCurve_rotationCurve a v x).maximalIntegralCurveInterval_eq_univ
      h0 ▸ mem_univ _)
  exact (timeDependentFlowOf_const_eq_flowOf_of_mem
    (contMDiff_hamiltonianVectorField_mul_sphereHeight a v) hmem).2

/-- **The fixed points of a rotation of `S²`.** A point is fixed by the time-`t` map of the
Hamiltonian flow of `a h_v` exactly when the rotation angle `a t` has cosine `1` or the point is
one of the poles `±v`. -/
theorem flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff {a t : ℝ} {v x : S²} :
    flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)
      t x = x ↔
      cos (a * t) = 1 ∨ x = v ∨ x = -v := by
  have hx : (x = v ∨ x = -v) ↔
      ofLp (x : ℝ³) = ofLp (v : ℝ³) ∨ ofLp (x : ℝ³) = -ofLp (v : ℝ³) := by
    simp only [Subtype.ext_iff, coe_neg_sphere]
    exact or_congr (WithLp.ofLp_injective 2).eq_iff.symm
      (by rw [← ofLp_neg]; exact (WithLp.ofLp_injective 2).eq_iff.symm)
  rw [hx, ← cross_eq_zero_iff (dotProduct_ofLp_self_eq_one v) (dotProduct_ofLp_self_eq_one x),
    ← rodrigues_eq_self_iff (dotProduct_ofLp_self_eq_one v), Subtype.ext_iff,
    coe_flowOf_hamiltonianVectorField_mul_sphereHeight, ← ofLp_rotationCurve,
    ← (WithLp.ofLp_injective 2).eq_iff, rotationCurve]

/-- A rotation of `S²` of angle `a t` with `cos (a t) ≠ 1` fixes exactly the poles `±v`. -/
theorem fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight {a t : ℝ} (v : S²)
    (h : cos (a * t) ≠ 1) :
    fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
      a * sphereHeight v y) t) = {v, -v} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, h, false_or, mem_insert_iff, mem_singleton_iff,
    flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff]

/-- A rotation of `S²` of angle `a t` with `cos (a t) = 1`, a whole number of turns, is the
identity. -/
theorem flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id {a t : ℝ} (v : S²)
    (h : cos (a * t) = 1) :
    flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)
      t = id :=
  funext fun _ ↦ flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff.2 (Or.inl h)

/-- **Rotations attain the critical-point bound on `S²`.** A rotation of `S²` that is not the
identity, the time-`t` map of the Hamiltonian flow of `a h_v` with `cos (a t) ≠ 1`, has exactly
`c(S²) = 2` fixed points, the least number of critical points of a smooth function on `S²`. -/
theorem encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight {a t : ℝ} (v : S²)
    (h : cos (a * t) ≠ 1) :
    (fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
      a * sphereHeight v y) t)).encard = minCriticalCount (𝓡 2) S² := by
  rw [fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight v h,
    Set.encard_pair (ne_neg_of_mem_unit_sphere ℝ v),
    minCriticalCount_sphere]

/-- **Fixed points of a time map need not be critical points.** If `a ≠ 0` and `cos (a t) = 1`,
the time-`t` map of the Hamiltonian flow of `a h_v` makes whole turns and fixes every point of
`S²`, while `a h_v` has only the two poles as critical points. -/
theorem criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight
    {a t : ℝ} (v : S²) (ha : a ≠ 0) (h : cos (a * t) = 1) :
    criticalPoints (𝓡 2) (fun y : S² ↦ a * sphereHeight v y) ⊂
      fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
        a * sphereHeight v y) t) := by
  rw [flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id v h, fixedPoints_id,
    criticalPoints_mul_sphereHeight ha v, ssubset_univ_iff]
  -- A point of the equator, at height `0`, is neither pole.
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range (sphereHeight v) := by
    rw [range_sphereHeight (n := 2) (by norm_num) v]
    norm_num
  intro hall
  have hmem : x ∈ ({v, -v} : Set S²) := hall ▸ mem_univ x
  rcases hmem with rfl | rfl
  all_goals simp at hx

end Sphere

end TauCeti
