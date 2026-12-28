/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Chart
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic
import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple

/-!
# The a priori bound for Floer trajectories of Hamiltonians quadratic at infinity

Let `ω` be a symplectic form on a finite-dimensional real inner product space `V`. On a noncompact
space the moduli spaces of Floer trajectories are compact only if the trajectories between given
orbits stay in a fixed compact set. This file proves this for the Hamiltonians that are quadratic
outside a ball, `H_z(x) = a(z) ‖x‖² + b(z)` for `‖x‖ > R`, and the almost complex structures that
are of contact type there, `⟪x, J_z(x) v⟫ = -ω(x, v)`: a solution of the Floer equation whose loops
converge to loops in the ball of radius `R` has all its values in that ball. The slope `a` may
depend on both coordinates of the cylinder, provided it does not decrease along `s`, so the bound
holds for Floer trajectories and for the solutions of continuation equations with nondecreasing
slope.

## The argument

Let `ρ(x) = ‖x‖² / 4` and let `λ_x(v) = ω(x, v) / 2` be the radial primitive of `ω`. Outside the
ball, the condition on `J` says `dρ ∘ J = -λ`, the Hamiltonian vector field of `H_z` is `4 a(z) X`
for the Hamiltonian vector field `X` of `ρ`, and `λ(X) = -ρ`. These are the hypotheses of the
maximum principle for the Floer equation,
`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`: where `u` is
outside the ball, `Δ(ρ ∘ u) = ω(∂ₛu, J ∂ₛu) + 4 ∂ₛa ρ(u) ≥ 0`. The ends of the trajectory need not
enter the ball of radius `R` in finite time, but they enter every larger ball, and the bound is
applied to each of these.

If the slope is a constant `a` that is not an integer multiple of `π`, the one-periodic orbits also
lie in the ball: the norm is constant along an orbit outside the ball, so an orbit that is not
contained in the ball is an orbit of `a ‖x‖²`, whose flow at time one is the rotation by the angle
`2 a` and has no fixed point but the origin.

## Main results

* `TauCeti.SymplecticForm.norm_le_of_isComplexLinearMap_perturbedFDeriv`: the a priori bound for
  Floer cylinders with a slope nondecreasing in `s`.
* `TauCeti.SymplecticForm.norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic`,
  `TauCeti.SymplecticForm.periodicOrbitsIn_eq_closedBall`: for a nonresonant slope, the one-periodic
  orbits lie in the ball.
* `TauCeti.SymplecticForm.connectingTrajectorySpace_eq_closedBall`,
  `TauCeti.SymplecticForm.floerMatrix_submatrix_inclusion`: the connecting trajectories between
  orbits in the ball, and the entries of the Floer matrix between them, are the same in every set
  that contains the ball.
* `TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace_univ`,
  `TauCeti.SymplecticForm.finite_connectingModuliSpace_univ_of_orbitConleyZehnderIndex_eq`: the
  moduli space of all connecting trajectories between two orbits in the ball, without a condition
  on their values, is a manifold in the regular case and is finite in index one.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, for the maximum principle and the class of Hamiltonians linear at infinity.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, for the Floer complex and the continuation maps.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold NNReal RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {R : ℝ}

section Cylinder

variable {H : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {a b : ℝ × ℝ → ℝ}
  {u : ℝ × ℝ → V}

/-- Where a function is `c ‖x‖² + d` outside a ball, its Hamiltonian vector field is that of
`c ‖x‖²`. -/
private theorem hamiltonianVectorField_eq_of_eq_mul_norm_sq_add {h : V → ℝ} {c d : ℝ}
    (hh : ∀ x, R < ‖x‖ → h x = c * ‖x‖ ^ 2 + d) {x : V} (hx : R < ‖x‖) :
    ω.hamiltonianVectorField h x = ω.hamiltonianVectorField (fun y ↦ c * ‖y‖ ^ 2) x := by
  have hev : h =ᶠ[𝓝 x] fun y ↦ c * ‖y‖ ^ 2 + d := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hh y hy
  rw [ω.hamiltonianVectorField_congr_of_eventuallyEq hev, hamiltonianVectorField_add_const]

/-- A smooth family of almost complex structures on a vector space is a smooth almost complex
structure on the space as a manifold. -/
private theorem exists_smoothAlmostComplexStructure_eq {J : V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J x).toLinearMap.toContinuousLinearMap) :
    ∃ j : SmoothAlmostComplexStructure 𝓘(ℝ, V) V, ∀ x (v : V), j x v = J x v := by
  refine ⟨⟨Manifold.tangentEndomorphismOfModel _ hJ, fun x ↦ ?_⟩, fun x v ↦
    DFunLike.congr_fun (Manifold.tangentEndomorphismOfModel_apply _ hJ x) v⟩
  rw [Manifold.tangentEndomorphismOfModel_apply]
  ext v
  exact (J x).apply_apply v

omit [FiniteDimensional ℝ V] in
/-- The derivative of `‖x‖² / 4`. -/
private theorem fderiv_inv_four_mul_norm_sq (x v : V) :
    fderiv ℝ (fun x : V ↦ 4⁻¹ * ‖x‖ ^ 2) x v = 2⁻¹ * ⟪x, v⟫ := by
  rw [fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x), smul_apply,
    fderiv_norm_sq_apply]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The equation of the Hamiltonian vector field of `‖x‖² / 4`. -/
private theorem apply_hamiltonianVectorField_inv_four_mul_norm_sq (x v : V) :
    ω v (ω.hamiltonianVectorField (fun x ↦ 4⁻¹ * ‖x‖ ^ 2) x) = -(2⁻¹ * ⟪x, v⟫) := by
  rw [← ω.neg_eq _ v, apply_hamiltonianVectorField, fderiv_inv_four_mul_norm_sq]

/-- The Floer equation at a point of the cylinder that `u` maps outside the ball, in terms of the
Hamiltonian vector field of `‖x‖² / 4`. -/
private theorem fderiv_add_apply_sub_eq_zero_of_lt_norm
    (hH : ∀ z x, R < ‖x‖ → H z x = a z * ‖x‖ ^ 2 + b z)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V)) {z : ℝ × ℝ} (hz : R < ‖u z‖) :
    fderiv ℝ u z stdComplexLineReal + J z (u z) (fderiv ℝ u z stdComplexLineImag -
      (4 * a z) • ω.hamiltonianVectorField (fun x ↦ 4⁻¹ * ‖x‖ ^ 2) (u z)) = 0 := by
  have hX : ω.hamiltonianVectorField (H z) (u z) =
      (4 * a z) • ω.hamiltonianVectorField (fun x ↦ 4⁻¹ * ‖x‖ ^ 2) (u z) := by
    rw [hamiltonianVectorField_eq_of_eq_mul_norm_sq_add (hH z) hz,
      ← hamiltonianVectorField_const_mul]
    congr 1
    funext y
    ring
  have h := (ω.isComplexLinearMap_perturbedFDeriv_iff _ _ _ _ _).1 (hfl z)
  have h0 : ω.hamiltonianVectorField (fun _ : V ↦ (0 : ℝ)) (u z) = 0 := by simp
  rwa [hX, h0, sub_zero] at h

/-- If `a` does not decrease along `s`, then neither does `4 a` in the complex coordinate. -/
private theorem fderiv_four_mul_comp_equivRealProdCLM_one_nonneg (ha : Differentiable ℝ a)
    (has : ∀ t, Monotone fun s ↦ a (s, t)) (w : ℂ) :
    0 ≤ fderiv ℝ (fun w ↦ 4 * a (Complex.equivRealProdCLM w)) w 1 := by
  have hd : HasDerivAt (fun s ↦ a (s, w.im)) (fderiv ℝ (a ∘ Complex.equivRealProdCLM) w 1)
      w.re := by
    rw [fderiv_comp_equivRealProdCLM_one a w, stdComplexLineReal_eq, Complex.equivRealProdCLM_apply]
    exact (ha (w.re, w.im)).hasFDerivAt.comp_hasDerivAt w.re
      ((hasDerivAt_id w.re).prodMk (hasDerivAt_const w.re w.im))
  have h0 : 0 ≤ fderiv ℝ (a ∘ Complex.equivRealProdCLM) w 1 :=
    hd.deriv ▸ (has w.im).deriv_nonneg
  have h4 : fderiv ℝ (fun w ↦ 4 * a (Complex.equivRealProdCLM w)) w =
      (4 : ℝ) • fderiv ℝ (a ∘ Complex.equivRealProdCLM) w :=
    fderiv_const_mul ((ha _).comp w Complex.equivRealProdCLM.differentiableAt) 4
  rw [h4, smul_apply, smul_eq_mul]
  positivity

/-- The a priori bound for a Floer cylinder that lies in the ball for `|s| ≥ T`. -/
private theorem norm_le_of_forall_le_abs_norm_le (hR : 0 ≤ R)
    (hH : ∀ z x, R < ‖x‖ → H z x = a z * ‖x‖ ^ 2 + b z)
    (ha : Differentiable ℝ a) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ z, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J z x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ z x, R < ‖x‖ → ∀ v, ⟪x, J z x v⟫ = -ω x v)
    (hJt : ∀ z x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J z x v))
    (hu : ContDiff ℝ 2 u) (hper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V))
    {T : ℝ} (hends : ∀ s t, T ≤ |s| → ‖u (s, t)‖ ≤ R) (z : ℝ × ℝ) : ‖u z‖ ≤ R := by
  choose j hj using fun z ↦ exists_smoothAlmostComplexStructure_eq (hJ z)
  set c := Complex.equivRealProdCLM
  have hlt {x : V} : R ^ 2 / 4 < 4⁻¹ * ‖x‖ ^ 2 ↔ R < ‖x‖ := by
    rw [← sq_lt_sq₀ hR (norm_nonneg x)]
    constructor <;> intro h <;> linarith
  have hle {x : V} : 4⁻¹ * ‖x‖ ^ 2 ≤ R ^ 2 / 4 ↔ ‖x‖ ≤ R := by
    simpa only [not_lt] using hlt.not
  have hρ : ContDiff ℝ 2 fun x : V ↦ 4⁻¹ * ‖x‖ ^ 2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hdρ (x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
      mvfderiv 𝓘(ℝ, V) (fun x : V ↦ 4⁻¹ * ‖x‖ ^ 2) x v =
        2⁻¹ * ⟪x, NormedSpace.fromTangentSpace x v⟫ :=
    (mvfderiv_eq_fderiv_apply _ x v).trans (fderiv_inv_four_mul_norm_sq x _)
  set X : V → V := ω.hamiltonianVectorField fun x ↦ 4⁻¹ * ‖x‖ ^ 2
  have key := Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends
    (I := 𝓘(ℝ, V)) (J := fun w ↦ j (c w)) (α := ω.radialPrimitive.val)
    (ρ := fun x : V ↦ 4⁻¹ * ‖x‖ ^ 2) (u := u ∘ c) (c := fun w ↦ 4 * a (c w))
    (X := X) (R := R ^ 2 / 4) (T := T) (by positivity)
    (fun w ↦ by simpa [c] using hper w.re w.im)
    (hρ.continuous.comp (hu.continuous.comp c.continuous))
    (fun w _ ↦ (hu.comp c.contDiff).contMDiff w)
    (fun w hw ↦ (mfderiv_comp_equivRealProdCLM_I_eq (I := 𝓘(ℝ, V)) (J := J (c w) (u (c w)))
      (X := (4 * a (c w)) • X (u (c w))) ?_).trans
        (congrArg (· + (4 * a (c w)) • X (u (c w))) (hj (c w) (u (c w)) _).symm))
    (fun w _ ↦ ((ha _).comp w c.differentiableAt).const_mul 4)
    (fun w _ ↦ fderiv_four_mul_comp_equivRealProdCLM_one_nonneg ha has w)
    (fun x _ ↦ hρ.contMDiff x) (fun x _ ↦ ω.radialPrimitive.contMDiff.of_le (by simp) x)
    (fun w x hx v ↦ ?_) (fun x _ ↦ ?_) (fun x _ v ↦ ?_) (fun w x hx v ↦ ?_)
    (fun w hw ↦ hle.2 (hends _ _ hw)) (c.symm z)
  · simpa using hle.1 key
  · rw [mfderiv_eq_fderiv]
    -- The tangent spaces of `ℝ × ℝ` and `V` are, by definition, these vector spaces.
    exact fderiv_add_apply_sub_eq_zero_of_lt_norm hH hfl (hlt.1 hw)
  · refine (hdρ x _).trans ((congrArg (2⁻¹ * ⟪x, ·⟫) (hj (c w) x v)).trans ?_)
    refine Eq.trans ?_ (congrArg Neg.neg (ω.radialPrimitive_apply x v)).symm
    rw [← mul_neg]
    exact congrArg (2⁻¹ * ·) (hJx _ x (hlt.1 hx) v)
  · refine (ω.radialPrimitive_apply x _).trans ?_
    rw [apply_hamiltonianVectorField_inv_four_mul_norm_sq, real_inner_self_eq_norm_sq]
    ring
  · rw [mextDeriv_radialPrimitive]
    exact (ω.constSmooth_val_apply_pair x v _).trans
      ((apply_hamiltonianVectorField_inv_four_mul_norm_sq x v).trans
        (congrArg Neg.neg (hdρ x v).symm))
  · rw [mextDeriv_radialPrimitive]
    refine le_of_le_of_eq (hJt (c w) x (hlt.1 hx) v) ?_
    exact ((ω.constSmooth_val_apply_pair x v _).trans (congrArg (ω v) (hj (c w) x v))).symm

/-- **The a priori bound for Floer cylinders of Hamiltonians quadratic at infinity.** Let
`H_z(x) = a(z) ‖x‖² + b(z)` for `‖x‖ > R`, where the slope `a(s, t)` is nondecreasing in `s`, and
let the smooth almost complex structures `J_z` satisfy `⟪x, J_z(x) v⟫ = -ω(x, v)` and
`ω(v, J_z(x) v) ≥ 0` for `‖x‖ > R`. Let `u` be a `C²` solution of the Floer equation
`∂_s u + J_z(u) (∂_t u - X_{H_z}(u)) = 0`, of period one in `t`, whose loops `u(s, ·)` converge
uniformly as `s → ±∞` to maps with values in the closed ball of radius `R`. Then `u` takes values in
this ball. -/
theorem norm_le_of_isComplexLinearMap_perturbedFDeriv {p q : ℝ → V}
    (hH : ∀ z x, R < ‖x‖ → H z x = a z * ‖x‖ ^ 2 + b z)
    (ha : Differentiable ℝ a) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ z, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J z x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ z x, R < ‖x‖ → ∀ v, ⟪x, J z x v⟫ = -ω x v)
    (hJt : ∀ z x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J z x v))
    (hu : ContDiff ℝ 2 u) (hper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) H u z : ℝ × ℝ →ₗ[ℝ] V))
    (hp : ∀ t, ‖p t‖ ≤ R) (hq : ∀ t, ‖q t‖ ≤ R)
    (hup : TendstoUniformly (fun s t ↦ u (s, t)) p atBot)
    (huq : TendstoUniformly (fun s t ↦ u (s, t)) q atTop) (z : ℝ × ℝ) : ‖u z‖ ≤ R := by
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  have hR : 0 ≤ R' := ((norm_nonneg _).trans (hp 0)).trans hR'.le
  -- The loops near the ends lie in the ball of radius `R'`.
  have hnear {v w : V} (hw : ‖w‖ ≤ R) (h : dist w v < R' - R) : ‖v‖ ≤ R' := by
    have := norm_le_norm_add_norm_sub' v w
    rw [dist_comm, dist_eq_norm] at h
    linarith
  obtain ⟨S, hS⟩ := eventually_atBot.1 (tendstoUniformly_iff.1 hup _ (sub_pos.2 hR'))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (tendstoUniformly_iff.1 huq _ (sub_pos.2 hR'))
  refine norm_le_of_forall_le_abs_norm_le (T := max (-S) T) hR
    (fun z x hx ↦ hH z x (hR'.trans hx)) ha has hJ (fun z x hx ↦ hJx z x (hR'.trans hx))
    (fun z x hx ↦ hJt z x (hR'.trans hx)) hu hper hfl (fun s t hs ↦ ?_) z
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    exact hnear (hq t) (hT s ((le_max_right _ _).trans hs) t)
  · rw [abs_of_nonpos h] at hs
    exact hnear (hp t) (hS s (neg_le_neg_iff.1 ((le_max_left _ _).trans hs)) t)

end Cylinder

section Orbits

omit [FiniteDimensional ℝ V] in
/-- An almost complex structure `J₀` with `ω(v, J₀ w) = ⟪v, w⟫`, such as multiplication by `i` for
the standard symplectic form of a complex inner product space, is of contact type on all spheres
centred at the origin: `⟪x, J₀ v⟫ = -ω(x, v)`. -/
theorem inner_apply_eq_neg_of_forall_apply_eq_inner (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (x v : V) :
    ⟪x, J₀ v⟫ = -ω x v := by
  rw [← hg, J₀.apply_apply, ω.apply_neg]

variable {H : ℝ → V → ℝ} {x : ℝ → V}

/-- An orbit that leaves the ball at some time is outside the ball at all times, since the norm is
constant along an orbit outside the ball. -/
private theorem lt_norm_of_lt_norm (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R) {a b : ℝ → ℝ}
    (hH : ∀ t x, R < ‖x‖ → H t x = a t * ‖x‖ ^ 2 + b t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {t₀ : ℝ}
    (h₀ : R < ‖x t₀‖) (t : ℝ) : R < ‖x t‖ := by
  have hlt (t : ℝ) : R < ‖x t‖ ↔ 0 < max (‖x t‖ ^ 2 - R ^ 2) 0 := by
    rw [lt_max_iff, or_iff_left (lt_irrefl _), sub_pos, sq_lt_sq₀ hR (norm_nonneg _)]
  -- The square of the positive part of `‖x‖² - R²` has derivative zero.
  have hd (t : ℝ) : HasDerivAt (fun t ↦ max (‖x t‖ ^ 2 - R ^ 2) 0 ^ 2) 0 t := by
    refine (((hx t).norm_sq.sub_const (R ^ 2)).max_zero_pow (by simp)).congr_deriv ?_
    by_cases h : R < ‖x t‖
    · have h0 : ⟪x t, J₀ (x t)⟫ = 0 := by
        rw [inner_apply_eq_neg_of_forall_apply_eq_inner hg, ω.self_eq_zero, neg_zero]
      rw [hamiltonianVectorField_eq_of_eq_mul_norm_sq_add (hH t) h,
        hamiltonianVectorField_mul_norm_sq hg]
      simp [inner_smul_right, h0]
    · rw [hlt, not_lt] at h
      simp [le_antisymm h (le_max_right _ _)]
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t t₀
  rw [hlt] at h₀ ⊢
  have h := pow_pos h₀ 2
  rw [← hc] at h
  exact (le_max_right _ _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 h.ne')

/-- **The one-periodic orbits of a Hamiltonian quadratic at infinity with nonresonant slope lie in
the ball.** Let `J₀` be an almost complex structure with `ω(v, J₀ w) = ⟪v, w⟫`, and let
`H_t(x) = a ‖x‖² + b(t)` for `‖x‖ > R`, where `R ≥ 0` and `a` is not an integer multiple of `π`.
Then every one-periodic orbit of `H` takes values in the closed ball of radius `R`. -/
theorem norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    {b : ℝ → ℝ} (hH : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hper : Periodic x 1)
    (t : ℝ) : ‖x t‖ ≤ R := by
  by_contra! h
  -- Otherwise `x` is an orbit of `a ‖x‖²`, which has no orbit of period one but the origin.
  have hx' (s : ℝ) : HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) (x s)) s :=
    hamiltonianVectorField_eq_of_eq_mul_norm_sq_add (hH s)
      (lt_norm_of_lt_norm (a := fun _ ↦ a) hg hR hH hx h s) ▸ hx s
  rw [eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic hg ha hx' hper,
    Pi.zero_apply, norm_zero] at h
  exact h.not_ge hR

/-- For a Hamiltonian quadratic outside the ball of radius `R` with nonresonant slope, the
one-periodic orbits in a set containing the ball are those in the ball. -/
theorem periodicOrbitsIn_eq_closedBall (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R) {a : ℝ}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) {b : ℝ → ℝ}
    (hH : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t) {K : Set V} (hK : closedBall 0 R ⊆ K) :
    ω.periodicOrbitsIn H K = ω.periodicOrbitsIn H (closedBall 0 R) := by
  ext x
  simp only [mem_periodicOrbitsIn]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂, fun t ↦ mem_closedBall_zero_iff.2
    (norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic hg hR ha hH h₂ h₁ t)⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun t ↦ hK (h₃ t)⟩⟩

end Orbits

section Trajectories

variable {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V} {a b : ℝ → ℝ}
  {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- **The a priori bound for connecting trajectories.** Let `H_t(x) = a(t) ‖x‖² + b(t)` for
`‖x‖ > R`, and let the smooth almost complex structures `J_t` satisfy `⟪x, J_t(x) v⟫ = -ω(x, v)` and
`ω(v, J_t(x) v) ≥ 0` for `‖x‖ > R`. Then a connecting trajectory whose ends take values in the
closed ball of radius `R` takes values in this ball. -/
theorem IsConnectingTrajectory.norm_le (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ∀ t x, R < ‖x‖ → H t x = a t * ‖x‖ ^ 2 + b t) (ha : Differentiable ℝ a)
    (hJ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
    (hJt : ∀ t x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J t x v))
    (hx₀ : ∀ t, ‖x₀ t‖ ≤ R) (hx₁ : ∀ t, ‖x₁ t‖ ≤ R) (z : ℝ × ℝ) : ‖u z‖ ≤ R :=
  norm_le_of_isComplexLinearMap_perturbedFDeriv (H := fun z ↦ H z.2) (J := fun z ↦ J z.2)
    (a := fun z ↦ a z.2) (b := fun z ↦ b z.2) (fun z ↦ hH z.2) (ha.comp differentiable_snd)
    (fun _ _ _ _ ↦ le_rfl) (fun z ↦ hJ z.2) (fun z ↦ hJx z.2) (fun z ↦ hJt z.2)
    (h.contDiff_nat 2) h.periodic h.isComplexLinearMap hx₀ hx₁ h.tendstoUniformly_atBot
    h.tendstoUniformly_atTop z

/-- Under the assumptions of `TauCeti.SymplecticForm.IsConnectingTrajectory.norm_le`, a connecting
trajectory in a set containing the ball is a connecting trajectory in the ball. -/
theorem isConnectingTrajectory_iff_closedBall
    (hH : ∀ t x, R < ‖x‖ → H t x = a t * ‖x‖ ^ 2 + b t) (ha : Differentiable ℝ a)
    (hJ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
    (hJt : ∀ t x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J t x v))
    (hx₀ : ∀ t, ‖x₀ t‖ ≤ R) (hx₁ : ∀ t, ‖x₁ t‖ ≤ R) (hK : closedBall 0 R ⊆ K) :
    ω.IsConnectingTrajectory H J K x₀ x₁ u ↔
      ω.IsConnectingTrajectory H J (closedBall 0 R) x₀ x₁ u :=
  ⟨fun h ↦ { h with
    mem := fun z ↦ mem_closedBall_zero_iff.2 (h.norm_le hH ha hJ hJx hJt hx₀ hx₁ z) },
    fun h ↦ h.mono hK⟩

/-- Under the assumptions of `TauCeti.SymplecticForm.IsConnectingTrajectory.norm_le`, the space of
connecting trajectories in a set containing the ball is that of the connecting trajectories in the
ball. -/
theorem connectingTrajectorySpace_eq_closedBall
    (hH : ∀ t x, R < ‖x‖ → H t x = a t * ‖x‖ ^ 2 + b t) (ha : Differentiable ℝ a)
    (hJ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
    (hJt : ∀ t x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J t x v))
    (hx₀ : ∀ t, ‖x₀ t‖ ≤ R) (hx₁ : ∀ t, ‖x₁ t‖ ≤ R) (hK : closedBall 0 R ⊆ K) :
    ω.connectingTrajectorySpace H J K x₀ x₁ =
      ω.connectingTrajectorySpace H J (closedBall 0 R) x₀ x₁ := by
  ext u
  simp only [mem_connectingTrajectorySpace]
  exact isConnectingTrajectory_iff_closedBall hH ha hJ hJx hJt hx₀ hx₁ hK

/-- **The Floer matrix does not depend on the set containing the ball.** Under the assumptions of
`TauCeti.SymplecticForm.IsConnectingTrajectory.norm_le`, the matrix of the Floer differential for
the closed ball of radius `R` is the submatrix, on the orbits in the ball, of the one for every set
`K` containing the ball. If moreover the slope is constant and nonresonant, there are no other
orbits, by `TauCeti.SymplecticForm.periodicOrbitsIn_eq_closedBall`. -/
theorem floerMatrix_submatrix_inclusion {hH₂ : ContDiff ℝ 2 (uncurry H)}
    (hH : ∀ t x, R < ‖x‖ → H t x = a t * ‖x‖ ^ 2 + b t) (ha : Differentiable ℝ a)
    (hJ : ∀ t, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
    (hJt : ∀ t x, R < ‖x‖ → ∀ v, 0 ≤ ω v (J t x v)) (hK : closedBall 0 R ⊆ K) :
    (ω.floerMatrix J K hH₂).submatrix (inclusion (periodicOrbitsIn_mono hK))
        (inclusion (periodicOrbitsIn_mono hK)) =
      ω.floerMatrix J (closedBall 0 R) hH₂ := by
  ext x y
  have hball (w : ω.periodicOrbitsIn H (closedBall 0 R)) (t : ℝ) : ‖w.val t‖ ≤ R :=
    mem_closedBall_zero_iff.1 (periodicOrbitsIn.apply_mem w t)
  rw [Matrix.submatrix_apply, floerMatrix_apply, floerMatrix_apply, ConnectingModuliSpace,
    coe_inclusion (periodicOrbitsIn_mono hK), coe_inclusion (periodicOrbitsIn_mono hK),
    connectingTrajectorySpace_eq_closedBall hH ha hJ hJx hJt (hball x) (hball y) hK]
  simp only [floerDegree_def]

end Trajectories

section Global

variable {L : ℝ≥0} {a : ℝ} {b : ℝ → ℝ} {x₀ x₁ : ℝ → V}

/-- **The moduli space of all connecting trajectories is a manifold in the regular case.** Let `H`
and `J` be smooth of period one in `t`, with `J` tamed by `ω`, with a globally Lipschitz suspended
Hamiltonian vector field and with all one-periodic orbits nondegenerate. Suppose that
`H_t(x) = a ‖x‖² + b(t)` and `⟪x, J_t(x) v⟫ = -ω(x, v)` for `‖x‖ > R`. Let `x₀ ≠ x₁` be orbits in
the closed ball of radius `R` such that, for some `2 < q < ∞` and `d`, the linearized operators on
`W^{1,q}(ℝ × S¹, V)` of the connecting trajectories from `x₀` to `x₁` are onto with kernels of
dimension `d + 1`. Then the moduli space of these trajectories is a topological manifold modelled on
`ℝ^d`. No compact set containing the trajectories is prescribed: the a priori bound supplies the
confinement assumed in `TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace`. -/
theorem nonempty_chartedSpace_connectingModuliSpace_univ {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {q : ENNReal} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ⊤)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJt : ∀ t x, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, ⟪x, J t x v⟫ = -ω x v)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hx₀R : ∀ t, ‖x₀ t‖ ≤ R) (hx₁R : ∀ t, ‖x₁ t‖ ≤ R) {d : ℕ}
    (hreg : ∀ w, ω.IsConnectingTrajectory H J univ x₀ x₁ w →
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w) ∧
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) w).ker = d + 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (ω.ConnectingModuliSpace H J univ x₀ x₁)) := by
  have hJ' (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap :=
    hJ.comp (contDiff_prodMk_right t)
  have hJ0 (t : ℝ) (x : V) (_ : R < ‖x‖) (v : V) : 0 ≤ ω v (J t x v) :=
    symplecticForm_apply_apply_self_nonneg ((ω.tames_iff_associated_pos _).1 (hJt t x)) v
  have hball : closedBall (0 : V) R ⊆ closedBall 0 (R + 1) := closedBall_subset_closedBall (by simp)
  have hS : ω.connectingTrajectorySpace H J univ x₀ x₁ =
      ω.connectingTrajectorySpace H J (closedBall 0 (R + 1)) x₀ x₁ :=
    (connectingTrajectorySpace_eq_closedBall hHR (differentiable_const a) hJ' hJx hJ0 hx₀R hx₁R
      (subset_univ _)).trans (connectingTrajectorySpace_eq_closedBall hHR (differentiable_const a)
        hJ' hJx hJ0 hx₀R hx₁R hball).symm
  unfold ConnectingModuliSpace
  rw [hS]
  refine nonempty_chartedSpace_connectingModuliSpace hq hqt hH hHper hJ hJper
    (isCompact_closedBall _ _) (fun t x _ ↦ hJt t x) hL (fun y hy hy' _ ↦ hnd y hy hy') hx₀ hx₁ hne
    (fun w hw ↦ ⟨closedBall 0 R, isCompact_closedBall _ _, ?_, fun z ↦ mem_closedBall_zero_iff.2
      (hw.norm_le hHR (differentiable_const a) hJ' hJx hJ0 hx₀R hx₁R z)⟩)
    fun w hw ↦ hreg w (hw.mono (subset_univ _))
  exact mem_of_superset (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (lt_add_one R)))
    ball_subset_closedBall

/-- **The moduli space of all connecting trajectories of index one is finite.** Let `H` and `J` be
smooth and one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫`, with a globally Lipschitz
suspended Hamiltonian vector field and with all one-periodic orbits nondegenerate. Suppose that
`H_t(x) = a ‖x‖² + b(t)` and that `J_t(x)` is multiplication by `i` for `‖x‖ > R`, and that the
linearized operator of every nonstationary connecting trajectory is surjective. If `x₀` and `x₁` are
orbits in the closed ball of radius `R` and the Conley–Zehnder index of `x₁` is that of `x₀` plus
one, then there are finitely many connecting trajectories from `x₀` to `x₁` modulo translation. -/
theorem finite_connectingModuliSpace_univ_of_orbitConleyZehnderIndex_eq {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
    {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
    {x₀ x₁ : ℝ → F} (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, J t x v = Complex.I • v)
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J univ y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hx₀R : ∀ t, ‖x₀ t‖ ≤ R) (hx₁R : ∀ t, ‖x₁ t‖ ≤ R)
    (hindex : ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 1) :
    Finite (ω.ConnectingModuliSpace H J univ x₀ x₁) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hJ' (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap :=
    hJ.comp (contDiff_prodMk_right t)
  have hJx' (t : ℝ) (x : F) (hx : R < ‖x‖) (v : F) : ⟪x, J t x v⟫ = -ω x v := by
    rw [hJx t x hx, hω, real_inner_eq_re_inner ℂ, inner_smul_right]
    simp
  rw [ConnectingModuliSpace, connectingTrajectorySpace_eq_closedBall hHR (differentiable_const a)
    hJ' hJx' (fun t x _ ↦ (hJc t x).symplecticForm_apply_apply_self_nonneg) hx₀R hx₁R
    (subset_univ _)]
  exact finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω hH hHper hJ hJper
    (isCompact_closedBall _ _) hJc hL (fun y hy hy' _ ↦ hnd y hy hy')
    (fun y₀ y₁ v hv ↦ hreg y₀ y₁ v (hv.mono (subset_univ _))) hx₀ hx₁ hindex

end Global

end TauCeti.SymplecticForm
