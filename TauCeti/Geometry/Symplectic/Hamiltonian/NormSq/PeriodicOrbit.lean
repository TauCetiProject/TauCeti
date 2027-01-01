/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Periodic orbits of Hamiltonians quadratic at infinity

Let `ω` be a symplectic form on a finite-dimensional real inner product space `V`, and let
`H_t(x) = a ‖x‖² + b(t)` for `‖x‖ > R`. Outside the ball of radius `R` the Hamiltonian vector field
of `H_t` is that of `a ‖x‖²`
(`TauCeti.SymplecticForm.hamiltonianVectorField_eq_of_eq_mul_norm_sq_add`). Although `a ‖x‖²` is
quadratic in the norm, it is linear at infinity with slope `a` in the Liouville radial coordinate
(`TauCeti.isLinearAtInfinity_mul_norm_sq`), which is the class of Hamiltonians of the reference.

If moreover the inner product is the metric `ω(·, J₀ ·)` of an almost complex structure `J₀`, and
the slope `a` is not an integer multiple of `π`, all one-periodic orbits of `H` lie in the closed
ball of radius `R`: the norm is constant along an orbit outside the ball, so an orbit that is not
contained in the ball is an orbit of `a ‖x‖²`, whose flow at time one is the rotation by the angle
`2 a` and has no fixed point but the origin.

## Main results

* `TauCeti.SymplecticForm.norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic`: for a
  nonresonant slope and `ω(v, J₀ w) = ⟪v, w⟫`, the one-periodic orbits lie in the ball.
* `TauCeti.SymplecticForm.periodicOrbitsIn_eq_of_closedBall_subset`: under the same assumptions,
  the one-periodic orbits in a set containing the ball are those in the ball, so the two sets of
  orbits are in bijection (`TauCeti.SymplecticForm.periodicOrbitsInClosedBallEquiv`).
* `TauCeti.SymplecticForm.finite_periodicOrbitsIn_of_eq_mul_norm_sq_add`: if moreover the
  suspended Hamiltonian vector field is globally Lipschitz and the orbits are nondegenerate, there
  are finitely many of them, in any set.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, for the Hamiltonians linear at infinity.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold NNReal RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {R : ℝ}

/-- Where a function is `c ‖x‖² + d` outside a ball, its Hamiltonian vector field is that of
`c ‖x‖²`. -/
theorem hamiltonianVectorField_eq_of_eq_mul_norm_sq_add {h : V → ℝ} {c d : ℝ}
    (hh : ∀ x, R < ‖x‖ → h x = c * ‖x‖ ^ 2 + d) {x : V} (hx : R < ‖x‖) :
    ω.hamiltonianVectorField h x = ω.hamiltonianVectorField (fun y ↦ c * ‖y‖ ^ 2) x := by
  have hev : h =ᶠ[𝓝 x] fun y ↦ c * ‖y‖ ^ 2 + d := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hh y hy
  rw [ω.hamiltonianVectorField_congr_of_eventuallyEq hev, hamiltonianVectorField_add_const]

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
        rw [real_inner_comm, inner_apply_left_eq_of_apply_apply_eq_inner hg, ω.self_eq_zero]
      rw [hamiltonianVectorField_eq_of_eq_mul_norm_sq_add (hH t) h,
        hamiltonianVectorField_mul_norm_sq hg]
      simp [inner_smul_right, h0]
    · rw [hlt, not_lt] at h
      simp [le_antisymm h (le_max_right _ _)]
  have hc := is_const_of_hasDerivAt_zero hd t t₀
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

/-- Let `ω(v, J₀ w) = ⟪v, w⟫` for an almost complex structure `J₀`. For a Hamiltonian quadratic
outside the ball of radius `R` with nonresonant slope, the one-periodic orbits in a set containing
the ball are those in the ball. -/
theorem periodicOrbitsIn_eq_of_closedBall_subset (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R)
    {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi) {b : ℝ → ℝ}
    (hH : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t) {K : Set V} (hK : closedBall 0 R ⊆ K) :
    ω.periodicOrbitsIn H K = ω.periodicOrbitsIn H (closedBall 0 R) := by
  ext x
  simp only [mem_periodicOrbitsIn]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂, fun t ↦ mem_closedBall_zero_iff.2
    (norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic hg hR ha hH h₂ h₁ t)⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun t ↦ hK (h₃ t)⟩⟩

section ClosedBall

variable {a : ℝ} {b : ℝ → ℝ} {K : Set V} (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hR : 0 ≤ R)
  (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hH : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
  (hK : closedBall 0 R ⊆ K)

include hg hR ha hH

/-- Let `ω(v, J₀ w) = ⟪v, w⟫` for an almost complex structure `J₀`. For a Hamiltonian which is
`a ‖x‖² + b(t)` outside the ball of radius `R`, with `a` not an integer multiple of `π`, the
one-periodic orbits in the ball are those in any set `K` containing the ball. -/
noncomputable def periodicOrbitsInClosedBallEquiv :
    ω.periodicOrbitsIn H (closedBall 0 R) ≃ ω.periodicOrbitsIn H K :=
  Set.equivOfEq (periodicOrbitsIn_eq_of_closedBall_subset hg hR ha hH hK).symm

@[simp]
theorem coe_periodicOrbitsInClosedBallEquiv (y : ω.periodicOrbitsIn H (closedBall 0 R)) :
    (periodicOrbitsInClosedBallEquiv hg hR ha hH hK y : ℝ → V) = y :=
  (rfl)

@[simp]
theorem coe_periodicOrbitsInClosedBallEquiv_symm (y : ω.periodicOrbitsIn H K) :
    ((periodicOrbitsInClosedBallEquiv hg hR ha hH hK).symm y : ℝ → V) = y :=
  (rfl)

omit hK in
/-- **Finitely many orbits.** Let `ω(v, J₀ w) = ⟪v, w⟫` for an almost complex structure `J₀`. A
Hamiltonian which is `a ‖x‖² + b(t)` outside a ball, with `a` not an integer multiple of `π`, whose
suspended Hamiltonian vector field is globally Lipschitz and whose one-periodic orbits are
nondegenerate has finitely many one-periodic orbits, in any set `K`. -/
theorem finite_periodicOrbitsIn_of_eq_mul_norm_sq_add {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0)) :
    (ω.periodicOrbitsIn H K).Finite := by
  have : Finite (ω.periodicOrbitsIn H (closedBall 0 R)) :=
    ω.finite_periodicOrbitsIn hL (isCompact_closedBall 0 R) fun y hy hy' _ ↦ hnd y hy hy'
  have : Finite (ω.periodicOrbitsIn H univ) :=
    .of_equiv _ (periodicOrbitsInClosedBallEquiv hg hR ha hH (subset_univ _))
  exact (toFinite _).subset (periodicOrbitsIn_mono (subset_univ K))

end ClosedBall

end TauCeti.SymplecticForm
