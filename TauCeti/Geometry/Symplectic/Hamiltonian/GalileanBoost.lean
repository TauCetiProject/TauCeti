/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.FreeParticle
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

/-!
# Galilean boosts as time-dependent conserved quantities

A particle of mass `m` in a real inner product space `E` has phase space the linear cotangent
space `E × E'`, with positions `q`, momenta `p` and the canonical symplectic form
`ω((v, α), (w, β)) = β(v) - α(w)` (`TauCeti.strongDualCotangentSymplecticForm`). In a potential
`U : E → ℝ` its energy is

`H(q, p) = ‖p‖² / (2m) + U(q)`,

written `freeParticleHamiltonian m + U ∘ Prod.fst`, with Hamilton's equations `q' = p♯ / m`,
`p' = -DU(q)`. For a direction `e ∈ E`, the **Galilean boost** is the time-dependent function

`F(t, q, p) = m ⟪q, e⟫ - t p(e)` (`TauCeti.galileanBoost m e`).

At each time `t` it is linear in `(q, p)`, and its Hamiltonian vector field is the constant field
`X_{F_t} = (-t e, -m e♭)` (`TauCeti.hamiltonianVectorField_galileanBoost`). Its explicit time
derivative is `∂_t F = -p(e)` (`TauCeti.timeFDeriv_uncurry_galileanBoost`), and the Poisson
bracket of the energy with it is `{H, F_t} = dF_t(X_H) = p(e) + t DU(q)(e)` for `m ≠ 0`
(`TauCeti.poissonBracket_galileanBoost`). So

`∂_t F + {H, F_t} = t DU(q)(e)`

(`TauCeti.timeFDeriv_add_poissonBracket_galileanBoost`). By the conservation criterion for
time-dependent functions
(`TauCeti.SymplecticForm.forall_apply_timeDependentHamiltonianFlow_eq_iff`), the boost is
constant along the time-dependent Hamiltonian evolution of `H` exactly when the potential is
invariant to first order in the direction `e`, that is `DU(q)(e) = 0` for every `q`
(`TauCeti.forall_galileanBoost_timeDependentHamiltonianFlow_eq_iff`). Under this hypothesis the
boost is also constant along every solution of Hamilton's equations defined on an open interval,
with no global Lipschitz hypothesis on the Hamiltonian vector field
(`TauCeti.galileanBoost_eq_of_hasDerivAt`). Since `DU(e) = 0` also keeps the momentum component
`p(e)` constant, the conserved value says that the `e`-component of the position moves uniformly,
`m ⟪q(t), e⟫ = m ⟪q(0), e⟫ + t p(0)(e)`; this is the Hamiltonian counterpart of the Noether
charge of the Lagrangian boost (`TauCeti.mul_inner_sub_inner_eq_of_eulerLagrange`).

For the free particle, `U = 0`, the identity reads `∂_t F + {H, F_t} = -p(e) + p(e) = 0`
(`TauCeti.timeFDeriv_add_poissonBracket_galileanBoost_freeParticleHamiltonian`), and the boost is
constant along free motion (`TauCeti.galileanBoost_freeParticleEvolution`). The criterion with the
opposite sign, `∂_t F - {H, F_t} = 0`, would reject this conserved quantity: there the left side is
`-2 p(e)` (`TauCeti.timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian`), which
is nonzero at some state for every `e ≠ 0`
(`TauCeti.not_forall_timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian_eq_zero`).
This fixes the sign in the conservation criterion against the convention `ι_{X_H} ω = -dH` and
`{F, G} = ω(X_F, X_G) = dG(X_F)`.

## Main definitions

* `TauCeti.galileanBoost m e`: the Galilean boost `F(t, q, p) = m ⟪q, e⟫ - t p(e)`.

## Main results

* `TauCeti.hamiltonianVectorField_galileanBoost`: `X_{F_t} = (-t e, -m e♭)`.
* `TauCeti.timeFDeriv_add_poissonBracket_galileanBoost`: `∂_t F + {H, F_t} = t DU(q)(e)`.
* `TauCeti.forall_galileanBoost_timeDependentHamiltonianFlow_eq_iff`: the boost is conserved by
  the evolution of `H` exactly when `DU(q)(e) = 0` for all `q`.
* `TauCeti.galileanBoost_eq_of_hasDerivAt`: the boost is constant along solutions on an open
  interval when `DU(e) = 0` along them.
* `TauCeti.galileanBoost_freeParticleEvolution`: the boost is constant along free motion.
* `TauCeti.not_forall_timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian_eq_zero`:
  the criterion with the opposite sign rejects the free-particle boost.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Chapter 1, §2 (the Galilean group and Galileo's principle of
  relativity).
-/

public section

open ContinuousLinearMap InnerProductSpace Function
open scoped RealInnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Galilean boost** `F(t, q, p) = m ⟪q, e⟫ - t p(e)` of a particle of mass `m` in the
direction `e`, a time-dependent function on the phase space `E × E'`. -/
def galileanBoost (m : ℝ) (e : E) (t : ℝ) (x : E × StrongDual ℝ E) : ℝ :=
  m * ⟪x.1, e⟫ - t * x.2 e

theorem galileanBoost_apply (m : ℝ) (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    galileanBoost m e t x = m * ⟪x.1, e⟫ - t * x.2 e :=
  (rfl)

/-- At each time `t`, the Galilean boost is the continuous linear functional
`(δq, δp) ↦ m ⟪e, δq⟫ - t δp(e)`, so this is also its derivative at every point. -/
theorem hasFDerivAt_galileanBoost (m : ℝ) (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    HasFDerivAt (galileanBoost m e t)
      (m • (innerSL ℝ e).comp (fst ℝ E (StrongDual ℝ E)) -
        t • (apply ℝ ℝ e).comp (snd ℝ E (StrongDual ℝ E))) x := by
  set L : (E × StrongDual ℝ E) →L[ℝ] ℝ := m • (innerSL ℝ e).comp (fst ℝ E (StrongDual ℝ E)) -
    t • (apply ℝ ℝ e).comp (snd ℝ E (StrongDual ℝ E))
  have h : galileanBoost m e t = ⇑L := by
    funext y
    simp [L, galileanBoost_apply, real_inner_comm]
  rw [h]
  exact L.hasFDerivAt

/-- The Galilean boost is jointly differentiable in time and phase. -/
theorem differentiable_uncurry_galileanBoost (m : ℝ) (e : E) :
    Differentiable ℝ (uncurry (galileanBoost m e)) := by
  have h : uncurry (galileanBoost m e) =
      fun z : ℝ × (E × StrongDual ℝ E) ↦ m * innerSL ℝ e z.2.1 - z.1 * z.2.2 e :=
    funext fun z ↦ by
      rw [uncurry_apply_pair, galileanBoost_apply, innerSL_apply_apply, real_inner_comm]
  rw [h]
  fun_prop

/-- The explicit time derivative of the Galilean boost is `∂_t F(t, q, p) = -p(e)`. -/
theorem timeFDeriv_uncurry_galileanBoost (m : ℝ) (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    timeFDeriv (uncurry (galileanBoost m e)) t x = -x.2 e := by
  refine (hasDerivAt_parameterCurve (differentiable_uncurry_galileanBoost m e (t, x))).unique ?_
  simpa [galileanBoost_apply] using
    ((hasDerivAt_id t).mul_const (x.2 e)).const_sub (m * ⟪x.1, e⟫)

section CompleteSpace

variable [CompleteSpace E]

/-- **The boost is conserved by free motion.** For a free particle of nonzero mass `m`, moving
from time `s` to time `t` by `(q, p) ↦ (q + ((t - s) / m) p♯, p)` does not change the Galilean
boost: `F(t, Φ_{t - s}(q, p)) = F(s, q, p)`. -/
theorem galileanBoost_freeParticleEvolution {m : ℝ} (hm : m ≠ 0) (e : E) (s t : ℝ)
    (x : E × StrongDual ℝ E) :
    galileanBoost m e t (freeParticleEvolution m (t - s) x) = galileanBoost m e s x := by
  simp only [galileanBoost_apply, freeParticleEvolution_apply_fst,
    freeParticleEvolution_apply_snd, inner_add_left, real_inner_smul_left, toDual_symm_apply]
  field_simp
  ring

end CompleteSpace

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The Hamiltonian vector field of the boost.** At each time `t`, the Galilean boost generates
the constant field `X_{F_t}(q, p) = (-t e, -m e♭)`, where `e♭ = ⟪e, ·⟫`. -/
theorem hamiltonianVectorField_galileanBoost (m : ℝ) (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField (galileanBoost m e t) x =
      (-t • e, -m • toDual ℝ E e) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_galileanBoost m e t x).fderiv]
  intro v
  simp [toDual_apply_apply]
  ring

/-- **The bracket of the energy with the boost.** For a particle of nonzero mass `m` in a
potential `U` differentiable at `q`, the Poisson bracket of the energy with the boost
`H(q, p) = ‖p‖² / (2m) + U(q)` is `{H, F_t}(q, p) = p(e) + t DU(q)(e)`. -/
theorem poissonBracket_galileanBoost {m : ℝ} (hm : m ≠ 0) (e : E) (t : ℝ) {U : E → ℝ}
    {x : E × StrongDual ℝ E} (hU : DifferentiableAt ℝ U x.1) :
    (strongDualCotangentSymplecticForm (V := E)).poissonBracket
        (freeParticleHamiltonian m + U ∘ Prod.fst) (galileanBoost m e t) x =
      x.2 e + t * fderiv ℝ U x.1 e := by
  have hH : HasFDerivAt (freeParticleHamiltonian m + U ∘ Prod.fst)
      (m⁻¹ • (apply ℝ ℝ ((toDual ℝ E).symm x.2)).comp (snd ℝ E (StrongDual ℝ E)) +
        (fderiv ℝ U x.1).comp (fst ℝ E (StrongDual ℝ E))) x :=
    (hasFDerivAt_freeParticleHamiltonian m x).add (hU.hasFDerivAt.comp x hasFDerivAt_fst)
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hamiltonianVectorField_galileanBoost,
    hH.fderiv]
  -- `X_{F_t} = (-t e, -m e♭)`, and `e♭(p♯) = ⟪e, p♯⟫ = p(e)`.
  have hp : toDual ℝ E e ((toDual ℝ E).symm x.2) = x.2 e := by
    rw [toDual_apply_apply, real_inner_comm, toDual_symm_apply]
  simp only [add_apply, smul_apply, coe_comp, Function.comp_apply, coe_snd', coe_fst',
    apply_apply, map_neg, map_smul, smul_eq_mul, neg_smul, hp]
  field_simp
  ring

/-- **The rate of change of the boost.** Along the motion of a particle of nonzero mass `m` in a
potential `U` differentiable at `q`, the Galilean boost changes at the rate
`∂_t F + {H, F_t} = t DU(q)(e)`. -/
theorem timeFDeriv_add_poissonBracket_galileanBoost {m : ℝ} (hm : m ≠ 0) (e : E) (t : ℝ)
    {U : E → ℝ} {x : E × StrongDual ℝ E} (hU : DifferentiableAt ℝ U x.1) :
    timeFDeriv (uncurry (galileanBoost m e)) t x +
        (strongDualCotangentSymplecticForm (V := E)).poissonBracket
          (freeParticleHamiltonian m + U ∘ Prod.fst) (galileanBoost m e t) x =
      t * fderiv ℝ U x.1 e := by
  rw [timeFDeriv_uncurry_galileanBoost, poissonBracket_galileanBoost hm e t hU]
  ring

/-- With the opposite sign, `∂_t F - {H, F_t} = -2 p(e) - t DU(q)(e)`. -/
theorem timeFDeriv_sub_poissonBracket_galileanBoost {m : ℝ} (hm : m ≠ 0) (e : E) (t : ℝ)
    {U : E → ℝ} {x : E × StrongDual ℝ E} (hU : DifferentiableAt ℝ U x.1) :
    timeFDeriv (uncurry (galileanBoost m e)) t x -
        (strongDualCotangentSymplecticForm (V := E)).poissonBracket
          (freeParticleHamiltonian m + U ∘ Prod.fst) (galileanBoost m e t) x =
      -(2 * x.2 e) - t * fderiv ℝ U x.1 e := by
  rw [timeFDeriv_uncurry_galileanBoost, poissonBracket_galileanBoost hm e t hU]
  ring

/-- **Conservation of the boost along solutions.** Let a particle of nonzero mass `m` move in a
potential `U` along a solution `x` of Hamilton's equations for `H(q, p) = ‖p‖² / (2m) + U(q)`,
defined on an open preconnected set of times `s`. If `U` is differentiable along the solution with
`DU(e) = 0` there, as when `U` is invariant under translation in the direction `e`, then the
Galilean boost `m ⟪q(t), e⟫ - t p(t)(e)` is the same at any two times of `s`. -/
theorem galileanBoost_eq_of_hasDerivAt {m : ℝ} (hm : m ≠ 0) {e : E} {U : E → ℝ}
    {x : ℝ → E × StrongDual ℝ E} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hU : ∀ t ∈ s, DifferentiableAt ℝ U (x t).1) (hUe : ∀ t ∈ s, fderiv ℝ U (x t).1 e = 0)
    (hx : ∀ t ∈ s, HasDerivAt x ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
      (freeParticleHamiltonian m + U ∘ Prod.fst) (x t)) t)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    galileanBoost m e t₀ (x t₀) = galileanBoost m e t₁ (x t₁) := by
  -- Along the solution the boost has derivative `∂_t F + {H, F_t} = t DU(e) = 0`.
  have hderiv (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun u ↦ galileanBoost m e u (x u)) 0 t := by
    have h := SymplecticForm.hasDerivAt_apply_of_hasDerivAt_hamiltonianVectorField
      (strongDualCotangentSymplecticForm (V := E))
      (H := fun _ ↦ freeParticleHamiltonian m + U ∘ Prod.fst)
      (differentiable_uncurry_galileanBoost m e _) (hx t ht)
    rwa [timeFDeriv_add_poissonBracket_galileanBoost hm e t (hU t ht), hUe t ht, mul_zero] at h
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) h₀ h₁

/-- **The boost is conserved exactly for potentials invariant in its direction.** For a particle
of nonzero mass `m` in a differentiable potential `U` whose time-suspended Hamiltonian vector
field is globally Lipschitz, the Galilean boost in the direction `e` is constant along the
Hamiltonian evolution, `F(t, Φ_{s,t} x) = F(s, x)`, exactly when `DU(q)(e) = 0` for every `q`. -/
theorem forall_galileanBoost_timeDependentHamiltonianFlow_eq_iff {m : ℝ} (hm : m ≠ 0) (e : E)
    {U : E → ℝ} (hU : Differentiable ℝ U) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((strongDualCotangentSymplecticForm (V := E)).timeDependentHamiltonianSuspension
        fun _ ↦ freeParticleHamiltonian m + U ∘ Prod.fst)) :
    (∀ s t x, galileanBoost m e t
        ((strongDualCotangentSymplecticForm (V := E)).timeDependentHamiltonianFlow _ hX s t x) =
          galileanBoost m e s x) ↔
      ∀ q, fderiv ℝ U q e = 0 := by
  have hrate (t : ℝ) (x : E × StrongDual ℝ E) :=
    timeFDeriv_add_poissonBracket_galileanBoost hm e t (hU x.1)
  rw [SymplecticForm.forall_apply_timeDependentHamiltonianFlow_eq_iff _ hX
    (differentiable_uncurry_galileanBoost m e)]
  simp only [hrate]
  refine ⟨fun h q ↦ ?_, fun h t x ↦ by rw [h, mul_zero]⟩
  simpa using h 1 (q, 0)

/-! ### The free particle -/

/-- **The free-particle boost satisfies the conservation criterion.** For the free particle of
nonzero mass `m`, `∂_t F + {H, F_t} = -p(e) + p(e) = 0`. -/
theorem timeFDeriv_add_poissonBracket_galileanBoost_freeParticleHamiltonian {m : ℝ} (hm : m ≠ 0)
    (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    timeFDeriv (uncurry (galileanBoost m e)) t x +
        (strongDualCotangentSymplecticForm (V := E)).poissonBracket
          (freeParticleHamiltonian m) (galileanBoost m e t) x = 0 := by
  simpa using timeFDeriv_add_poissonBracket_galileanBoost hm e t (U := 0) (x := x)
    (differentiableAt_const 0)

/-- For the free particle, the criterion with the opposite sign evaluates the boost to
`∂_t F - {H, F_t} = -2 p(e)`. -/
theorem timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian {m : ℝ} (hm : m ≠ 0)
    (e : E) (t : ℝ) (x : E × StrongDual ℝ E) :
    timeFDeriv (uncurry (galileanBoost m e)) t x -
        (strongDualCotangentSymplecticForm (V := E)).poissonBracket
          (freeParticleHamiltonian m) (galileanBoost m e t) x = -(2 * x.2 e) := by
  simpa using timeFDeriv_sub_poissonBracket_galileanBoost hm e t (U := 0) (x := x)
    (differentiableAt_const 0)

/-- **The opposite sign convention rejects the boost.** For the free particle of nonzero mass and
a direction `e ≠ 0`, the identity `∂_t F - {H, F_t} = 0` fails at the state `(0, e♭)`, where
`p(e) = ‖e‖² ≠ 0`; so a conservation criterion with this sign would wrongly reject the conserved
Galilean boost. -/
theorem not_forall_timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian_eq_zero
    {m : ℝ} (hm : m ≠ 0) {e : E} (he : e ≠ 0) :
    ¬ ∀ t x, timeFDeriv (uncurry (galileanBoost m e)) t x -
        (strongDualCotangentSymplecticForm (V := E)).poissonBracket
          (freeParticleHamiltonian m) (galileanBoost m e t) x = 0 := by
  intro h
  have h₀ := h 0 (0, toDual ℝ E e)
  rw [timeFDeriv_sub_poissonBracket_galileanBoost_freeParticleHamiltonian hm,
    toDual_apply_apply] at h₀
  simp [he] at h₀

end FiniteDimensional

end TauCeti
