/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.HamiltonianPropagator
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Two-time Heisenberg evolution and Duhamel identity in a C⋆-algebra

For a family of Hamiltonians `H : ℝ → B` in a complete normed complex star algebra `B`, the
two-time Schrödinger propagator from `s` to `t` is
`U(s, t) = TauCeti.hamiltonianPropagator (fun r => H (s + r)) 1 (t - s)`.
The corresponding **two-time Heisenberg evolution** is the `ℂ`-linear map
`TauCeti.heisenbergEvolution H s t x = U(s, t)⋆ * x * U(s, t)`.

When `H` is continuous and pointwise self-adjoint, `U(s, t)` is unitary, so
`heisenbergEvolution H s t` is a unital multiplicative star-preserving map obeying the cocycle law
`τ_{s,r} ∘ τ_{r,t} = τ_{s,t}`, the Heisenberg equation `∂_t τ_{s,t}(x) = i τ_{s,t}([H(t), x])`, and
the Duhamel comparison identity
`τ_{H₁}(s, t)(x) - τ_{H₂}(s, t)(x) = ∫_s^t τ_{H₁}(s, r)(i [H₁(r) - H₂(r), τ_{H₂}(r, t)(x)]) dr`.
In a C⋆-ring, `τ_{s,t}` is isometric, yielding the integral norm bound
`‖τ_{H₁}(s, t)(x) - τ_{H₂}(s, t)(x)‖ ≤ |∫_s^t ‖[τ_{H₂}(r, t)(x), H₁(r) - H₂(r)]‖ dr|`.

## Main definitions

* `TauCeti.heisenbergEvolution`: `x ↦ U(s, t)⋆ x U(s, t)` bundled as a `ℂ`-linear map.

## Main results

* `TauCeti.heisenbergEvolution_heisenbergEvolution`: the cocycle law `τ_{s,r} ∘ τ_{r,t} = τ_{s,t}`.
* `TauCeti.heisenbergEvolution_const`: for a constant self-adjoint `h`,
  `τ_{s,t}(x) = exp(i(t - s)h) x exp(-i(t - s)h)`.
* `TauCeti.hasDerivAt_heisenbergEvolution`: the Heisenberg equation
  `∂_t τ_{s,t}(x) = i τ_{s,t}([H(t), x])`.
* `TauCeti.hamiltonianPropagator_conj_heisenbergEvolution`:
  `U(s, r) τ_{s,t}(x) U(s, r)⋆ = τ_{r,t}(x)`.
* `TauCeti.heisenbergEvolution_sub_heisenbergEvolution_eq_integral`: the Duhamel identity.
* `TauCeti.norm_heisenbergEvolution` and
  `TauCeti.norm_heisenbergEvolution_sub_heisenbergEvolution_le`: isometry and Duhamel norm bound
  in a C⋆-ring.
-/

public section

noncomputable section

open Complex NormedSpace intervalIntegral

namespace TauCeti

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]

/-- The **two-time Heisenberg evolution** `τ_{s,t}(x) = U(s, t)⋆ x U(s, t)` associated with a
family of Hamiltonians `H : ℝ → B`, bundled as a `ℂ`-linear map, where
`U(s, t) = hamiltonianPropagator (fun r => H (s + r)) 1 (t - s)` is the left Dyson series of
`r ↦ -i H(s + r)` at `t - s`. When `H` is continuous and pointwise self-adjoint, `U(s, t)` is
unitary (`hamiltonianPropagator_mem_unitary`) and `τ_{s,t}` solves the Heisenberg equation
`∂_t τ_{s,t}(x) = i τ_{s,t}([H(t), x])` (`hasDerivAt_heisenbergEvolution`). -/
def heisenbergEvolution (H : ℝ → B) (s t : ℝ) : B →ₗ[ℂ] B :=
  LinearMap.mulLeftRight ℂ
    (star (hamiltonianPropagator (fun r => H (s + r)) 1 (t - s)),
      hamiltonianPropagator (fun r => H (s + r)) 1 (t - s))

/-- Evaluation of `heisenbergEvolution` at an element `x`. -/
theorem heisenbergEvolution_apply (H : ℝ → B) (s t : ℝ) (x : B) :
    heisenbergEvolution H s t x =
      star (hamiltonianPropagator (fun r => H (s + r)) 1 (t - s)) * x *
        hamiltonianPropagator (fun r => H (s + r)) 1 (t - s) :=
  (rfl)

/-- At equal times `s = t`, the Heisenberg evolution is the identity. -/
@[simp]
theorem heisenbergEvolution_self (H : ℝ → B) (s : ℝ) (x : B) :
    heisenbergEvolution H s s x = x := by
  simp [heisenbergEvolution_apply]

/-- The Heisenberg evolution commutes with the star operation. -/
@[simp]
theorem star_heisenbergEvolution (H : ℝ → B) (s t : ℝ) (x : B) :
    star (heisenbergEvolution H s t x) = heisenbergEvolution H s t (star x) := by
  simp only [heisenbergEvolution_apply, star_mul, star_star, mul_assoc]

/-- Shifting time by `s` reduces `τ_{s,t}` to the evolution of `r ↦ H (s + r)` from `0` to
`t - s`. -/
theorem heisenbergEvolution_shift (H : ℝ → B) (s t : ℝ) (x : B) :
    heisenbergEvolution H s t x = heisenbergEvolution (fun r => H (s + r)) 0 (t - s) x := by
  simp [heisenbergEvolution_apply]

variable [CompleteSpace B] {H H₁ H₂ : ℝ → B}

omit [StarRing B] in
private theorem propagator_mul_propagator (hH : Continuous H) (s r t : ℝ) :
    hamiltonianPropagator (fun u => H (r + u)) 1 (t - r) *
        hamiltonianPropagator (fun u => H (s + u)) 1 (r - s) =
      hamiltonianPropagator (fun u => H (s + u)) 1 (t - s) := by
  have h := hamiltonianPropagator_add (hH.comp (continuous_const_add s)) 1 (r - s) (t - r)
  dsimp only [Function.comp_def] at h
  have h1 : (r - s) + (t - r) = t - s := by ring
  have h2 : (fun u => H (s + ((r - s) + u))) = fun u => H (r + u) := by
    ext u; congr 1; ring
  rw [h1, h2] at h
  exact h.symm

/-- **Cocycle law for the Heisenberg evolution:** for a continuous family `H`,
`τ_{s,r}(τ_{r,t}(x)) = τ_{s,t}(x)`. -/
theorem heisenbergEvolution_heisenbergEvolution (hH : Continuous H) (s r t : ℝ) (x : B) :
    heisenbergEvolution H s r (heisenbergEvolution H r t x) = heisenbergEvolution H s t x := by
  simp only [heisenbergEvolution_apply, ← propagator_mul_propagator hH s r t, star_mul, mul_assoc]

/-- Running the Heisenberg evolution of `r ↦ -H (-r)` from `0` to `-t` equals running that of
`H` from `0` to `t`. -/
theorem heisenbergEvolution_neg_comp_neg (hH : Continuous H) (t : ℝ) (x : B) :
    heisenbergEvolution (fun r => -H (-r)) 0 (-t) x = heisenbergEvolution H 0 t x := by
  simp only [heisenbergEvolution_apply, zero_add, sub_zero,
    hamiltonianPropagator_neg_comp_neg hH 1 (-t), neg_neg]

/-- The Heisenberg evolution of a continuous family is jointly continuous with any continuous
observable path in its second time argument. -/
theorem continuous_heisenbergEvolution [ContinuousStar B] (hH : Continuous H) (s : ℝ)
    {x : ℝ → B} (hx : Continuous x) :
    Continuous fun t => heisenbergEvolution H s t (x t) := by
  have hUc : Continuous fun t => hamiltonianPropagator (fun r => H (s + r)) 1 (t - s) :=
    (continuous_hamiltonianPropagator (hH.comp (continuous_const_add s)) 1).comp
      (continuous_id.sub continuous_const)
  simp_rw [heisenbergEvolution_apply]
  exact (hUc.star.mul hx).mul hUc

section SelfAdjoint

variable [StarModule ℂ B] [ContinuousStar B]

/-- For a constant self-adjoint Hamiltonian `h`, the Heisenberg evolution is
`τ_{s,t}(x) = exp(i(t - s)h) x exp(-i(t - s)h)`. -/
theorem heisenbergEvolution_const {h : B} (hh : IsSelfAdjoint h) (s t : ℝ) (x : B) :
    heisenbergEvolution (fun _ => h) s t x =
      exp ((I * ((t - s : ℝ) : ℂ)) • h) * x * exp (-(I * ((t - s : ℝ) : ℂ)) • h) := by
  simp only [heisenbergEvolution_apply, hamiltonianPropagator_const, Complex.ofReal_one, one_mul,
    neg_smul, star_exp, star_neg, star_smul, hh.star_eq]
  have hcoeff : star (((t - s : ℝ) : ℂ) * I) = -(I * ((t - s : ℝ) : ℂ)) := by
    simp [mul_comm]
  rw [hcoeff, neg_smul, neg_neg, mul_comm ((t - s : ℝ) : ℂ) I]

/-- For a continuous self-adjoint family, the Heisenberg evolution fixes `1`. -/
@[simp]
theorem heisenbergEvolution_one (hH : Continuous H) (hsa : ∀ r, IsSelfAdjoint (H r))
    (s t : ℝ) : heisenbergEvolution H s t 1 = 1 := by
  rw [heisenbergEvolution_apply, mul_one]
  exact Unitary.star_mul_self_of_mem
    (hamiltonianPropagator_mem_unitary (hH.comp (continuous_const_add s))
      (fun r => hsa (s + r)) 1 (t - s))

/-- For a continuous self-adjoint family, the Heisenberg evolution is multiplicative. -/
theorem heisenbergEvolution_mul (hH : Continuous H) (hsa : ∀ r, IsSelfAdjoint (H r))
    (s t : ℝ) (x y : B) :
    heisenbergEvolution H s t (x * y) = heisenbergEvolution H s t x * heisenbergEvolution H s t y :=
  let U : unitary B :=
    ⟨hamiltonianPropagator (fun r => H (s + r)) 1 (t - s),
      hamiltonianPropagator_mem_unitary (hH.comp (continuous_const_add s))
        (fun r => hsa (s + r)) 1 (t - s)⟩
  by
    simpa [U, heisenbergEvolution_apply, Unitary.conjStarAlgAut_symm_apply] using
      map_mul (Unitary.conjStarAlgAut ℂ B U).symm x y

/-- Conjugating `τ_{s,t}(x)` by the forward propagator `U(s, r)` yields `τ_{r,t}(x)`. -/
theorem hamiltonianPropagator_conj_heisenbergEvolution (hH : Continuous H)
    (hsa : ∀ r, IsSelfAdjoint (H r)) (s r t : ℝ) (x : B) :
    hamiltonianPropagator (fun u => H (s + u)) 1 (r - s) * heisenbergEvolution H s t x *
        star (hamiltonianPropagator (fun u => H (s + u)) 1 (r - s)) =
      heisenbergEvolution H r t x := by
  let U : unitary B :=
    ⟨hamiltonianPropagator (fun u => H (s + u)) 1 (r - s),
      hamiltonianPropagator_mem_unitary (hH.comp (continuous_const_add s))
        (fun u => hsa (s + u)) 1 (r - s)⟩
  rw [show hamiltonianPropagator (fun u => H (s + u)) 1 (r - s) * heisenbergEvolution H s t x *
      star (hamiltonianPropagator (fun u => H (s + u)) 1 (r - s)) =
      Unitary.conjStarAlgAut ℂ B U (heisenbergEvolution H s t x) by
    rw [Unitary.conjStarAlgAut_apply]]
  rw [← heisenbergEvolution_heisenbergEvolution hH s r t x]
  have hsymm : heisenbergEvolution H s r (heisenbergEvolution H r t x) =
      (Unitary.conjStarAlgAut ℂ B U).symm (heisenbergEvolution H r t x) := by
    rw [heisenbergEvolution_apply, Unitary.conjStarAlgAut_symm_apply]
  rw [hsymm, (Unitary.conjStarAlgAut ℂ B U).apply_symm_apply]

/-- For a continuous self-adjoint family, the Heisenberg evolution `r ↦ τ_{r,t}(x)` is continuous
in its first time argument. -/
theorem continuous_heisenbergEvolution_left (hH : Continuous H) (hsa : ∀ r, IsSelfAdjoint (H r))
    (t : ℝ) (x : B) : Continuous fun r => heisenbergEvolution H r t x := by
  have hUc : Continuous fun r => hamiltonianPropagator (fun u => H (0 + u)) 1 (r - 0) :=
    (continuous_hamiltonianPropagator (hH.comp (continuous_const_add 0)) 1).comp
      (continuous_id.sub continuous_const)
  have heq : (fun r => heisenbergEvolution H r t x) =
      fun r => hamiltonianPropagator (fun u => H (0 + u)) 1 (r - 0) *
        heisenbergEvolution H 0 t x *
        star (hamiltonianPropagator (fun u => H (0 + u)) 1 (r - 0)) :=
    funext fun r => (hamiltonianPropagator_conj_heisenbergEvolution hH hsa 0 r t x).symm
  rw [heq]
  exact (hUc.mul continuous_const).mul hUc.star

omit [StarRing B] [CompleteSpace B] [StarModule ℂ B] [ContinuousStar B] in
private theorem heisenbergEvolution_deriv_alg (u u' h x : B) :
    (u' * (I • h)) * x * u + u' * x * ((-I) • (h * u)) = I • (u' * (h * x - x * h) * u) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_smul, mul_neg,
    smul_sub, mul_assoc]
  abel

/-- **Heisenberg equation:** for a continuous self-adjoint family `H`,
`∂_t τ_{s,t}(x) = i τ_{s,t}([H(t), x])`. -/
theorem hasDerivAt_heisenbergEvolution (hH : Continuous H) (hsa : ∀ r, IsSelfAdjoint (H r))
    (s t : ℝ) (x : B) :
    HasDerivAt (fun r => heisenbergEvolution H s r x)
      (I • heisenbergEvolution H s t (H t * x - x * H t)) t := by
  have hHs : Continuous fun r => H (s + r) := hH.comp (continuous_const_add s)
  have hsas : ∀ r, IsSelfAdjoint (H (s + r)) := fun r => hsa (s + r)
  have hd : HasDerivAt (fun r => hamiltonianPropagator (fun u => H (s + u)) 1 (r - s))
      ((-I) • (H t * hamiltonianPropagator (fun u => H (s + u)) 1 (t - s))) t := by
    have h := (hasDerivAt_hamiltonianPropagator hHs 1 (t - s)).scomp t
      ((hasDerivAt_id t).sub_const s)
    simpa [add_sub_cancel] using! h
  have hds : HasDerivAt (fun r => star (hamiltonianPropagator (fun u => H (s + u)) 1 (r - s)))
      (star (hamiltonianPropagator (fun u => H (s + u)) 1 (t - s)) * (I • H t)) t := by
    have h := (hasDerivAt_star_hamiltonianPropagator hHs hsas 1 (t - s)).scomp t
      ((hasDerivAt_id t).sub_const s)
    simpa [add_sub_cancel] using! h
  refine ((hds.mul_const x).mul hd).congr_deriv ?_
  simpa [heisenbergEvolution_apply] using! heisenbergEvolution_deriv_alg
    (hamiltonianPropagator (fun u => H (s + u)) 1 (t - s))
    (star (hamiltonianPropagator (fun u => H (s + u)) 1 (t - s))) (H t) x

omit [StarRing B] [CompleteSpace B] [StarModule ℂ B] [ContinuousStar B] in
private theorem duhamel_deriv_alg (U₁ U₁' h₁ h₂ y : B) :
    (U₁' * (I • h₁)) * y * U₁ + U₁' * ((-I) • h₂ * y + y * (I • h₂)) * U₁ +
        U₁' * y * ((-I) • h₁ * U₁) =
      U₁' * (I • ((h₁ - h₂) * y - y * (h₁ - h₂))) * U₁ := by
  have ht1 : (U₁' * (I • h₁)) * y * U₁ = I • (U₁' * h₁ * y * U₁) := by simp [mul_assoc]
  have ht2 : U₁' * ((-I) • h₂ * y + y * (I • h₂)) * U₁ =
      -(I • (U₁' * h₂ * y * U₁)) + I • (U₁' * y * h₂ * U₁) := by
    simp [mul_add, add_mul, mul_assoc]
  have ht3 : U₁' * y * ((-I) • h₁ * U₁) = -(I • (U₁' * y * h₁ * U₁)) := by simp [mul_assoc]
  have hr : U₁' * (I • ((h₁ - h₂) * y - y * (h₁ - h₂))) * U₁ =
      (I • (U₁' * h₁ * y * U₁) - I • (U₁' * h₂ * y * U₁)) -
      (I • (U₁' * y * h₁ * U₁) - I • (U₁' * y * h₂ * U₁)) := by
    simp [mul_sub, sub_mul, mul_assoc, smul_sub]
  rw [ht1, ht2, ht3, hr]; abel

private theorem hasDerivAt_duhamel_aux (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hsa₁ : ∀ r, IsSelfAdjoint (H₁ r)) (hsa₂ : ∀ r, IsSelfAdjoint (H₂ r))
    (s t : ℝ) (x : B) (r : ℝ) :
    HasDerivAt (fun u => heisenbergEvolution H₁ s u
        (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s) * heisenbergEvolution H₂ s t x *
          star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s))))
      (heisenbergEvolution H₁ s r
        (I • ((H₁ r - H₂ r) * heisenbergEvolution H₂ r t x -
          heisenbergEvolution H₂ r t x * (H₁ r - H₂ r)))) r := by
  have hconj := hamiltonianPropagator_conj_heisenbergEvolution hH₂ hsa₂ s r t x
  have hd₁ : HasDerivAt (fun u => hamiltonianPropagator (fun v => H₁ (s + v)) 1 (u - s))
      ((-I) • (H₁ r * hamiltonianPropagator (fun v => H₁ (s + v)) 1 (r - s))) r := by
    simpa [add_sub_cancel] using!
      (hasDerivAt_hamiltonianPropagator (hH₁.comp (continuous_const_add s)) 1 (r - s)).scomp r
        ((hasDerivAt_id r).sub_const s)
  have hds₁ : HasDerivAt (fun u => star (hamiltonianPropagator (fun v => H₁ (s + v)) 1 (u - s)))
      (star (hamiltonianPropagator (fun v => H₁ (s + v)) 1 (r - s)) * (I • H₁ r)) r := by
    simpa [add_sub_cancel] using!
      (hasDerivAt_star_hamiltonianPropagator (hH₁.comp (continuous_const_add s))
        (fun v => hsa₁ (s + v)) 1 (r - s)).scomp r ((hasDerivAt_id r).sub_const s)
  have hd₂ : HasDerivAt (fun u => hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s))
      ((-I) • (H₂ r * hamiltonianPropagator (fun v => H₂ (s + v)) 1 (r - s))) r := by
    simpa [add_sub_cancel] using!
      (hasDerivAt_hamiltonianPropagator (hH₂.comp (continuous_const_add s)) 1 (r - s)).scomp r
        ((hasDerivAt_id r).sub_const s)
  have hds₂ : HasDerivAt (fun u => star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s)))
      (star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (r - s)) * (I • H₂ r)) r := by
    simpa [add_sub_cancel] using!
      (hasDerivAt_star_hamiltonianPropagator (hH₂.comp (continuous_const_add s))
        (fun v => hsa₂ (s + v)) 1 (r - s)).scomp r ((hasDerivAt_id r).sub_const s)
  have hmid : HasDerivAt (fun u => hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s) *
      heisenbergEvolution H₂ s t x * star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (u - s)))
      ((-I) • H₂ r * heisenbergEvolution H₂ r t x + heisenbergEvolution H₂ r t x * (I • H₂ r)) r :=
    ((hd₂.mul_const _).mul hds₂).congr_deriv (by
      rw [← hconj]; simp only [smul_mul_assoc, mul_assoc])
  refine ((hds₁.mul hmid).mul hd₁).congr_deriv ?_
  have halg := duhamel_deriv_alg (hamiltonianPropagator (fun v => H₁ (s + v)) 1 (r - s))
    (star (hamiltonianPropagator (fun v => H₁ (s + v)) 1 (r - s)))
    (H₁ r) (H₂ r) (heisenbergEvolution H₂ r t x)
  rw [heisenbergEvolution_apply H₁ s r]
  simp only [Pi.mul_apply, hconj]
  simpa only [smul_mul_assoc, add_mul, mul_assoc] using! halg

/-- **Duhamel identity for two-time Heisenberg evolutions.** For continuous self-adjoint families
`H₁` and `H₂`,
`τ_{H₁}(s, t)(x) - τ_{H₂}(s, t)(x) = ∫_s^t τ_{H₁}(s, r)(i [H₁(r) - H₂(r), τ_{H₂}(r, t)(x)]) dr`. -/
theorem heisenbergEvolution_sub_heisenbergEvolution_eq_integral
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hsa₁ : ∀ r, IsSelfAdjoint (H₁ r)) (hsa₂ : ∀ r, IsSelfAdjoint (H₂ r))
    (s t : ℝ) (x : B) :
    heisenbergEvolution H₁ s t x - heisenbergEvolution H₂ s t x =
      ∫ r in s..t, heisenbergEvolution H₁ s r
        (I • ((H₁ r - H₂ r) * heisenbergEvolution H₂ r t x -
          heisenbergEvolution H₂ r t x * (H₁ r - H₂ r))) := by
  have hτc := continuous_heisenbergEvolution_left hH₂ hsa₂ t x
  have hcont_int : Continuous fun r => heisenbergEvolution H₁ s r
      (I • ((H₁ r - H₂ r) * heisenbergEvolution H₂ r t x -
        heisenbergEvolution H₂ r t x * (H₁ r - H₂ r))) :=
    continuous_heisenbergEvolution hH₁ s ((((hH₁.sub hH₂).mul hτc).sub
      (hτc.mul (hH₁.sub hH₂))).const_smul I)
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hasDerivAt_duhamel_aux hH₁ hH₂ hsa₁ hsa₂ s t x r)
    (hcont_int.intervalIntegrable s t)).symm
  have hht : heisenbergEvolution H₁ s t
      (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (t - s) * heisenbergEvolution H₂ s t x *
        star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (t - s))) =
      heisenbergEvolution H₁ s t x := by
    rw [hamiltonianPropagator_conj_heisenbergEvolution hH₂ hsa₂ s t t x, heisenbergEvolution_self]
  have hhs : heisenbergEvolution H₁ s s
      (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (s - s) * heisenbergEvolution H₂ s t x *
        star (hamiltonianPropagator (fun v => H₂ (s + v)) 1 (s - s))) =
      heisenbergEvolution H₂ s t x := by
    simp
  rwa [hht, hhs] at hftc

/-- In a C⋆-ring, the Heisenberg evolution of a continuous self-adjoint family is isometric. -/
@[simp]
theorem norm_heisenbergEvolution [CStarRing B] (hH : Continuous H)
    (hsa : ∀ r, IsSelfAdjoint (H r)) (s t : ℝ) (x : B) :
    ‖heisenbergEvolution H s t x‖ = ‖x‖ := by
  let U : unitary B :=
    ⟨hamiltonianPropagator (fun r => H (s + r)) 1 (t - s),
      hamiltonianPropagator_mem_unitary (hH.comp (continuous_const_add s))
        (fun r => hsa (s + r)) 1 (t - s)⟩
  simpa [U, heisenbergEvolution_apply] using CStarRing.norm_unitary_conj (star U) x

/-- **Duhamel norm estimate in a C⋆-ring.** For continuous self-adjoint families `H₁` and `H₂`,
`‖τ_{H₁}(s, t)(x) - τ_{H₂}(s, t)(x)‖ ≤ |∫_s^t ‖[τ_{H₂}(r, t)(x), H₁(r) - H₂(r)]‖ dr|`. -/
theorem norm_heisenbergEvolution_sub_heisenbergEvolution_le [CStarRing B]
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hsa₁ : ∀ r, IsSelfAdjoint (H₁ r)) (hsa₂ : ∀ r, IsSelfAdjoint (H₂ r))
    (s t : ℝ) (x : B) :
    ‖heisenbergEvolution H₁ s t x - heisenbergEvolution H₂ s t x‖ ≤
      |∫ r in s..t, ‖heisenbergEvolution H₂ r t x * (H₁ r - H₂ r) -
        (H₁ r - H₂ r) * heisenbergEvolution H₂ r t x‖| := by
  have hτc := continuous_heisenbergEvolution_left hH₂ hsa₂ t x
  have hcont : Continuous fun r => ‖heisenbergEvolution H₂ r t x * (H₁ r - H₂ r) -
      (H₁ r - H₂ r) * heisenbergEvolution H₂ r t x‖ :=
    ((hτc.mul (hH₁.sub hH₂)).sub ((hH₁.sub hH₂).mul hτc)).norm
  rw [heisenbergEvolution_sub_heisenbergEvolution_eq_integral hH₁ hH₂ hsa₁ hsa₂ s t x]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall fun r => ?_)
    (hcont.intervalIntegrable s t)
  rw [norm_heisenbergEvolution hH₁ hsa₁ s r, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]

end SelfAdjoint

end TauCeti
