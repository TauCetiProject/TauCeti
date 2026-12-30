/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.HeisenbergEvolution
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Time-dependent Heisenberg evolution and Duhamel identity for quantum spin systems

For a family of interactions `Φ : ℝ → Interaction ℂ L S` on a finite region `Λ`, the two-time
propagator `QuantumSpin.Interaction.timeEvolutionPropagator Φ Λ s t` is the Schrödinger
propagator `TauCeti.hamiltonianPropagator` of the shifted local-Hamiltonian path
`r ↦ (Φ (s + r)).localHamiltonian Λ` at time scale `1` and time `t - s`.
The corresponding Heisenberg evolution `QuantumSpin.Interaction.timeEvolution Φ Λ s t` is
`TauCeti.heisenbergEvolution (fun r => (Φ r).localHamiltonian Λ) s t`, bundled as a `ℂ`-linear
map on `Matrix (Λ → S) (Λ → S) ℂ` with the Euclidean (`ℓ²`) operator norm.

This file specializes the general C⋆-algebra evolution and Duhamel API from
`TauCeti.Analysis.CStarAlgebra.HeisenbergEvolution` to quantum spin interactions and adds the
support-dependent restriction identity `timeEvolution_restrict`, showing that restricting `Φ` to
`Λ₁ ⊆ Λ₂` preserves the evolution of observables localized in `Λ₁`.

## Main definitions

* `QuantumSpin.Interaction.timeEvolutionPropagator`: `U(s, t)` as a `hamiltonianPropagator`.
* `QuantumSpin.Interaction.timeEvolution`: `τ_{s,t}(X) = U(s, t)ᴴ X U(s, t)` as a `ℂ`-linear map.

## Main results

* `QuantumSpin.Interaction.timeEvolutionPropagator_mem_unitary`,
  `QuantumSpin.Interaction.hasDerivAt_timeEvolutionPropagator`,
  `QuantumSpin.Interaction.eq_timeEvolutionPropagator_mul`: unitarity, ODE, and uniqueness.
* `QuantumSpin.Interaction.timeEvolution_timeEvolution`: the cocycle law
  `τ_{s,r} ∘ τ_{r,t} = τ_{s,t}`.
* `QuantumSpin.Interaction.timeEvolution_const`: agreement with `Interaction.localDynamics` for
  constant interactions.
* `QuantumSpin.Interaction.timeEvolution_restrict`: restriction compatibility on `Λ₁ ⊆ Λ₂`.
* `QuantumSpin.Interaction.timeEvolution_sub_timeEvolution_eq_integral` and
  `QuantumSpin.Interaction.norm_timeEvolution_sub_timeEvolution_le_integral`: the Duhamel identity
  and integral comparison bound
  `‖τ_Φ(s, t)(Y) - τ_Ψ(s, t)(Y)‖ ≤ |∫_s^t ∑_{Z ⊆ Λ} ‖[τ_Ψ(r, t)(Y), ι_Z(Φ r Z - Ψ r Z)]‖ dr|`.

## References

* B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Comm.
  Math. Phys. **265** (2006), 119–130.
-/

public section

noncomputable section

open Matrix Complex NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedSpaceReal Matrix.l2OpNormedAlgebraReal

namespace TauCeti.QuantumSpin.Interaction

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The **two-time propagator** `U(s, t)` of `Φ : ℝ → Interaction ℂ L S` on `Λ`, defined as the
left Dyson series `hamiltonianPropagator (fun r => (Φ (s + r)).localHamiltonian Λ) 1 (t - s)` of
`r ↦ -i H_{Φ(s+r)}(Λ)` at time `t - s`. When `r ↦ (Φ r).localHamiltonian Λ` is continuous,
`U(s, t)` is unitary (`timeEvolutionPropagator_mem_unitary`) and solves
`∂_t U(s, t) = -i H_{Φ(t)}(Λ) U(s, t)` with `U(s, s) = 1` (`hasDerivAt_timeEvolutionPropagator`). -/
def timeEvolutionPropagator (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  hamiltonianPropagator (fun r => (Φ (s + r)).localHamiltonian Λ) 1 (t - s)

/-- Definitional unfolding of `timeEvolutionPropagator` in terms of `hamiltonianPropagator`. -/
theorem timeEvolutionPropagator_def (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    timeEvolutionPropagator Φ Λ s t =
      hamiltonianPropagator (fun r => (Φ (s + r)).localHamiltonian Λ) 1 (t - s) :=
  (rfl)

/-- The **finite-volume Heisenberg evolution** `τ_{s,t}(X) = U(s, t)ᴴ X U(s, t)` associated with
`Φ : ℝ → Interaction ℂ L S` on `Λ`, bundled as a `ℂ`-linear map via
`heisenbergEvolution (fun r => (Φ r).localHamiltonian Λ) s t`. When `r ↦ (Φ r).localHamiltonian Λ`
is continuous, it is a unitary `*`-automorphism solving the Heisenberg equation
`∂_t τ_{s,t}(X) = i τ_{s,t}([H_{Φ(t)}(Λ), X])` (`hasDerivAt_timeEvolution`). -/
def timeEvolution (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
  heisenbergEvolution (fun r => (Φ r).localHamiltonian Λ) s t

/-- Evaluation of `timeEvolution` at an observable `X`. -/
theorem timeEvolution_apply (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X =
      (timeEvolutionPropagator Φ Λ s t)ᴴ * X * timeEvolutionPropagator Φ Λ s t := by
  simp only [timeEvolution, timeEvolutionPropagator, heisenbergEvolution_apply,
    star_eq_conjTranspose]

/-- At equal times `s = t`, the propagator is the identity matrix. -/
@[simp]
theorem timeEvolutionPropagator_self (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s : ℝ) :
    timeEvolutionPropagator Φ Λ s s = 1 := by
  simp [timeEvolutionPropagator_def]

/-- At equal times `s = t`, the Heisenberg evolution is the identity. -/
@[simp]
theorem timeEvolution_self (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) : timeEvolution Φ Λ s s X = X := by
  simp [timeEvolution]

/-- For a continuous local Hamiltonian path, the propagator `U(s, t)` is unitary. -/
theorem timeEvolutionPropagator_mem_unitary {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    timeEvolutionPropagator Φ Λ s t ∈ unitary (Matrix (Λ → S) (Λ → S) ℂ) :=
  hamiltonianPropagator_mem_unitary (hΦ.comp (continuous_const_add s))
    (fun r => ((Φ (s + r)).isHermitian_localHamiltonian Λ).isSelfAdjoint) 1 (t - s)

/-- For a continuous local Hamiltonian path, the propagator solves
`∂_t U(s, t) = -i H_{Φ(t)}(Λ) U(s, t)`. -/
theorem hasDerivAt_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    HasDerivAt (fun r => timeEvolutionPropagator Φ Λ s r)
      (((-Complex.I) • (Φ t).localHamiltonian Λ) * timeEvolutionPropagator Φ Λ s t) t := by
  have hd := (hasDerivAt_hamiltonianPropagator (hΦ.comp (continuous_const_add s)) 1 (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  simpa [timeEvolutionPropagator_def, add_sub_cancel, smul_mul_assoc] using! hd

/-- For a continuous local Hamiltonian path, the adjoint propagator solves
`∂_t U(s, t)ᴴ = U(s, t)ᴴ (i H_{Φ(t)}(Λ))`. -/
theorem hasDerivAt_conjTranspose_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    HasDerivAt (fun r => (timeEvolutionPropagator Φ Λ s r)ᴴ)
      ((timeEvolutionPropagator Φ Λ s t)ᴴ * (Complex.I • (Φ t).localHamiltonian Λ)) t := by
  have hd := (hasDerivAt_star_hamiltonianPropagator (hΦ.comp (continuous_const_add s))
    (fun r => ((Φ (s + r)).isHermitian_localHamiltonian Λ).isSelfAdjoint) 1 (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  simpa [timeEvolutionPropagator_def, star_eq_conjTranspose, add_sub_cancel] using! hd

/-- For a continuous local Hamiltonian path, the propagator `t ↦ U(s, t)` is continuous. -/
theorem continuous_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ) :
    Continuous fun t => timeEvolutionPropagator Φ Λ s t :=
  (continuous_hamiltonianPropagator (hΦ.comp (continuous_const_add s)) 1).comp
    (continuous_id.sub continuous_const)

/-- **ODE uniqueness for the propagator.** Any solution `f` of
`f' r = -i H_{Φ(r)}(Λ) f(r)` satisfies `f t = U(s, t) * f s`. -/
theorem eq_timeEvolutionPropagator_mul {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ)
    {f : ℝ → Matrix (Λ → S) (Λ → S) ℂ}
    (hf : ∀ r, HasDerivAt f (((-Complex.I) • (Φ r).localHamiltonian Λ) * f r) r) (t : ℝ) :
    f t = timeEvolutionPropagator Φ Λ s t * f s := by
  have h := eq_hamiltonianPropagator_mul (hΦ.comp (continuous_const_add s)) (T := 1)
    (f := fun u => f (s + u)) (fun u => by
      simpa [smul_mul_assoc] using! (hf (s + u)).comp_const_add s u) (t - s)
  simpa [timeEvolutionPropagator_def, Function.comp_def, add_sub_cancel] using h

/-- **Propagator cocycle identity:** `U(r, t) * U(s, r) = U(s, t)`. -/
theorem timeEvolutionPropagator_mul_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ) :
    timeEvolutionPropagator Φ Λ r t * timeEvolutionPropagator Φ Λ s r =
      timeEvolutionPropagator Φ Λ s t := by
  have h := hamiltonianPropagator_add (hΦ.comp (continuous_const_add s)) 1 (r - s) (t - r)
  dsimp only [Function.comp_def] at h
  have h1 : (r - s) + (t - r) = t - s := by ring
  have h2 : (fun u => (Φ (s + ((r - s) + u))).localHamiltonian Λ) =
      fun u => (Φ (r + u)).localHamiltonian Λ := by
    ext u; congr 2; ring
  rw [h1, h2] at h
  exact h.symm

/-- For a constant interaction `Φ`, the propagator is `exp(-i(t - s) H_Φ(Λ))`. -/
@[simp]
theorem timeEvolutionPropagator_const (Φ : Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    timeEvolutionPropagator (fun _ => Φ) Λ s t =
      exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • Φ.localHamiltonian Λ) := by
  simp only [timeEvolutionPropagator_def, hamiltonianPropagator_const, Complex.ofReal_one, one_mul]
  congr 2; ring

/-- For `Λ₁ ⊆ Λ₂`, the propagator of `Φ.restrict Λ₁` on `Λ₂` equals the inclusion of the
propagator of `Φ` on `Λ₁`. -/
theorem timeEvolutionPropagator_restrict {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ₁) (h : Λ₁ ⊆ Λ₂) (s t : ℝ) :
    timeEvolutionPropagator (fun r => (Φ r).restrict Λ₁) Λ₂ s t =
      inclusion h (timeEvolutionPropagator Φ Λ₁ s t) := by
  have hΦ₂ : Continuous fun r => ((Φ r).restrict Λ₁).localHamiltonian Λ₂ := by
    simp_rw [localHamiltonian_restrict _ h]
    exact (continuous_inclusion h).comp hΦ
  let incL : Matrix (Λ₁ → S) (Λ₁ → S) ℂ →L[ℝ] Matrix (Λ₂ → S) (Λ₂ → S) ℂ :=
    ((inclusion (S := S) (R := ℂ) h).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hincL (M : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) : incL M = inclusion h M := rfl
  have hf : ∀ r, HasDerivAt (fun u => inclusion h (timeEvolutionPropagator Φ Λ₁ s u))
      (((-Complex.I) • ((Φ r).restrict Λ₁).localHamiltonian Λ₂) *
        inclusion h (timeEvolutionPropagator Φ Λ₁ s r)) r := fun r => by
    have hc := incL.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_timeEvolutionPropagator hΦ s r)
    refine hc.congr_deriv ?_
    rw [hincL, map_mul, localHamiltonian_restrict _ h, map_smul]
  have heq := eq_timeEvolutionPropagator_mul hΦ₂ s hf t
  simpa [timeEvolutionPropagator_self, map_one] using heq.symm

/-- **Cocycle law for the Heisenberg evolution:** `τ_{s,r}(τ_{r,t}(X)) = τ_{s,t}(X)`. -/
theorem timeEvolution_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s r (timeEvolution Φ Λ r t X) = timeEvolution Φ Λ s t X :=
  heisenbergEvolution_heisenbergEvolution hΦ s r t X

/-- For a constant interaction `Φ`, `timeEvolution` coincides with `Φ.localDynamics`. -/
@[simp]
theorem timeEvolution_const (Φ : Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun _ => Φ) Λ s t X = Φ.localDynamics Λ (Multiplicative.ofAdd (t - s)) X := by
  rw [timeEvolution, localDynamics_apply, toAdd_ofAdd]
  exact heisenbergEvolution_const ((Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X

/-- Specialization of `timeEvolution_const` to initial time `s = 0`. -/
theorem timeEvolution_zero_const (Φ : Interaction ℂ L S) (Λ : Finset L) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun _ => Φ) Λ 0 t X = Φ.localDynamics Λ (Multiplicative.ofAdd t) X := by
  simp

/-- Shifting time by `s` reduces `τ_{s,t}` to the evolution of `r ↦ Φ (s + r)` from `0` to
`t - s`. -/
theorem timeEvolution_shift (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X = timeEvolution (fun r => Φ (s + r)) Λ 0 (t - s) X :=
  heisenbergEvolution_shift (fun r => (Φ r).localHamiltonian Λ) s t X

/-- Running the evolution of `r ↦ -(Φ (-r))` from `0` to `-t` equals running that of `Φ` from `0`
to `t`. -/
theorem timeEvolution_neg_comp_neg {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun r => -(Φ (-r))) Λ 0 (-t) X = timeEvolution Φ Λ 0 t X := by
  simp only [timeEvolution, localHamiltonian_neg]
  exact heisenbergEvolution_neg_comp_neg hΦ t X

/-- For a continuous local Hamiltonian path, the Heisenberg evolution preserves the identity. -/
@[simp]
theorem timeEvolution_one {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    timeEvolution Φ Λ s t 1 = 1 :=
  heisenbergEvolution_one hΦ (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t

/-- For a continuous local Hamiltonian path, the Heisenberg evolution is isometric in the
Euclidean (`ℓ²`) operator norm. -/
@[simp]
theorem norm_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t X‖ = ‖X‖ :=
  norm_heisenbergEvolution hΦ (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X

/-- For a continuous local Hamiltonian path, the Heisenberg evolution is multiplicative. -/
theorem timeEvolution_mul {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (X * Y) = timeEvolution Φ Λ s t X * timeEvolution Φ Λ s t Y :=
  heisenbergEvolution_mul hΦ (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X Y

/-- The Heisenberg evolution commutes with conjugate transposition. -/
@[simp]
theorem timeEvolution_conjTranspose (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    (timeEvolution Φ Λ s t X)ᴴ = timeEvolution Φ Λ s t Xᴴ := by
  simpa only [timeEvolution, star_eq_conjTranspose] using
    star_heisenbergEvolution (fun r => (Φ r).localHamiltonian Λ) s t X

/-- **Heisenberg equation:** for a continuous local Hamiltonian path,
`∂_t τ_{s,t}(X) = i τ_{s,t}([H_{Φ(t)}(Λ), X])`. -/
theorem hasDerivAt_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    HasDerivAt (fun r => timeEvolution Φ Λ s r X)
      (Complex.I • timeEvolution Φ Λ s t
        ((Φ t).localHamiltonian Λ * X - X * (Φ t).localHamiltonian Λ)) t :=
  hasDerivAt_heisenbergEvolution hΦ
    (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X

/-- Continuity of `t ↦ τ_{s,t}(Y t)` in the second time argument for a continuous observable path
`Y`. -/
theorem continuous_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ)
    {Y : ℝ → Matrix (Λ → S) (Λ → S) ℂ} (hY : Continuous Y) :
    Continuous fun t => timeEvolution Φ Λ s t (Y t) :=
  continuous_heisenbergEvolution hΦ s hY

/-- Conjugating `τ_{s,t}(X)` by the forward propagator `U(s, r)` yields `τ_{r,t}(X)`. -/
theorem timeEvolutionPropagator_conj_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolutionPropagator Φ Λ s r * timeEvolution Φ Λ s t X *
        (timeEvolutionPropagator Φ Λ s r)ᴴ =
      timeEvolution Φ Λ r t X := by
  simpa only [timeEvolutionPropagator_def, timeEvolution, star_eq_conjTranspose] using
    hamiltonianPropagator_conj_heisenbergEvolution hΦ
      (fun u => ((Φ u).isHermitian_localHamiltonian Λ).isSelfAdjoint) s r t X

/-- Continuity of `r ↦ τ_{r,t}(X)` in the first time argument. -/
theorem continuous_timeEvolution_left {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    Continuous fun r => timeEvolution Φ Λ r t X :=
  continuous_heisenbergEvolution_left hΦ
    (fun u => ((Φ u).isHermitian_localHamiltonian Λ).isSelfAdjoint) t X

/-- **Restriction compatibility:** for `Λ₁ ⊆ Λ₂`, the evolution on `Λ₂` of `Φ.restrict Λ₁` agrees
on observables localized in `Λ₁` with the included evolution on `Λ₁`. -/
theorem timeEvolution_restrict {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ₁) (h : Λ₁ ⊆ Λ₂) (s t : ℝ)
    (X : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) :
    timeEvolution (fun r => (Φ r).restrict Λ₁) Λ₂ s t (inclusion h X) =
      inclusion h (timeEvolution Φ Λ₁ s t X) := by
  simp only [timeEvolution_apply, timeEvolutionPropagator_restrict hΦ h s t,
    ← star_eq_conjTranspose, ← map_star, ← map_mul]

/-- **Duhamel identity for finite-volume evolutions.** For continuous local Hamiltonian paths
generated by `Φ` and `Ψ` on `Λ`,
`τ_Φ(s, t)(Y) - τ_Ψ(s, t)(Y) = ∫_s^t τ_Φ(s, r)(i [H_Φ(Λ) - H_Ψ(Λ), τ_Ψ(r, t)(Y)]) dr`. -/
theorem timeEvolution_sub_timeEvolution_eq_integral {Φ Ψ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ)
    (hΨ : Continuous fun r => (Ψ r).localHamiltonian Λ) (s t : ℝ)
    (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t Y - timeEvolution Ψ Λ s t Y =
      ∫ r in s..t, timeEvolution Φ Λ s r
        (Complex.I • (((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) *
            timeEvolution Ψ Λ r t Y -
          timeEvolution Ψ Λ r t Y * ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ))) :=
  heisenbergEvolution_sub_heisenbergEvolution_eq_integral hΦ hΨ
    (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint)
    (fun r => ((Ψ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t Y

/-- **Duhamel comparison of finite-volume evolutions.** For interaction paths `Φ` and `Ψ` with
continuous terms on `Λ` and any observable `Y ∈ A_Λ`,
`‖τ_Φ(s, t)(Y) - τ_Ψ(s, t)(Y)‖ ≤ |∫_s^t ∑_{Z ⊆ Λ} ‖[τ_Ψ(r, t)(Y), ι_Z(Φ r Z - Ψ r Z)]‖ dr|`. -/
theorem norm_timeEvolution_sub_timeEvolution_le_integral {Φ Ψ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z)
    (hΨterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Ψ r Z)
    (s t : ℝ) (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t Y - timeEvolution Ψ Λ s t Y‖ ≤
      |∫ r in s..t, ∑ Z ∈ Λ.powerset.attach,
        ‖timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
            timeEvolution Ψ Λ r t Y‖| := by
  have hΦ := continuous_localHamiltonian hΦterm
  have hΨ := continuous_localHamiltonian hΨterm
  have hτc := continuous_timeEvolution_left hΨ t Y
  have hcr : Continuous fun r => ∑ Z ∈ Λ.powerset.attach,
      ‖timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
        inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
          timeEvolution Ψ Λ r t Y‖ :=
    continuous_finsetSum _ fun Z _ => continuous_norm.comp <| by
      have hΔ : Continuous fun r =>
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) :=
        (continuous_inclusion _).comp ((hΦterm Z.val Z.property).sub (hΨterm Z.val Z.property))
      exact (hτc.mul hΔ).sub (hΔ.mul hτc)
  rw [timeEvolution_sub_timeEvolution_eq_integral hΦ hΨ s t Y]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall fun r => ?_)
    (hcr.intervalIntegrable s t)
  rw [norm_timeEvolution hΦ s r, norm_smul, Complex.norm_I, one_mul, norm_sub_rev,
    ← localHamiltonian_sub, localHamiltonian_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

end TauCeti.QuantumSpin.Interaction
