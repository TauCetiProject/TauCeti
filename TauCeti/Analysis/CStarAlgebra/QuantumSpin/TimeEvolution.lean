/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.HeisenbergEvolution
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Ring.Basic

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
support-dependent restriction identity `timeEvolution_restrict`, showing that the evolution on
`Λ₂` of `Φ.restrict Λ₁` agrees, on observables localized in `Λ₁`, with the included evolution of
`Φ` on `Λ₁`.

## Main definitions

* `QuantumSpin.Interaction.timeEvolutionPropagator`: `U(s, t)` as a `hamiltonianPropagator`.
* `QuantumSpin.Interaction.timeEvolution`: `τ_{s,t}(X) = U(s, t)ᴴ X U(s, t)` as a `ℂ`-linear map.

## Main results

* `QuantumSpin.Interaction.hasDerivAt_timeEvolutionPropagator`,
  `QuantumSpin.Interaction.eq_timeEvolutionPropagator_mul`: ODE and uniqueness.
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

/-- Definitional unfolding of `timeEvolution` in terms of `heisenbergEvolution`. -/
theorem timeEvolution_def (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    timeEvolution Φ Λ s t = heisenbergEvolution (fun r => (Φ r).localHamiltonian Λ) s t :=
  (rfl)

/-- Evaluation of `timeEvolution` at an observable `X`. -/
theorem timeEvolution_apply (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X =
      (timeEvolutionPropagator Φ Λ s t)ᴴ * X * timeEvolutionPropagator Φ Λ s t := by
  simp only [timeEvolution_def, timeEvolutionPropagator_def, heisenbergEvolution_apply,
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
  simp [timeEvolution_def]

/-- For a continuous local Hamiltonian path, the propagator is unitary. -/
theorem timeEvolutionPropagator_mem_unitary {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    timeEvolutionPropagator Φ Λ s t ∈ unitary (Matrix (Λ → S) (Λ → S) ℂ) := by
  rw [timeEvolutionPropagator_def]
  exact hamiltonianPropagator_mem_unitary (hΦ.comp (continuous_const_add s))
    (fun r => ((Φ (s + r)).isHermitian_localHamiltonian Λ).isSelfAdjoint) 1 (t - s)

/-- **Cocycle law for the propagator:** for a continuous local Hamiltonian path,
`U(r, t) * U(s, r) = U(s, t)`. -/
@[simp]
theorem timeEvolutionPropagator_mul_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ) :
    timeEvolutionPropagator Φ Λ r t * timeEvolutionPropagator Φ Λ s r =
      timeEvolutionPropagator Φ Λ s t := by
  simp only [timeEvolutionPropagator_def]
  exact hamiltonianPropagator_comp_const_add_cocycle hΦ 1 s r t

/-- **Cocycle law for the Heisenberg evolution:** for a continuous local Hamiltonian path,
`τ_{s,r}(τ_{r,t}(X)) = τ_{s,t}(X)`. -/
@[simp]
theorem timeEvolution_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s r (timeEvolution Φ Λ r t X) = timeEvolution Φ Λ s t X := by
  simp only [timeEvolution_def]
  exact heisenbergEvolution_heisenbergEvolution hΦ s r t X

/-- For a continuous local Hamiltonian path, the Heisenberg evolution fixes `1`. -/
@[simp]
theorem timeEvolution_one {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    timeEvolution Φ Λ s t 1 = 1 := by
  rw [timeEvolution_def]
  exact heisenbergEvolution_one hΦ
    (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t

/-- For a continuous local Hamiltonian path, the propagator solves
`∂_t U(s, t) = -i H_{Φ(t)}(Λ) U(s, t)`. -/
theorem hasDerivAt_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    HasDerivAt (fun r => timeEvolutionPropagator Φ Λ s r)
      (((-Complex.I) • (Φ t).localHamiltonian Λ) * timeEvolutionPropagator Φ Λ s t) t := by
  simpa [timeEvolutionPropagator_def, smul_mul_assoc] using
    hasDerivAt_hamiltonianPropagator_comp_const_add_sub hΦ 1 s t

/-- **ODE uniqueness for the propagator.** Any solution `f` of
`f' r = -i H_{Φ(r)}(Λ) f(r)` satisfies `f t = U(s, t) * f s`. -/
theorem eq_timeEvolutionPropagator_mul {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ)
    {f : ℝ → Matrix (Λ → S) (Λ → S) ℂ}
    (hf : ∀ r, HasDerivAt f (((-Complex.I) • (Φ r).localHamiltonian Λ) * f r) r) (t : ℝ) :
    f t = timeEvolutionPropagator Φ Λ s t * f s := by
  rw [timeEvolutionPropagator_def]
  exact eq_hamiltonianPropagator_comp_const_add_sub_mul hΦ (T := 1) s
    (fun r => (hf r).congr_deriv (by simp)) t

/-- For `Λ₁ ⊆ Λ₂`, the propagator of `Φ.restrict Λ₁` on `Λ₂` equals the inclusion of the
propagator of `Φ` on `Λ₁`. -/
@[simp]
theorem timeEvolutionPropagator_restrict {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ₁) (h : Λ₁ ⊆ Λ₂) (s t : ℝ) :
    timeEvolutionPropagator (fun r => (Φ r).restrict Λ₁) Λ₂ s t =
      inclusion h (timeEvolutionPropagator Φ Λ₁ s t) := by
  have hcont : Continuous (inclusion (S := S) (R := ℂ) h).toAlgHom := by
    simpa only [StarAlgHom.coe_toAlgHom] using continuous_inclusion (R := ℂ) (S := S) h
  have hmap := map_hamiltonianPropagator (inclusion (S := S) (R := ℂ) h).toAlgHom hcont
    (H := fun r => (Φ (s + r)).localHamiltonian Λ₁)
    (hΦ.comp (continuous_const_add s)) 1 (t - s)
  simp only [StarAlgHom.coe_toAlgHom] at hmap
  rw [timeEvolutionPropagator_def, timeEvolutionPropagator_def]
  simp_rw [localHamiltonian_restrict _ h]
  exact hmap.symm

/-- For a constant interaction `Φ`, `timeEvolution` coincides with `Φ.localDynamics`. -/
@[simp]
theorem timeEvolution_const (Φ : Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun _ => Φ) Λ s t X = Φ.localDynamics Λ (Multiplicative.ofAdd (t - s)) X := by
  rw [timeEvolution_def, localDynamics_apply, toAdd_ofAdd]
  exact heisenbergEvolution_const ((Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X

/-- Shifting time by `s` reduces `τ_{s,t}` to the evolution of `r ↦ Φ (s + r)` from `0` to
`t - s`. -/
theorem timeEvolution_shift (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X = timeEvolution (fun r => Φ (s + r)) Λ 0 (t - s) X :=
  heisenbergEvolution_shift (fun r => (Φ r).localHamiltonian Λ) s t X

/-- Running the evolution of `r ↦ -(Φ (-r))` from `-s` to `-t` equals running that of `Φ` from
`s` to `t`. -/
theorem timeEvolution_neg_comp_neg {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun r => -(Φ (-r))) Λ (-s) (-t) X = timeEvolution Φ Λ s t X := by
  simp only [timeEvolution_def, localHamiltonian_neg]
  exact heisenbergEvolution_neg_comp_neg hΦ s t X

/-- For a continuous local Hamiltonian path, the Heisenberg evolution is isometric in the
Euclidean (`ℓ²`) operator norm. -/
@[simp]
theorem norm_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t X‖ = ‖X‖ :=
  norm_heisenbergEvolution hΦ (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X

/-- Evolving an observable localized in `A ⊆ Λ` does not increase its operator norm. -/
theorem norm_timeEvolution_inclusion_le {Φ : ℝ → Interaction ℂ L S} {Λ A : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (hA : A ⊆ Λ) (s t : ℝ)
    (O_A : Matrix (A → S) (A → S) ℂ) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A)‖ ≤ ‖O_A‖ :=
  (norm_timeEvolution hΦ s t _).trans_le (NonUnitalStarAlgHom.norm_apply_le _ _)

/-- A priori bound `‖[τ_{s,t}(ι_A O_A), ι_B O_B]‖ ≤ 2 ‖O_A‖ ‖O_B‖`. -/
theorem norm_commutator_timeEvolution_le_two_mul {Φ : ℝ → Interaction ℂ L S} {Λ A B : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (hA : A ⊆ Λ) (hB : B ⊆ Λ) (s t : ℝ)
    (O_A : Matrix (A → S) (A → S) ℂ) (O_B : Matrix (B → S) (B → S) ℂ) :
    ‖timeEvolution Φ Λ s t (inclusion hA O_A) * inclusion hB O_B -
      inclusion hB O_B * timeEvolution Φ Λ s t (inclusion hA O_A)‖ ≤
      2 * ‖O_A‖ * ‖O_B‖ := by
  have h1 := norm_timeEvolution_inclusion_le hΦ hA s t O_A
  have h2 : ‖inclusion hB O_B‖ ≤ ‖O_B‖ := NonUnitalStarAlgHom.norm_apply_le _ _
  exact (TauCeti.norm_commutator_le_two_mul _ _).trans (by gcongr)

/-- For a continuous local Hamiltonian path, the Heisenberg evolution is multiplicative. -/
@[simp]
theorem timeEvolution_mul {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (X * Y) = timeEvolution Φ Λ s t X * timeEvolution Φ Λ s t Y :=
  heisenbergEvolution_mul hΦ (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t X Y

/-- The Heisenberg evolution commutes with conjugate transposition. -/
@[simp]
theorem timeEvolution_conjTranspose (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t Xᴴ = (timeEvolution Φ Λ s t X)ᴴ := by
  simpa only [timeEvolution_def, star_eq_conjTranspose] using
    heisenbergEvolution_star (fun r => (Φ r).localHamiltonian Λ) s t X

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

/-- Continuity of `r ↦ τ_{r,t}(X)` in the first time argument. -/
theorem continuous_timeEvolution_left {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    Continuous fun r => timeEvolution Φ Λ r t X :=
  continuous_heisenbergEvolution_left hΦ
    (fun u => ((Φ u).isHermitian_localHamiltonian Λ).isSelfAdjoint) t X

/-- **Restriction compatibility:** for `Λ₁ ⊆ Λ₂`, the evolution on `Λ₂` of `Φ.restrict Λ₁` agrees
on observables localized in `Λ₁` with the included evolution on `Λ₁`. -/
@[simp]
theorem timeEvolution_restrict {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ₁) (h : Λ₁ ⊆ Λ₂) (s t : ℝ)
    (X : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) :
    timeEvolution (fun r => (Φ r).restrict Λ₁) Λ₂ s t (inclusion h X) =
      inclusion h (timeEvolution Φ Λ₁ s t X) := by
  rw [timeEvolution_def, timeEvolution_def]
  simp_rw [localHamiltonian_restrict _ h]
  exact (map_heisenbergEvolution (inclusion h) (continuous_inclusion h) hΦ s t X).symm

/-- **Duhamel identity for finite-volume evolutions.** For continuous local Hamiltonian paths
generated by `Φ` and `Ψ` on `Λ`,
`τ_Φ(s, t)(Y) - τ_Ψ(s, t)(Y) = ∫_s^t τ_Φ(s, r)(i [H_{Φ(r)}(Λ) - H_{Ψ(r)}(Λ), τ_Ψ(r, t)(Y)]) dr`. -/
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
  have hbase : ‖timeEvolution Φ Λ s t Y - timeEvolution Ψ Λ s t Y‖ ≤
      |∫ r in s..t,
        ‖timeEvolution Ψ Λ r t Y * ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) -
          ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) * timeEvolution Ψ Λ r t Y‖| := by
    simpa only [timeEvolution_def] using
      norm_heisenbergEvolution_sub_heisenbergEvolution_le hΦ hΨ
        (fun r => ((Φ r).isHermitian_localHamiltonian Λ).isSelfAdjoint)
        (fun r => ((Ψ r).isHermitian_localHamiltonian Λ).isSelfAdjoint) s t Y
  refine hbase.trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall fun r => ?_)
    (hcr.intervalIntegrable s t)
  rw [norm_norm]
  have hexp :
      timeEvolution Ψ Λ r t Y * ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) -
        ((Φ r).localHamiltonian Λ - (Ψ r).localHamiltonian Λ) * timeEvolution Ψ Λ r t Y =
      ∑ Z ∈ Λ.powerset.attach,
        (timeEvolution Ψ Λ r t Y * inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) -
          inclusion (Finset.mem_powerset.1 Z.property) (Φ r Z - Ψ r Z) *
            timeEvolution Ψ Λ r t Y) := by
    simp only [localHamiltonian_def, ← Finset.sum_sub_distrib, ← map_sub, Finset.mul_sum,
      Finset.sum_mul]
  rw [hexp]
  exact norm_sum_le _ _

end TauCeti.QuantumSpin.Interaction
