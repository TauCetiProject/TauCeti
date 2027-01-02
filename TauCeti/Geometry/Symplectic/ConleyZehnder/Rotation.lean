/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Symplectic.ConleyZehnder.Homotopy
import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# The Conley–Zehnder index does not depend on the time origin

Let `A : ℝ → Sp(V, ω)` be a continuous path of linear symplectic maps with `A(t + 1) = A(t) A(1)`,
so that `A(0) = 1`, such as the fundamental solution of a linear Hamiltonian system with
one-periodic coefficients. Starting the system at the time `θ` instead of `0` replaces `A` by the
path `A'(t) = A(t + θ) A(θ)⁻¹`. This file proves that `A` and `A'` have the same Conley–Zehnder
index over `[0, 1]`, whether or not `A(1)` has the eigenvalue `1`
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_apply_add`).

The paths `t ↦ A(t + s θ) A(s θ)⁻¹`, `0 ≤ s ≤ 1`, form a homotopy from `A` to `A'` through paths
starting at `1`, so the two indices differ by the index of the path `s ↦ A(s θ) A(1) A(s θ)⁻¹` of
their end points (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). The maps on
this path are conjugate to `A(1)`, so the multiplicity of the eigenvalue `1` is constant along it
and its index is zero
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).

## Main results

* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_apply_add`: the index does not depend on the
  time origin.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a periodic orbit).
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 2 (the homotopy and zero axioms).
-/

public section

open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- **The Conley–Zehnder index does not depend on the time origin.** Let `A` be a continuous family
of linear maps preserving `ω`, defined for all times, with `A(t + 1) = A(t) A(1)`, so that
`A(0) = 1`, such as the fundamental solution of a one-periodic linear Hamiltonian system. If `Ψ` is
the path `A` on `[0, 1]` and `Ψ'` is the path `t ↦ A(t + θ) A(θ)⁻¹` of the system started at the
time `θ`, then `Ψ` and `Ψ'` have the same Conley–Zehnder index. -/
theorem conleyZehnderIndex_eq_of_apply_add {A : ℝ → V →L[ℝ] V} (hA : Continuous A)
    (hAω : ∀ t u v, ω (A t u) (A t v) = ω u v)
    (hA₁ : ∀ t v, A (t + 1) v = A t (A 1 v)) (θ : ℝ) {B₀ B₁ C₀ C₁ : V →L[ℝ] V}
    (Ψ : Path B₀ B₁) (Ψ' : Path C₀ C₁) (hΨω : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hΨ'ω : ∀ t u v, ω (Ψ' t u) (Ψ' t v) = ω u v) (hΨ : ∀ t : I, Ψ t = A t)
    (hΨ' : ∀ (t : I) v, Ψ' t (A θ v) = A (t + θ) v) :
    ω.conleyZehnderIndex Ψ' hΨ'ω = ω.conleyZehnderIndex Ψ hΨω := by
  -- The inverses `A(t)⁻¹`, which depend continuously on `t`.
  let e (t : ℝ) : V ≃L[ℝ] V := (ω.equivOfMapEq (A t) (hAω t)).toContinuousLinearEquiv
  have he (t : ℝ) (v : V) : e t v = A t v := by simp [e, SymplecticForm.equivOfMapEq_apply]
  have he' (t : ℝ) : (e t : V →L[ℝ] V) = A t := ContinuousLinearMap.ext (he t)
  have hAe (t : ℝ) (v : V) : A t ((e t).symm v) = v := by rw [← he, (e t).apply_symm_apply]
  have heA (t : ℝ) (v : V) : (e t).symm (A t v) = v := (e t).symm_apply_apply v
  have hinv : Continuous fun t ↦ ((e t).symm : V →L[ℝ] V) := by
    simpa only [Function.comp_def, ← he', ContinuousLinearMap.inverse_equiv] using
      ContinuousLinearMap.continuousOn_inverse.comp_continuous hA fun t ↦ ⟨e t, he' t⟩
  -- `A 0` is the identity, since `A 1 = A 0 A 1` and `A 1` is onto.
  have hA₀ : A 0 = 1 := ContinuousLinearMap.ext fun v ↦ by
    simpa [hAe] using (hA₁ 0 ((e 1).symm v)).symm
  have hsymm (t : ℝ) (u v : V) : ω ((e t).symm u) ((e t).symm v) = ω u v := by
    rw [← hAω t, hAe, hAe]
  obtain rfl : B₀ = 1 := by simpa [hA₀] using hΨ 0
  obtain rfl : C₀ = 1 := ContinuousLinearMap.ext fun v ↦ by
    simpa [hAe] using hΨ' 0 ((e θ).symm v)
  -- The square of the paths `A(t + s θ) A(s θ)⁻¹` started at the times `s θ`.
  let F : C(I × I, V →L[ℝ] V) :=
    ⟨fun p ↦ A (p.2 + p.1 * θ) ∘L ((e (p.1 * θ)).symm : V →L[ℝ] V),
      (hA.comp (by fun_prop)).clm_comp (hinv.comp (by fun_prop))⟩
  have hF (p : I × I) (v : V) : F p v = A (p.2 + p.1 * θ) ((e (p.1 * θ)).symm v) := rfl
  have hFω (p : I × I) (u v : V) : ω (F p u) (F p v) = ω u v := by rw [hF, hF, hAω, hsymm]
  have h₀ (t : I) : F (0, t) = Ψ t := ContinuousLinearMap.ext fun v ↦ by
    have h : (e 0).symm v = v := by simpa [hA₀] using hAe 0 v
    simp [hF, hΨ, h]
  have h₁ (t : I) : F (1, t) = Ψ' t := ContinuousLinearMap.ext fun v ↦ by
    simp [hF, ← hΨ', hAe]
  -- The end points `A(s θ) A(1) A(s θ)⁻¹` are conjugate to `A(1)`.
  let β : Path B₁ C₁ :=
    { toFun := fun s ↦ F (s, 1)
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := by simpa using h₀ 1
      target' := by simpa using h₁ 1 }
  have hβF (s : I) : β s = F (s, 1) := rfl
  have hβ : ω.conleyZehnderIndex β (fun s ↦ hFω (s, 1)) = 0 := by
    refine ω.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq β _
      (k := Module.finrank ℝ (Module.End.eigenspace ((A 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) 1)) fun s ↦ ?_
    have hs : ((β s : V →L[ℝ] V) : V →ₗ[ℝ] V) = (A (s * θ) : V →ₗ[ℝ] V) ∘ₗ (A 1 : V →ₗ[ℝ] V) ∘ₗ
        ((e (s * θ)).symm : V →ₗ[ℝ] V) := LinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, hβF, hF]
      rw [← hA₁, add_comm]
      simp
    rw [hs]
    exact Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id _
      (LinearMap.ext (heA _)) isUnit_one
  have key := ω.conleyZehnderIndex_eq_add_of_forall_eq_one Ψ Ψ' β F hFω h₀ h₁ (fun _ ↦ rfl)
    fun s ↦ ContinuousLinearMap.ext fun v ↦ by simp [hF, hAe]
  rw [key, hβ, add_zero]

end TauCeti.SymplecticForm
