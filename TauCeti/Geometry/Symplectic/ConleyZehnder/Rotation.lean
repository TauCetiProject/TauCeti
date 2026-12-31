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
# Rotating the time origin of a path of linear symplectic maps

Let `(V, ω)` be a finite-dimensional symplectic vector space and `Ψ(t)`, `t ∈ ℝ`, a continuous
family of linear symplectic maps with `Ψ(t + 1) = Ψ(t) Ψ(1)`, so that `Ψ(0) = 1`, such as the
propagator of a linear Hamiltonian equation with coefficients of period one, or the linearized
Hamiltonian flow along a one-periodic orbit read in a one-periodic symplectic frame. Moving the
time origin to `θ` turns `Ψ` into the family `Ψ_θ(t) = Ψ(t + θ) Ψ(θ)⁻¹`. Over the unit interval
the two paths from the identity have the same Conley–Zehnder index
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add`).

The paths `Ψ_{s θ}`, `0 ≤ s ≤ 1`, form a square of linear symplectic maps, so the two indices differ
by the index of the path `s ↦ Ψ_{s θ}(1)` of return maps
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). Since
`Ψ_{s θ}(1) = Ψ(s θ) Ψ(1) Ψ(s θ)⁻¹`, the eigenvalue `1` keeps its multiplicity along that path, and
its index is zero. No nondegeneracy is needed.

## Main results

* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add`: the Conley–Zehnder
  index does not depend on the time origin.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 2 (the homotopy and zero axioms).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a periodic orbit).
-/

public section

open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- **The Conley–Zehnder index does not depend on the time origin.** Let `Ψ(t)`, `t ∈ ℝ`, be a
continuous family of linear symplectic maps with `Ψ(t + 1) = Ψ(t) Ψ(1)`, so that `Ψ(0) = 1`. A
path `γ` which is `Ψ` on the unit interval and a path `γ'` with `γ'(t) Ψ(θ) = Ψ(t + θ)`, the
family started at the time `θ`, have the same Conley–Zehnder index. -/
theorem conleyZehnderIndex_eq_of_forall_apply_eq_apply_add {Ψ : ℝ → V →L[ℝ] V}
    (hΨ : Continuous Ψ) (hΨω : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v)
    (hper : ∀ t v, Ψ (t + 1) v = Ψ t (Ψ 1 v)) (θ : ℝ)
    {A B A' B' : V →L[ℝ] V} {γ : Path A B} {γ' : Path A' B'} (hγ : ∀ (t : I) v, γ t v = Ψ t v)
    (hγ' : ∀ (t : I) v, γ' t (Ψ θ v) = Ψ (t + θ) v)
    (hγω : ∀ t u v, ω (γ t u) (γ t v) = ω u v) (hγω' : ∀ t u v, ω (γ' t u) (γ' t v) = ω u v) :
    ω.conleyZehnderIndex γ' hγω' = ω.conleyZehnderIndex γ hγω := by
  -- Linear maps preserving `ω` are isomorphisms.
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ' : ℝ → V ≃L[ℝ] V, Ψ = fun t ↦ (Ψ' t : V →L[ℝ] V) :=
    ⟨fun t ↦ (ω.equivOfMapEq (Ψ t) (hΨω t)).toContinuousLinearEquiv, rfl⟩
  replace hΨω (t : ℝ) (u v : V) : ω (Ψ t u) (Ψ t v) = ω u v := hΨω t u v
  simp only [ContinuousLinearEquiv.coe_coe] at hper hγ hγ'
  -- `Ψ 0` is the identity, since `Ψ 1 = Ψ 0 Ψ 1` and `Ψ 1` is onto.
  have h₀ (v : V) : Ψ 0 v = v := by
    obtain ⟨w, rfl⟩ := (Ψ 1).surjective v
    rw [← hper 0 w, zero_add]
  have hinv : Continuous fun t ↦ ((Ψ t).symm : V →L[ℝ] V) := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ContinuousLinearMap.continuousOn_inverse.comp_continuous hΨ fun t ↦ ⟨Ψ t, rfl⟩
  -- The square `F (s, t) = Ψ (t + s θ) Ψ (s θ)⁻¹` of the families started at the times `s θ`.
  let F : C(I × I, V →L[ℝ] V) :=
    { toFun p := (Ψ (p.2 + p.1 * θ) : V →L[ℝ] V) ∘L ((Ψ (p.1 * θ)).symm : V →L[ℝ] V)
      continuous_toFun := (hΨ.comp (by fun_prop : Continuous fun p : I × I ↦
        (p.2 + p.1 * θ : ℝ))).clm_comp (hinv.comp (by fun_prop)) }
  have hF (p : I × I) (v : V) : F p v = Ψ (p.2 + p.1 * θ) ((Ψ (p.1 * θ)).symm v) := rfl
  have hFω (p : I × I) (u v : V) : ω (F p u) (F p v) = ω u v := by
    rw [hF, hF, hΨω, ← hΨω (p.1 * θ), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have h₀' (v : V) : (Ψ 0).symm v = v := (Ψ 0).symm_apply_eq.2 (h₀ v).symm
  have hFγ (t : I) : F (0, t) = γ t := ContinuousLinearMap.ext fun v ↦ by simp [hF, hγ, h₀']
  have hFγ' (t : I) : F (1, t) = γ' t := ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨w, rfl⟩ := (Ψ θ).surjective v
    simp [hF, hγ']
  have hF₀ (s : I) : F (s, 0) = 1 := ContinuousLinearMap.ext fun v ↦ by simp [hF]
  obtain rfl : A = 1 := by rw [← γ.source, ← hFγ, hF₀]
  obtain rfl : A' = 1 := by rw [← γ'.source, ← hFγ', hF₀]
  -- The path of the return maps, each of which is conjugate to `Ψ 1`.
  let β : Path B B' :=
    { toFun s := F (s, 1)
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := by rw [hFγ, γ.target]
      target' := by rw [hFγ', γ'.target] }
  have hβ : ω.conleyZehnderIndex β (fun s ↦ hFω (s, 1)) = 0 := by
    refine ω.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq β _ (k := Module.finrank ℝ
      (Module.End.eigenspace ((Ψ 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) 1)) fun s ↦ ?_
    have hs : ((β s : V →L[ℝ] V) : V →ₗ[ℝ] V) = ((Ψ (s * θ) : V →L[ℝ] V) : V →ₗ[ℝ] V) ∘ₗ
        ((Ψ 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ∘ₗ (((Ψ (s * θ)).symm : V →L[ℝ] V) : V →ₗ[ℝ] V) :=
      LinearMap.ext fun v ↦ (hF (s, 1) v).trans (by simp [add_comm (1 : ℝ), hper])
    rw [hs]
    exact Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id _
      (LinearMap.ext fun v ↦ by simp) isUnit_one
  exact (ω.conleyZehnderIndex_eq_add_of_forall_eq_one γ γ' β F hFω hFγ hFγ' (fun _ ↦ rfl)
    hF₀).trans (by rw [hβ, add_zero])

end TauCeti.SymplecticForm
