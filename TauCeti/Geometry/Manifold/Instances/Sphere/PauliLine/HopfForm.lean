/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Curvature
public import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.Hopf
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Pauli curvature and the Hopf connection on the three-sphere

The Hopf connection on `S³` is the one-form `A = 2 λ|S³`, `A_z(v) = Im ⟪z, v⟫`, whose curvature is
`dA = h^* (σ / 2)` for the Hopf map `h` and the area form `σ` of `S²`
(`TauCeti.mextDerivₗ_sphereContactForm_eq_mpullback_hopfMap`). This file relates it to the Pauli
eigenlines `L_ε`: the connection form of a unit section of `L_ε` is the pullback of `A` along the
section, read as a map to `S³`; the curvature form of the upper line pulls back along `h` to
`dA`; and the trace formula for the curvature becomes `i tr (P [dP, dP]) = -dA` on `S³`. It also
records the flux of the two lines divided by `2 π`.

## Main results

* `TauCeti.pauliPhaseForm_eq_mpullback_sphereContactForm`: connection forms are pullbacks of `A`.
* `TauCeti.mpullback_hopfMap_pauliCurvatureForm_one`: `h^* f_1 = dA`.
* `TauCeti.I_mul_trace_pauli_commutator_hopfMap`: `i tr (P [dP, dP]) = -dA`.
* `TauCeti.inv_two_pi_mul_integralTopForm_pauliCurvatureForm`: the flux divided by `2 π` is `ε`.
-/

public section

noncomputable section

open Complex Matrix Metric WithLp
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : ℂ²) 1
local notation "S²" => sphere (0 : ℝ³) 1

namespace TauCeti

/-- A tangent vector of `S²`, read in `ℝ³`. -/
local notation "dι" => mvfderiv (𝓡 2) ((↑) : S² → ℝ³)

variable {Ω : SymplecticForm ℂ²}

/-- **Connection forms are pullbacks of the Hopf connection.** If a section `s` of `L_ε` is read
near `x` as a map `z` to `S³`, its connection form at `x` is the pullback `z^* A` of the Hopf
connection `A = 2 λ|S³`. -/
theorem pauliPhaseForm_eq_mpullback_sphereContactForm (hΩ : ∀ v w, Ω v w = (⟪v, w⟫_ℂ).im)
    {ε : ℤˣ} {s : Π x, PauliLine ε x} {z : S² → S³} {x : S²}
    (hz : MDifferentiableAt (𝓡 2) (𝓡 3) z x) (hs : ∀ᶠ y in 𝓝 x, (s y : ℂ²) = z y)
    (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε s x v =
      mpullback (F := ℝ) (𝓡 2) (𝓡 3) z ((2 : ℝ) • Ω.sphereContactForm 3).val x ![v] := by
  have hd : mvfderiv (𝓡 2) (fun y ↦ (s y : ℂ²)) x v =
      mvfderiv (𝓡 3) ((↑) : S³ → ℂ²) (z x) (mfderiv (𝓡 2) (𝓡 3) z x v) := by
    have hs' : (fun y ↦ (s y : ℂ²)) =ᶠ[𝓝 x] ((↑) : S³ → ℂ²) ∘ z := hs
    rw [hs'.mvfderiv_eq]
    exact mvfderiv_comp_apply x
      ((contMDiff_coe_sphere (n := 3) (m := 1)).mdifferentiable one_ne_zero _) hz v
  rw [pauliPhaseForm_apply, hd, hs.self_of_nhds, mpullback_apply_one]
  -- Evaluate the scalar multiple of a smooth one-form pointwise on the tangent vector.
  change _ = (2 : ℝ) * (Ω.sphereContactForm 3).val _ ![_]
  rw [SymplecticForm.sphereContactForm_apply, hΩ]
  ring

/-- **The curvature of the upper Pauli eigenline is that of the Hopf connection**: the Hopf map
pulls the curvature form `f_1` back to `dA`, for `A = 2 λ|S³`. -/
theorem mpullback_hopfMap_pauliCurvatureForm_one (hΩ : ∀ v w, Ω v w = (⟪v, w⟫_ℂ).im) :
    mpullback (F := ℝ) (𝓡 3) (𝓡 2) hopfMap (pauliCurvatureForm 1) =
      (mextDerivₗ (𝓡 3) 1 ((2 : ℝ) • Ω.sphereContactForm 3)).val := by
  have h := (mpullback_hopfMap_eq_mextDerivₗ_iff hΩ 1 (β := ((1 : ℝ) / 2) • sphereAreaForm)).2 rfl
  have h1 : (((1 : ℤˣ) : ℤ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [mul_one] at h
  rw [pauliCurvatureForm_eq, h1, ← h, SmoothForm.coe_mpullback]

/-- **The trace formula on `S³`.** At `x = h(z)`, for `P = (1 + x ⬝ σ) / 2` and its derivatives
`dP(u) = u ⬝ σ / 2` along the images `dh(v)`, `dh(w)` of tangent vectors of `S³`, the trace
`i tr (P [dP, dP])` is `-dA(v, w)`, minus the curvature of the Hopf connection `A = 2 λ|S³`. -/
theorem I_mul_trace_pauli_commutator_hopfMap (hΩ : ∀ v w, Ω v w = (⟪v, w⟫_ℂ).im) (z : S³)
    (v w : TangentSpace (𝓡 3) z) :
    I * trace (((2 : ℂ)⁻¹ • (1 + pauli (ofLp (hopfMap z : ℝ³)))) *
      (((2 : ℂ)⁻¹ • pauli (ofLp (dι (hopfMap z) (mfderiv (𝓡 3) (𝓡 2) hopfMap z v)))) *
          ((2 : ℂ)⁻¹ • pauli (ofLp (dι (hopfMap z) (mfderiv (𝓡 3) (𝓡 2) hopfMap z w)))) -
        ((2 : ℂ)⁻¹ • pauli (ofLp (dι (hopfMap z) (mfderiv (𝓡 3) (𝓡 2) hopfMap z w)))) *
          ((2 : ℂ)⁻¹ • pauli (ofLp (dι (hopfMap z) (mfderiv (𝓡 3) (𝓡 2) hopfMap z v)))))) =
      -(((mextDerivₗ (𝓡 3) 1 ((2 : ℝ) • Ω.sphereContactForm 3)).val z ![v, w] : ℝ) : ℂ) := by
  have h := I_mul_trace_pauli_commutator 1 (hopfMap z) (mfderiv (𝓡 3) (𝓡 2) hopfMap z v)
    (mfderiv (𝓡 3) (𝓡 2) hopfMap z w)
  simp only [Units.val_one, Int.cast_one, one_smul, one_div] at h
  rw [h, ← mpullback_hopfMap_pauliCurvatureForm_one hΩ, mpullback_apply_pair]

/-- **The normalized flux of the Pauli eigenline `L_ε` is `ε`**, for the outward orientation of
`S²`. The curvature is `F = i f_ε`, so `∫ i F / (2 π) = -ε`. -/
theorem inv_two_pi_mul_integralTopForm_pauliCurvatureForm (ε : ℤˣ) :
    (2 * Real.pi)⁻¹ *
      integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        (pauliCurvatureForm ε) = ((ε : ℤ) : ℝ) := by
  rw [integralTopForm_pauliCurvatureForm]
  exact inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) _

/-- **The normalized fluxes of the two Pauli bands add to zero.** -/
theorem inv_two_pi_mul_integralTopForm_pauliCurvatureForm_one_add_neg_one :
    (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm 1) +
      (2 * Real.pi)⁻¹ *
        integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
          (pauliCurvatureForm (-1)) = 0 := by
  rw [inv_two_pi_mul_integralTopForm_pauliCurvatureForm,
    inv_two_pi_mul_integralTopForm_pauliCurvatureForm]
  norm_num

end TauCeti
