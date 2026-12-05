/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Diagonal circle actions on complex projective space

For real weights `θ : Fin (n + 1) → ℝ`, the circle acts on complex projective space `CPⁿ` through
the diagonal unitary matrices `diag(e^{i θ₀ t}, …, e^{i θₙ t})` of the torus `U(1)ⁿ⁺¹ ⊆ U(n + 1)`
(`TauCeti.unitaryTorusHom`):

`t • [y₀ : ⋯ : yₙ] = [e^{i θ₀ t} y₀ : ⋯ : e^{i θₙ t} yₙ]`.

This file identifies the orbits of these circles with the infinitesimal unitary action of
`𝔲(n + 1)` on `CPⁿ` (`TauCeti.ComplexProjectiveSpace.unitaryAction`), and their Hamiltonians with
the components of the unitary moment map (`TauCeti.ComplexProjectiveSpace.unitaryMomentMap`).

* The orbit `t ↦ diag(e^{i θₖ t}) • x` of every point `x` is smooth
  (`TauCeti.ComplexProjectiveSpace.contMDiff_unitaryTorusHom_smul`), and its velocity at `t = 0` is
  the generator of the unitary action at the diagonal skew-Hermitian matrix `i diag(θ)`
  (`TauCeti.unitaryTorusLieMap`) at `x`
  (`TauCeti.ComplexProjectiveSpace.mfderiv_unitaryTorusHom_smul`). Indeed, at the line spanned by a
  unit vector `y`, the orbit is the image under the Hopf projection of the curve
  `t ↦ (e^{i θₖ t} yₖ)ₖ` on the sphere, whose velocity at `t = 0` is `i diag(θ) y`, and the
  generator is the image of that vector (`TauCeti.ComplexProjectiveSpace.unitaryAction_apply_mk`).
* The component of the moment map at `i diag(θ)` is the weighted sum of the squared moduli of the
  homogeneous coordinates, `[y] ↦ ∑ₖ θₖ |yₖ|²` for a unit vector `y`, by
  `TauCeti.apply_unitaryTorusLieMap` and
  `TauCeti.ComplexProjectiveSpace.unitaryTorusRestriction_unitaryMomentMap_mk`.

Since `μ` is a moment map for `-2π ω_FS`, where `ω_FS` is the Fubini–Study form of total area one,
the circle with weights `θ` is generated, for the symplectic form `2π c ω_FS` of total area `c`, by
the Hamiltonian `[y] ↦ -c ∑ₖ θₖ |yₖ|²`
(`TauCeti.ComplexProjectiveSpace.isHamiltonianVectorField_unitaryAction`). For instance, on `CP¹`
with weights `(1, -1)` the circle rotates the affine coordinate `y₀ / y₁` with speed `2`, and for
`c = 1` its Hamiltonian is `|y₁|² - |y₀|²`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 22 (moment maps, and the moment map of the diagonal torus on complex
  projective space).
-/

public section

noncomputable section

open Complex (I)
open Matrix Metric
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The orbits of the diagonal circles -/

/-- The rotation `y ↦ (e^{i θₖ t} yₖ)ₖ` of a point of the unit sphere of `ℂⁿ⁺¹`, by the diagonal
unitary matrix `diag(e^{i θₖ t})`. -/
private def diagonalRotation (θ : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (t : ℝ) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  UnitaryGroup.toLinearIsometryEquiv (unitaryTorusHom (Fin (n + 1)) fun k ↦ Circle.exp (θ k * t)) •
    y

private theorem coe_diagonalRotation (θ : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (t : ℝ) :
    (diagonalRotation θ y t : EuclideanSpace ℂ (Fin (n + 1))) =
      WithLp.toLp 2 fun k ↦
        Complex.exp ((θ k * t : ℝ) * I) * (y : EuclideanSpace ℂ (Fin (n + 1))) k := by
  rw [diagonalRotation, ← UnitaryGroup.smul_unitSphere_def, UnitaryGroup.coe_smul_unitSphere,
    coe_unitaryTorusHom]
  ext k
  simp [mulVec_diagonal, Circle.coe_exp]

/-- The orbit of the diagonal circle through the line spanned by a unit vector `y` is the image
under the Hopf projection of the rotation of `y`. -/
private theorem unitaryTorusHom_smul_mk (θ : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (fun t ↦ unitaryTorusHom (Fin (n + 1)) (fun k ↦ Circle.exp (θ k * t)) • mk n y) =
      mk n ∘ diagonalRotation θ y :=
  funext fun _ ↦ smul_mk _ y

private theorem contMDiff_diagonalRotation (θ : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ContMDiff 𝓘(ℝ) (𝓡 (2 * n + 1)) ∞ (diagonalRotation θ y) := by
  have h : ContDiff ℝ ∞ fun t : ℝ ↦ (WithLp.toLp 2 fun k ↦
      Complex.exp ((θ k * t : ℝ) * I) * (y : EuclideanSpace ℂ (Fin (n + 1))) k :
        EuclideanSpace ℂ (Fin (n + 1))) :=
    (contDiff_piLp 2).2 fun _ ↦
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp.mul contDiff_const
  convert h.contMDiff.codRestrict_sphere fun t ↦ by
    rw [← coe_diagonalRotation]
    exact (diagonalRotation θ y t).property using 1
  funext t
  exact Subtype.ext (coe_diagonalRotation θ y t)

/-- The velocity at `t = 0` of the rotated vector is `i diag(θ) y`. -/
private theorem hasDerivAt_coe_diagonalRotation (θ : Fin (n + 1) → ℝ)
    (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    HasDerivAt (fun t ↦ (diagonalRotation θ y t : EuclideanSpace ℂ (Fin (n + 1))))
      (toEuclideanCLM (𝕜 := ℂ) (unitaryTorusLieMap (Fin (n + 1)) θ : Matrix _ _ ℂ) y) 0 := by
  have h : HasDerivAt
      (fun t : ℝ ↦ fun k ↦ Complex.exp ((θ k * t : ℝ) * I) * (y : EuclideanSpace ℂ (Fin (n + 1))) k)
      (fun k ↦ I * θ k * (y : EuclideanSpace ℂ (Fin (n + 1))) k) 0 := hasDerivAt_pi.2 fun k ↦ by
    have hk : HasDerivAt (fun t : ℝ ↦ ((θ k * t : ℝ) : ℂ) * I) (θ k * I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (θ k)).ofReal_comp.mul_const I
    simpa [mul_comm I] using hk.cexp.mul_const _
  simp only [coe_diagonalRotation]
  refine ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ) h).congr_deriv ?_
  ext k
  simp [mulVec_diagonal, mul_assoc]

/-- The orbits `t ↦ diag(e^{i θ₀ t}, …, e^{i θₙ t}) • x` of the diagonal circles in `CPⁿ` are
smooth. -/
theorem contMDiff_unitaryTorusHom_smul (θ : Fin (n + 1) → ℝ) (x : ComplexProjectiveSpace n) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin n → ℂ) ∞
      fun t ↦ unitaryTorusHom (Fin (n + 1)) (fun k ↦ Circle.exp (θ k * t)) • x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    rw [unitaryTorusHom_smul_mk]
    exact (contMDiff_mk ∞).comp (contMDiff_diagonalRotation θ y)

/-- **The diagonal circles are generated by the unitary action.** The orbit
`t ↦ diag(e^{i θ₀ t}, …, e^{i θₙ t}) • x` of a point `x` of `CPⁿ` has velocity at `t = 0` the
generator of `TauCeti.ComplexProjectiveSpace.unitaryAction` at the diagonal skew-Hermitian matrix
`i diag(θ)`. -/
theorem mfderiv_unitaryTorusHom_smul (θ : Fin (n + 1) → ℝ) (x : ComplexProjectiveSpace n) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin n → ℂ)
        (fun t ↦ unitaryTorusHom (Fin (n + 1)) (fun k ↦ Circle.exp (θ k * t)) • x) 0 (1 : ℝ) =
      unitaryAction n (unitaryTorusLieMap (Fin (n + 1)) θ) x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    have hs0 : diagonalRotation θ y 0 = y := Subtype.ext <| by
      rw [coe_diagonalRotation]
      ext k
      simp
    have hs : MDifferentiableAt 𝓘(ℝ) (𝓡 (2 * n + 1)) (diagonalRotation θ y) 0 :=
      (contMDiff_diagonalRotation θ y).mdifferentiableAt (by simp)
    have hmk : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) y :=
      ((contMDiff_mk ∞) y).mdifferentiableAt (by simp)
    have hcoe : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) y :=
      (contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero
    -- Read in `ℂⁿ⁺¹`, the velocity of the rotation at `0` is `i diag(θ) y`.
    have hu : mvfderiv (𝓡 (2 * n + 1))
        ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1))) y
        (mfderiv 𝓘(ℝ) (𝓡 (2 * n + 1)) (diagonalRotation θ y) 0 (1 : ℝ)) =
        toEuclideanCLM (𝕜 := ℂ) (unitaryTorusLieMap (Fin (n + 1)) θ : Matrix _ _ ℂ) y :=
      (mvfderiv_comp_apply_of_eq 0 hcoe hs hs0 _).symm.trans
        ((mvfderiv_apply_one_eq_deriv _ _).trans (hasDerivAt_coe_diagonalRotation θ y).deriv)
    rw [unitaryTorusHom_smul_mk]
    exact (mfderiv_comp_apply_of_eq 0 hmk hs hs0 _).trans (unitaryAction_apply_mk _ y hu).symm

/-! ### The Hamiltonians -/

/-- **The Hamiltonians of the diagonal circles.** For the symplectic form `2π c ω_FS`, of total
area `c` on a line, the generator of the unitary action at `i diag(θ)`, the velocity field of the
diagonal circle with weights `θ`, is the Hamiltonian vector field of `-c` times the component of
the moment map at `i diag(θ)`, the function `[y] ↦ -c ∑ₖ θₖ |yₖ|²`. -/
theorem isHamiltonianVectorField_unitaryAction (c : ℝ) (θ : Fin (n + 1) → ℝ) :
    ((2 * Real.pi * c) • fubiniStudyForm n).IsHamiltonianVectorField
      (fun x ↦ -c * unitaryMomentMap n x (unitaryTorusLieMap (Fin (n + 1)) θ))
      (unitaryAction n (unitaryTorusLieMap (Fin (n + 1)) θ)) := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_
  have h := SmoothTwoForm.isHamiltonianVectorField_iff.1
    (isMomentMap_unitaryMomentMap.isHamiltonianVectorField (unitaryTorusLieMap (Fin (n + 1)) θ)) x v
  have hf : (fun x ↦ -c * unitaryMomentMap n x (unitaryTorusLieMap (Fin (n + 1)) θ)) =
      (-c) • fun x ↦ unitaryMomentMap n x (unitaryTorusLieMap (Fin (n + 1)) θ) :=
    funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [SmoothForm.eval₂_smul] at h
  rw [SmoothForm.eval₂_smul, hf, mvfderiv_const_smul_field, smul_apply, ← h, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

end TauCeti.ComplexProjectiveSpace
