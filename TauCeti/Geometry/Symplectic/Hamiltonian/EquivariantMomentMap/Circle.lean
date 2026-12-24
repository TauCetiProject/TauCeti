/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage

/-!
# The moment map of the diagonal circle action on a complex inner product space

Give a complex inner product space `E`, such as `ℂ^ι = EuclideanSpace ℂ ι`, its symplectic form
`ω(v, w) = Im ⟪v, w⟫_ℂ` (`TauCeti.imInnerSymplecticForm`), which in the coordinates
`z_j = q_j + i p_j` of `ℂ^ι` is `Σ_j dq_j ∧ dp_j`, and let the circle `S¹ = Circle ⊆ ℂ` act by
scalar multiplication, `g • z = g z`. Write `ψ₀` for the functional `ξ ↦ Im (ι_* ξ)` on the Lie
algebra of the circle (`TauCeti.imCircleLieAlgebra`), where `ι_* ξ ∈ ℂ` is the image of `ξ` under
the derivative of the inclusion `ι : S¹ → ℂ`; it takes the value `1` on the generator of
`t ↦ exp (t i)`.

The circle acts by unitary, hence symplectic, linear maps, and its moment map is

`μ(z) = -(‖z‖² / 2) ψ₀`

(`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`): it is the moment map of a
Hamiltonian circle action (`TauCeti.hamiltonianTorusData_circle`), with the
conventions `d⟨μ, ξ⟩ = ι_(ξ_M) ω` for the fundamental vector field `ξ_M(z) = (ι_* ξ) z`. The circle
acts freely away from the origin (`TauCeti.stabilizer_circle_eq_bot_of_ne_zero`), so every value
`-(r² / 2) ψ₀` with `r ≠ 0` is a regular value, its level is the sphere `‖z‖ = |r|`
(`TauCeti.mem_levelSubMulAction_circle_iff`), and the circle acts freely on it
(`TauCeti.isCancelSMul_levelSubMulAction_circle`). For `E = ℂⁿ⁺¹` the reduced spaces at these
values are complex projective spaces, which
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ComplexProjectiveSpace` computes. At the
singular value `0` the level is the origin
(`TauCeti.mem_orbitPreimageSubMulAction_zero_circle_iff`), so the reduced space there is a point
(`TauCeti.subsingleton_orbitRel_quotient_orbitPreimageSubMulAction_zero_circle`,
`TauCeti.nonempty_orbitRel_quotient_orbitPreimageSubMulAction_zero_circle`).

## Main results

* `TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`,
  `TauCeti.hamiltonianTorusData_circle`: the diagonal circle action on a complex inner product
  space is Hamiltonian with moment map `-(‖z‖² / 2) ψ₀`.
* `TauCeti.mem_levelSubMulAction_circle_iff`: the level of `-(r² / 2) ψ₀` is the sphere
  `‖z‖² = r²`.
* `TauCeti.differential_surjective_circle_of_apply_eq`,
  `TauCeti.isCancelSMul_levelSubMulAction_circle`: for `r ≠ 0` the value `-(r² / 2) ψ₀` is regular
  and the circle acts freely on its level.
* `TauCeti.mem_orbitPreimageSubMulAction_zero_circle_iff`,
  `TauCeti.subsingleton_orbitRel_quotient_orbitPreimageSubMulAction_zero_circle`: the zero level
  is the origin and the reduced space at `0` is a point.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with the reduction of `ℂⁿ` by the diagonal
  circle to `CPⁿ⁻¹` among its examples).
-/

public section

noncomputable section

open Complex Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

namespace TauCeti

/-! ### The moment map of the diagonal circle action -/

section MomentMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The moment map of the diagonal circle action.** For the circle acting on a complex inner
product space by scalar multiplication, the quadratic moment map `μ(z)(ξ) = ½ ω(ξ_V z, z)` of the
linear action, for `ω = Im ⟪·, ·⟫_ℂ`, is `-(‖z‖² / 2) ψ₀`, where `ψ₀(ξ) = Im (ι_* ξ)`. -/
theorem imInnerSymplecticForm_linearActionMomentMap_circle (z : E) :
    (imInnerSymplecticForm E).linearActionMomentMap (𝓡 1) Circle z =
      (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra := by
  ext ξ
  rw [SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_circle_apply,
    imInnerSymplecticForm_apply, LinearMap.smul_apply, smul_eq_mul, imCircleLieAlgebra_apply]
  generalize mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = ζ
  -- `⟪ζ z, z⟫ = conj ζ ‖z‖²`, whose imaginary part is `-Im ζ ‖z‖²`.
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [mul_im, ← ofReal_pow]
  ring

variable [FiniteDimensional ℝ E]

/-- **The diagonal circle action is Hamiltonian.** The circle acting on a finite-dimensional
complex inner product space by scalar multiplication is a Hamiltonian circle action for
`ω = Im ⟪·, ·⟫_ℂ`, with moment map `z ↦ -(‖z‖² / 2) ψ₀`, where `ψ₀(ξ) = Im (ι_* ξ)`. -/
theorem hamiltonianTorusData_circle :
    (imInnerSymplecticForm E).constSmooth.HamiltonianTorusData
      fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra := by
  have h : (fun z : E ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra) =
      (imInnerSymplecticForm E).linearActionMomentMap (𝓡 1) Circle :=
    funext fun z ↦ (imInnerSymplecticForm_linearActionMomentMap_circle z).symm
  rw [h]
  exact SymplecticForm.hamiltonianTorusData_linearActionMomentMap (I := 𝓡 1) (T := Circle) _
    imInnerSymplecticForm_circle_smul

end MomentMap

/-! ### Levels: the singular zero level, regular values and free levels -/

section Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  {h : (imInnerSymplecticForm E).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra}

/-- **The levels of the diagonal circle action are spheres.** A vector lies on the level of
`-(r² / 2) ψ₀` exactly when its squared length is `r²`. -/
theorem mem_levelSubMulAction_circle_iff {r : ℝ} {z : E} :
    z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) ↔ ‖z‖ ^ 2 = r ^ 2 := by
  rw [h.mem_levelSubMulAction]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]⟩
  have := smul_left_injective ℝ imCircleLieAlgebra_ne_zero hz
  linarith

/-- **The zero level of the diagonal circle action is the origin**: the preimage of the coadjoint
orbit `{0}` is the level of `-(r² / 2) ψ₀` for `r = 0`. -/
theorem mem_orbitPreimageSubMulAction_zero_circle_iff {z : E} :
    z ∈ h.orbitPreimageSubMulAction 0 ↔ z = 0 := by
  have h₀ := mem_levelSubMulAction_circle_iff (h := h) (r := 0) (z := z)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    zero_smul, sq_eq_zero_iff, norm_eq_zero, h.mem_levelSubMulAction] at h₀
  rw [h.mem_orbitPreimageSubMulAction_zero, h₀]

/-- **The reduced space of the diagonal circle action at `0` has at most one point**: the zero
level is the origin. -/
theorem subsingleton_orbitRel_quotient_orbitPreimageSubMulAction_zero_circle :
    Subsingleton (MulAction.orbitRel.Quotient Circle (h.orbitPreimageSubMulAction 0)) :=
  ⟨Quotient.ind₂ fun x y ↦ congrArg (Quotient.mk _) <| Subtype.ext <| by
    rw [mem_orbitPreimageSubMulAction_zero_circle_iff.1 x.property,
      mem_orbitPreimageSubMulAction_zero_circle_iff.1 y.property]⟩

/-- The reduced space of the diagonal circle action at `0` contains the orbit of the origin. -/
theorem nonempty_orbitRel_quotient_orbitPreimageSubMulAction_zero_circle :
    Nonempty (MulAction.orbitRel.Quotient Circle (h.orbitPreimageSubMulAction 0)) :=
  ⟨Quotient.mk _ ⟨0, mem_orbitPreimageSubMulAction_zero_circle_iff.2 rfl⟩⟩

/-- Every multiple `r u` of a unit vector `u` lies on the level of `-(r² / 2) ψ₀`. -/
theorem smul_mem_levelSubMulAction_circle (r : ℝ) (u : sphere (0 : E) 1) :
    r • (u : E) ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) := by
  rw [mem_levelSubMulAction_circle_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
    Real.norm_eq_abs, sq_abs]

/-- For `r > 0`, a vector `z` on the level of `-(r² / 2) ψ₀` has length `r`, so `r⁻¹ z` is a unit
vector. -/
theorem inv_smul_mem_sphere_of_mem_levelSubMulAction_circle {r : ℝ} (hr : 0 < r) {z : E}
    (hz : z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    r⁻¹ • z ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (mem_levelSubMulAction_circle_iff.1 hz),
    inv_mul_cancel₀ hr.ne']

/-- For `r ≠ 0`, the level of `-(r² / 2) ψ₀` does not contain the origin. -/
theorem ne_zero_of_mem_levelSubMulAction_circle {r : ℝ} (hr : r ≠ 0) {z : E}
    (hz : z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) : z ≠ 0 := by
  rintro rfl
  have := mem_levelSubMulAction_circle_iff.1 hz
  rw [norm_zero] at this
  exact hr (by simpa using this.symm)

/-- **Nonzero vectors are regular points of the moment map.** At every `z ≠ 0` the differential of
the moment map of the diagonal circle action is onto. -/
theorem differential_surjective_circle_of_ne_zero {z : E} (hz : z ≠ 0) :
    Surjective (h.differential z) :=
  h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    ((SymplecticForm.isSymplectic_constSmooth _).isNondegenerate.nondegenerate_bilinFormAt z)
    (stabilizer_circle_eq_bot_of_ne_zero hz)

/-- **Nonzero values are regular values.** For `r ≠ 0`, the differential of the moment map of the
diagonal circle action is onto at every point of the level of `-(r² / 2) ψ₀`. -/
theorem differential_surjective_circle_of_apply_eq {r : ℝ} (hr : r ≠ 0) :
    ∀ z : E, (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra = (-(r ^ 2 / 2)) • imCircleLieAlgebra →
      Surjective (h.differential z) := fun _ hz ↦
  differential_surjective_circle_of_ne_zero (h := h)
    (ne_zero_of_mem_levelSubMulAction_circle hr (h.mem_levelSubMulAction.2 hz))

/-- **The circle acts freely on the levels of nonzero values.** For `r ≠ 0` the circle acts freely
on the level of `-(r² / 2) ψ₀`, the sphere of radius `|r|`. -/
theorem isCancelSMul_levelSubMulAction_circle {r : ℝ} (hr : r ≠ 0) :
    IsCancelSMul
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
        ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
      (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :=
  h.isCancelSMul_levelSubMulAction fun _ hx ↦ stabilizer_circle_eq_bot_of_ne_zero
    (ne_zero_of_mem_levelSubMulAction_circle hr (h.mem_levelSubMulAction.2 hx))

end Level

end TauCeti
