/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

/-!
# The reduced spaces of `ℂⁿ⁺¹` by the diagonal circle are complex projective spaces

Give a finite-dimensional complex inner product space `E`, such as `ℂ^ι = EuclideanSpace ℂ ι`,
its symplectic form `ω(v, w) = Im ⟪v, w⟫_ℂ` (`TauCeti.imInnerSymplecticForm`), which in the
coordinates `z_j = q_j + i p_j` of `ℂ^ι` is `Σ_j dq_j ∧ dp_j`, and let the circle `S¹ = Circle ⊆ ℂ`
act by scalar multiplication, `g • z = g z`. Write `ψ₀` for the functional `ξ ↦ Im (ι_* ξ)` on the
Lie algebra of the circle (`TauCeti.imCircleLieAlgebra`), where `ι_* ξ ∈ ℂ` is the image of `ξ`
under the derivative of the inclusion `ι : S¹ → ℂ`; it takes the value `1` on the generator of
`t ↦ exp (t i)`.

**The moment map.** The circle acts by unitary, hence symplectic, linear maps, and its moment map
is

`μ(z) = -(‖z‖² / 2) ψ₀`

(`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`): it is the moment map of a
Hamiltonian circle action (`TauCeti.hamiltonianTorusData_circle`), with the
conventions `d⟨μ, ξ⟩ = ι_(ξ_M) ω` for the fundamental vector field `ξ_M(z) = (ι_* ξ) z`. The circle
acts freely away from the origin (`TauCeti.stabilizer_circle_eq_bot_of_ne_zero`), so every value
`-(r² / 2) ψ₀` with `r ≠ 0` is a regular value, its level is the sphere `‖z‖ = |r|`
(`TauCeti.mem_levelSubMulAction_circle_iff`), and the circle acts freely on it
(`TauCeti.isCancelSMul_levelSubMulAction_circle`).

**The reduced spaces.** For `r > 0`, the Marsden–Weinstein–Meyer reduced space
`μ⁻¹(-(r² / 2) ψ₀) / S¹` of `ℂⁿ⁺¹`, with the atlas of the Marsden–Weinstein–Meyer theorem, is
diffeomorphic to complex projective space `CPⁿ` (`TauCeti.circleReducedSpaceDiffeomorph`). The
diffeomorphism sends the orbit of a point `z` of the level, a vector of length `r`, to the
complex line through it, `[r⁻¹ z]` (`TauCeti.circleReducedSpaceDiffeomorph_mk`), and it carries
the reduced symplectic form to `π r²` times the Fubini–Study form
(`TauCeti.mpullback_circleReducedSpaceDiffeomorph`):

`(μ⁻¹(-(r² / 2) ψ₀) / S¹, ω_red) ≅ (CPⁿ, π r² ω_FS)`.

The Fubini–Study form `TauCeti.ComplexProjectiveSpace.fubiniStudyForm` is normalized to give a
projective line the area `1`, and the factor `π r²` is the area of a disc of radius `r` in a
complex line of `ℂⁿ⁺¹`. At the value `-½ ψ₀` the level is the unit sphere `S²ⁿ⁺¹` and the
reduced form is `π ω_FS`; for `n = 1` this is the Hopf reduction of `ℂ²` to `CP¹`, which
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Hopf` computes in the model `S² ⊆ ℝ³`. The
dimension count `dim CPⁿ = 2n = dim ℂⁿ⁺¹ - dim S¹ - dim S¹` is the one of the
Marsden–Weinstein–Meyer theorem at a value fixed by the coadjoint action.

The diffeomorphism comes from the recognition of reduced spaces
(`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`), applied to the map
`z ↦ [r⁻¹ z]` from the level to `CPⁿ`. Its fibres are the circle orbits, since two unit vectors
span the same line exactly when they differ by a unit scalar
(`TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff_exists_circle_smul`), and it pulls `π r² ω_FS` back
to the restriction of `ω` to the level, since the Fubini–Study form is `π⁻¹` times the
restriction of `ω` to the unit sphere
(`TauCeti.ComplexProjectiveSpace.mpullback_mk_fubiniStudyForm`) and the dilation `z ↦ r⁻¹ z`
scales `ω` by `r⁻²` (`TauCeti.SymplecticForm.mpullback_smul_id_constSmooth`).

## Main definitions

* `TauCeti.circleReducedSpaceDiffeomorph`: the diffeomorphism from the reduced space of `ℂⁿ⁺¹` at
  `-(r² / 2) ψ₀` onto `CPⁿ`.

## Main results

* `TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`,
  `TauCeti.hamiltonianTorusData_circle`: the diagonal circle action on a complex inner product
  space is Hamiltonian with moment map `-(‖z‖² / 2) ψ₀`.
* `TauCeti.mem_levelSubMulAction_circle_iff`: the level of `-(r² / 2) ψ₀` is the sphere
  `‖z‖² = r²`.
* `TauCeti.differential_surjective_circle_of_apply_eq`,
  `TauCeti.isCancelSMul_levelSubMulAction_circle`: for `r ≠ 0` the value `-(r² / 2) ψ₀` is regular
  and the circle acts freely on its level.
* `TauCeti.circleReducedSpaceDiffeomorph_mk`, `TauCeti.circleReducedSpaceDiffeomorph_symm_mk`,
  `TauCeti.mpullback_circleReducedSpaceDiffeomorph`: the reduced space is `(CPⁿ, π r² ω_FS)`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with the reduction of `ℂⁿ` by the diagonal
  circle to `CPⁿ⁻¹` among its examples).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 5.4 (symplectic reduction and complex projective space).
-/

public section

noncomputable section

open Complex Function Metric Module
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

/-! ### Regular values and free levels -/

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

/-! ### The reduced spaces -/

section ReducedSpace

variable {n : ℕ} {r : ℝ}
  {h : (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra} (hr : 0 < r)
  (hreg : ∀ z : EuclideanSpace ℂ (Fin (n + 1)),
    (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra = (-(r ^ 2 / 2)) • imCircleLieAlgebra →
      Surjective (h.differential z))
  {k : ℕ} (hk : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) -
    finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = k)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData (𝓡 1)
    ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
      ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) F)

/-- The point `r⁻¹ z` of the unit sphere, for a vector `z` of length `r > 0` on the level. -/
private def levelSphere (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))),
    inv_smul_mem_sphere_of_mem_levelSubMulAction_circle hr z.property⟩

/-- The point `levelSphere hr z` of the unit sphere is the vector `r⁻¹ z`. -/
@[simp]
private theorem coe_levelSphere (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    (levelSphere hr z : EuclideanSpace ℂ (Fin (n + 1))) =
      r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))) :=
  rfl

/-- The complex line `[r⁻¹ z]` through a vector `z` of the level. -/
private def levelLine (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.mk n (levelSphere hr z)

/-- The map `z ↦ [r⁻¹ z]` factors through the unit sphere. -/
private theorem levelLine_eq_comp :
    levelLine (h := h) hr = ComplexProjectiveSpace.mk n ∘ levelSphere hr :=
  rfl

/-- Every complex line is the line through a vector of the level: through `r u` for a unit vector
`u` spanning it. -/
private theorem levelLine_surjective : Surjective (levelLine (h := h) hr) := by
  intro x
  obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective n x
  refine ⟨⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))), smul_mem_levelSubMulAction_circle r u⟩, ?_⟩
  rw [levelLine]
  refine congrArg (ComplexProjectiveSpace.mk n) (Subtype.ext ?_)
  simp [levelSphere, smul_smul, inv_mul_cancel₀ hr.ne']

/-- Two vectors of the level span the same complex line exactly when they lie in the same circle
orbit. -/
private theorem levelLine_eq_iff
    (z z' : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    levelLine hr z = levelLine hr z' ↔
      (Quotient.mk _ z : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))) = Quotient.mk _ z' := by
  rw [h.quotientMk_eq_quotientMk_iff_levelSubMulAction, levelLine, levelLine,
    ComplexProjectiveSpace.mk_eq_mk_iff_exists_circle_smul]
  refine exists_congr fun g ↦ ?_
  rw [Subtype.ext_iff, Circle.coe_smul_sphere, Circle.smul_def]
  simp only [levelSphere]
  rw [smul_comm (g : ℂ) r⁻¹]
  exact (smul_right_injective _ (inv_ne_zero hr.ne')).eq_iff

include hr in
/-- The map `z ↦ r⁻¹ z` from the level to the unit sphere is smooth. -/
private theorem contMDiff_levelSphere :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * n + 1)) ∞ (levelSphere (h := h) hr) := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  exact ((r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (n + 1)))).contMDiff.comp
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff).codRestrict_sphere
    fun z ↦ (levelSphere hr z).property

/-- The map `z ↦ [r⁻¹ z]` from the level to `CPⁿ` is smooth. -/
private theorem contMDiff_levelLine :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ (levelLine (h := h) hr) := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  exact (ComplexProjectiveSpace.contMDiff_mk ∞).comp (contMDiff_levelSphere (h := h) hr hreg hk)

/-- The map `z ↦ [r⁻¹ z]` pulls `π r²` times the Fubini–Study form back to the restriction of
`Im ⟪·, ·⟫_ℂ` to the level. -/
private theorem mpullback_levelLine :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    haveI := h.isManifold_levelSubMulAction hreg hk
    SmoothForm.mpullback (levelLine hr) (contMDiff_levelLine hr hreg hk)
        ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) =
      SmoothForm.mpullback Subtype.val
        (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  have hι := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
  have hs := contMDiff_levelSphere (h := h) hr hreg hk
  have hmk := ComplexProjectiveSpace.contMDiff_mk (n := n) ∞
  -- Step 1: `[r⁻¹ z]` factors through the unit sphere, on which the Fubini–Study form is `π⁻¹ ω`.
  have hsphere : SmoothForm.mpullback (levelLine hr) (contMDiff_levelLine hr hreg hk)
      (ComplexProjectiveSpace.fubiniStudyForm n) =
      Real.pi⁻¹ • SmoothForm.mpullback (levelSphere hr) hs
        (SmoothForm.mpullback ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _)
          contMDiff_coe_sphere (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth)
      := by
    rw [SmoothForm.mpullback_congr _ (hmk.comp hs) (levelLine_eq_comp hr),
      ← SmoothForm.mpullback_mpullback _ _ hs hmk,
      ComplexProjectiveSpace.mpullback_mk_fubiniStudyForm, SmoothForm.mpullback_smul]
  -- Step 2: the composite of `z ↦ r⁻¹ z` with the inclusion of the sphere is the dilation `L` by
  -- `r⁻¹`, which scales `ω` by `r⁻²`.
  set L := r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (n + 1)))
  have hcomp : ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) ∘ levelSphere hr =
      L ∘ (Subtype.val : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) → _) :=
    funext fun z ↦ by simp [L]
  have hdilation : SmoothForm.mpullback (levelSphere hr) hs
      (SmoothForm.mpullback ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _)
        contMDiff_coe_sphere (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth) =
      (r⁻¹ ^ 2) • SmoothForm.mpullback Subtype.val hι
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ (L.contMDiff.comp hι) hcomp,
      ← SmoothForm.mpullback_mpullback _ _ hι L.contMDiff,
      SymplecticForm.mpullback_smul_id_constSmooth, SmoothForm.mpullback_smul]
  rw [SmoothForm.mpullback_smul, hsphere, hdilation, smul_smul, smul_smul,
    show Real.pi * r ^ 2 * Real.pi⁻¹ * r⁻¹ ^ 2 = 1 by field_simp, one_smul]

variable [IsCancelSMul
  ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
  (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))]

include hreg hk d in
/-- The reduced space of `ℂⁿ⁺¹` at `-(r² / 2) ψ₀` is recognized as `(CPⁿ, π r² ω_FS)` through
the map `z ↦ [r⁻¹ z]`. -/
private theorem exists_reducedSpace_diffeomorph :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    haveI := h.isManifold_levelSubMulAction hreg hk
    haveI := h.isManifold_orbitRelQuotient hreg hk d
    ∃ Φ : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ)), 𝓘(ℝ, Fin n → ℂ)⟯
        ComplexProjectiveSpace n,
      (∀ z, Φ (Quotient.mk _ z) = levelLine hr z) ∧
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ))
          (MulAction.orbitRel.Quotient
            ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
              ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
            (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hk d).contMDiff
            η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth →
        SmoothForm.mpullback Φ Φ.contMDiff
          ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) = η := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  let := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
  have := h.isManifold_orbitRelQuotient hreg hk d
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hk d
  have hσ := SymplecticForm.isSymplectic_constSmooth
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))))
  obtain ⟨η₀, ⟨hη₀s, hη₀⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg hk d hσ
      hamiltonianTorusData_circle.mpullback_smul
  -- Along the level, `ω` is the pullback of `π r² ω_FS`.
  have hpΨ : SmoothForm.mpullback _ (contMDiff_levelLine hr hreg hk)
      ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) =
      SmoothForm.mpullback _ hp.contMDiff η₀ := by
    rw [hη₀]
    exact mpullback_levelLine hr hreg hk
  -- The reduced space has dimension `2 (n + 1) - 1 - 1 = 2 n`.
  obtain ⟨z₀, -⟩ := levelLine_surjective (h := h) hr (Classical.arbitrary _)
  have hdim : finrank ℝ (ProperSMul.QuotientModelSpace F (Fin k → ℝ)) =
      finrank ℝ (Fin n → ℂ) := by
    have := h.finrank_quotientModelSpace_add_finrank_add_finrank_lieAnnihilator hreg hk d
      hσ.isNondegenerate z₀
    -- The circle is commutative, so it fixes every functional on its Lie algebra.
    rw [lieAnnihilator_eq_top, LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at this
    have hV : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1 :=
      (factFinrankEuclideanSpaceComplex n).out
    have h𝔤 : finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 := by simp
    have hCP : finrank ℝ (Fin n → ℂ) = 2 * n := by
      rw [Module.finrank_pi_fintype]
      simp [mul_comm]
    omega
  obtain ⟨Φ, hΦp, hΦη⟩ := SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq hp
    Quotient.mk_surjective hη₀s.isNondegenerate (contMDiff_levelLine hr hreg hk)
    (levelLine_surjective hr) (fun z z' ↦ levelLine_eq_iff hr z z') hdim hpΨ
  refine ⟨Φ, fun z ↦ congrFun hΦp z, fun η hη ↦ hΦη.trans ?_⟩
  -- Pulling back along the orbit projection is injective, so `η` is the reduced form.
  exact SmoothForm.mpullback_injective_of_surjective hp.contMDiff Quotient.mk_surjective
    (fun _ ↦ hp.surjective_mfderiv (by simp) _) (hη₀.trans hη.symm)

variable (h) in
/-- **The reduced spaces of `ℂⁿ⁺¹` by the diagonal circle are `CPⁿ`.** For `r > 0`, the
Marsden–Weinstein–Meyer reduced space `μ⁻¹(-(r² / 2) ψ₀) / S¹` of the circle acting on `ℂⁿ⁺¹` by
scalar multiplication, with the atlas of the Marsden–Weinstein–Meyer theorem, is diffeomorphic to
complex projective space `CPⁿ`. The diffeomorphism sends the orbit of a vector `z` of length `r`
to the complex line `[r⁻¹ z]` through it (`TauCeti.circleReducedSpaceDiffeomorph_mk`), and it
carries the reduced symplectic form to `π r²` times the Fubini–Study form
(`TauCeti.mpullback_circleReducedSpaceDiffeomorph`).

The hypotheses `h`, `hreg` and the freeness instance are those of the atlas: they hold by
`TauCeti.hamiltonianTorusData_circle`,
`TauCeti.differential_surjective_circle_of_apply_eq` and
`TauCeti.isCancelSMul_levelSubMulAction_circle`. -/
def circleReducedSpaceDiffeomorph :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ)), 𝓘(ℝ, Fin n → ℂ)⟯
        ComplexProjectiveSpace n :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose

/-- **The reduced space of `ℂⁿ⁺¹`, in coordinates.** The diffeomorphism
`μ⁻¹(-(r² / 2) ψ₀) / S¹ ≅ CPⁿ` sends the orbit of a vector `z` of the level, of length `r`, to the
complex line `[r⁻¹ z]`. -/
@[simp]
theorem circleReducedSpaceDiffeomorph_mk
    (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    circleReducedSpaceDiffeomorph h hr hreg hk d (Quotient.mk _ z) =
      ComplexProjectiveSpace.mk n ⟨r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))),
        inv_smul_mem_sphere_of_mem_levelSubMulAction_circle hr z.property⟩ :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose_spec.1 z

/-- **The inverse of the reduced-space diffeomorphism.** It sends the complex line spanned by a
unit vector `u` to the orbit of `r u`. -/
@[simp]
theorem circleReducedSpaceDiffeomorph_symm_mk (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    (circleReducedSpaceDiffeomorph h hr hreg hk d).symm (ComplexProjectiveSpace.mk n u) =
      Quotient.mk _ ⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))),
        smul_mem_levelSubMulAction_circle r u⟩ := by
  let := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
  have hu : ComplexProjectiveSpace.mk n u = circleReducedSpaceDiffeomorph h hr hreg hk d
      (Quotient.mk _ ⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))),
        smul_mem_levelSubMulAction_circle r u⟩) := by
    rw [circleReducedSpaceDiffeomorph_mk]
    congr 1
    ext
    simp [smul_smul, inv_mul_cancel₀ hr.ne']
  rw [hu, Diffeomorph.symm_apply_apply]

/-- **Reduction of `ℂⁿ⁺¹` by the diagonal circle: the symplectic forms.** The diffeomorphism
`μ⁻¹(-(r² / 2) ψ₀) / S¹ ≅ CPⁿ` pulls `π r²` times the Fubini–Study form back to the reduced
symplectic form `η` of the Marsden–Weinstein–Meyer theorem, the form on the reduced space with
`p^* η = i^* ω` for the orbit projection `p` and the inclusion `i` of the level into `ℂⁿ⁺¹`
(`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback` in
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So the reduced space is symplectomorphic to
`(CPⁿ, π r² ω_FS)`; at `r = 1`, to `(CPⁿ, π ω_FS)`. -/
theorem mpullback_circleReducedSpaceDiffeomorph :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    haveI := h.isManifold_levelSubMulAction hreg hk
    haveI := h.isManifold_orbitRelQuotient hreg hk d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ))
        (MulAction.orbitRel.Quotient
          ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
            ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
          (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hk d).contMDiff
          η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth →
      SmoothForm.mpullback (circleReducedSpaceDiffeomorph h hr hreg hk d)
          (circleReducedSpaceDiffeomorph h hr hreg hk d).contMDiff
          ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) = η :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose_spec.2

end ReducedSpace

end TauCeti
