/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
public import TauCeti.Algebra.Algebra.Unipotent

/-!
# Change of coordinates between conjugate tangent frames

Conjugation carries a tangent frame to the tangent space of the conjugate subgroup.
Coordinates in a second frame give a linear map between the parameter spaces.
For an injective representation, the lifted exponential of the new vector is the
conjugate of the original lifted exponential.
-/

public section

open Set TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R : Type*}

section

variable [MulOneClass G] {𝕜 : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R]
  [TopologicalSpace R]
  {E F : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Conjugate the vector in frame `B` by `ρ g` and read its coordinates with `Q`. -/
noncomputable def MonoidHom.frameChange (ρ : G →* Rˣ) (B : E →L[𝕜] R)
    (g : G) (Q : R →L[𝕜] F) : E →ₗ[𝕜] F :=
  Q.toLinearMap ∘ₗ Units.conjLinear 𝕜 (ρ g) ∘ₗ B.toLinearMap

/-- A change of frame is the composite of the original frame, conjugation,
and the new coordinate map. -/
theorem MonoidHom.frameChange_def (ρ : G →* Rˣ) (B : E →L[𝕜] R)
    (g : G) (Q : R →L[𝕜] F) :
    ρ.frameChange B g Q = Q.toLinearMap ∘ₗ Units.conjLinear 𝕜 (ρ g) ∘ₗ B.toLinearMap := (rfl)

/-- Apply the coordinate map to a vector. -/
@[simp] theorem MonoidHom.frameChange_apply (ρ : G →* Rˣ) (B : E →L[𝕜] R)
    (g : G) (Q : R →L[𝕜] F) (v : E) :
    ρ.frameChange B g Q v = Q (Units.conjLinear 𝕜 (ρ g) (B v)) := by rfl

end

namespace Subgroup.IsTangentFrame

variable [Group G] {k m : ℕ} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [TopologicalSpace G] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  {D : (Fin m → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin m → ℝ)}
  (h : IsTangentFrame ρ H B P) {g : G}
  (h' : IsTangentFrame ρ (H.map (MulAut.conj g).toMonoidHom) D Q)

include h h'

/-- The target frame recovers the conjugated vector from the new coordinates. -/
theorem apply_frameChange (v : Fin k → ℝ) :
    D (ρ.frameChange B g Q v) = Units.conjLinear ℝ (ρ g) (B v) := by
  rw [MonoidHom.frameChange_apply]
  apply h'.right_inv
  apply mem_linearTangent_iff.mpr
  intro t
  obtain ⟨a, ha, he⟩ := mem_linearTangent_iff.mp (h.mem v) t
  refine ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, ?_⟩
  rw [← map_smul (Units.conjLinear ℝ (ρ g))]
  simpa only [map_mul, map_inv, he, Units.conjLinear_apply, Units.inv_eq_val_inv] using
    (expUnit_units_conj (ρ g) (t • B v)).symm

/-- A change between tangent frames preserves distinct coordinates. -/
theorem frameChange_injective : Function.Injective (ρ.frameChange B g Q) := by
  intro v w hv
  apply h.left_inv.injective
  apply ((Module.End.isUnit_iff _).mp ((Group.isUnit (ρ g)).map (Units.conjLinear ℝ))).injective
  rw [← h.apply_frameChange h', ← h.apply_frameChange h', hv]

/-- Exponentiation in the new coordinates gives the conjugate group element. -/
theorem linearExp_frameChange (hρ : Function.Injective ρ) (v : Fin k → ℝ) :
    linearExp ρ (D (ρ.frameChange B g Q v)) = g * linearExp ρ (B v) * g⁻¹ := by
  apply hρ
  rw [h'.map_linearExp]
  simpa only [map_mul, map_inv, h.map_linearExp,
    h.apply_frameChange h', Units.conjLinear_apply, Units.inv_eq_val_inv] using
    expUnit_units_conj (ρ g) (B v)

end Subgroup.IsTangentFrame
