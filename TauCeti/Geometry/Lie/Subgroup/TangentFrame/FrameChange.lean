/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
public import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Conjugation

/-!
# Change of tangent coordinates under conjugation

Suppose that conjugation by `g` maps `H` into `K`. A tangent frame for `K` gives
coordinates for each conjugated tangent vector of `H`. The coordinate map is
injective even when the target frame has larger dimension. If the representation
is injective, the lifted exponential of the new vector is the conjugate of the
original lifted exponential.
-/

public section

open Set TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R : Type*}

section

variable [MulOneClass G] {𝕜 : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R]
  {E F : Type*} [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]

/-- Conjugate the vector in frame `B` by `ρ g` and read its coordinates with `Q`. -/
noncomputable def MonoidHom.frameChange (ρ : G →* Rˣ) (B : E →ₗ[𝕜] R)
    (g : G) (Q : R →ₗ[𝕜] F) : E →ₗ[𝕜] F :=
  Q ∘ₗ Units.conjLinear 𝕜 (ρ g) ∘ₗ B

/-- A change of frame is the composite of the original frame, conjugation,
and the new coordinate map. -/
theorem MonoidHom.frameChange_def (ρ : G →* Rˣ) (B : E →ₗ[𝕜] R)
    (g : G) (Q : R →ₗ[𝕜] F) :
    ρ.frameChange B g Q = Q ∘ₗ Units.conjLinear 𝕜 (ρ g) ∘ₗ B := (rfl)

/-- Apply the coordinate map to a vector. -/
@[simp] theorem MonoidHom.frameChange_apply (ρ : G →* Rˣ) (B : E →ₗ[𝕜] R)
    (g : G) (Q : R →ₗ[𝕜] F) (v : E) :
    ρ.frameChange B g Q v = Q (Units.conjLinear 𝕜 (ρ g) (B v)) := (rfl)

end

namespace Subgroup.IsTangentFrame

variable [Group G] {k m : ℕ} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [TopologicalSpace G] {ρ : G →* Rˣ} {H K : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  {D : (Fin m → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin m → ℝ)}
  (h : IsTangentFrame ρ H B P) {g : G}
  (h' : IsTangentFrame ρ K D Q) (hle : H.map (MulAut.conj g).toMonoidHom ≤ K)

include h h' hle

/-- The target frame recovers the conjugated vector from the new coordinates. -/
theorem apply_frameChange (v : Fin k → ℝ) :
    D (ρ.frameChange B.toLinearMap g Q.toLinearMap v) = Units.conjLinear ℝ (ρ g) (B v) := by
  simp only [MonoidHom.frameChange_apply, ContinuousLinearMap.coe_coe]
  apply h'.right_inv
  exact Subgroup.conjLinear_mem_linearTangent H g (fun a ha ↦ hle ⟨a, ha, rfl⟩) (h.mem v)

/-- A change between tangent frames preserves distinct coordinates. -/
theorem frameChange_injective :
    Function.Injective (ρ.frameChange B.toLinearMap g Q.toLinearMap) := by
  intro v w hv
  apply h.left_inv.injective
  apply ((Module.End.isUnit_iff _).mp ((Group.isUnit (ρ g)).map (Units.conjLinear ℝ))).injective
  rw [← h.apply_frameChange h' hle, ← h.apply_frameChange h' hle, hv]

/-- Exponentiation in the new coordinates gives the conjugate group element. -/
theorem linearExp_frameChange (hρ : Function.Injective ρ) (v : Fin k → ℝ) :
    linearExp ρ (D (ρ.frameChange B.toLinearMap g Q.toLinearMap v)) =
      g * linearExp ρ (B v) * g⁻¹ := by
  apply hρ
  rw [h'.map_linearExp, h.apply_frameChange h' hle, expUnit_conjLinear, map_mul, map_mul,
    map_inv, h.map_linearExp]

end Subgroup.IsTangentFrame
