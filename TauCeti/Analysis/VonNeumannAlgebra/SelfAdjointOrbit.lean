/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Closed self-adjoint orbits

On a real or complex Hilbert space, evaluating the self-adjoint elements of a star
subalgebra at a vector gives a real subspace. Its closure can be tested against closed
real subspaces and real orthogonal complements without assuming cyclicity or any
closure condition on the algebra.

On a complex Hilbert space, `StarMemClass.apply_eq_apply_star_of_eq_on_selfAdjoint_orbit`
extends agreement of a conjugate-linear and a linear map on the self-adjoint orbit
to the full orbit, with an adjoint on the linear side.
-/

namespace StarSubalgebra

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
local notation "Op" => H →L[𝕜] H
variable {M : StarSubalgebra 𝕜 (H →L[𝕜] H)} {Ω : H}

section
variable [NormedSpace ℝ H]

/-- The real subspace obtained by evaluating the self-adjoint part of `M` at `Ω`. -/
private noncomputable def selfAdjointOrbit (M : StarSubalgebra 𝕜 Op) (Ω : H) : Submodule ℝ H :=
  (M.toSubalgebra.toSubmodule.restrictScalars ℝ ⊓
    selfAdjoint.submodule ℝ Op).map
      ((ContinuousLinearMap.apply 𝕜 H Ω).toLinearMap.restrictScalars ℝ)

/-- The norm closure of the self-adjoint orbit of `Ω` under `M`, as a closed real subspace. -/
public noncomputable def selfAdjointOrbitClosure (M : StarSubalgebra 𝕜 Op) (Ω : H) :
    ClosedSubmodule ℝ H :=
  (M.selfAdjointOrbit Ω).closure

private theorem coe_selfAdjointOrbit (M : StarSubalgebra 𝕜 Op) (Ω : H) :
    (M.selfAdjointOrbit Ω : Set H) = {y : H | ∃ a ∈ M, IsSelfAdjoint a ∧ a Ω = y} := by
  ext y
  simp [selfAdjointOrbit, ← Submodule.mem_toAddSubgroup (selfAdjoint.submodule ℝ Op),
    selfAdjoint.mem_iff, isSelfAdjoint_iff, and_assoc]

/-- The closed real orbit is the closed real span of self-adjoint orbit vectors. -/
public theorem selfAdjointOrbitClosure_eq_closure_span (M : StarSubalgebra 𝕜 Op) (Ω : H) :
    M.selfAdjointOrbitClosure Ω =
      (Submodule.span ℝ {y : H | ∃ a ∈ M, IsSelfAdjoint a ∧ a Ω = y}).closure := by
  rw [← coe_selfAdjointOrbit, Submodule.span_eq, selfAdjointOrbitClosure]

/-- Membership in the closed real orbit is approximation by self-adjoint orbit vectors. -/
public theorem mem_selfAdjointOrbitClosure_iff {x : H} :
    x ∈ M.selfAdjointOrbitClosure Ω ↔
      x ∈ closure {y : H | ∃ a ∈ M, IsSelfAdjoint a ∧ a Ω = y} := by
  rw [selfAdjointOrbitClosure, ← SetLike.mem_coe, Submodule.coe_closure, coe_selfAdjointOrbit]

/-- Each self-adjoint element gives a vector of the closed real orbit. -/
@[grind ←] public theorem mem_selfAdjointOrbitClosure {a : Op} (ha : a ∈ M) (sa : IsSelfAdjoint a) :
    a Ω ∈ M.selfAdjointOrbitClosure Ω :=
  mem_selfAdjointOrbitClosure_iff.mpr (subset_closure ⟨a, ha, sa, rfl⟩)

/-- The vector itself belongs to the closed real orbit. -/
@[simp] public theorem mem_selfAdjointOrbitClosure_self (M : StarSubalgebra 𝕜 Op) (Ω : H) :
    Ω ∈ M.selfAdjointOrbitClosure Ω := by
  simpa using mem_selfAdjointOrbitClosure (Ω := Ω) (a := (1 : Op)) (one_mem M)
    (IsSelfAdjoint.one _)

/-- A closed real subspace contains the closed orbit iff it contains each generator. -/
@[simp] public theorem selfAdjointOrbitClosure_le_iff {K : ClosedSubmodule ℝ H} :
    M.selfAdjointOrbitClosure Ω ≤ K ↔ ∀ a ∈ M, IsSelfAdjoint a → a Ω ∈ K := by
  rw [selfAdjointOrbitClosure, Submodule.closure_le, ← SetLike.coe_subset_coe,
    coe_selfAdjointOrbit]
  exact ⟨fun h a ha sa => h ⟨a, ha, sa, rfl⟩, by
    rintro h _ ⟨a, ha, sa, rfl⟩
    exact h a ha sa⟩

end

variable [InnerProductSpace ℝ H]

/-- Real orthogonality to the closed orbit can be tested on self-adjoint elements. -/
public theorem mem_orthogonal_selfAdjointOrbitClosure_iff {x : H} :
    x ∈ (M.selfAdjointOrbitClosure Ω)ᗮ ↔ ∀ a ∈ M, IsSelfAdjoint a → inner ℝ (a Ω) x = 0 := by
  rw [selfAdjointOrbitClosure, ← ClosedSubmodule.mem_orthogonal_toSubmodule_iff,
    ClosedSubmodule.orthogonal_closure, Submodule.mem_orthogonal]
  simp only [← SetLike.mem_coe, coe_selfAdjointOrbit, Set.mem_ofPred_eq,
    forall_exists_index, and_imp]
  exact ⟨fun h a ha sa => h _ a ha sa rfl, fun h _ a ha sa he => he ▸ h a ha sa⟩

end StarSubalgebra

namespace StarMemClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Type*} [SetLike S (H →L[ℂ] H)] [AddMemClass S (H →L[ℂ] H)]
  [StarMemClass S (H →L[ℂ] H)] [SMulMemClass S ℂ (H →L[ℂ] H)] {M : S}

/-- If a conjugate-linear map `D` and a linear map `A` agree on the self-adjoint orbit
of `Ω` under `M`, then `D (a Ω) = A (a* Ω)` on the full orbit. -/
public theorem apply_eq_apply_star_of_eq_on_selfAdjoint_orbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : H} {D : H →L⋆[ℂ] E} {A : H →L[ℂ] E}
    (h : ∀ b ∈ M, IsSelfAdjoint b → D (b Ω) = A (b Ω))
    {a : H →L[ℂ] H} (ha : a ∈ M) : D (a Ω) = A (star a Ω) := by
  rw [← realPart_add_I_smul_imaginaryPart a]
  simp only [star_add, star_smul, (realPart a).property.star_eq,
    (imaginaryPart a).property.star_eq, add_apply, smul_apply, map_add, map_smulₛₗ,
    starRingEnd_apply, RingHom.id_apply, h _ (realPart_mem ha) (realPart a).property,
    h _ (imaginaryPart_mem ha) (imaginaryPart a).property]

end StarMemClass
