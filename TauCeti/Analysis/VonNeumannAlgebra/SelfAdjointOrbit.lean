/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Closed self-adjoint orbits

Evaluating the self-adjoint part of a complex star subalgebra at a vector gives a real
subspace. Its closure can be tested against closed real subspaces and real orthogonal
complements before imposing cyclicity or any closure condition on the algebra.
-/

namespace StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
variable {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}

section
variable [NormedSpace ℝ H]

/-- The real subspace obtained by evaluating the self-adjoint part of `M` at `Ω`. -/
private noncomputable def selfAdjointOrbit (M : StarSubalgebra ℂ Op) (Ω : H) : Submodule ℝ H :=
  (M.toSubalgebra.toSubmodule.restrictScalars ℝ ⊓
    selfAdjoint.submodule ℝ Op).map
      ((ContinuousLinearMap.apply ℂ H Ω).toLinearMap.restrictScalars ℝ)

/-- The norm closure of the self-adjoint orbit of `Ω` under `M`, as a closed real subspace. -/
public noncomputable def selfAdjointOrbitClosure (M : StarSubalgebra ℂ Op) (Ω : H) :
    ClosedSubmodule ℝ H :=
  (M.selfAdjointOrbit Ω).closure

private theorem coe_selfAdjointOrbit (M : StarSubalgebra ℂ Op) (Ω : H) :
    (M.selfAdjointOrbit Ω : Set H) = {y : H | ∃ a ∈ M, IsSelfAdjoint a ∧ a Ω = y} := by
  ext y
  simp [selfAdjointOrbit, ← Submodule.mem_toAddSubgroup (selfAdjoint.submodule ℝ Op),
    selfAdjoint.mem_iff, isSelfAdjoint_iff, and_assoc]

/-- The closed real orbit is the closed real span of self-adjoint orbit vectors. -/
public theorem selfAdjointOrbitClosure_eq_closure_span (M : StarSubalgebra ℂ Op) (Ω : H) :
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
@[simp] public theorem mem_selfAdjointOrbitClosure_self (M : StarSubalgebra ℂ Op) (Ω : H) :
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
