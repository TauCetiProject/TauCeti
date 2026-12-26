/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology

/-!
# Units of degree zero act bijectively on each degree of module cohomology

Let `M` be a right DG module over a DG algebra `A`. A class `c ∈ H⁰(A)` acts on `H(M)` preserving
degrees (`TauCeti.IsDGRightModule.cohomologyGradingAction`). If `c` is a unit of `H(A)`, its action
on `H(M)` is bijective, and this file proves that so is its action on each `H^p(M)`: the component
of degree `p` of a preimage of a class of degree `p` is again a preimage.

## Main results

* `TauCeti.IsDGRightModule.bijective_cohomologyGradingAction_of_isUnit`: a unit of degree zero acts
  bijectively on `H^p(M)`.

## References

* B. Keller, *Deriving DG categories*, Section 2.
-/

public section

namespace TauCeti

namespace IsDGRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ]
  {dM : M →ₗ[R] M}

/-- **A unit of degree zero acts bijectively on each degree of module cohomology.** -/
theorem bijective_cohomologyGradingAction_of_isUnit (hM : IsDGRightModule h ℳ dM)
    {c : h.Cohomology} (hc : c ∈ h.cohomologyGrading 0) (hu : IsUnit c) (p : ℤ) :
    Function.Bijective (hM.cohomologyGradingAction hc p) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hM.injective_cohomologyAction_of_isUnit hu ?_), fun y ↦ ?_⟩
  · rw [← coe_cohomologyGradingAction_apply hM hc, hxy, coe_cohomologyGradingAction_apply]
  · obtain ⟨x, hx⟩ :=
      (Module.End.isUnit_iff _ |>.1 (hu.map hM.cohomologyAction).unop).surjective (y : _)
    -- The component of degree `p` of a preimage `x` of `y` is a preimage of `y` of degree `p`.
    refine ⟨DirectSum.decompose hM.cohomologyGrading x p, Subtype.ext ?_⟩
    have hd := DirectSum.map_decompose_shift hM.cohomologyGrading hM.cohomologyGrading
      (hM.cohomologyAction c).unop.toAddMonoidHom id Function.injective_id
      (fun q w hw ↦ by simpa using hM.cohomologyAction_apply_mem_cohomologyGrading hc hw) p x
    rw [coe_cohomologyGradingAction_apply]
    refine hd.trans ?_
    rw [LinearMap.toAddMonoidHom_coe, hx, id, DirectSum.decompose_coe, DirectSum.of_eq_same]

end IsDGRightModule

end TauCeti
