/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology

/-!
# The cohomology of a DG right module with zero differential

If the differential of a DG right module `M` vanishes, every element of `M` is a cycle and the only
boundary is zero, so `M` is its own cohomology
(`TauCeti.IsDGRightModule.cohomologyEquivOfEqZero`). This applies to modules concentrated in one
degree, such as the DG local system of a classical local system.

## Main definitions

* `TauCeti.IsDGRightModule.cohomologyEquivOfEqZero`: the linear equivalence from a DG right module
  with zero differential to its cohomology, sending an element to its class.
-/

public noncomputable section

namespace TauCeti

namespace IsDGRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM) (hd : dM = 0)

/-- **A DG right module with zero differential is its own cohomology**: the linear equivalence
sending an element, which is a cycle, to its class. -/
def cohomologyEquivOfEqZero : M ≃ₗ[R] hM.Cohomology :=
  have hz (a : M) : a ∈ hM.cycles := hM.mem_cycles.2 (by rw [hd, LinearMap.zero_apply])
  let q : M →ₗ[R] hM.Cohomology :=
    { toFun a := Submodule.Quotient.mk (⟨a, hz a⟩ : hM.cycles)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  LinearEquiv.ofBijective q <| by
    refine ⟨(injective_iff_map_eq_zero q).2 fun a ha ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨b, hb⟩ := hM.mem_boundaries.1 (hM.quotientMk_eq_zero_iff.1 ha)
      exact hb.symm.trans (LinearMap.congr_fun hd b)
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨z, rfl⟩

/-- The equivalence of a DG right module with zero differential with its cohomology sends an
element to its class. -/
theorem cohomologyEquivOfEqZero_apply (a : M) :
    hM.cohomologyEquivOfEqZero hd a =
      Submodule.Quotient.mk (⟨a, hM.mem_cycles.2 (by rw [hd, LinearMap.zero_apply])⟩ :
        hM.cycles) :=
  (rfl)

/-- The class of a cycle corresponds to the cycle. -/
@[simp]
theorem cohomologyEquivOfEqZero_symm_mk (z : hM.cycles) :
    (hM.cohomologyEquivOfEqZero hd).symm (Submodule.Quotient.mk z) = z :=
  (LinearEquiv.symm_apply_eq _).2 (hM.cohomologyEquivOfEqZero_apply hd z).symm

end IsDGRightModule

end TauCeti
