/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology

/-!
# The cohomology of a DG algebra as a right module over itself

A differential graded algebra `A` is a right DG module over itself
(`TauCeti.IsDGAlgebra.isDGRightModule`), the free module of rank one. Its module cohomology is the
cohomology algebra `H(A)`, with `H(A)` acting by right multiplication: the cycles and boundaries
of the module are those of the algebra. This file records the identification
`H(A) ≃ H(A_A)` (`TauCeti.IsDGAlgebra.cohomologyEquivRegular`), which sends the class of a cycle
to the class of the same cycle, and its compatibility with the actions
(`TauCeti.IsDGAlgebra.cohomologyAction_cohomologyEquivRegular`): a class `c'` acts on the image
of `c` as the image of `c * c'`.

## Main definitions

* `TauCeti.IsDGAlgebra.cohomologyEquivRegular`: the cohomology algebra as the module cohomology of
  the algebra over itself.

## Main results

* `TauCeti.IsDGAlgebra.cohomologyEquivRegular_mk`: it sends the class of a cycle to the class of
  the same cycle.
* `TauCeti.IsDGAlgebra.cohomologyAction_cohomologyEquivRegular`: the action of `H(A)` on the
  module cohomology is right multiplication.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

namespace IsDGAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)

/-- The class of the unit, as a class of the module cohomology of the algebra over itself. -/
private def oneCohomologyClass : h.isDGRightModule.Cohomology :=
  Submodule.Quotient.mk ⟨1, h.isDGRightModule.mem_cycles.2 h.map_one_eq_zero⟩

/-- A class of `H(A)` acts on the class of the unit as the class of the same cycle. -/
private theorem cohomologyAction_mk_oneCohomologyClass (z : h.cycles) :
    (h.isDGRightModule.cohomologyAction (Ideal.Quotient.mk h.boundaries.asIdeal z)).unop
        h.oneCohomologyClass =
      Submodule.Quotient.mk ⟨z, h.isDGRightModule.mem_cycles.2 (h.mem_cycles.1 z.property)⟩ := by
  rw [IsDGRightModule.cohomologyAction_mk, oneCohomologyClass, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- The cycles act on the module through their underlying elements, by right multiplication.
  exact one_mul (z : A)

/-- The map `H(A) → H(A_A)`, `c ↦ [1] · c`. -/
private def cohomologyLinearMapRegular : h.Cohomology →ₗ[R] h.isDGRightModule.Cohomology :=
  (LinearMap.applyₗ h.oneCohomologyClass).comp
    ((opLinearEquiv R).symm.toLinearMap.comp h.isDGRightModule.cohomologyAction.toLinearMap)

private theorem cohomologyLinearMapRegular_mk (z : h.cycles) :
    h.cohomologyLinearMapRegular (Ideal.Quotient.mk h.boundaries.asIdeal z) =
      Submodule.Quotient.mk ⟨z, h.isDGRightModule.mem_cycles.2 (h.mem_cycles.1 z.property)⟩ :=
  h.cohomologyAction_mk_oneCohomologyClass z

private theorem bijective_cohomologyLinearMapRegular :
    Function.Bijective h.cohomologyLinearMapRegular := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [cohomologyLinearMapRegular_mk, IsDGRightModule.quotientMk_eq_zero_iff,
      IsDGRightModule.mem_boundaries] at hc
    exact (h.quotientMk_eq_zero_iff).2 (h.mem_boundaries.2 hc)
  · induction x using Submodule.Quotient.induction_on with
    | H w =>
      refine ⟨Ideal.Quotient.mk h.boundaries.asIdeal
        ⟨w, h.mem_cycles.2 (h.isDGRightModule.mem_cycles.1 w.property)⟩, ?_⟩
      rw [cohomologyLinearMapRegular_mk]

/-- **The cohomology of a DG algebra as a right module over itself**: the module cohomology of the
free module of rank one `A_A` is the cohomology algebra `H(A)`. The class of a cycle goes to the
class of the same cycle (`TauCeti.IsDGAlgebra.cohomologyEquivRegular_mk`). -/
def cohomologyEquivRegular : h.Cohomology ≃ₗ[R] h.isDGRightModule.Cohomology :=
  LinearEquiv.ofBijective h.cohomologyLinearMapRegular h.bijective_cohomologyLinearMapRegular

/-- The identification `H(A) ≃ H(A_A)` sends the class of a cycle to the class of the same
cycle. -/
@[simp]
theorem cohomologyEquivRegular_mk (z : h.cycles) :
    h.cohomologyEquivRegular (Ideal.Quotient.mk h.boundaries.asIdeal z) =
      Submodule.Quotient.mk ⟨z, h.isDGRightModule.mem_cycles.2 (h.mem_cycles.1 z.property)⟩ :=
  h.cohomologyLinearMapRegular_mk z

/-- **`H(A)` acts on `H(A_A)` by right multiplication**: through the identification
`H(A) ≃ H(A_A)`, a class `c'` acts on the image of `c` as the image of `c * c'`. -/
theorem cohomologyAction_cohomologyEquivRegular (c c' : h.Cohomology) :
    (h.isDGRightModule.cohomologyAction c').unop (h.cohomologyEquivRegular c) =
      h.cohomologyEquivRegular (c * c') := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective c'
  rw [← map_mul, cohomologyEquivRegular_mk, cohomologyEquivRegular_mk,
    IsDGRightModule.cohomologyAction_mk, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- The cycles act on the module through their underlying elements, by right multiplication.
  rfl

end IsDGAlgebra

end TauCeti
