/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology as a kernel or a cokernel next to a vanishing differential

For a homological complex `K` of modules, the homology in degree `j` is the kernel of the outgoing
differential when the incoming one vanishes
(`HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero`), and the cokernel of the incoming
differential when the outgoing one vanishes
(`HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero`). These are the case of the identity
equivalence of `HomologicalComplex.homologyEquivOfIncomingDEqZero` and
`HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero`. Both are described on homology classes of
kernel elements, and their inverses on kernel elements and on classes modulo the boundaries; the
inclusion of the homology into the opcycles sends the class of `x` modulo the boundaries to the
image of `x` (`HomologicalComplex.homologyι_homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)

/-- The homology class of an element `z` of the kernel of the outgoing differential is the class of
the cycle `z`. -/
private theorem moduleCatKerHomologyClass_eq_homologyπ (z : LinearMap.ker (K.d j k).hom) :
    K.moduleCatKerHomologyClass hk z =
      K.homologyπ j (K.moduleCatCyclesMk z k hk (LinearMap.mem_ker.1 z.property)) := by
  have hz : K.moduleCatCyclesToKer j k
      (K.moduleCatCyclesMk z k hk (LinearMap.mem_ker.1 z.property)) = z :=
    Subtype.ext ((K.coe_moduleCatCyclesToKer j k _).trans
      (K.iCycles_moduleCatCyclesMk j _ k hk _))
  conv_lhs => rw [← hz]
  exact K.moduleCatKerHomologyClass_moduleCatCyclesToKer hk _

/-- **Homology with zero incoming differential.** If the incoming differential `K.d i j` vanishes,
the homology in degree `j` is the kernel of the outgoing differential `K.d j k`, by the
equivalence `HomologicalComplex.homologyEquivOfIncomingDEqZero` for the identity of `K.X j`. It
sends the class of `z` to `z`
(`HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivKerOfIncomingDEqZero (hij : K.d i j = 0) :
    K.homology j ≃ₗ[R] LinearMap.ker (K.d j k).hom :=
  K.homologyEquivOfIncomingDEqZero hi hk (LinearEquiv.refl R _) hij
    (by rw [LinearEquiv.refl_toLinearMap, Submodule.map_id])

/-- The equivalence `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends the class
of a cycle `z` to `z`, as an element of the kernel. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_homologyπ (hij : K.d i j = 0) (z : K.cycles j) :
    K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij (K.homologyπ j z) =
      K.moduleCatCyclesToKer j k z := by
  apply Subtype.ext
  rw [homologyLinearEquivKerOfIncomingDEqZero, coe_homologyEquivOfIncomingDEqZero_homologyπ,
    LinearEquiv.refl_apply, coe_moduleCatCyclesToKer]

/-- The equivalence `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends the
homology class of `z` to `z`. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass (hij : K.d i j = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij (K.moduleCatKerHomologyClass hk z) = z := by
  have hz : K.moduleCatCyclesToKer j k (K.moduleCatCyclesMk z k hk z.property) = z :=
    Subtype.ext ((K.coe_moduleCatCyclesToKer j k _).trans
      (K.iCycles_moduleCatCyclesMk j _ k hk _))
  rw [← hz, moduleCatKerHomologyClass_moduleCatCyclesToKer,
    homologyLinearEquivKerOfIncomingDEqZero_homologyπ]

/-- The inverse of `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends `z` to its
homology class. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_symm_apply (hij : K.d i j = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    (K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij).symm z =
      K.moduleCatKerHomologyClass hk z := by
  rw [LinearEquiv.symm_apply_eq, homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass]

/-- **Homology with zero outgoing differential.** If the outgoing differential `K.d j k` vanishes,
the homology in degree `j` is the cokernel of the incoming differential `K.d i j`, by the
equivalence `HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero` for the identity of `K.X j`.
It sends the class of `z` to the class of `z` modulo the boundaries
(`HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivQuotOfOutgoingDEqZero (hjk : K.d j k = 0) :
    K.homology j ≃ₗ[R] K.X j ⧸ LinearMap.range (K.d i j).hom :=
  K.homologyEquivQuotOfOutgoingDEqZero hi hk (LinearEquiv.refl R _) hjk
    (by rw [LinearEquiv.refl_toLinearMap, Submodule.map_id])

/-- The equivalence `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the class
of a cycle `z` to the class of `z` modulo the boundaries. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_homologyπ (hjk : K.d j k = 0)
    (z : K.cycles j) :
    K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk (K.homologyπ j z) =
      Submodule.Quotient.mk (K.iCycles j z) := by
  rw [homologyLinearEquivQuotOfOutgoingDEqZero, homologyEquivQuotOfOutgoingDEqZero_homologyπ,
    LinearEquiv.refl_apply]

/-- The equivalence `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the
homology class of `z` to the class of `z` modulo the boundaries. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass (hjk : K.d j k = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk (K.moduleCatKerHomologyClass hk z) =
      Submodule.Quotient.mk (z : K.X j) := by
  rw [moduleCatKerHomologyClass_eq_homologyπ, homologyLinearEquivQuotOfOutgoingDEqZero_homologyπ,
    iCycles_moduleCatCyclesMk]

/-- The inverse of `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the class
of `x` modulo the boundaries to the homology class of `x`. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk (hjk : K.d j k = 0) (x : K.X j) :
    (K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk).symm (Submodule.Quotient.mk x) =
      K.moduleCatKerHomologyClass hk
        ⟨x, by rw [LinearMap.mem_ker, hjk, ModuleCat.hom_zero, LinearMap.zero_apply]⟩ := by
  rw [LinearEquiv.symm_apply_eq,
    homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass]

/-- Under `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero`, the inclusion of the
homology into the opcycles sends the class of `x` modulo the boundaries to the image of `x` in the
opcycles. -/
theorem homologyι_homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk (hjk : K.d j k = 0)
    (x : K.X j) :
    K.homologyι j ((K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk).symm
      (Submodule.Quotient.mk x)) = K.pOpcycles j x := by
  rw [homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk, moduleCatKerHomologyClass_eq_homologyπ,
    ← ModuleCat.comp_apply, homology_π_ι, ModuleCat.comp_apply, iCycles_moduleCatCyclesMk]

end HomologicalComplex
