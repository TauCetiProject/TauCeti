/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.UniversalCoefficient.Dual
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.Algebra.Category.ModuleCat.Ext.Torsion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.Dual.FractionRing

/-!
# Integral and rational Kronecker duality

For a cochain complex over a domain, the universal coefficient sequence measures the
failure of evaluation on cohomology to be perfect. Under its splitting and projectivity
hypotheses, if the next cohomology is finite then the kernel is exactly the torsion of
the homology of the dual complex. Thus the integral correction is the entire torsion
submodule, canonically identified with Ext¹.

If the current cohomology is also finite and its cycles split off, the same pairing
becomes perfect over the fraction field. This applies in particular to complexes of
finite free modules over a discrete valuation ring, without requiring the cohomology
modules themselves to be free.
-/

public section

open CategoryTheory CategoryTheory.Abelian HomologicalComplex

universe w u

namespace CochainComplex

variable {R : Type u} [CommRing R] [IsDomain R] {α : Type*} [AddCommGroup α] [One α]
  (C : CochainComplex (ModuleCat.{u} R) α) (i : α)
  [Projective (C.cycles (i + 1))] [IsSplitMono (C.iCycles (i + 1))]
  [Module.Finite R (C.homology (i + 1))]

/-- A class of the dual complex pairs trivially with cohomology exactly when it is torsion. -/
theorem ker_dualKronecker_eq_torsion :
    LinearMap.ker (C.dualKronecker i) = Submodule.torsion R (C.dual.homology i) := by
  refine le_antisymm ?_ (C.dualKronecker i).torsion_le_ker
  rw [(C.exact_extToDualHomology_dualKronecker.{u} i).linearMap_ker_eq]
  rintro _ ⟨e, rfl⟩
  obtain ⟨a, ha⟩ := (C.homology (i + 1)).isTorsion_ext_succ.{u} (ModuleCat.of R R) 0 (x := e)
  exact ⟨a, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]⟩

section

variable [HasExt.{w} (ModuleCat.{u} R)]

/-- The integral Ext correction identifies canonically with the torsion of dual homology. -/
noncomputable def extEquivTorsionDualHomology :
    Ext.{w} (C.homology (i + 1)) (ModuleCat.of R R) 1 ≃ₗ[R]
      Submodule.torsion R (C.dual.homology i) :=
  (LinearEquiv.ofInjective _ (C.extToDualHomology_injective.{w} i)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [← (C.exact_extToDualHomology_dualKronecker.{w} i).linearMap_ker_eq,
        C.ker_dualKronecker_eq_torsion]))

/-- The inclusion into dual homology is the universal coefficient map. -/
@[simp]
theorem coe_extEquivTorsionDualHomology_apply
    (e : Ext.{w} (C.homology (i + 1)) (ModuleCat.of R R) 1) :
    (C.extEquivTorsionDualHomology i e : C.dual.homology i) = C.extToDualHomology i e := by
  simp [extEquivTorsionDualHomology]

/-- The inverse equivalence recovers the extension class representing a torsion class. -/
@[simp]
theorem extToDualHomology_extEquivTorsionDualHomology_symm_apply
    (x : Submodule.torsion R (C.dual.homology i)) :
    C.extToDualHomology.{w} i ((C.extEquivTorsionDualHomology i).symm x) = x := by
  rw [← coe_extEquivTorsionDualHomology_apply, LinearEquiv.apply_symm_apply]

end

/-- After extension to the fraction field, evaluation identifies each of the two
rationalized homology groups with the linear dual of the other. -/
theorem isPerfPair_baseChangePairing_dualKronecker
    [IsSplitMono (C.iCycles i)] [Module.Finite R (C.homology i)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    ((C.dualKronecker i).baseChangePairing K).IsPerfPair := by
  have : Module.Finite K (TensorProduct R K (C.homology i)) := Module.Finite.base_change ..
  have : Module.IsReflexive K (TensorProduct R K (C.homology i)) :=
    Module.IsReflexive.of_finite_of_free K _
  apply LinearMap.IsPerfPair.of_bijective
  rw [LinearMap.baseChangePairing_eq_baseChangeEvaluation_comp, LinearMap.coe_comp]
  refine (TauCeti.Module.Dual.baseChangeEvaluation_bijective_of_isFractionRing K _).comp
    ⟨?_, LinearMap.baseChange_surjective K (C.dualKronecker_surjective i)⟩
  rw [LinearMap.baseChange_injective_iff_isTorsion_ker, C.ker_dualKronecker_eq_torsion]
  exact Submodule.torsion_isTorsion

end CochainComplex
