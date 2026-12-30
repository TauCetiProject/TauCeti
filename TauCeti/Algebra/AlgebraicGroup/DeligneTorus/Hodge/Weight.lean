/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Weight
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Central
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Centrality of the weight from adjoint Hodge types

If every adjoint Hodge type of a homomorphism from the Deligne torus has weight zero,
the inverse diagonal acts trivially on the real Lie algebra. For a connected target of
finite type, evaluating this action at 2 shows that the weight cocharacter is central.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} {h : H ⟶ CommHopfAlgCat.of ℝ S}

/-- If the adjoint Hodge types have weight zero, the inverse diagonal acts trivially
on the real Lie algebra. -/
@[simp]
theorem adjointRealAction_weight [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
    (hh : ∀ p q, p + q ≠ 0 → adjointHodgeComponent h p q = ⊥) (r : ℝˣ) :
    adjointRealAction h (weight ℝ r) = 1 := by
  let z := weight ℝ r
  have hz : star (realPointsMulEquiv z) = realPointsMulEquiv z := by
    apply Units.ext
    simp [z]
  apply (LinearMap.baseChange_inj ℝ _ ℂ).mp
  rw [LinearMap.baseChange_one]
  apply Submodule.hom_ext_of_iSup_eq_top
    (isInternal_adjointHodgeComponent h).submodule_iSup_eq_top
  rintro ⟨p, q⟩ v hv
  by_cases hpq : p + q = 0
  · rw [baseChange_adjointRealAction_of_mem_adjointHodgeComponent h z hv, hz, ← zpow_add,
      ← neg_add, hpq]
    simp
  · simp only [hh p q hpq, Submodule.mem_bot] at hv
    simp [hv]

/-- For a connected real group of finite type with adjoint Hodge types of weight zero,
the composite with the weight cocharacter of the Deligne torus is scheme-theoretically central. -/
theorem isCentralPoint_weightCocharacter_comp [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] (hh : ∀ p q, p + q ≠ 0 → adjointHodgeComponent h p q = ⊥) :
    HopfAlgebra.IsCentralPoint (toConv (weightCocharacter.comp h.hom).toAlgHom) := by
  let t : ℝˣ := Units.mk0 2 two_ne_zero
  refine BialgHom.isCentralPoint_of_forall_basePointsAdjointLieEquiv_eq_self _ t ?_ fun x ↦ ?_
  · intro m n hmn
    exact zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
      (by simpa [t] using congrArg Units.val hmn)
  · have hp : Cocharacter.pointsHom ℝ (weightCocharacter.comp h.hom) t =
        BialgHom.mapDomain h.hom (weight ℝ t) := by
      simp only [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply,
        BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    rw [hp, ← adjointRealAction_apply, adjointRealAction_weight hh, one_apply_eq_self]

end TauCeti.DeligneTorus
