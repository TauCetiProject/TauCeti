/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Commutative
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# The maximal pro-p quotient of the integral units

The quotient of the integral units by the principal units has order prime to the residue
characteristic. The inclusion of the principal units therefore induces an isomorphism onto the
maximal pro-`p` quotient of the integral units by
`IsProPSylow.continuousMulEquivMaximalProPQuotient`. Its inverse sends a quotient class to the
principal component of a representative under the Teichmüller splitting
`unitFiltrationZeroEquivProd`.
-/

public section

open ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [CharP 𝓀[K] p]

/-- The first unit filtration step, included in the group of integral units, is a Sylow pro-`p`
subgroup. The quotient of the integral units by the principal units is identified with the
residue-field units by `unitFiltrationGradedZeroEquivResidueFieldUnits`. -/
theorem isProPSylow_unitFiltration_one :
    IsProPSylow p ((unitFiltration K 1).subgroupOf (unitFiltration K 0)) := by
  let P := (unitFiltration K 1).subgroupOf (unitFiltration K 0)
  have hP : IsProP p P :=
    (Subgroup.isProP_subgroupOf_iff (unitFiltration_antitone (Nat.zero_le 1))).mpr
      (isProP_unitFiltration_succ p 0)
  have hPo : IsOpen (P : Set (unitFiltration K 0)) :=
    (isOpen_unitFiltration 1).preimage continuous_subtypeVal
  refine isProPSylow_of_not_dvd_index (P.isClosed_of_isOpen hPo) hP ?_
  rw [← Subgroup.relIndex, relIndex_unitFiltration_one_zero, ← ringChar.eq 𝓀[K] p,
    ← IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K])]
  simpa only [pow_one] using isUnit_natCast_natCard_pow_sub_one K one_ne_zero

/-- The principal units identify with the maximal pro-`p` quotient of the integral units by
the inclusion followed by the quotient map. -/
noncomputable def principalUnitsEquivMaximalProPQuotient :
    unitFiltration K 1 ≃ₜ* maximalProPQuotient p (unitFiltration K 0) :=
  haveI : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[K] p⟩
  (Subgroup.subgroupOfContinuousMulEquivOfLe (unitFiltration_antitone (Nat.zero_le 1))).symm.trans
    ((isProPSylow_unitFiltration_one K p).continuousMulEquivMaximalProPQuotient)

/-- On a principal unit, the comparison with the maximal pro-`p` quotient takes its class. -/
@[simp]
theorem principalUnitsEquivMaximalProPQuotient_apply (u : unitFiltration K 1) :
    principalUnitsEquivMaximalProPQuotient K p u =
      maximalProPQuotient.mk p (unitFiltration K 0)
        (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le 1)) u) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[K] p⟩
  rw [principalUnitsEquivMaximalProPQuotient, ContinuousMulEquiv.trans_apply,
    IsProPSylow.continuousMulEquivMaximalProPQuotient_apply]
  apply congrArg (maximalProPQuotient.mk p (unitFiltration K 0))
  apply Subtype.ext
  rw [Subgroup.subgroupOfContinuousMulEquivOfLe_symm_apply, Subgroup.coe_inclusion]

/-- The comparison inverse sends the class of an integral unit to its principal component in
the Teichmüller decomposition. -/
@[simp]
theorem principalUnitsEquivMaximalProPQuotient_symm_mk (u : unitFiltration K 0) :
    (principalUnitsEquivMaximalProPQuotient K p).symm (QuotientGroup.mk u) =
      (unitFiltrationZeroEquivProd K u).2 := by
  let e := principalUnitsEquivMaximalProPQuotient K p
  let f := (MonoidHom.snd _ _).comp (MonoidHom.ofClass (unitFiltrationZeroEquivProd K))
  have hf_apply (x : unitFiltration K 0) : f x = (unitFiltrationZeroEquivProd K x).2 := by
    simp only [f, MonoidHom.comp_apply, MonoidHom.coe_snd, MonoidHom.coe_ofClass]
  have hf : Continuous f := continuous_snd.comp (unitFiltrationZeroEquivProd K).continuous
  let g := maximalProPQuotient.lift (isProP_unitFiltration_succ p 0) f hf
  have hg_mk (x : unitFiltration K 0) : g (maximalProPQuotient.mk p (unitFiltration K 0) x) =
      f x := maximalProPQuotient.lift_mk (isProP_unitFiltration_succ p 0) f hf x
  have hg (x : maximalProPQuotient p (unitFiltration K 0)) : e.symm x = g x := by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [ContinuousMulEquiv.symm_apply_apply, principalUnitsEquivMaximalProPQuotient_apply,
      hg_mk, hf_apply, unitFiltrationZeroEquivProd_apply_inclusion]
  rw [← maximalProPQuotient.mk_apply p (unitFiltration K 0) u, hg, hg_mk, hf_apply]

/-- An integral unit and its principal component have the same class in the maximal pro-`p`
quotient. -/
@[simp]
theorem maximalProPQuotient_mk_unitFiltrationZeroEquivProd_snd (u : unitFiltration K 0) :
    (QuotientGroup.mk (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le 1))
      (unitFiltrationZeroEquivProd K u).2) : maximalProPQuotient p (unitFiltration K 0)) =
      QuotientGroup.mk u := by
  simpa only [principalUnitsEquivMaximalProPQuotient_symm_mk,
    principalUnitsEquivMaximalProPQuotient_apply, maximalProPQuotient.mk_apply] using
    (principalUnitsEquivMaximalProPQuotient K p).apply_symm_apply (QuotientGroup.mk u)

end TauCeti
