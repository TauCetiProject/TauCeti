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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Commutative
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# The maximal pro-p quotient of the integral units

The quotient of the integral units by the principal units has order prime to the residue
characteristic. The inclusion of the principal units therefore induces an isomorphism onto the
maximal pro-`p` quotient of the integral units.
-/

public section

open ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [CharP 𝓀[K] p]

/-- The first unit filtration step, included in the group of integral units, is a Sylow pro-`p`
subgroup. Its quotient is the multiplicative group of the residue field. -/
theorem isProPSylow_unitFiltration_one :
    IsProPSylow p ((unitFiltration K 1).subgroupOf (unitFiltration K 0)) := by
  let P := (unitFiltration K 1).subgroupOf (unitFiltration K 0)
  have hP : IsProP p P :=
    (Subgroup.isProP_subgroupOf_iff (unitFiltration_antitone (Nat.zero_le 1))).mpr
      (isProP_unitFiltration_succ p 0)
  have hPo : IsOpen (P : Set (unitFiltration K 0)) :=
    (isOpen_unitFiltration 1).preimage continuous_subtypeVal
  have : DiscreteTopology (unitFiltration K 0 ⧸ P) := QuotientGroup.discreteTopology hPo
  have hp := CharP.char_is_prime 𝓀[K] p
  have : Fact p.Prime := ⟨hp⟩
  have hcard : (Nat.card (unitFiltration K 0 ⧸ P)).Coprime p := by
    rw [← Subgroup.index, ← Subgroup.relIndex, relIndex_unitFiltration_one_zero,
      Nat.coprime_comm, hp.coprime_iff_not_dvd]
    let _ := Fintype.ofFinite 𝓀[K]
    obtain ⟨d, -, hq⟩ := FiniteField.card 𝓀[K] p
    have hdiv : p ∣ p ^ (d : ℕ) := dvd_pow_self p (Nat.ne_of_gt d.pos)
    rw [Nat.card_eq_fintype_card, hq]
    intro h
    have hdiff := Nat.dvd_sub hdiv h
    have hpos : 0 < p ^ (d : ℕ) := pow_pos hp.pos _
    have hone : p ^ (d : ℕ) - (p ^ (d : ℕ) - 1) = 1 := by omega
    rw [hone] at hdiff
    exact hp.not_dvd_one hdiff
  refine isProPSylow_of_maximal hP fun Q hQ _ u hu ↦ ?_
  let f := (QuotientGroup.mk' P).comp Q.subtype
  have hf : Continuous f := QuotientGroup.continuous_mk.comp continuous_subtypeVal
  have hker := hQ.ker_eq_top_of_coprime_card hf hcard
  have hmem : (⟨u, hu⟩ : Q) ∈ f.ker := hker.symm ▸ Subgroup.mem_top _
  exact (QuotientGroup.eq_one_iff u).mp (MonoidHom.mem_ker.mp hmem)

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
  rfl

/-- The comparison inverse sends the class of an integral unit to its principal component in
the Teichmüller decomposition. -/
theorem principalUnitsEquivMaximalProPQuotient_symm_mk (u : unitFiltration K 0) :
    (principalUnitsEquivMaximalProPQuotient K p).symm
      (maximalProPQuotient.mk p (unitFiltration K 0) u) = (unitFiltrationZeroEquivProd K u).2 := by
  let e := principalUnitsEquivMaximalProPQuotient K p
  let f := (MonoidHom.snd _ _).comp (unitFiltrationZeroEquivProd K).toMonoidHom
  have hf : Continuous f := continuous_snd.comp (unitFiltrationZeroEquivProd K).continuous
  let g := maximalProPQuotient.lift (isProP_unitFiltration_succ p 0) f hf
  have hg_mk (x : unitFiltration K 0) : g (maximalProPQuotient.mk p (unitFiltration K 0) x) =
      f x := maximalProPQuotient.lift_mk (isProP_unitFiltration_succ p 0) f hf x
  have hg (x : maximalProPQuotient p (unitFiltration K 0)) : e.symm x = g x := by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [ContinuousMulEquiv.symm_apply_apply, principalUnitsEquivMaximalProPQuotient_apply,
      hg_mk]
    have hv : (unitFiltrationZeroEquivProd K).symm (1, v) =
        Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le 1)) v := by
      apply Subtype.ext
      simp
    rw [← hv]
    simp [f]
  rw [hg, hg_mk]
  rfl

end TauCeti
