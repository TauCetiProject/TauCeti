/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.Padics.UnitsCharacter
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Closed subgroups of the p-adic units

Every closed subgroup of `ℤ_pˣ` is finite or has an open subgroup topologically isomorphic
to the additive group of `ℤ_p`. In the infinite case the subgroup itself is open in
`ℤ_pˣ`. The intersection with the deep principal units is nontrivial, because the quotient
by the deep principal units is finite. Under the logarithm it is a nontrivial closed
subgroup of `ℤ_p`, hence a level `p^n ℤ_p`.

In particular, the image of a continuous character of a compact group into `ℤ_pˣ` satisfies
the finite-or-one-dimensional character-image hypothesis in the Tate–Sen character criterion.
A continuous character of a compact group into `ℚ_pˣ` factors through the p-adic units.
-/

public section

open TauCeti

namespace Subgroup

variable {p : ℕ} [Fact p.Prime] (H : Subgroup ℤ_[p]ˣ)

/-- A subgroup of infinite order meets the deep principal units nontrivially. -/
private theorem comap_unitsPrincipal_ne_bot_of_not_finite (hfin : ¬Finite H) :
    H.comap (unitsPrincipal p (padicUnitsDepth p)).subtype ≠ ⊥ := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  intro he
  let f : H →* (ℤ_[p]ˣ ⧸ U) := (QuotientGroup.mk' U).comp H.subtype
  have hfker : f.ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hxU : (x : ℤ_[p]ˣ) ∈ U := (QuotientGroup.eq_one_iff _).mp hx
    have hxJ : (⟨(x : ℤ_[p]ˣ), hxU⟩ : U) ∈ H.comap U.subtype := x.property
    rw [he, Subgroup.mem_bot] at hxJ
    exact Subtype.ext (congrArg (fun y : U ↦ (y : ℤ_[p]ˣ)) hxJ)
  exact hfin (Finite.of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hfker))

/-- Every infinite closed subgroup of the p-adic units is open. -/
theorem isOpen_padicUnits_of_isClosed_of_not_finite
    (hH : IsClosed (H : Set ℤ_[p]ˣ)) (hfin : ¬Finite H) :
    IsOpen (H : Set ℤ_[p]ˣ) := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  have hU : IsOpen (U : Set ℤ_[p]ˣ) := isOpen_unitsPrincipal p _
  have hne : H ⊓ U ≠ ⊥ := by
    intro he
    apply comap_unitsPrincipal_ne_bot_of_not_finite H hfin
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hx' : (x : ℤ_[p]ˣ) ∈ H ⊓ U := ⟨hx, x.property⟩
    rw [he, Subgroup.mem_bot] at hx'
    exact Subtype.ext hx'
  obtain ⟨n, -, hn⟩ := exists_eq_unitsPrincipal_of_isClosed (padicUnitsDepth_pos p)
    two_le_padicUnitsDepth (hH.inter (U.isClosed_of_isOpen hU)) inf_le_right hne
  exact Subgroup.isOpen_mono (show H ⊓ U ≤ H from inf_le_left) (hn ▸ isOpen_unitsPrincipal p n)

/-- An infinite closed subgroup of the p-adic units has an open subgroup isomorphic as
a topological group to the additive p-adic integers. -/
theorem exists_openSubgroup_padicInt_equiv_of_isClosed_of_not_finite
    (hH : IsClosed (H : Set ℤ_[p]ˣ)) (hfin : ¬Finite H) :
    ∃ V : OpenSubgroup H, Nonempty (V ≃ₜ* Multiplicative ℤ_[p]) := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  let J := H.comap U.subtype
  have hJ : IsClosed (J : Set U) := hH.preimage continuous_subtypeVal
  have hJne : J ≠ ⊥ := comap_unitsPrincipal_ne_bot_of_not_finite H hfin
  let e := unitsPrincipalLogEquiv p
  let M := J.map e.toMulEquiv.toMonoidHom
  have hM : IsClosed (M : Set (Multiplicative ℤ_[p])) := by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isClosedMap _ hJ
  have hMne : M ≠ ⊥ := by
    intro hm
    apply hJne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hxe : e x ∈ M := ⟨x, hx, rfl⟩
    rw [hm, Subgroup.mem_bot] at hxe
    exact e.injective (hxe.trans e.map_one.symm)
  obtain ⟨n, hn⟩ := M.exists_eq_padicIntLevel_of_isClosed hM hMne
  let V : OpenSubgroup H :=
    ⟨U.comap H.subtype, (isOpen_unitsPrincipal p _).preimage continuous_subtypeVal⟩
  let b : V ≃ₜ* J :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  exact ⟨V, ⟨b.trans ((e.ofSubgroups J (padicIntLevel p n).toSubgroup hn).trans
    (padicIntLevelEquiv p n).symm)⟩⟩

end Subgroup

namespace ContinuousMonoidHom

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ)

/-- The image of a continuous p-adic unit character of a compact group is finite or has an
open subgroup topologically isomorphic to the additive p-adic integers. -/
theorem finite_range_or_exists_openSubgroup_padicInt_equiv :
    Finite χ.toMonoidHom.range ∨
      ∃ V : OpenSubgroup χ.toMonoidHom.range, Nonempty (V ≃ₜ* Multiplicative ℤ_[p]) := by
  by_cases h : Finite χ.toMonoidHom.range
  · exact Or.inl h
  · exact Or.inr (χ.toMonoidHom.range.exists_openSubgroup_padicInt_equiv_of_isClosed_of_not_finite
      (isCompact_range χ.continuous).isClosed h)


/-- A continuous character of a compact group with values in the p-adic field takes values
in the integral units. It factors through its unit-part character. -/
theorem eq_padicIntUnitsInclusion_comp_padicUnitPart (ψ : G →ₜ* ℚ_[p]ˣ) :
    ψ = (padicIntUnitsInclusion p).comp ((padicUnitPart p).comp ψ) := by
  let v : ℚ_[p]ˣ →ₜ* Multiplicative ℤ :=
    ⟨normalizedValuation ℚ_[p], continuous_normalizedValuation ℚ_[p]⟩
  have h := (v.comp ψ).eq_one_of_isMulTorsionFree
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  have hv : (normalizedValuation ℚ_[p] (ψ g)).toAdd = 0 :=
    congrArg (fun f : G →ₜ* Multiplicative ℤ ↦ (f g).toAdd) h
  rw [Padic.toAdd_normalizedValuation_eq_valuation] at hv
  change (ψ g : ℚ_[p]) = (padicIntUnitsInclusion p (padicUnitPart p (ψ g)) : ℚ_[p])
  rw [coe_eq_zpow_valuation_mul_padicUnitPart (ψ g), hv, zpow_zero, one_mul,
    coe_padicIntUnitsInclusion_apply]

end ContinuousMonoidHom
