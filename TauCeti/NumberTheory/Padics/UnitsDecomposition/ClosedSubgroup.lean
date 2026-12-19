/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits

/-!
# Closed subgroups of the p-adic units

Every closed subgroup of `ℤ_pˣ` is finite or has an open subgroup topologically isomorphic
to the additive group of `ℤ_p`. In the infinite case the subgroup itself is open in
`ℤ_pˣ`. Its intersection with the deep principal units is nontrivial, because the quotient
by the deep principal units is finite. The classification of closed subgroups of the principal
units identifies this intersection with a principal unit group of some finite level.

## Main results

* `Subgroup.isOpen_padicUnits_of_isClosed_of_not_finite`: an infinite closed subgroup is open.
* `Subgroup.exists_openSubgroup_padicInt_equiv_of_isClosed_of_not_finite`: an infinite closed
  subgroup has an open subgroup topologically isomorphic to the additive `ℤ_p`.
-/

public section

open TauCeti

namespace Subgroup

variable {p : ℕ} [Fact p.Prime] (H : Subgroup ℤ_[p]ˣ)

/-- An infinite subgroup meets the deep principal units nontrivially. -/
private theorem not_disjoint_unitsPrincipal_of_not_finite (hfin : ¬Finite H) :
    ¬ Disjoint H (unitsPrincipal p (padicUnitsDepth p)) := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  intro hdis
  let f : H →* (ℤ_[p]ˣ ⧸ U) := (QuotientGroup.mk' U).comp H.subtype
  have hfker : f.ker = ⊥ := by
    dsimp only [f]
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_eq_bot.mpr hdis.symm
  exact hfin (Finite.of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hfker))

/-- The intersection of an infinite closed subgroup with the deep principal units is a
principal unit group. -/
private theorem exists_inf_unitsPrincipal_eq_of_isClosed_of_not_finite
    (hH : IsClosed (H : Set ℤ_[p]ˣ)) (hfin : ¬Finite H) :
    ∃ n, padicUnitsDepth p ≤ n ∧
      H ⊓ unitsPrincipal p (padicUnitsDepth p) = unitsPrincipal p n := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  have hU : IsOpen (U : Set ℤ_[p]ˣ) := isOpen_unitsPrincipal p _
  have hne : H ⊓ U ≠ ⊥ := disjoint_iff.not.mp (not_disjoint_unitsPrincipal_of_not_finite H hfin)
  exact exists_eq_unitsPrincipal_of_isClosed (padicUnitsDepth_pos p)
    two_le_padicUnitsDepth (hH.inter (U.isClosed_of_isOpen hU)) inf_le_right hne

/-- Every infinite closed subgroup of the p-adic units is open. -/
theorem isOpen_padicUnits_of_isClosed_of_not_finite
    (hH : IsClosed (H : Set ℤ_[p]ˣ)) (hfin : ¬Finite H) :
    IsOpen (H : Set ℤ_[p]ˣ) := by
  obtain ⟨n, -, hn⟩ := exists_inf_unitsPrincipal_eq_of_isClosed_of_not_finite H hH hfin
  exact Subgroup.isOpen_mono (show H ⊓ unitsPrincipal p (padicUnitsDepth p) ≤ H from inf_le_left)
    (hn ▸ isOpen_unitsPrincipal p n)

/-- An infinite closed subgroup of the p-adic units has an open subgroup isomorphic as
a topological group to the additive p-adic integers. -/
theorem exists_openSubgroup_padicInt_equiv_of_isClosed_of_not_finite
    (hH : IsClosed (H : Set ℤ_[p]ˣ)) (hfin : ¬Finite H) :
    ∃ V : OpenSubgroup H, Nonempty (V ≃ₜ* Multiplicative ℤ_[p]) := by
  let U := unitsPrincipal p (padicUnitsDepth p)
  obtain ⟨n, hn_ge, hn⟩ := exists_inf_unitsPrincipal_eq_of_isClosed_of_not_finite H hH hfin
  have hopen : IsOpen ((H ⊓ U : Subgroup ℤ_[p]ˣ) : Set ℤ_[p]ˣ) := hn ▸ isOpen_unitsPrincipal p n
  let V : OpenSubgroup H := ⟨(H ⊓ U).subgroupOf H, hopen.preimage continuous_subtypeVal⟩
  have hn_pos := (padicUnitsDepth_pos p).trans_le hn_ge
  obtain ⟨w, hw, hw'⟩ := exists_mem_unitsPrincipal_and_notMem_succ_of_pos p hn_pos
  have e : Nonempty ((H ⊓ U : Subgroup ℤ_[p]ˣ) ≃ₜ* Multiplicative ℤ_[p]) := by
    rw [hn]
    exact ⟨(principalUnitsEquiv hn_pos (fun h ↦ (two_le_padicUnitsDepth h).trans hn_ge)
      hw hw').symm⟩
  exact ⟨V, ⟨(Subgroup.subgroupOfContinuousMulEquivOfLe inf_le_left).trans e.some⟩⟩

end Subgroup
