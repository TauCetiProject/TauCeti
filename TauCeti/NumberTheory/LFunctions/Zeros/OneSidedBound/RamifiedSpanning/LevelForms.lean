/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSpanning
public import TauCeti.RepresentationTheory.LevelForms.Action
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Spanning by translates of ramified level forms

The cyclic norms at the places of the level factor cut out a submodule of the source level
forms. At each place the dimension loss is controlled by the index of the level enlarged by
the corresponding translation. The number of these places and the size of the level prime
on admissible data absorb the total loss in the selection of translates.

The selection and its constants are those of `New.Data.enough_forms` in
`New/Reduction/ShortAndEnough.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`.
-/

public section

open Finset Module MulOpposite Representation
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- On admissible data, select translates of the simultaneous cyclic norm kernels on weighted
level forms. If the translations have return period `N - 1` and their individual enlarged
levels are free, the fixed-space bounds and the numerical budget need not be supplied separately.
Writing `U` for the common cyclic norm kernel, the selected set `t` has weighted cost
`#t · dim U ≤ 5 log(1 + 2b²) · dim W`. The images of `U` under the selected maps span at least
`(1 - 4/b²) · dim W` dimensions. -/
theorem exists_card_mul_finrank_le_and_le_finrank_biSup_map_levelForms
    {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
    {G K M W Θ : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup W] [Module K W]
    {J J' : Subgroup G} (ρ : Representation K Jᵐᵒᵖ M) (Γ : Subgroup G) (h : J' ≤ J)
    (hn : J ≤ Subgroup.normalizer (J' : Set G))
    [(J'.subgroupOf J).Normal] [Finite (DoubleCoset.Quotient (Γ : Set G) J')]
    {B : Θ → levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ →ₗ[K] W}
    (hB : IsSpread B (3 / (16 * (D.b : ℝ) ^ 2)))
    (hV : 0 < finrank K (levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ))
    (z : D.levelPrimePlaces → J) (hz : ∀ w, orderOf (z w : J ⧸ J'.subgroupOf J) = D.N - 1)
    (hfree : ∀ w g, mackeySubgroup g (J' ⊔ Subgroup.zpowers (z w : G)) Γ = ⊥) :
    let U := ⨅ w, LinearMap.ker (∑ i ∈ range (D.N - 1), (ρ.levelFormsAction Γ h hn (z w)) ^ i)
    ∃ t : Finset Θ, #t * finrank K U ≤ 5 * Real.log (1 + 2 * (D.b : ℝ) ^ 2) * finrank K W ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hN : (1 : ℝ) < D.N := by exact_mod_cast D.prime_N.one_lt
  have hbudget : (Fintype.card D.levelPrimePlaces : ℝ) * (D.b : ℝ) ^ 8 ≤ (D.N : ℝ) - 1 := by
    rw [Fintype.card_coe, D.card_levelPrimePlaces]
    simpa only [one_mul] using
      (div_le_div_iff₀ (sub_pos.mpr hN) (pow_pos hb _)).mp D.f_div_level_sub_one_le
  have hpow (w : D.levelPrimePlaces) (n : ℕ) :
      z w ^ n ∈ J'.subgroupOf J ↔ (D.N - 1) ∣ n := by
    rw [← hz w]
    exact (QuotientGroup.orderOf_mk_dvd_iff_pow_mem _ _ _).symm
  refine hB.exists_card_mul_finrank_le_and_le_finrank_biSup_map_cyclicNormKernels hb.ne' hV
    (fun w ↦ ρ.levelFormsAction Γ h hn (z w)) hbudget ?_ ?_
  · intro w
    rw [← map_pow, ← SubgroupClass.inclusion_right h (z w ^ (D.N - 1)) ((hpow w _).2 dvd_rfl)]
    exact LinearMap.ext (ρ.levelFormsAction_apply_inclusion Γ h hn _)
  · intro w
    have hw : IsLeast {n : ℕ | 0 < n ∧ (z w : G) ^ n ∈ J'} (D.N - 1) := by
      refine ⟨⟨Nat.sub_pos_of_lt D.prime_N.one_lt, (hpow w _).2 dvd_rfl⟩, ?_⟩
      intro n hn'
      exact Nat.le_of_dvd hn'.1 ((hpow w n).1 hn'.2)
    exact (ρ.mul_finrank_fixedSubmodule_levelFormsAction_eq_of_isLeast Γ h hn (z w) hw (hfree w)).le

end TauCeti.OneSidedBound.AdmissibleData
