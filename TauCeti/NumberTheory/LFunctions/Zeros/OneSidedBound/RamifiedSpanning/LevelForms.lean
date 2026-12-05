/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSpanning
public import TauCeti.RepresentationTheory.LevelForms.Cyclic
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
The selected translates, counted with weight the ramified dimension, span at least a share
`1 - 4/b²` of the target dimensions. -/
theorem exists_card_mul_finrank_le_and_le_finrank_biSup_map_levelForms
    {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
    {G K M W Θ : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup W] [Module K W]
    {J J' : Subgroup G} (ρ : Representation K Jᵐᵒᵖ M) (Γ : Subgroup G) (h : J' ≤ J)
    [(J'.subgroupOf J).Normal] [Finite (DoubleCoset.Quotient (Γ : Set G) J')]
    {B : Θ → levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ →ₗ[K] W}
    (hB : IsSpread B (3 / (16 * (D.b : ℝ) ^ 2)))
    (hV : 0 < finrank K (levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ))
    (z : D.levelPrimePlaces → J) (hz : ∀ w, orderOf (z w : J ⧸ J'.subgroupOf J) = D.N - 1)
    (hfree : ∀ w g, mackeySubgroup g (J' ⊔ Subgroup.zpowers (z w : G)) Γ = ⊥) :
    let hn := (Subgroup.normal_subgroupOf_iff_le_normalizer h).mp inferInstance
    let U := ⨅ w, LinearMap.ker (∑ i ∈ range (D.N - 1), (ρ.levelFormsAction Γ h hn (z w)) ^ i)
    ∃ t : Finset Θ, #t * finrank K U ≤ 5 * Real.log (1 + 2 * (D.b : ℝ) ^ 2) * finrank K W ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  intro hn
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hN : (1 : ℝ) < D.N := by exact_mod_cast D.prime_N.one_lt
  have hbudget : (Fintype.card D.levelPrimePlaces : ℝ) * (D.b : ℝ) ^ 8 ≤ (D.N : ℝ) - 1 := by
    rw [Fintype.card_coe, D.card_levelPrimePlaces]
    simpa only [one_mul] using
      (div_le_div_iff₀ (sub_pos.mpr hN) (pow_pos hb _)).mp D.f_div_level_sub_one_le
  refine hB.exists_card_mul_finrank_le_and_le_finrank_biSup_map_cyclicNormKernels hb.ne' hV
    (fun w ↦ ρ.levelFormsAction Γ h hn (z w)) hbudget ?_ ?_
  · intro w
    apply ρ.levelFormsAction_pow_eq_one_of_pow_mem Γ h hn
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hz, pow_orderOf_eq_one]
  · intro w
    simpa only [hz] using
      (ρ.orderOf_mul_finrank_fixedSubmodule_levelFormsAction Γ h (z w) (hfree w)).le

end TauCeti.OneSidedBound.AdmissibleData
