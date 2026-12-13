/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Spreading
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.RepresentationTheory.LevelForms.Action
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Spanning.CyclicNormKernels
import TauCeti.RepresentationTheory.LevelForms.Dimension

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

/-- Select translates of the common cyclic norm kernel `U` on weighted level forms of positive
rank. The maps `B` must spread with error `3 / (16 * b²)`. Each translation has least positive
period `N - 1` modulo `J'`, and each level obtained by adjoining just that translation to `J'`
has trivial arithmetic stabilizers.

The selected set `t` satisfies `#t · finrank K U ≤ 5 log(1 + 2b²) · finrank K W`. The span of
its images of `U` has `Module.finrank` at least `(1 - 4/b²) · finrank K W`: for finite-dimensional
`W` this is a fraction of the target dimension, while for infinite-dimensional `W` the lower
bound is zero. -/
theorem exists_card_mul_finrank_le_and_le_finrank_biSup_map_levelForms
    {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
    {G K M W Θ : Type*} [Group G] [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W]
    {J J' : Subgroup G} (ρ : Representation K Jᵐᵒᵖ M) (Γ : Subgroup G) (h : J' ≤ J)
    (hn : J ≤ Subgroup.normalizer (J' : Set G))
    {B : Θ → levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ →ₗ[K] W}
    (hB : IsSpread B (3 / (16 * (D.b : ℝ) ^ 2)))
    (hV : 0 < finrank K (levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ))
    (z : D.levelPrimePlaces → J)
    (hz : ∀ w, IsLeast {n : ℕ | 0 < n ∧ (z w : G) ^ n ∈ J'} (D.N - 1))
    (hfree : ∀ w g, mackeySubgroup g (J' ⊔ Subgroup.zpowers (z w : G)) Γ = ⊥) :
    let U := ⨅ w, LinearMap.ker (∑ i ∈ range (D.N - 1), (ρ.levelFormsAction Γ h hn (z w)) ^ i)
    ∃ t : Finset Θ, #t * finrank K U ≤ 5 * Real.log (1 + 2 * (D.b : ℝ) ^ 2) * finrank K W ∧
      (1 - 4 / (D.b : ℝ) ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  have hw : Nonempty D.levelPrimePlaces := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, D.card_levelPrimePlaces]
    exact Fintype.card_pos
  obtain ⟨w⟩ := hw
  have hfree' (g : G) : mackeySubgroup g J' Γ = ⊥ :=
    eq_bot_mono (mackeySubgroup_mono_left le_sup_left) (hfree w g)
  obtain ⟨hclasses, hcoeff⟩ := finite_of_finrank_levelForms_pos_of_mackeySubgroup_eq_bot
    (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ hfree' hV
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hN : (1 : ℝ) < D.N := by exact_mod_cast D.prime_N.one_lt
  have hbudget : (Fintype.card D.levelPrimePlaces : ℝ) * (D.b : ℝ) ^ 8 ≤ (D.N : ℝ) - 1 := by
    rw [Fintype.card_coe, D.card_levelPrimePlaces]
    simpa only [one_mul] using
      (div_le_div_iff₀ (sub_pos.mpr hN) (pow_pos hb _)).mp D.f_div_level_sub_one_le
  refine hB.exists_card_mul_finrank_le_and_le_finrank_biSup_map_cyclicNormKernels hb.ne' hV
    (fun w ↦ ρ.levelFormsAction Γ h hn (z w)) hbudget
    (fun w ↦ ρ.levelFormsAction_pow_eq_one_of_pow_mem Γ h hn (z w) (hz w).1.2) fun w ↦ ?_
  exact (ρ.mul_finrank_fixedSubmodule_levelFormsAction_eq_of_isLeast Γ h hn
    (z w) (hz w) (hfree w)).le

end TauCeti.OneSidedBound.AdmissibleData
