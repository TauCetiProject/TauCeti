/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.BruhatTits.Iwasawa
import TauCeti.GroupTheory.BruhatTits.SL2

/-!
# The Iwasawa decomposition of `SL₂`

Let `ω` be a nontrivial real valuation of a field `K` and `O` a subring of `K` that contains every
element of nonnegative value, for instance the valuation ring of `ω`. The base point of the
apartment of the standard valuation of `SL₂(K)` is special, and `SL₂(O)` contains the elements of
nonnegative value of the two root subgroups. So the Iwasawa decomposition of the valued root datum
gives `SL₂(K) = U T SL₂(O)`, with `U` the upper unipotent subgroup and `T` the diagonal torus.
-/

open _root_.Matrix.SpecialLinearGroup TauCeti.DynkinType
open scoped MatrixGroups Pointwise

namespace TauCeti.BruhatTits

variable {K : Type*} [Field K] (ω : AddValuation K (WithTop ℝ))

/-- The Iwasawa decomposition `SL₂(K) = U T SL₂(O)`. -/
example (hω : ∃ x : K, x ≠ 0 ∧ ω x ≠ 0) (O : Subring K) (hO : ∀ c, 0 ≤ ω c → c ∈ O) :
    ((transvectionHom (zero_ne_one : (0 : Fin 2) ≠ 1) : Multiplicative K →* SL(2, K)).range :
      Set SL(2, K)) *
      (_root_.Matrix.SpecialLinearGroup.diagonalTorus K 2 : Set SL(2, K)) *
      ((map O.subtype : SL(2, O) →* SL(2, K)).range : Set SL(2, K)) = Set.univ := by
  have hx : (Apartment.base (Valuation.sl2 ℝ ω hω)).IsSpecial :=
      Apartment.isSpecial_iff.mpr fun i ↦ by
    have h : (0 : ℝ) ∈ (Valuation.sl2 ℝ ω hω).primedValueSet i := by
      rw [Valuation.primedValueSet_eq_valueSet, Valuation.valueSet_sl2]
      exact ⟨1, one_ne_zero, by simp⟩
    exact ⟨⟨i, 0, h⟩, by simp, 1, one_pos, by simp⟩
  have h := hx.positiveSubgroup_mul_T_mul_eq_univ (RootDatum.isGenerating_sl2 ℝ K)
    (K := (map O.subtype : SL(2, O) →* SL(2, K)).range) fun i g hg ↦ by
      rw [Apartment.val_base] at hg
      obtain ⟨p, rfl⟩ := (typeAIndexEquiv 1).surjective i
      have hU := Valuation.filtration_le_U _ _ _ hg
      rw [RootDatum.sl2_U_typeAIndexEquiv] at hU
      obtain ⟨c, rfl⟩ := hU
      rw [transvectionHom_apply] at hg ⊢
      have h0 := (Valuation.transvection_mem_filtration_sl2_iff ℝ ω hω p _ 0).mp hg
      exact ⟨transvection p.property ⟨c.toAdd, hO _ (by exact_mod_cast h0)⟩,
        map_transvection _ _ _⟩
  rwa [RootDatum.sl2_positiveSubgroup, RootDatum.sl2_T] at h

end TauCeti.BruhatTits
