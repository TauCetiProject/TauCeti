/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Zorn

/-!
# Small quotients in which finitely many vectors stay nonzero

Let `V` be a vector space over a finite field `K`, of any dimension, and let `D` be a finite set
of vectors. `Submodule.exists_finite_quotient_forall_mem_eq_zero` gives a subspace `W` containing
no nonzero element of `D` and whose quotient `V ⧸ W` is finite, with at most
`(#K - 1) * #(D \ {0}) + 1` elements. So the nonzero elements of `D` are kept nonzero by a linear
map to a space whose size is linear in that of `D`.

This bounds the size of the finite vector space in which a set of small doubling has a Freiman
model, with `D` an iterated difference set.
-/

public section

open scoped Finset

namespace Submodule

/-- Over a finite field `K`, for every finite set `D` of vectors there is a subspace `W` that
contains no nonzero element of `D` and has a finite quotient with at most
`(#K - 1) * #(D \ {0}) + 1` elements. -/
theorem exists_finite_quotient_forall_mem_eq_zero {K V : Type*} [DivisionRing K]
    [Finite K] [AddCommGroup V] [Module K V] [DecidableEq V] (D : Finset V) :
    ∃ W : Submodule K V, (∀ x ∈ D, x ∈ W → x = 0) ∧ Finite (V ⧸ W) ∧
      Nat.card (V ⧸ W) ≤ (Nat.card K - 1) * #(D.erase 0) + 1 := by
  obtain ⟨W, -, hW⟩ := zorn_le_nonempty₀ {W : Submodule K V | ∀ x ∈ D, x ∈ W → x = 0}
    (fun c hc hchain y hy ↦ ⟨sSup c, fun x hx hxc ↦ by
      obtain ⟨W, hWc, hxW⟩ := (mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxc
      exact hc hWc x hx hxW, fun _ ↦ le_sSup⟩) ⊥ (by simp)
  -- By maximality, every nonzero class is a nonzero multiple of the class of a point of `D`.
  have hsurj : ((fun p : Kˣ × V ↦ p.1 • W.mkQ p.2) '' (Set.univ ×ˢ (D.erase 0 : Set V))) ∪ {0} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    by_cases hv : v ∈ W
    · exact Or.inr (by simpa using hv)
    have hlt : W < W ⊔ span K {v} := by
      rw [left_lt_sup, span_singleton_le_iff_mem]; exact hv
    obtain ⟨x, hxD, hx, hx0⟩ : ∃ x ∈ D, x ∈ W ⊔ span K {v} ∧ x ≠ 0 := by
      simpa using hW.not_prop_of_gt hlt
    obtain ⟨w, hw, _, hcv, rfl⟩ := mem_sup.1 hx
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hcv
    have hc : c ≠ 0 := by
      rintro rfl
      exact hx0 (hW.prop _ hxD (by simpa using hw))
    refine Or.inl ⟨⟨(Units.mk0 c hc)⁻¹, w + c • v⟩, by simp [hxD, hx0], ?_⟩
    have hw0 : W.mkQ w = 0 := (Quotient.mk_eq_zero W).2 hw
    dsimp only
    rw [map_add, map_smul, hw0, zero_add, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_smul_smul₀ hc]
  have hfin : ((fun p : Kˣ × V ↦ p.1 • W.mkQ p.2) ''
      (Set.univ ×ˢ (D.erase 0 : Set V))).Finite :=
    (Set.finite_univ.prod (D.erase 0).finite_toSet).image _
  refine ⟨W, hW.prop, Set.finite_univ_iff.1 (hsurj ▸ hfin.union (Set.finite_singleton 0)), ?_⟩
  rw [← Set.ncard_univ, ← hsurj]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_singleton]
  gcongr
  refine (Set.ncard_image_le (Set.finite_univ.prod (D.erase 0).finite_toSet)).trans ?_
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_units, Set.ncard_coe_finset]

end Submodule
