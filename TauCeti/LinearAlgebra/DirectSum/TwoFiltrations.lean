/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompactlyGenerated.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The splitting of a vector space by an increasing and a decreasing filtration

Let `V` and `W` be families of subspaces of a finite-dimensional vector space, `W` decreasing,
indexed by a linear order, whose dimensions count a finite list of jumps: `dim V t` is the number of
jumps at most `t` and `dim W t` the number of jumps at least `t`, where the total number of jumps is
the dimension of the space. If `V s` and `W t` are disjoint for `s < t`, then the space
is the direct sum of the intersections `V t ⊓ W t` over the jumps `t`, and the dimension of
`V t ⊓ W t` is the multiplicity of `t`.

## Main results

* `TauCeti.iSupIndep_inf_of_disjoint`: the intersections `V t ⊓ W t` over all `t` are independent.
* `TauCeti.finrank_inf_eq_card_filter_of_disjoint`: the dimension of `V t ⊓ W t`.
* `TauCeti.isInternal_inf_of_disjoint`: the direct sum decomposition.
-/

public section

open Module

namespace TauCeti

variable {K M R ι : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [LinearOrder R] {V W : R → Submodule K M} {I : Finset ι} {jump : ι → R}

omit [FiniteDimensional K M] in
/-- If `W` is decreasing and `V s` and `W t` are disjoint for `s < t`, then the subspaces
`V t ⊓ W t` over all `t` are independent. -/
theorem iSupIndep_inf_of_disjoint (hW : Antitone W)
    (hdisj : ∀ s t, s < t → Disjoint (V s) (W t)) : iSupIndep fun t ↦ V t ⊓ W t := by
  refine iSupIndep_iff_supIndep.2 fun J ↦ ?_
  induction J using Finset.induction_on_min with
  | empty => exact Finset.supIndep_empty _
  | insert s J hs ih =>
    refine ih.insert ?_
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · rw [Finset.sup_empty]
      exact disjoint_bot_right
    -- All the members of larger index lie in `W t` for the next index `t` after `s`.
    · exact (hdisj s _ (hs _ (J.min'_mem hJ))).mono inf_le_left
        (Finset.sup_le fun t ht ↦ inf_le_right.trans (hW (J.min'_le t ht)))

/-- The multiplicity of `t` is at most the dimension of `V t ⊓ W t`. -/
private theorem card_filter_eq_le_finrank_inf (hcard : I.card = finrank K M)
    (hdimV : ∀ t, finrank K (V t) = (I.filter fun i ↦ jump i ≤ t).card)
    (hdimW : ∀ t, finrank K (W t) = (I.filter fun i ↦ t ≤ jump i).card) (t : R) :
    (I.filter fun i ↦ jump i = t).card ≤ finrank K (V t ⊓ W t : Submodule K M) := by
  classical
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V t) (W t)
  have hsup := Submodule.finrank_le (V t ⊔ W t)
  have hcount := Finset.card_union_add_card_inter (I.filter fun i ↦ jump i ≤ t)
    (I.filter fun i ↦ t ≤ jump i)
  have hunion : (I.filter fun i ↦ jump i ≤ t) ∪ (I.filter fun i ↦ t ≤ jump i) = I := by
    rw [← Finset.filter_or, Finset.filter_true_of_mem fun i _ ↦ le_total _ _]
  have hinter : (I.filter fun i ↦ jump i ≤ t) ∩ (I.filter fun i ↦ t ≤ jump i) =
      I.filter fun i ↦ jump i = t := by
    rw [← Finset.filter_and]
    exact Finset.filter_congr fun i _ ↦ le_antisymm_iff.symm
  rw [hunion, hinter, ← hdimV, ← hdimW] at hcount
  omega

/-- Let `V` and `W` be families of subspaces of a finite-dimensional space, `W` decreasing, where
`dim V t` is the number of jumps at most `t`, `dim W t` is the number of jumps at least `t`, there
are as many jumps as the dimension of the space, and `V s` and `W t` are disjoint for `s < t`. Then
for every `t` the dimension of `V t ⊓ W t` is the multiplicity of `t` as a jump. -/
theorem finrank_inf_eq_card_filter_of_disjoint (hW : Antitone W) (hcard : I.card = finrank K M)
    (hdimV : ∀ t, finrank K (V t) = (I.filter fun i ↦ jump i ≤ t).card)
    (hdimW : ∀ t, finrank K (W t) = (I.filter fun i ↦ t ≤ jump i).card)
    (hdisj : ∀ s t, s < t → Disjoint (V s) (W t)) (t : R) :
    finrank K (V t ⊓ W t : Submodule K M) = (I.filter fun i ↦ jump i = t).card := by
  classical
  -- Over the jumps and `t`, the multiplicities add up to `dim M` and the dimensions to at most it.
  set J := insert t (I.image jump)
  have hle : ∑ s ∈ J, finrank K (V s ⊓ W s : Submodule K M) ≤ finrank K M := by
    have hind : iSupIndep fun s : J ↦ V s ⊓ W s :=
      (iSupIndep_inf_of_disjoint hW hdisj).comp Subtype.val_injective
    rw [← Finset.sum_coe_sort, ← finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
    exact Submodule.finrank_le _
  have hmult : I.card = ∑ s ∈ J, (I.filter fun i ↦ jump i = s).card :=
    Finset.card_eq_sum_card_fiberwise fun i hi ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  have hterm : ∀ s ∈ J, (I.filter fun i ↦ jump i = s).card ≤
      finrank K (V s ⊓ W s : Submodule K M) := fun s _ ↦
    card_filter_eq_le_finrank_inf hcard hdimV hdimW s
  exact ((Finset.sum_eq_sum_iff_of_le hterm).1 (le_antisymm (Finset.sum_le_sum hterm)
    (hle.trans_eq (hcard.symm.trans hmult))) t (Finset.mem_insert_self _ _)).symm

/-- Under the hypotheses of `TauCeti.finrank_inf_eq_card_filter_of_disjoint`, the space is the
direct sum of the subspaces `V t ⊓ W t` over the jumps `t`. -/
theorem isInternal_inf_of_disjoint (hW : Antitone W) (hcard : I.card = finrank K M)
    (hdimV : ∀ t, finrank K (V t) = (I.filter fun i ↦ jump i ≤ t).card)
    (hdimW : ∀ t, finrank K (W t) = (I.filter fun i ↦ t ≤ jump i).card)
    (hdisj : ∀ s t, s < t → Disjoint (V s) (W t)) :
    DirectSum.IsInternal fun t : I.image jump ↦ V t ⊓ W t := by
  have hind : iSupIndep fun t : I.image jump ↦ V t ⊓ W t :=
    (iSupIndep_inf_of_disjoint hW hdisj).comp Subtype.val_injective
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind ?_
  refine Submodule.eq_top_of_finrank_eq ?_
  simp only [finrank_iSup_eq_sum_finrank_of_iSupIndep hind,
    finrank_inf_eq_card_filter_of_disjoint hW hcard hdimV hdimW hdisj]
  rw [Finset.sum_coe_sort (I.image jump) fun t ↦ (I.filter fun i ↦ jump i = t).card, ← hcard]
  exact (Finset.card_eq_sum_card_image jump I).symm

end TauCeti
