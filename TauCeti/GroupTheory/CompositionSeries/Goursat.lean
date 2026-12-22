/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.JordanHolder
import Mathlib.GroupTheory.Goursat

/-!
# Subdirect products and composition factors

Let `G` and `H` be finite groups and let `I ≤ G × H` project onto both factors.
Goursat's lemma (`Subgroup.goursat_surjective`) gives isomorphic quotients of `G` and `H`.
Every composition factor of this common quotient occurs in both groups by
`TauCeti.compositionFactors_quotient_add`.

* `Subgroup.eq_top_of_mem_compositionFactors_quotient_left` proves `I = ⊤` if a fixed
  isomorphism class occurs in every nontrivial quotient of `G` and is absent from `H`.
* `Subgroup.eq_top_of_mem_compositionFactors_quotient_right` exchanges `G` and `H`.

Neither group needs to be perfect. In particular the criterion can apply to the joint
image of two representations even when one image is solvable.

## References

For the Goursat argument in residual monodromy, see the following proofs.

* Qian, *Potential automorphy for GLₙ*, arXiv:2104.09761v1, Proposition 3.7.
* Boxer–Calegari–Gee–Newton–Thorne, *The Ramanujan and Sato–Tate conjectures for Bianchi
  modular forms*, arXiv:2309.15880v3, Proposition 4.4.2.
* Barnet-Lamb–Geraghty–Harris–Taylor, *A family of Calabi–Yau varieties and potential
  automorphy II*, Corollary 4.8.
-/

public section

open Function TauCeti

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
  (I : Subgroup (G × H)) {c : IsoClass}

/-- A subdirect product of finite groups is the full product if the same composition factor
`c` occurs in every nontrivial quotient of the left group and is absent from the right group. -/
theorem eq_top_of_mem_compositionFactors_quotient_left
    (h₁ : Surjective (Prod.fst ∘ I.subtype)) (h₂ : Surjective (Prod.snd ∘ I.subtype))
    (hG : ∀ (N : Subgroup G) [N.Normal], Nontrivial (G ⧸ N) → c ∈ compositionFactors (G ⧸ N))
    (hH : c ∉ compositionFactors H) : I = ⊤ := by
  have := normal_goursatFst h₁
  have := normal_goursatSnd h₂
  obtain ⟨e, -⟩ := goursat_surjective h₁ h₂
  have h : Subsingleton (G ⧸ I.goursatFst) := by
    by_contra! hnt
    apply hH
    rw [← compositionFactors_quotient_add I.goursatSnd, ← compositionFactors_congr e]
    exact Multiset.mem_add.mpr (.inl (hG _ hnt))
  have hle := I.goursatFst_prod_goursatSnd_le
  rw [QuotientGroup.subsingleton_iff.mp h,
    QuotientGroup.subsingleton_iff.mp (e.toEquiv.subsingleton_congr.mp h),
    top_prod_top] at hle
  exact top_unique hle

/-- A subdirect product of finite groups is the full product if the same composition factor
`c` occurs in every nontrivial quotient of the right group and is absent from the left group. -/
theorem eq_top_of_mem_compositionFactors_quotient_right
    (h₁ : Surjective (Prod.fst ∘ I.subtype)) (h₂ : Surjective (Prod.snd ∘ I.subtype))
    (hH : ∀ (N : Subgroup H) [N.Normal], Nontrivial (H ⧸ N) → c ∈ compositionFactors (H ⧸ N))
    (hG : c ∉ compositionFactors G) : I = ⊤ := by
  let e : G × H ≃* H × G := MulEquiv.prodComm
  rw [← map_eq_top_iff e.mapSubgroup, MulEquiv.mapSubgroup_apply]
  refine eq_top_of_mem_compositionFactors_quotient_left _ ?_ ?_ hH hG
  all_goals
    apply Surjective.of_comp (g := e.subgroupMap I)
    simp only [comp_def, coe_subtype, MulEquiv.coe_subgroupMap_apply, e, MulEquiv.coe_prodComm,
      Prod.fst_swap, Prod.snd_swap] at h₁ h₂ ⊢
    assumption

end Subgroup
