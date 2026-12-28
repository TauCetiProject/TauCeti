/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Action.Faithful

/-!
# Subgroups that displace supports contain commutators

Let a group `G` act faithfully on `α`. The support of `g ∈ G` is the set of points that it moves,
the complement of `MulAction.fixedBy α g`. If `a` maps the support of `f` off the support of `g`,
then `a * f⁻¹ * a⁻¹` commutes with `g`, and hence `⁅⁅f, a⁆, g⁆ = ⁅f, g⁆`. So a subgroup `N`
normalized by `f` and `g` that contains `a` contains `⁅f, g⁆`.

This is the usual first step in proofs, following Higman, that the commutator subgroup of a group
of homeomorphisms or permutations is simple: if a subgroup `N` normalized by `D` displaces the
supports of the elements of `D`, then it contains `⁅D, D⁆`.

## Main results

* `commutatorElement_commutatorElement_eq_of_commute`: `⁅⁅f, a⁆, g⁆ = ⁅f, g⁆` if `a * f⁻¹ * a⁻¹`
  commutes with `g`.
* `Subgroup.commutator_le_of_forall_exists_disjoint_smul`: if `D` normalizes `N` and for all
  `f, g ∈ D` some element of `N` maps the support of `f` off the support of `g`, then
  `⁅D, D⁆ ≤ N`.

## References

* G. Higman, *On infinite simple permutation groups*, Publ. Math. Debrecen 3 (1954), 221–226.
-/

public section

open MulAction
open scoped commutatorElement Pointwise

variable {G α : Type*} [Group G]

/-- If the conjugate `a * f⁻¹ * a⁻¹` commutes with `g`, then `⁅⁅f, a⁆, g⁆ = ⁅f, g⁆`. -/
theorem commutatorElement_commutatorElement_eq_of_commute {f g a : G}
    (h : Commute (a * f⁻¹ * a⁻¹) g) : ⁅⁅f, a⁆, g⁆ = ⁅f, g⁆ := by
  rw [show ⁅f, a⁆ = f * (a * f⁻¹ * a⁻¹) by rw [commutatorElement_def]; group,
    commutatorElement_def, commutatorElement_def, mul_assoc f, h.eq]
  group

/-- Let `G` act faithfully on `α`, and let `D` be a subgroup that normalizes the subgroup `N`. If
for all `f, g ∈ D` some element of `N` maps the support of `f` off the support of `g`, then `N`
contains the commutator subgroup of `D`. -/
theorem Subgroup.commutator_le_of_forall_exists_disjoint_smul [MulAction G α] [FaithfulSMul G α]
    {D N : Subgroup G} (hDN : D ≤ normalizer N)
    (h : ∀ f ∈ D, ∀ g ∈ D, ∃ a ∈ N, Disjoint (a • (fixedBy α f)ᶜ) (fixedBy α g)ᶜ) :
    ⁅D, D⁆ ≤ N := by
  refine commutator_le.2 fun f hf g hg ↦ ?_
  obtain ⟨a, ha, hfg⟩ := h f hf g hg
  -- The support of `a * f⁻¹ * a⁻¹` is the image under `a` of the support of `f`.
  have hcomm : Commute (a * f⁻¹ * a⁻¹) g := by
    refine FaithfulSMul.commute_of_smul_eq_self_or_smul_eq_self (α := α) fun x ↦
      or_iff_not_imp_left.2 fun hx ↦ not_not.1 (Set.disjoint_left.1 hfg ?_)
    rwa [Set.smul_set_compl, smul_fixedBy, ← fixedBy_inv, conj_inv]
  have hN : ∀ b ∈ N, ∀ d ∈ D, ⁅d, b⁆ ∈ N := fun b hb d hd ↦
    le_normalizer_iff_commutator_le_right.1 hDN (commutator_mem_commutator hd hb)
  rw [← commutatorElement_commutatorElement_eq_of_commute hcomm, ← commutatorElement_inv]
  exact inv_mem (hN _ (hN a ha f hf) g hg)
