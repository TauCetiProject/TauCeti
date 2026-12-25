/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Set.Card
public import Mathlib.Order.UpperLower.CompleteLattice
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Distributive
import TauCeti.Order.UpperLower.Grade

/-!
# The Möbius function of the lattice of lower sets

Let `α` be a partial order whose lattice of lower sets (order ideals) `LowerSet α` is locally
finite, for instance a finite poset. For lower sets `I ≤ J`, the Möbius function of `LowerSet α`
is
* `μ(I, J) = (-1) ^ #(J \ I)` when `J \ I` is an antichain
  (`LowerSet.mu_eq_neg_one_pow_ncard_sdiff`), and
* `μ(I, J) = 0` otherwise (`LowerSet.mu_eq_zero_of_not_isAntichain`).

`LowerSet α` is a distributive lattice, so its Möbius function is given by
`IncidenceAlgebra.mu_distribLattice`: `μ(I, J)` is `(-1) ^ k` if `J` is the join of the `k` atoms
of `[I, J]`, and `0` otherwise. The atoms of `[I, J]` are the lower sets `I ∪ {a}` for the minimal
elements `a` of `J \ I` (`LowerSet.covBy_sup_Iic_iff`). If `J \ I` is an antichain, every element
of it is minimal, so the atoms are indexed by `J \ I` and their join is `J`. If `a < b` in
`J \ I`, then no atom contains `b`, and every atom lies below the lower set of the elements of `J`
not above `b`, which is strictly below `J`; so `μ(I, J) = 0`
(`IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le`).

## Main results

* `LowerSet.mu_eq_neg_one_pow_ncard_sdiff`: `μ(I, J) = (-1) ^ #(J \ I)` when `I ≤ J` and `J \ I`
  is an antichain.
* `LowerSet.mu_eq_zero_of_not_isAntichain`: `μ(I, J) = 0` when `J \ I` is not an antichain.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.9.6.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), §5, Example 1.
-/

public section

namespace LowerSet

variable {α 𝕜 : Type*} [PartialOrder α] [LocallyFiniteOrder (LowerSet α)]
  [DecidableEq (LowerSet α)] {I J : LowerSet α}

/-- The Möbius function of the lattice of lower sets: if `I ≤ J` and `J \ I` is an antichain, then
`μ(I, J) = (-1) ^ #(J \ I)`. -/
theorem mu_eq_neg_one_pow_ncard_sdiff [Ring 𝕜] (hIJ : I ≤ J)
    (hA : IsAntichain (· ≤ ·) ((J : Set α) \ I)) :
    IncidenceAlgebra.mu 𝕜 I J = (-1) ^ ((J : Set α) \ I).ncard := by
  classical
  have hmem (a : α) : a ∈ I ⊔ Iic a := mem_sup_iff.2 (Or.inr (mem_Iic_iff.2 le_rfl))
  -- every element `a` of the antichain `J \ I` is minimal in it, so `I ⊔ Iic a` covers `I`
  have hcov {a : α} (ha : a ∈ (J : Set α) \ I) : I ⋖ I ⊔ Iic a :=
    covBy_sup_Iic_iff.2 ⟨ha.2, fun b hba => by_contra fun hb =>
      hA ⟨J.lower hba.le ha.1, hb⟩ ha hba.ne hba.le⟩
  -- the atoms of `[I, J]` are the lower sets `I ⊔ Iic a` for `a ∈ J \ I`
  have hatoms : (({K ∈ Finset.Icc I J | I ⋖ K} : Finset (LowerSet α)) : Set (LowerSet α)) =
      (fun a => I ⊔ Iic a) '' ((J : Set α) \ I) := by
    ext K
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨-, hKJ⟩, hK⟩
      obtain ⟨a, ha, hK'⟩ := covBy_iff_exists_insert.1 hK
      have haK : a ∈ K := by
        rw [← SetLike.mem_coe, ← hK']
        exact Set.mem_insert a _
      refine ⟨a, ⟨hKJ haK, ha⟩, ?_⟩
      exact (hK.eq_or_eq le_sup_left (sup_le hK.le (Iic_le.2 haK))).resolve_left
        fun he => ha (he ▸ hmem a)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨le_sup_left, sup_le hIJ (Iic_le.2 ha.1)⟩, hcov ha⟩
  -- distinct elements of `J \ I` give distinct atoms
  have hinj : Set.InjOn (fun a => I ⊔ Iic a) ((J : Set α) \ I) := by
    have hle {a b : α} (ha : a ∉ I) (hab : I ⊔ Iic a = I ⊔ Iic b) : a ≤ b :=
      mem_Iic_iff.1 ((mem_sup_iff.1 (hab ▸ hmem a)).resolve_left ha)
    exact fun a ha b hb hab => le_antisymm (hle ha.2 hab) (hle hb.2 hab.symm)
  -- `J` is the only element of `[I, J]` above every atom
  have hjoin : ∀ K ∈ Finset.Icc I J, (∀ a, I ⋖ a → a ≤ J → a ≤ K) → K = J := by
    intro K hK hall
    rw [Finset.mem_Icc] at hK
    refine le_antisymm hK.2 fun x hx => ?_
    by_cases hxI : x ∈ I
    · exact hK.1 hxI
    · exact hall _ (hcov ⟨hx, hxI⟩) (sup_le hIJ (Iic_le.2 hx)) (hmem x)
  rw [IncidenceAlgebra.mu_distribLattice hIJ, ite_eq_left hjoin, ← Set.ncard_coe_finset, hatoms,
    hinj.ncard_image]

/-- The Möbius function of the lattice of lower sets vanishes at `(I, J)` when `J \ I` is not an
antichain. -/
theorem mu_eq_zero_of_not_isAntichain [AddCommGroup 𝕜] [One 𝕜]
    (hA : ¬IsAntichain (· ≤ ·) ((J : Set α) \ I)) : IncidenceAlgebra.mu 𝕜 I J = 0 := by
  by_cases hIJ : I ≤ J
  swap
  · exact IncidenceAlgebra.apply_eq_zero_of_not_le hIJ _
  -- two comparable elements `a < b` of `J \ I`
  obtain ⟨a, -, haI, b, hbJ, hbI, hne, hab⟩ : ∃ a ∈ J, a ∉ I ∧ ∃ b ∈ J, b ∉ I ∧ a ≠ b ∧ a ≤ b := by
    simpa [IsAntichain, Set.Pairwise] using hA
  -- the elements of `J` not above `b` form a lower set `u` with `I ≤ u < J` above every atom
  refine IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le (u := J ⊓ (UpperSet.Ici b).compl)
    (le_inf hIJ fun x hx hbx => hbI (I.lower hbx hx))
    (lt_of_le_of_ne inf_le_left fun he => ?_) fun K hK hKJ => le_inf hKJ fun x hx hbx => ?_
  · have hbu : b ∈ J ⊓ (UpperSet.Ici b).compl := by
      rw [he]
      exact hbJ
    exact (mem_inf_iff.1 hbu).2 le_rfl
  · -- an atom `K = I ∪ {c}` containing `x ≥ b` contains `a`, so `a = c`, and then `x = c = a`
    obtain ⟨c, -, hK'⟩ := covBy_iff_exists_insert.1 hK
    have hmemK {y : α} (hy : y ∈ K) (hyI : y ∉ I) : y = c := by
      rw [← SetLike.mem_coe, ← hK'] at hy
      exact hy.resolve_right hyI
    have hxI : x ∉ I := fun hxI => hbI (I.lower hbx hxI)
    have hac : a = c := hmemK (K.lower (hab.trans hbx) hx) haI
    exact hne (le_antisymm hab (hbx.trans (hmemK hx hxI ▸ hac.symm).le))

end LowerSet
