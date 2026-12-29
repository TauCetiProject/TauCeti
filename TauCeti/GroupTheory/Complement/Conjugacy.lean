/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Complement.Local
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.PGroup.Coset

/-!
# Conjugacy of coprime complements

Let `N` be a normal subgroup of a group `G` whose order is coprime to its index. Mathlib proves
that `N` has a complement (`Subgroup.exists_right_complement'_of_coprime`, the Schur–Zassenhaus
theorem). This file proves the conjugacy half: if `N` or `G ⧸ N` is solvable, any two complements
of `N` are conjugate by an element of `N`.

For abelian `N`, a complement `K` is the stabilizer of its own class in Mathlib's
`Subgroup.QuotientDiff`, on which `N` acts transitively (`Subgroup.exists_smul_eq`); conjugating
the base point conjugates the stabilizer. For solvable `N`, one passes to the quotient by an
abelian minimal normal subgroup `A ≤ N` and finishes with the abelian case inside the subgroup
`K ⊔ A`. For solvable `G ⧸ N`, a nontrivial normal `p`-subgroup `Q` of one complement lies in a
conjugate `K₁` of the other (as `p` does not divide `|N|`), and `K₁` normalizes `Q`; one then
applies induction either in `G ⧸ Q`, when `Q` is normal, or in the normalizer of `Q`.

## Main results

* `Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`: complements of a solvable normal
  subgroup of coprime order and index are conjugate.
* `Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable_quotient`: complements of a normal
  subgroup of coprime order and index with solvable quotient are conjugate.
* `Subgroup.IsLocalComplement.exists_mem_conj_smul_eq_of_coprime`: two local complements of `N`
  in the same subgroup `L`, of order coprime to `|N|`, are conjugate if `N` is normal in `L` and
  they or `N` are solvable.

## References

* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, Theorem 2.3.15.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, Chapter 3.
-/

public section

open scoped Pointwise

namespace Subgroup

universe u

variable {G : Type*} [Group G] {N H K : Subgroup G}

/-- Two complements of `N` are conjugate by an element of `N` when `N` is trivial or the whole
group, for then they coincide. -/
private theorem IsComplement'.exists_mem_conj_smul_eq_of_eq_bot_or_eq_top (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) (h : N = ⊥ ∨ N = ⊤) : ∃ n ∈ N, MulAut.conj n • H = K := by
  refine ⟨1, one_mem N, ?_⟩
  rw [map_one, one_smul]
  rcases h with rfl | rfl
  · rw [isComplement'_bot_left.mp hH, isComplement'_bot_left.mp hK]
  · rw [isComplement'_top_left.mp hH, isComplement'_top_left.mp hK]

/-- A conjugacy statement for complements in a finite group, together with its trivial cases,
gives the statement without finiteness. -/
private theorem exists_mem_conj_smul_eq_of_finite (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH : N.IsComplement' H) (hK : N.IsComplement' K)
    (hfin : Finite G → ∃ g : G, MulAut.conj g • H = K) : ∃ n ∈ N, MulAut.conj n • H = K := by
  rcases finite_or_eq_bot_or_eq_top_of_coprime hcop with hG | h
  · obtain ⟨g, rfl⟩ := hfin hG
    exact hH.exists_mem_conj_smul_eq_conj_smul g
  · exact hH.exists_mem_conj_smul_eq_of_eq_bot_or_eq_top hK h

section Abelian

open MulAction MulOpposite

/-- The class in `N.QuotientDiff` of a complement of `N`, viewed as a left transversal. -/
private noncomputable def IsComplement'.quotientDiffMk [IsMulCommutative N] [N.FiniteIndex]
    (hK : N.IsComplement' K) : N.QuotientDiff :=
  Quotient.mk'' ⟨(K : Set G), hK.symm⟩

/-- A complement `K` of an abelian normal subgroup `N` of coprime order and index is the
stabilizer of its class in `N.QuotientDiff`. -/
private theorem IsComplement'.eq_stabilizer_quotientDiffMk [N.Normal] [IsMulCommutative N]
    [N.FiniteIndex] (hcop : Nat.Coprime (Nat.card N) N.index) (hK : N.IsComplement' K) :
    K = stabilizer G hK.quotientDiffMk := by
  refine hK.eq_of_le (isComplement'_stabilizer_of_coprime hcop).disjoint fun k hk => ?_
  -- By definition of the action on `N.QuotientDiff`, `k` acts on the class of a transversal
  -- through its right translate by `k⁻¹`, which is `K` again.
  have hT : (op k⁻¹ • ⟨(K : Set G), hK.symm⟩ : N.LeftTransversal) = ⟨K, hK.symm⟩ :=
    Subtype.ext (op_smul_coe_set (K.inv_mem hk))
  exact congrArg Quotient.mk'' hT

/-- Complements of an abelian normal subgroup whose order is coprime to its index are conjugate by
an element of the subgroup. This is the base case of
`Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`. -/
private theorem IsComplement'.exists_mem_conj_smul_eq_of_isMulCommutative [N.Normal]
    [IsMulCommutative N] (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) :
    ∃ n ∈ N, MulAut.conj n • H = K := by
  obtain hG | h := finite_or_eq_bot_or_eq_top_of_coprime hcop
  swap
  · exact hH.exists_mem_conj_smul_eq_of_eq_bot_or_eq_top hK h
  obtain ⟨n, hn⟩ := exists_smul_eq hcop hH.quotientDiffMk hK.quotientDiffMk
  refine ⟨n, n.property, ?_⟩
  rw [hH.eq_stabilizer_quotientDiffMk hcop, hK.eq_stabilizer_quotientDiffMk hcop, ← hn,
    Subgroup.smul_def, stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    TauCeti.map_conj_eq_conj_smul]

end Abelian

/-- Conjugacy of complements of a solvable normal subgroup, for finite groups. -/
private theorem exists_conj_smul_eq_of_isSolvable_of_finite {G : Type u} [Group G] [Finite G]
    {N H K : Subgroup G} [N.Normal] [Group.IsSolvable N] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) : ∃ g : G, MulAut.conj g • H = K := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hN : N = ⊥
  · exact (hH.exists_mem_conj_smul_eq_of_eq_bot_or_eq_top hK (Or.inl hN)).imp
      fun _ => And.right
  -- A minimal normal subgroup `A ≤ N` is abelian, being solvable.
  obtain ⟨A, hA, hAN⟩ := exists_isMinimalNormal_le hN
  have := hA.normal
  have : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective (inclusion_injective hAN)
  have := hA.isMulCommutative
  -- By induction, the images of `H` and `K` in `G ⧸ A` are conjugate.
  have hπ := QuotientGroup.mk'_surjective A
  have hker : (QuotientGroup.mk' A).ker ≤ N := by rwa [QuotientGroup.ker_mk']
  have : (N.map (QuotientGroup.mk' A)).Normal := Normal.map inferInstance _ hπ
  have : Group.IsSolvable (N.map (QuotientGroup.mk' A)) :=
    Group.isSolvable_of_surjective ((QuotientGroup.mk' A).subgroupMap_surjective N)
  have hcard : Nat.card (G ⧸ A) < n := hn ▸ A.card_quotient_lt_card_of_ne_bot hA.ne_bot
  have hcop' : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' A)))
      (N.map (QuotientGroup.mk' A)).index := by
    rw [index_map_eq N hπ hker]
    exact hcop.coprime_dvd_left (card_map_dvd _ _)
  obtain ⟨x, hx⟩ := ih _ hcard hcop' (hH.map_of_ker_le_left hπ hker)
    (hK.map_of_ker_le_left hπ hker) rfl
  obtain ⟨y, rfl⟩ := hπ x
  -- So `H₁ = y H y⁻¹` and `K` are complements of `A` in `L = K ⊔ A`.
  have hsup := conj_smul_sup_eq_sup_of_map_mk' y hx
  have hH₁L : MulAut.conj y • H ≤ K ⊔ A := hsup ▸ le_sup_left
  have hcH := (isLocalComplement_iff_isComplement'_subgroupOf le_sup_right hH₁L).mp
    ⟨disjoint_iff.mp ((hH.conj_smul y).disjoint.mono_left hAN), by rw [sup_comm, hsup]⟩
  have hcK := (isLocalComplement_iff_isComplement'_subgroupOf le_sup_right le_sup_left).mp
    ⟨disjoint_iff.mp (hK.disjoint.mono_left hAN), sup_comm _ _⟩
  have hcopL : Nat.Coprime (Nat.card (A.subgroupOf (K ⊔ A))) (A.subgroupOf (K ⊔ A)).index := by
    rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv, hcK.symm.index_eq_card,
      Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv, ← hK.symm.index_eq_card]
    exact hcop.coprime_dvd_left (card_dvd_of_le hAN)
  -- The abelian case in `L` finishes.
  obtain ⟨z, -, hz⟩ := hcH.exists_mem_conj_smul_eq_of_isMulCommutative hcopL hcK
  exact ⟨z * y, by
    rw [map_mul, mul_smul, conj_smul_eq_of_conj_smul_subgroupOf_eq hH₁L le_sup_left z hz]⟩

/-- **Conjugacy of coprime complements, solvable normal subgroup.** If `N` is a solvable normal
subgroup whose order is coprime to its index, any two complements of `N` are conjugate by an
element of `N`. -/
theorem IsComplement'.exists_mem_conj_smul_eq_of_isSolvable [N.Normal] [Group.IsSolvable N]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ n ∈ N, MulAut.conj n • H = K :=
  exists_mem_conj_smul_eq_of_finite hcop hH hK fun _ =>
    exists_conj_smul_eq_of_isSolvable_of_finite hcop hH hK

/-- Let `Q ≤ H` be a nontrivial `p`-subgroup normalized by a complement `H` of the normal
subgroup `N`, where `|N|` and `|H|` are coprime. Then some conjugate of any other complement `K`
contains `Q` and normalizes it. -/
private theorem IsComplement'.exists_le_conj_smul_le_normalizer [N.Normal] [Finite G] {p : ℕ}
    [Fact p.Prime] {Q : Subgroup G} (hH : N.IsComplement' H) (hK : N.IsComplement' K)
    (hcop : Nat.Coprime (Nat.card N) (Nat.card H)) (hQp : IsPGroup p Q) (hQ1 : Q ≠ ⊥)
    (hQH : Q ≤ H) (hHQ : H ≤ normalizer (Q : Set G)) :
    ∃ g : G, Q ≤ MulAut.conj g • K ∧ MulAut.conj g • K ≤ normalizer (Q : Set G) := by
  -- As `p` divides `|H|`, it does not divide `|N| = [G : K]`.
  have hpN : ¬ p ∣ K.index := by
    rw [hK.index_eq_card]
    intro hpN
    have hpQ := (hQp.card_eq_or_dvd).resolve_left (((one_lt_card_iff_ne_bot _).mpr hQ1).ne')
    exact (Fact.out : p.Prime).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpN (hpQ.trans (card_dvd_of_le hQH)))
  obtain ⟨g, hg⟩ := hQp.exists_le_map_conj_of_not_dvd_index K hpN
  rw [MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul] at hg
  exact ⟨g, hg, hH.le_normalizer_of_le hHQ hg (hK.conj_smul g).disjoint⟩

/-- Conjugacy of complements with a solvable complement, for finite groups. -/
private theorem exists_conj_smul_eq_of_isSolvable_right_of_finite {G : Type u} [Group G]
    [Finite G] {N H K : Subgroup G} [N.Normal] [Group.IsSolvable H]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ g : G, MulAut.conj g • H = K := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hH1 : H = ⊥
  · have hN : N = ⊤ := isComplement'_bot_right.mp (hH1 ▸ hH)
    exact (hH.exists_mem_conj_smul_eq_of_eq_bot_or_eq_top hK (Or.inr hN)).imp
      fun _ => And.right
  rw [hH.symm.index_eq_card] at hcop
  obtain ⟨p, hp, Q, hQp, hQ1, hQH, hHQ⟩ := exists_isPGroup_le_le_normalizer hH1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg, hK₁Q⟩ := hH.exists_le_conj_smul_le_normalizer hK hcop hQp hQ1 hQH hHQ
  have hK₁ : N.IsComplement' (MulAut.conj g • K) := hK.conj_smul g
  suffices h : ∃ y : G, MulAut.conj y • H = MulAut.conj g • K by
    obtain ⟨y, hy⟩ := h
    exact ⟨g⁻¹ * y, by rw [map_mul, mul_smul, hy, map_inv, inv_smul_smul]⟩
  by_cases hQn : normalizer (Q : Set G) = ⊤
  · -- If `Q` is normal, induct in `G ⧸ Q`.
    have : Q.Normal := normalizer_eq_top_iff.mp hQn
    have hπ := QuotientGroup.mk'_surjective Q
    have : (N.map (QuotientGroup.mk' Q)).Normal := Normal.map inferInstance _ hπ
    have : Group.IsSolvable (H.map (QuotientGroup.mk' Q)) :=
      Group.isSolvable_of_surjective ((QuotientGroup.mk' Q).subgroupMap_surjective H)
    have hcH := hH.map_of_ker_le_right hπ ((QuotientGroup.ker_mk' Q).trans_le hQH)
    have hcard : Nat.card (G ⧸ Q) < n := hn ▸ Q.card_quotient_lt_card_of_ne_bot hQ1
    have hcop' : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' Q)))
        (N.map (QuotientGroup.mk' Q)).index := by
      rw [hcH.symm.index_eq_card]
      exact (hcop.coprime_dvd_left (card_map_dvd _ _)).coprime_dvd_right (card_map_dvd _ _)
    obtain ⟨x, hx⟩ := ih _ hcard hcop' hcH
      (hK₁.map_of_ker_le_right hπ ((QuotientGroup.ker_mk' Q).trans_le hg)) rfl
    exact exists_conj_smul_eq_of_map_mk' hQH hg x hx
  · -- Otherwise induct in the proper subgroup `L = N_G(Q)`, which contains `H` and `K₁`.
    set L := normalizer (Q : Set G)
    have hc := hH.subgroupOf_of_le hHQ
    have : Group.IsSolvable (H.subgroupOf L) :=
      Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hHQ).toMonoidHom)
        (subgroupOfEquivOfLe hHQ).injective
    have hcard : Nat.card L < n := hn ▸ L.card_lt_card_of_ne_top hQn
    have hcopL := hH.coprime_card_subgroupOf_of_le (by rwa [hH.symm.index_eq_card]) hHQ
    obtain ⟨z, hz⟩ := ih _ hcard hcopL hc (hK₁.subgroupOf_of_le hK₁Q) rfl
    exact ⟨z, conj_smul_eq_of_conj_smul_subgroupOf_eq hHQ hK₁Q z hz⟩

/-- **Conjugacy of coprime complements, solvable quotient.** If `N` is a normal subgroup whose
order is coprime to its index and `G ⧸ N` is solvable, any two complements of `N` are conjugate by
an element of `N`. -/
theorem IsComplement'.exists_mem_conj_smul_eq_of_isSolvable_quotient [N.Normal]
    [Group.IsSolvable (G ⧸ N)] (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) : ∃ n ∈ N, MulAut.conj n • H = K :=
  have : Group.IsSolvable H :=
    Group.isSolvable_of_surjective (f := hH.symm.QuotientMulEquiv.toMonoidHom)
      hH.symm.QuotientMulEquiv.surjective
  exists_mem_conj_smul_eq_of_finite hcop hH hK fun _ =>
    exists_conj_smul_eq_of_isSolvable_right_of_finite hcop hH hK

/-- **Conjugacy of coprime local complements.** Two local complements `H` and `K` of a
subgroup `N` in the same subgroup `L`, in which `N` is normal, are conjugate by an element of `N`,
if the orders of `N` and `H` are coprime and `N` or `H` is solvable. Neither normality of `N` in the
whole group nor its index there plays a role. -/
theorem IsLocalComplement.exists_mem_conj_smul_eq_of_coprime {L : Subgroup G}
    [(N.subgroupOf L).Normal] (hcop : Nat.Coprime (Nat.card N) (Nat.card H))
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable H) (hH : N.IsLocalComplement H L)
    (hK : N.IsLocalComplement K L) : ∃ n ∈ N, MulAut.conj n • H = K := by
  have hH' := hH.isComplement'_subgroupOf
  have hK' := hK.isComplement'_subgroupOf
  have hcop' : Nat.Coprime (Nat.card (N.subgroupOf L)) (N.subgroupOf L).index := by
    rwa [hH'.symm.index_eq_card, Nat.card_congr (subgroupOfEquivOfLe hH.left_le).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hH.right_le).toEquiv]
  have hsolv' {M : Subgroup G} (hM : M ≤ L) (_ : Group.IsSolvable M) :
      Group.IsSolvable (M.subgroupOf L) :=
    Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hM).toMonoidHom)
      (subgroupOfEquivOfLe hM).injective
  obtain ⟨n, hn, hconj⟩ : ∃ n ∈ N.subgroupOf L, MulAut.conj n • H.subgroupOf L = K.subgroupOf L :=
    exists_mem_conj_smul_eq_of_finite hcop' hH' hK' fun _ => by
      rcases hsolv with h | h
      · have := hsolv' hH.left_le h
        exact exists_conj_smul_eq_of_isSolvable_of_finite hcop' hH' hK'
      · have := hsolv' hH.right_le h
        exact exists_conj_smul_eq_of_isSolvable_right_of_finite hcop' hH' hK'
  exact ⟨n, hn, conj_smul_eq_of_conj_smul_subgroupOf_eq hH.right_le hK.right_le n hconj⟩

end Subgroup
