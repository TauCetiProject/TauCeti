/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Complement.Local
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Pointwise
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
conjugate of the other (as `p` does not divide `|N|`), and normalizes it; one then applies
induction either in `G ⧸ Q`, when `Q` is normal, or in the normalizer of `Q`.

## Main results

* `Subgroup.IsComplement'.map_of_ker_le_left`, `Subgroup.IsComplement'.map_of_ker_le_right`:
  complements are carried to complements by a surjective homomorphism whose kernel lies in one of
  the two factors.
* `Subgroup.IsComplement'.exists_mem_conj_smul_eq_conj_smul`: a conjugate of a complement `H` of
  `N` is already conjugate to `H` by an element of `N`.
* `Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`: complements of a solvable normal
  subgroup of coprime order and index are conjugate.
* `Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable_quotient`: complements of a normal
  subgroup of coprime order and index with solvable quotient are conjugate.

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

/-- A surjective homomorphism whose kernel lies in `N` carries complements of `N` to complements
of the image of `N`. -/
theorem IsComplement'.map_of_ker_le_left {G' : Type*} [Group G'] (h : N.IsComplement' H)
    {f : G →* G'} (hf : Function.Surjective f) (hker : f.ker ≤ N) :
    (N.map f).IsComplement' (H.map f) := by
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_def]
    rintro _ ⟨n, hn, rfl⟩ ⟨k, hk, hkn⟩
    have hkN : k ∈ N := by
      have : n⁻¹ * k ∈ f.ker := by simp [MonoidHom.mem_ker, hkn]
      simpa using N.mul_mem hn (hker this)
    rw [← hkn, disjoint_def.mp h.disjoint hkN hk, map_one]
  · rw [coe_map, coe_map, ← Set.image_mul, h.mul_eq, Set.image_univ_of_surjective hf]

/-- A surjective homomorphism whose kernel lies in `H` carries complements `H` of `N` to
complements of the image of `N`. -/
theorem IsComplement'.map_of_ker_le_right {G' : Type*} [Group G'] (h : N.IsComplement' H)
    {f : G →* G'} (hf : Function.Surjective f) (hker : f.ker ≤ H) :
    (N.map f).IsComplement' (H.map f) :=
  (h.symm.map_of_ker_le_left hf hker).symm

/-- A complement `H` of `N` contained in a subgroup `L` is, inside `L`, a complement of
`N ⊓ L`. -/
theorem IsComplement'.subgroupOf_of_le {L : Subgroup G} (hH : N.IsComplement' H) (hHL : H ≤ L) :
    (N.subgroupOf L).IsComplement' (H.subgroupOf L) := by
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun x => ?_)
  · exact disjoint_def.mpr fun hxN hxH => Subtype.ext (disjoint_def.mp hH.disjoint hxN hxH)
  -- Write `x = n h` in `G`; then `h ∈ L`, hence also `n = x h⁻¹ ∈ L`.
  obtain ⟨⟨n, h⟩, hnh⟩ := hH.surjective x
  have hhL : (h : G) ∈ L := hHL h.property
  have hnL : (n : G) ∈ L := by
    simpa [← hnh] using L.mul_mem x.property (L.inv_mem hhL)
  exact Set.mem_mul.mpr ⟨⟨n, hnL⟩, n.property, ⟨h, hhL⟩, h.property, Subtype.ext hnh⟩

/-- Every conjugate of a complement `H` of `N` is conjugate to `H` by an element of `N`, since
`G = N H`. -/
theorem IsComplement'.exists_mem_conj_smul_eq_conj_smul (hH : N.IsComplement' H) (g : G) :
    ∃ n ∈ N, MulAut.conj n • H = MulAut.conj g • H := by
  obtain ⟨⟨n, h⟩, rfl⟩ := hH.surjective g
  exact ⟨n, n.property, by rw [map_mul, mul_smul, conj_smul_eq_self_of_mem h.property]⟩

/-- Subgroups of `L` that are conjugate inside `L` are conjugate in `G`. -/
private theorem conj_smul_eq_of_subgroupOf {L X Y : Subgroup G} (hX : X ≤ L) (hY : Y ≤ L) (y : L)
    (h : MulAut.conj y • X.subgroupOf L = Y.subgroupOf L) : MulAut.conj (y : G) • X = Y := by
  rwa [conj_smul_subgroupOf hX, subgroupOf_inj, inf_of_le_left (conj_smul_le_of_le hX y),
    inf_of_le_left hY] at h

/-- A subgroup whose order is coprime to its index is trivial or the whole group, unless `G` is
finite. -/
private theorem finite_or_eq_bot_or_eq_top_of_coprime
    (hcop : Nat.Coprime (Nat.card N) N.index) : Finite G ∨ N = ⊥ ∨ N = ⊤ := by
  by_cases h0 : Nat.card N = 0
  · rw [h0, Nat.coprime_zero_left, index_eq_one] at hcop
    exact Or.inr (Or.inr hcop)
  by_cases h1 : N.index = 0
  · rw [h1, Nat.coprime_zero_right, card_eq_one] at hcop
    exact Or.inr (Or.inl hcop)
  refine Or.inl (Nat.finite_of_card_ne_zero ?_)
  rw [← N.card_mul_index]
  exact mul_ne_zero h0 h1

/-- Two complements of `N` coincide when `N` is trivial or the whole group. -/
private theorem IsComplement'.eq_of_eq_bot_or_eq_top (hH : N.IsComplement' H)
    (hK : N.IsComplement' K) (h : N = ⊥ ∨ N = ⊤) : H = K := by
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
  · exact ⟨1, one_mem N, by rw [map_one, one_smul, hH.eq_of_eq_bot_or_eq_top hK h]⟩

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
  by_cases h1 : N.index = 0
  · rw [h1, Nat.coprime_zero_right, card_eq_one] at hcop
    exact ⟨1, one_mem N, by rw [map_one, one_smul, hH.eq_of_eq_bot_or_eq_top hK (Or.inl hcop)]⟩
  have : N.FiniteIndex := ⟨h1⟩
  obtain ⟨n, hn⟩ := exists_smul_eq hcop hH.quotientDiffMk hK.quotientDiffMk
  refine ⟨n, n.property, ?_⟩
  rw [hH.eq_stabilizer_quotientDiffMk hcop, hK.eq_stabilizer_quotientDiffMk hcop, ← hn,
    Subgroup.smul_def, stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    TauCeti.map_conj_eq_conj_smul]

end Abelian

/-- If two subgroups containing a normal subgroup `Q` have conjugate images in `G ⧸ Q`, they are
conjugate. -/
private theorem exists_conj_smul_eq_of_map_mk' {Q : Subgroup G} [Q.Normal] (hQH : Q ≤ H)
    (hQK : Q ≤ K) (x : G ⧸ Q)
    (hx : MulAut.conj x • H.map (QuotientGroup.mk' Q) = K.map (QuotientGroup.mk' Q)) :
    ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q x
  -- `Subgroup.map_map_conj` is stated with `Subgroup.map`, definitionally the pointwise action.
  replace hx : (MulAut.conj g • H).map (QuotientGroup.mk' Q) = K.map (QuotientGroup.mk' Q) :=
    (map_map_conj H _ g).trans hx
  have hQg : Q ≤ MulAut.conj g • H := by
    rw [← Normal.conj_smul_eq_self g Q]
    exact pointwise_smul_le_pointwise_smul_iff.mpr hQH
  have h := congrArg (comap (QuotientGroup.mk' Q)) hx
  rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hQg,
    sup_eq_left.mpr hQK] at h
  exact ⟨g, h⟩

/-- If `Q ≤ H` is normalized by a complement `H` of the normal subgroup `N`, then every subgroup
`K` containing `Q` and meeting `N` trivially normalizes `Q`. -/
private theorem IsComplement'.le_normalizer_of_le [N.Normal] {Q : Subgroup G}
    (hH : N.IsComplement' H) (hHQ : H ≤ normalizer (Q : Set G)) (hQK : Q ≤ K)
    (hNK : Disjoint N K) : K ≤ normalizer (Q : Set G) := by
  have key : ∀ k ∈ K, ∀ q ∈ Q, k * q * k⁻¹ ∈ Q := by
    intro k hk q hq
    obtain ⟨⟨n, h⟩, rfl⟩ := hH.surjective k
    -- Write `k = n h`; then `h q h⁻¹ ∈ Q`, and `k q k⁻¹` differs from it by an element of
    -- `N ⊓ K = ⊥`.
    have hq' : (h : G) * q * (h : G)⁻¹ ∈ Q := (mem_normalizer_iff.mp (hHQ h.property) q).mp hq
    have hmemN : (n : G) * h * q * (n * h : G)⁻¹ * ((h : G) * q * (h : G)⁻¹)⁻¹ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem _ (N.inv_mem n.property) ((h : G) * q * h⁻¹)
      simpa [mul_assoc] using N.mul_mem n.property this
    have hmemK : (n : G) * h * q * (n * h : G)⁻¹ * ((h : G) * q * (h : G)⁻¹)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem (K.mul_mem hk (hQK hq)) (K.inv_mem hk)) (K.inv_mem (hQK hq'))
    rw [disjoint_def.mp hNK hmemN hmemK |> mul_inv_eq_one.mp]
    exact hq'
  intro k hk
  refine mem_normalizer_iff.mpr fun q => ⟨key k hk q, fun hq => ?_⟩
  simpa [mul_assoc] using key k⁻¹ (K.inv_mem hk) _ hq

/-- Conjugacy of complements of a solvable normal subgroup, for finite groups. -/
private theorem exists_conj_smul_eq_of_isSolvable_of_finite {G : Type u} [Group G] [Finite G]
    {N H K : Subgroup G} [N.Normal] [Group.IsSolvable N] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) : ∃ g : G, MulAut.conj g • H = K := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  by_cases hN : N = ⊥
  · exact ⟨1, by rw [map_one, one_smul, hH.eq_of_eq_bot_or_eq_top hK (Or.inl hN)]⟩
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
  have hcard : Nat.card (G ⧸ A) < n := by
    rw [← hn, ← index_eq_card, ← index_bot]
    exact index_strictAnti (bot_lt_iff_ne_bot.mpr hA.ne_bot)
  have hcop' : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' A)))
      (N.map (QuotientGroup.mk' A)).index := by
    rw [index_map_eq N hπ hker]
    exact hcop.coprime_dvd_left (card_map_dvd _ _)
  obtain ⟨x, hx⟩ := ih _ hcard hcop' (hH.map_of_ker_le_left hπ hker)
    (hK.map_of_ker_le_left hπ hker) rfl
  obtain ⟨y, rfl⟩ := hπ x
  -- So `H₁ = y H y⁻¹` and `K` are complements of `A` in `L = K ⊔ A`. Here
  -- `Subgroup.map_map_conj` is stated with `Subgroup.map`, definitionally the pointwise action.
  replace hx : (MulAut.conj y • H).map (QuotientGroup.mk' A) = K.map (QuotientGroup.mk' A) :=
    (map_map_conj H _ y).trans hx
  have hsup : MulAut.conj y • H ⊔ A = K ⊔ A := by
    have h := congrArg (comap (QuotientGroup.mk' A)) hx
    rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at h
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
  exact ⟨z * y, by rw [map_mul, mul_smul, conj_smul_eq_of_subgroupOf hH₁L le_sup_left z hz]⟩

/-- **Conjugacy of coprime complements, solvable normal subgroup.** If `N` is a solvable normal
subgroup whose order is coprime to its index, any two complements of `N` are conjugate by an
element of `N`. -/
theorem IsComplement'.exists_mem_conj_smul_eq_of_isSolvable [N.Normal] [Group.IsSolvable N]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ n ∈ N, MulAut.conj n • H = K :=
  exists_mem_conj_smul_eq_of_finite hcop hH hK fun _ =>
    exists_conj_smul_eq_of_isSolvable_of_finite hcop hH hK

/-- A nontrivial finite solvable subgroup `H` normalizes a nontrivial `p`-subgroup of itself, for
some prime `p`. -/
private theorem exists_isPGroup_le_le_normalizer {H : Subgroup G} [Finite H] [Group.IsSolvable H]
    (hH : H ≠ ⊥) : ∃ p : ℕ, p.Prime ∧ ∃ Q : Subgroup G, IsPGroup p Q ∧ Q ≠ ⊥ ∧ Q ≤ H ∧
      H ≤ normalizer (Q : Set G) := by
  have : Nontrivial H := (nontrivial_iff_ne_bot H).mpr hH
  -- A minimal normal subgroup of `H` is elementary abelian.
  obtain ⟨Q, hQ, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup H)) top_ne_bot
  have := hQ.normal
  refine ⟨_, hQ.prime_exponent, Q.map H.subtype,
    (IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [pow_one])).map _,
    (map_eq_bot_iff_of_injective _ H.subtype_injective).not.mpr hQ.ne_bot, map_subtype_le Q, ?_⟩
  have : ((Q.map H.subtype).subgroupOf H).Normal := by
    rwa [← comap_subtype, comap_map_eq_self_of_injective H.subtype_injective]
  exact le_normalizer_of_normal_subgroupOf (map_subtype_le Q)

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
    exact ⟨1, by rw [map_one, one_smul, hH.eq_of_eq_bot_or_eq_top hK (Or.inr hN)]⟩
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
    have hcard : Nat.card (G ⧸ Q) < n := by
      rw [← hn, ← index_eq_card, ← index_bot]
      exact index_strictAnti (bot_lt_iff_ne_bot.mpr hQ1)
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
    have hcard : Nat.card L < n :=
      hn ▸ card_top (G := G) ▸ card_lt_of_lt (lt_top_iff_ne_top.mpr hQn)
    have hcopL : Nat.Coprime (Nat.card (N.subgroupOf L)) (N.subgroupOf L).index := by
      rw [hc.symm.index_eq_card, Nat.card_congr (subgroupOfEquivOfLe hHQ).toEquiv,
        ← inf_subgroupOf_right, Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv]
      exact hcop.coprime_dvd_left (card_dvd_of_le inf_le_left)
    obtain ⟨z, hz⟩ := ih _ hcard hcopL hc (hK₁.subgroupOf_of_le hK₁Q) rfl
    exact ⟨z, conj_smul_eq_of_subgroupOf hHQ hK₁Q z hz⟩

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

end Subgroup
