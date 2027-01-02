/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Cardinality of coset spaces

Let `W` be a subgroup of a group `G` and `K ⊆ G` a union of left cosets of `W`, that is
`k * w ∈ K` for `k ∈ K` and `w ∈ W`. The left cosets of `W` meeting `K` are those contained in
`K`, so `K` is recovered from its image in `G ⧸ W`. This file counts that image along a refinement
`W' ≤ W`: each coset of `W` is the union of `[W : W']` cosets of `W'`. A subgroup `U`
meets exactly `[U : W ⊓ U]` left cosets of `W`. These counts compute volumes of compact open
sets in a locally profinite group, which are finite unions of cosets of a compact open subgroup.

## Main results

* `Subgroup.mk_mem_image_iff_of_forall_mul_mem`: for a union `K` of left cosets of `W`, the coset
  of `g` lies in the image of `K` exactly when `g ∈ K`.
* `Subgroup.ncard_image_mk_of_le`: for `W' ≤ W`, a union of left cosets of `W` meets `[W : W']`
  times as many left cosets of `W'` as of `W`.
* `Subgroup.ncard_image_mk_eq_relIndex`: a subgroup `U` meets `[U : W ⊓ U]` left cosets of `W`.
* `Subgroup.relIndex_eq_ncard_orbit`: the relative index of `W` in any subgroup `U` is the number
  of left cosets of `W` in the orbit of the coset `W` under `U`.
* `Subgroup.relIndex_eq_natCard_of_surjective`: if the fibres of a surjection `f : K → T` from a
  subgroup `K` are the left cosets of `L ∩ K`, then `[K : L ∩ K]` is the number of elements of `T`.
* `Subgroup.ncard_setOf_exists_inv_mul_out_mem`: for subgroups `J ≤ K`, `[J : L ∩ J]` of the left
  cosets of `L ∩ K` in `K` meet `J`.
* `Subgroup.relIndex_eq_relIndex_of_subset_mul`: for subgroups `J ≤ K` with `K ⊆ J L`, all of them
  do, so `[K : L ∩ K] = [J : L ∩ J]`.
* `Subgroup.subset_mul_of_relIndex_eq`: conversely, for subgroups `J ≤ K`, if
  `[K : L ∩ K] = [J : L ∩ J]` is finite, then `K ⊆ J L`.
* `Subgroup.ncard_setOf_conj_out_mem`: if `g` normalizes `N` and conjugates `K ∩ N` into itself,
  then `[K ∩ N : g (K ∩ N) g⁻¹]` of the left cosets `u (K ∩ N)` in `N` satisfy `g u g⁻¹ ∈ K`.
* `Subgroup.exists_eq_mul_of_relIndex_conjAct_smul_eq_mul`: every element of `K` is a product
  `a * b` with `u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L` if the number of left cosets of `L` in `HuvL` is
  finite and is the product of the numbers of left cosets of `K` in `HuK` and of `L` in `KvL`.
* `Subgroup.relIndex_conjAct_smul_sup_center`: a criterion for the index of `K ∩ g K g⁻¹` in `K` to
  be that of `K ∩ g K g⁻¹ Z`, for the centre `Z` of `G`.
* `Subgroup.finite_of_relIndex_ne_zero` and `Subgroup.natCard_le_of_relIndex_le`: one step of a
  tower of subgroups. A subgroup `U` in which a finite subgroup `W` has nonzero relative index is
  finite, and for `W ≤ U` a bound `n` on the relative index gives `|U| ≤ n * |W|`.
* `Subgroup.card_quotient_lt_card_of_ne_bot`: in a finite group, the coset space of a
  nontrivial subgroup has smaller cardinality than the group.
* `QuotientGroup.finite_support_indicator_of_isFiniteRelIndex`: if `K ∩ K'` has finite index in
  `K'`, the indicator of `K'` is supported on finitely many left cosets of `K`.
-/

public section

open Set

namespace Subgroup

variable {G : Type*} [Group G] {W : Subgroup G} {K : Set G}

/-- If the group order is nonzero in a semiring, so is the order of every subgroup. -/
theorem natCast_card_ne_zero_of_natCast_card_group_ne_zero {A : Type*} [Semiring A]
    (H : Subgroup G) (hG : (Nat.card G : A) ≠ 0) : (Nat.card H : A) ≠ 0 :=
  ne_zero_of_dvd_ne_zero hG (Nat.cast_dvd_cast H.card_subgroup_dvd_card)

/-- If the `Fintype.card` of the group is nonzero in a semiring, so is the order of every
subgroup. -/
theorem natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero {A : Type*} [Semiring A]
    [Fintype G] (H : Subgroup G) (hG : (Fintype.card G : A) ≠ 0) : (Nat.card H : A) ≠ 0 :=
  H.natCast_card_ne_zero_of_natCast_card_group_ne_zero
    (by simpa only [Nat.card_eq_fintype_card] using hG)

/-- For a union `K` of left cosets of `W`, the coset of `g` meets `K` only when `g ∈ K`. -/
@[to_additive /-- For a union `K` of cosets of `W`, the coset of `g` meets `K` only when
`g ∈ K`. -/]
theorem mk_mem_image_iff_of_forall_mul_mem (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) {g : G} :
    (g : G ⧸ W) ∈ ((↑) : G → G ⧸ W) '' K ↔ g ∈ K := by
  refine ⟨fun ⟨k, hk, hkg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  simpa using hKW k hk _ (QuotientGroup.eq.1 hkg)

/-- **Counting cosets along a refinement.** If `K` is a union of left cosets of `W` and `W' ≤ W`,
then `K` meets `[W : W']` times as many left cosets of `W'` as of `W`. -/
@[to_additive /-- If `K` is a union of cosets of `W` and `W' ≤ W`, then `K` meets `[W : W']`
times as many cosets of `W'` as of `W`. -/]
theorem ncard_image_mk_of_le (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) {W' : Subgroup G}
    (h : W' ≤ W) :
    (((↑) : G → G ⧸ W') '' K).ncard = (((↑) : G → G ⧸ W) '' K).ncard * W'.relIndex W := by
  let e := quotientEquivProdOfLE h
  -- The first coordinate of the tower equivalence is the projection `G ⧸ W' → G ⧸ W`.
  have he (g : G) : (e (g : G ⧸ W')).1 = (g : G ⧸ W) := by
    simp [e, quotientEquivProdOfLE_apply]
  have himage : e '' (((↑) : G → G ⧸ W') '' K) = (((↑) : G → G ⧸ W) '' K) ×ˢ univ := by
    ext ⟨q, r⟩
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hkqr⟩
      exact ⟨⟨k, hk, by rw [← he, hkqr]⟩, trivial⟩
    · rintro ⟨hq, -⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (q, r))
      have hgq : (g : G ⧸ W) = q := by rw [← he, hg, e.apply_symm_apply]
      refine ⟨g, ⟨g, (mk_mem_image_iff_of_forall_mul_mem hKW).1 (hgq ▸ hq), rfl⟩, ?_⟩
      rw [hg, e.apply_symm_apply]
  rw [← ncard_image_of_injective _ e.injective, himage, ncard_prod, ncard_univ,
    ← index_eq_card, relIndex]

/-- The relative index of `W` in a subgroup `U` is the number of left cosets of `W` in the orbit
of the coset `W` under `U`. -/
@[to_additive /-- The relative index of `W` in an additive subgroup `U` is the number of cosets
of `W` in the orbit of the coset `W` under `U`. -/]
theorem relIndex_eq_ncard_orbit (W U : Subgroup G) :
    W.relIndex U = (MulAction.orbit U ((1 : G) : G ⧸ W)).ncard := by
  rw [relIndex, ← MulAction.index_stabilizer, ← MulAction.stabilizer_subgroupOf,
    MulAction.stabilizer_quotient]

/-- A subgroup `U` meets exactly `W.relIndex U = [U : W ⊓ U]` left cosets of `W`. -/
@[to_additive /-- An additive subgroup `U` meets exactly `W.relIndex U = [U : W ⊓ U]` cosets of
`W`. -/]
theorem ncard_image_mk_eq_relIndex (W U : Subgroup G) :
    (((↑) : G → G ⧸ W) '' U).ncard = W.relIndex U := by
  rw [relIndex_eq_ncard_orbit, MulAction.orbit, ← Subtype.range_coe (s := (U : Set G)),
    ← range_comp]
  congr! with u
  simp [Subgroup.smul_def]

/-- A subgroup `U` in which a finite subgroup `W` has nonzero relative index is finite. -/
@[to_additive /-- An additive subgroup `U` in which a finite additive subgroup `W` has nonzero
relative index is finite. -/]
theorem finite_of_relIndex_ne_zero {U : Subgroup G} [Finite W] (h : W.relIndex U ≠ 0) :
    Finite U :=
  have : Finite (W ⊓ U : Subgroup G) := Finite.of_injective _ (inclusion_injective inf_le_left)
  Nat.finite_of_card_ne_zero (W.relIndex_mul_card U ▸ mul_ne_zero h Nat.card_pos.ne')

/-- A subgroup `U` in which a subgroup `W ≤ U` has relative index at most `n` has at most `n`
times as many elements as `W`. -/
@[to_additive /-- An additive subgroup `U` in which an additive subgroup `W ≤ U` has relative
index at most `n` has at most `n` times as many elements as `W`. -/]
theorem natCard_le_of_relIndex_le {U : Subgroup G} {n : ℕ} (h : W ≤ U)
    (hn : W.relIndex U ≤ n) : Nat.card U ≤ n * Nat.card W := by
  rw [← W.relIndex_mul_card U, inf_of_le_left h]
  exact Nat.mul_le_mul_right _ hn

/-- The coset space `G ⧸ H` of a nontrivial subgroup of a finite group `G` has strictly smaller
cardinality than `G`, whether or not `H` is normal. -/
theorem card_quotient_lt_card_of_ne_bot [Finite G] (H : Subgroup G) (hH : H ≠ ⊥) :
    Nat.card (G ⧸ H) < Nat.card G := by
  have hcard : 1 < Nat.card H := H.one_lt_card_iff_ne_bot.mpr hH
  rw [H.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos hcard

end Subgroup

namespace Subgroup

open scoped Pointwise

variable {G : Type*} [Group G] {J K L : Subgroup G}

/-- **Counting cosets through a function.** If `f : K → T` is surjective and takes the same value at
`a` and `b` exactly when `a⁻¹ * b ∈ L`, then `[K : L ∩ K]` is the number of elements of `T`. -/
@[to_additive /-- If `f : K → T` is surjective and takes the same value at `a` and `b` exactly when
`-a + b ∈ L`, then `[K : L ∩ K]` is the number of elements of `T`. -/]
theorem relIndex_eq_natCard_of_surjective {T : Type*} {f : K → T} (hf : Function.Surjective f)
    (h : ∀ a b : K, f a = f b ↔ (a : G)⁻¹ * b ∈ L) : L.relIndex K = Nat.card T := by
  rw [relIndex, index_eq_card]
  refine Nat.card_congr ((Quotient.congrRight fun a b ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective f hf))
  rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
  exact (h a b).symm

/-- **The cosets that meet a subgroup.** For `J ≤ K`, the number of left cosets of `L ∩ K` in `K`
that contain an element of `J` is `[J : L ∩ J]`. -/
@[to_additive /-- For `J ≤ K`, the number of cosets of `L ∩ K` in `K` that contain an element of `J`
is `[J : L ∩ J]`. -/]
theorem ncard_setOf_exists_inv_mul_out_mem (hJK : J ≤ K) :
    {q : K ⧸ L.subgroupOf K | ∃ b ∈ J, b⁻¹ * (q.out : G) ∈ L}.ncard = L.relIndex J := by
  rw [← relIndex_subgroupOf hJK, relIndex_eq_ncard_orbit]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨b, hb, hq⟩
    refine ⟨⟨⟨b, hJK hb⟩, mem_subgroupOf.2 hb⟩, ?_⟩
    rw [← QuotientGroup.out_eq' q]
    exact QuotientGroup.eq.2 (mem_subgroupOf.2 (by simpa using hq))
  · rintro ⟨b, rfl⟩
    refine ⟨b, mem_subgroupOf.1 b.property, ?_⟩
    have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (b • ((1 : K) : K ⧸ L.subgroupOf K))).symm
    simpa using mem_subgroupOf.1 h

/-- **The cosets that are conjugated into a subgroup.** If `g` normalizes `N` and conjugates `K ∩ N`
into itself, then the number of cosets `u (K ∩ N)` in `N` with `g u g⁻¹ ∈ K` is
`[K ∩ N : g (K ∩ N) g⁻¹]`. -/
theorem ncard_setOf_conj_out_mem {N : Subgroup G} {g : G}
    (hg : ConjAct.toConjAct g • (K ⊓ N) ≤ K ⊓ N) (hgN : g ∈ normalizer (N : Set G)) :
    {u : N ⧸ K.subgroupOf N | g * (u.out : G) * g⁻¹ ∈ K}.ncard =
      (ConjAct.toConjAct g • (K ⊓ N)).relIndex (K ⊓ N) := by
  -- The cosets in question are those that meet `I = g⁻¹ (K ∩ N) g`, and `K ∩ N ≤ I ≤ N`.
  set I := (ConjAct.toConjAct g)⁻¹ • (K ⊓ N) with hI
  have hmem {x : G} : x ∈ I ↔ g * x * g⁻¹ ∈ K ⊓ N := by
    rw [hI, ← map_inv, mem_conjAct_smul_iff, inv_inv]
  have hIN : I ≤ N := fun x hx ↦ (mem_normalizer_iff.1 hgN x).2 (hmem.1 hx).2
  have hle : K ⊓ N ≤ I := subset_pointwise_smul_iff.2 (by rwa [inv_inv])
  have hset : {u : N ⧸ K.subgroupOf N | g * (u.out : G) * g⁻¹ ∈ K} =
      {u | ∃ b ∈ I, b⁻¹ * (u.out : G) ∈ K} := by
    ext u
    refine ⟨fun hu ↦ ⟨u.out, hmem.2 ⟨hu, (mem_normalizer_iff.1 hgN _).1 u.out.property⟩, by simp⟩,
      fun ⟨b, hb, hbu⟩ ↦ ?_⟩
    have h := mul_mem hb (hle ⟨hbu, N.mul_mem (N.inv_mem (hIN hb)) u.out.property⟩)
    rw [mul_inv_cancel_left] at h
    exact (hmem.1 h).1
  have hindex : K.relIndex I = (K ⊓ N).relIndex I := by
    rw [← relIndex_inf_mul_relIndex, inf_eq_right.2 hIN, relIndex_eq_one.2 hIN, mul_one]
  rw [hset, ncard_setOf_exists_inv_mul_out_mem hIN, hindex,
    ← relIndex_pointwise_smul (ConjAct.toConjAct g), hI, smul_inv_smul]

/-- **The index in a factor.** If `J ≤ K` and `K ⊆ J L`, then `[K : L ∩ K] = [J : L ∩ J]`. -/
@[to_additive /-- If `J ≤ K` and `K ⊆ J + L`, then `[K : L ∩ K] = [J : L ∩ J]`. -/]
theorem relIndex_eq_relIndex_of_subset_mul (hJK : J ≤ K) (h : (K : Set G) ⊆ (J : Set G) * L) :
    L.relIndex K = L.relIndex J :=
  (Nat.card_eq_of_bijective (quotientSubgroupOfEmbeddingOfLE L hJK)
    ⟨(quotientSubgroupOfEmbeddingOfLE L hJK).injective,
      quotientSubgroupOfEmbeddingOfLE_surjective_of_subset_mul L hJK h⟩).symm

/-- **A subgroup meeting every coset.** If `J ≤ K` and `[K : L ∩ K] = [J : L ∩ J]` is finite, then
`K ⊆ J L`. -/
@[to_additive /-- If `J ≤ K` and `[K : L ∩ K] = [J : L ∩ J]` is finite, then `K ⊆ J + L`. -/]
theorem subset_mul_of_relIndex_eq [L.IsFiniteRelIndex K] (hJK : J ≤ K)
    (h : L.relIndex K = L.relIndex J) : (K : Set G) ⊆ (J : Set G) * L := by
  -- the cosets of `L ∩ J` in `J` inject into the equally many cosets of `L ∩ K` in `K`
  have hsurj := ((quotientSubgroupOfEmbeddingOfLE L hJK).injective.bijective_of_nat_card_le
    h.le).surjective
  intro k hk
  obtain ⟨c, hc⟩ := hsurj (QuotientGroup.mk ⟨k, hk⟩)
  induction c using QuotientGroup.induction_on with | H j => ?_
  rw [quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf] at hc
  exact ⟨j, j.property, (j : G)⁻¹ * k, by simpa using hc, mul_inv_cancel_left _ _⟩

/-- If the number of left cosets of `L` in `HuvL` is finite and is the product of the numbers of
left cosets of `K` in `HuK` and of `L` in `KvL`, then every element of `K` is a product `a * b` with
`u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L`. -/
theorem exists_eq_mul_of_relIndex_conjAct_smul_eq_mul {H : Subgroup G} {u v : G}
    (h₀ : (ConjAct.toConjAct (u * v) • L).relIndex H ≠ 0)
    (h : (ConjAct.toConjAct (u * v) • L).relIndex H =
      (ConjAct.toConjAct u • K).relIndex H * (ConjAct.toConjAct v • L).relIndex K)
    {c : G} (hc : c ∈ K) : ∃ a b : G, c = a * b ∧ u * a * u⁻¹ ∈ H ∧ v⁻¹ * b * v ∈ L := by
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.1 (h ▸ h₀)
  let K' := ConjAct.toConjAct u • K
  let L' := ConjAct.toConjAct (u * v) • L
  have hL : L'.relIndex K' = (ConjAct.toConjAct v • L).relIndex K := by
    simp only [L', K', ConjAct.toConjAct_mul, mul_smul, relIndex_pointwise_smul]
  -- `K' ∩ H` meets as many left cosets of `L'` as `K'`, so it meets all of them.
  have hle : L'.relIndex K' ≤ L'.relIndex (K' ⊓ H) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hu)
    rw [hL, relIndex_inf_mul_relIndex, mul_comm, ← h]
    exact relIndex_le_of_le_left inf_le_left (relIndex_inf_ne_zero h₀ hu)
  have hK' : L'.relIndex K' ≠ 0 := hL.trans_ne hv
  have : L'.IsFiniteRelIndex K' := ⟨hK'⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := subset_mul_of_relIndex_eq (inf_le_left : K' ⊓ H ≤ K')
    (hle.antisymm (relIndex_le_of_le_right inf_le_left hK'))
    (show u * c * u⁻¹ ∈ K' from mem_conjAct_smul_iff.2 (by simpa [mul_assoc] using hc))
  obtain rfl : y = x⁻¹ * (u * c * u⁻¹) := eq_inv_mul_of_mul_eq hxy
  rw [SetLike.mem_coe, mem_conjAct_smul_iff] at hy
  exact ⟨u⁻¹ * x * u, u⁻¹ * x⁻¹ * u * c, by simp [mul_assoc],
    by simpa [mul_assoc] using hx.2, by simpa [mul_assoc] using hy⟩

/-- If every central `z` with `g K g⁻¹ z ∩ K ≠ ∅` lies in `K`, then the index of `K ∩ g K g⁻¹` in
`K` does not change when `g K g⁻¹` is enlarged by the centre of `G`. -/
theorem relIndex_conjAct_smul_sup_center {g : G}
    (h : ∀ k ∈ K, ∀ z ∈ center G, g * k * g⁻¹ * z ∈ K → z ∈ K) :
    (ConjAct.toConjAct g • K ⊔ center G).relIndex K =
      (ConjAct.toConjAct g • K).relIndex K := by
  rw [← inf_relIndex_right, ← inf_relIndex_right (ConjAct.toConjAct _ • _)]
  congr 1
  refine le_antisymm (fun x hx ↦ ?_) (inf_le_inf_right _ le_sup_left)
  obtain ⟨hx, hxK⟩ := mem_inf.1 hx
  refine mem_inf.2 ⟨?_, hxK⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_of_normal_right.1 hx
  have hzK := h _ (mem_conjAct_smul_iff.1 hy) z hz (by simpa [mul_assoc] using hxK)
  refine mul_mem hy (mem_conjAct_smul_iff.2 ?_)
  rwa [mul_assoc, ← mem_center_iff.1 hz, inv_mul_cancel_left]

end Subgroup

namespace QuotientGroup

variable {A G : Type*} [Zero A] [One A] [Group G] {K K' : Subgroup G}

/-- If `K ∩ K'` has finite index in `K'`, the indicator of `K'` is supported on finitely many left
cosets of `K`: a left coset of `K` meeting `K'` is the image of a left coset of `K ∩ K'` in `K'`. -/
theorem finite_support_indicator_of_isFiniteRelIndex [K.IsFiniteRelIndex K'] :
    (Function.support fun q : G ⧸ K ↦ (K' : Set G).indicator (1 : G → A) q.out).Finite := by
  refine (Set.finite_range fun q : K' ⧸ K.subgroupOf K' ↦ ((q.out : G) : G ⧸ K)).subset
    fun q hq ↦ ?_
  -- `q.out = q.out * 1 ∈ K' K` lies in the coset of the representative of a coset of `K` in `K'`
  obtain ⟨w, hw⟩ := QuotientGroup.exists_out_inv_mul_mem (H := K)
    (Set.mem_mul.mpr ⟨q.out, Set.mem_of_indicator_ne_zero hq, 1, K.one_mem, mul_one _⟩)
  exact ⟨w, by rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]; exact hw⟩

end QuotientGroup
