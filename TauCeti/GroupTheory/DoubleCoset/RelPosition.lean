/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Subgroup.Map

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Normalizer
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Relative positions and products of double cosets

Let `H`, `K` and `L` be subgroups of a group `G`. The relative position
`DoubleCoset.relPosition p q` of two cosets `p = gH` and `q = g'K` is the double coset
`H g⁻¹ g' K`. This file describes the relative positions that occur in a triangle `p, r, q`. There
is an `r` such that `p, r` are in position `HuK` and `r, q` are in position `KvL` exactly when the
position of `p, q` is contained in the product `(HuK)(KvL)`.

The product `(HuK)(KvL)` is `HuvL` if every element of `K` is a product `a b` with `u a u⁻¹ ∈ H` and
`v⁻¹ b v ∈ L`. This holds if the number of left cosets of `L` in `HuvL` is finite and is the product
of the numbers of left cosets of `K` in `HuK` and of `L` in `KvL`.

The case where the product is as small as possible is singled out for one subgroup `I`. The
predicate `DoubleCoset.IsExactMul I u v` says that `(IuI)(IvI)` is the single double coset `IuvI`,
and that a factorization of an element of `IuvI` is unique up to the action of `I` on the two
factors. For two cosets in position `IuvI` it means that the intermediate coset is unique. The
main example is an Iwahori subgroup `I` and representatives `u`, `v` of elements of the
Iwahori–Weyl group whose lengths add.

## Main declarations

* `DoubleCoset.exists_relPosition_eq_iff`: the relative positions in a triangle.
* `DoubleCoset.relPosition_eq_of_mul_subset`: composition of two steps when `(HuK)(KvL) ⊆ HwL`.
* `DoubleCoset.mul_subset_doubleCoset_mul_of_forall_exists_eq_mul`: `(HuK)(KvL) ⊆ HuvL` if `K`
  splits along `u` and `v`.
* `Subgroup.exists_eq_mul_of_relIndex_conjAct_smul_eq_mul`: `K` splits along `u` and `v` if the
  numbers of left cosets multiply.
* `DoubleCoset.IsExactMul`: the product `(IuI)(IvI) = IuvI` is exact.
* `DoubleCoset.IsExactMul.existsUnique_relPosition_eq`: the intermediate coset is unique.
* `DoubleCoset.IsExactMul.map_mul_of_mem_normalizer`: exactness passes to the image under a
  homomorphism `ι` whose kernel lies in `I`, also after multiplication on the right by elements `s`
  and `t` normalizing `ι(I)`, where `v` is replaced by an element `v'` with `ι(v) = s ι(v') s⁻¹`.
-/

public section

open TauCeti
open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

section Triangle

variable {H K L : Subgroup G}

/-- The cosets `gH` and `g'K` are in relative position `HwK` exactly when `g⁻¹ g' ∈ HwK`. -/
theorem relPosition_mk_mk_eq_mk_iff {g g' w : G} :
    relPosition (g : G ⧸ H) (g' : G ⧸ K) = DoubleCoset.mk H K w ↔ g⁻¹ * g' ∈ doubleCoset w H K := by
  rw [relPosition_mk_mk, doubleCosetMk_eq_mk_iff_mem]

/-- Two cosets of `H` are in the relative position of `1` exactly when they are equal. -/
@[simp]
theorem relPosition_eq_mk_one_iff {p q : G ⧸ H} :
    relPosition p q = DoubleCoset.mk H H 1 ↔ p = q := by
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ g'
  rw [relPosition_mk_mk_eq_mk_iff, doubleCoset_one_self, SetLike.mem_coe, QuotientGroup.eq]

/-- Let `e` be an isomorphism of groups carrying `H` onto `H'` and `K` onto `K'`. The images under
`e` of a coset of `H` and a coset of `K` are in the relative position of `e w` exactly when the two
cosets are in the relative position of `w`. -/
@[simp]
theorem relPosition_congrOfMapEq_eq_mk_iff {G' : Type*} [Group G'] (e : G ≃* G')
    {H' K' : Subgroup G'} (hH : H.map (e : G →* G') = H') (hK : K.map (e : G →* G') = K')
    {p : G ⧸ H} {q : G ⧸ K} {w : G} :
    relPosition (QuotientGroup.congrOfMapEq e hH p) (QuotientGroup.congrOfMapEq e hK q) =
      DoubleCoset.mk H' K' (e w) ↔ relPosition p q = DoubleCoset.mk H K w := by
  subst hH hK
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ g'
  rw [QuotientGroup.congrOfMapEq_mk, QuotientGroup.congrOfMapEq_mk, relPosition_mk_mk_eq_mk_iff,
    relPosition_mk_mk_eq_mk_iff, ← map_inv, ← map_mul, Subgroup.coe_map, Subgroup.coe_map]
  exact mem_doubleCoset_image_iff e.injective w H K (g⁻¹ * g')

/-- **Relative positions in a triangle.** Two cosets have an intermediate coset with prescribed
relative positions `HuK` and `KvL` exactly when their own relative position is that of an element
of the product `(HuK)(KvL)`. -/
theorem exists_relPosition_eq_iff {p : G ⧸ H} {q : G ⧸ L} {u v : G} :
    (∃ r : G ⧸ K, relPosition p r = DoubleCoset.mk H K u ∧ relPosition r q = DoubleCoset.mk K L v) ↔
      ∃ z ∈ doubleCoset u H K * doubleCoset v K L, relPosition p q = DoubleCoset.mk H L z := by
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ g'
  constructor
  · rintro ⟨r, hr, hr'⟩
    induction r using QuotientGroup.induction_on with | _ k
    rw [relPosition_mk_mk_eq_mk_iff] at hr hr'
    exact ⟨_, Set.mul_mem_mul hr hr', by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hz⟩
    obtain ⟨i, hi, j, hj, he⟩ := mem_doubleCoset.mp (relPosition_mk_mk_eq_mk_iff.mp hz)
    refine ⟨(g * (i * x) : G), relPosition_mk_mk_eq_mk_iff.mpr ?_,
      relPosition_mk_mk_eq_mk_iff.mpr ?_⟩
    · rwa [inv_mul_cancel_left, mul_mem_doubleCoset_iff hi]
    · have : (g * (i * x))⁻¹ * g' = y * j := by
        rw [mul_inv_rev, mul_assoc, he]
        group
      rwa [this, mul_mem_doubleCoset_iff_right hj]

/-- If the product `(HuK)(KvL)` is contained in the single double coset `HwL`, then two steps in the
relative positions of `u` and `v` compose to one in the relative position of `w`. -/
theorem relPosition_eq_of_mul_subset {p : G ⧸ H} {r : G ⧸ K} {q : G ⧸ L} {u v w : G}
    (h : doubleCoset u H K * doubleCoset v K L ⊆ doubleCoset w H L)
    (hu : relPosition p r = DoubleCoset.mk H K u) (hv : relPosition r q = DoubleCoset.mk K L v) :
    relPosition p q = DoubleCoset.mk H L w := by
  obtain ⟨z, hz, hpq⟩ := exists_relPosition_eq_iff.mp ⟨r, hu, hv⟩
  exact hpq.trans ((doubleCosetMk_eq_mk_iff_mem _ _ _ _).mpr (h hz))

end Triangle

/-! ### Products along a splitting -/

/-- If every element of `K` is a product `a * b` with `u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L`, then
`(HuK)(KvL) ⊆ HuvL`. -/
theorem mul_subset_doubleCoset_mul_of_forall_exists_eq_mul {H K L : Subgroup G} {u v : G}
    (h : ∀ c ∈ K, ∃ a b : G, c = a * b ∧ u * a * u⁻¹ ∈ H ∧ v⁻¹ * b * v ∈ L) :
    doubleCoset u H K * doubleCoset v K L ⊆ doubleCoset (u * v) H L := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.1 hx
  obtain ⟨k₃, hk₃, k₄, hk₄, rfl⟩ := mem_doubleCoset.1 hy
  obtain ⟨a, b, hab, ha, hb⟩ := h _ (K.mul_mem hk₂ hk₃)
  refine mem_doubleCoset.2
    ⟨k₁ * (u * a * u⁻¹), H.mul_mem hk₁ ha, v⁻¹ * b * v * k₄, L.mul_mem hb hk₄, ?_⟩
  calc k₁ * u * k₂ * (k₃ * v * k₄) = k₁ * u * (k₂ * k₃) * v * k₄ := by simp only [mul_assoc]
    _ = _ := by simp [hab, mul_assoc]

/-- If the number of left cosets of `L` in `HuvL` is finite and is the product of the numbers of
left cosets of `K` in `HuK` and of `L` in `KvL`, then every element of `K` is a product `a * b` with
`u a u⁻¹ ∈ H` and `v⁻¹ b v ∈ L`. -/
theorem _root_.Subgroup.exists_eq_mul_of_relIndex_conjAct_smul_eq_mul {H K L : Subgroup G} {u v : G}
    (h₀ : (ConjAct.toConjAct (u * v) • L).relIndex H ≠ 0)
    (h : (ConjAct.toConjAct (u * v) • L).relIndex H =
      (ConjAct.toConjAct u • K).relIndex H * (ConjAct.toConjAct v • L).relIndex K)
    {c : G} (hc : c ∈ K) : ∃ a b : G, c = a * b ∧ u * a * u⁻¹ ∈ H ∧ v⁻¹ * b * v ∈ L := by
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.1 (h ▸ h₀)
  let K' := ConjAct.toConjAct u • K
  let L' := ConjAct.toConjAct (u * v) • L
  have hL : L'.relIndex K' = (ConjAct.toConjAct v • L).relIndex K := by
    simp only [L', K', ConjAct.toConjAct_mul, mul_smul, Subgroup.relIndex_pointwise_smul]
  -- `K' ∩ H` meets as many left cosets of `L'` as `K'`, so it meets all of them.
  have hle : L'.relIndex K' ≤ L'.relIndex (K' ⊓ H) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hu)
    rw [hL, Subgroup.relIndex_inf_mul_relIndex, mul_comm, ← h]
    exact Subgroup.relIndex_le_of_le_left inf_le_left (Subgroup.relIndex_inf_ne_zero h₀ hu)
  have : L'.IsFiniteRelIndex K' := ⟨hL.trans_ne hv⟩
  simp only [Subgroup.relIndex, Subgroup.index_eq_card] at hle
  obtain ⟨q, hq⟩ := ((Subgroup.quotientSubgroupOfEmbeddingOfLE L'
    (inf_le_left : K' ⊓ H ≤ K')).injective.bijective_of_nat_card_le hle).surjective
      (QuotientGroup.mk ⟨u * c * u⁻¹, Subgroup.mem_conjAct_smul_iff.2
        (by simpa [mul_assoc] using hc)⟩)
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_conjAct_smul_iff] at hq
  exact ⟨u⁻¹ * x * u, u⁻¹ * (x : G)⁻¹ * u * c, by simp [mul_assoc],
    by simpa [mul_assoc] using x.property.2, by simpa [mul_assoc] using hq⟩

/-! ### Exact products of double cosets -/

/-- **The product of `IuI` and `IvI` is exact** if it is the single double coset `IuvI` and the
factorizations of the elements of `IuvI` are unique up to the action of `I` on the two factors. By
`DoubleCoset.IsExactMul.existsUnique_relPosition_eq` this says that two cosets in relative position
`IuvI` have a unique intermediate coset. For an Iwahori subgroup it holds for representatives of
elements of the Iwahori–Weyl group whose lengths add. -/
structure IsExactMul (I : Subgroup G) (u v : G) : Prop where
  /-- The product of the double cosets is contained in the double coset of the product. -/
  mul_subset : doubleCoset u I I * doubleCoset v I I ⊆ doubleCoset (u * v) I I
  /-- If `x ∈ I` and `u⁻¹ x u v` lies in `IvI`, then `u⁻¹ x u` already lies in `I`. -/
  conj_mem : ∀ x ∈ I, u⁻¹ * x * u * v ∈ doubleCoset v I I → u⁻¹ * x * u ∈ I

namespace IsExactMul

variable {I : Subgroup G} {u v : G}

/-- An exact product of double cosets is the double coset of the product. -/
theorem mul_eq (h : IsExactMul I u v) :
    doubleCoset u I I * doubleCoset v I I = doubleCoset (u * v) I I :=
  h.mul_subset.antisymm (doubleCoset_mul_subset_mul_doubleCoset _ _ _ I.one_mem _ _)

/-- **For an exact product the intermediate coset exists and is unique.** -/
theorem existsUnique_relPosition_eq (h : IsExactMul I u v) {p q : G ⧸ I}
    (hpq : relPosition p q = DoubleCoset.mk I I (u * v)) :
    ∃! r : G ⧸ I, relPosition p r = DoubleCoset.mk I I u ∧
      relPosition r q = DoubleCoset.mk I I v := by
  obtain ⟨r₀, hr₀⟩ := exists_relPosition_eq_iff.mpr
    ⟨u * v, h.mul_eq ▸ mem_doubleCoset_self I I _, hpq⟩
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ g'
  obtain ⟨i, hi, j, hj, hij⟩ := mem_doubleCoset.mp (relPosition_mk_mk_eq_mk_iff.mp hpq)
  -- If `g⁻¹ g' = i u v j` with `i, j ∈ I`, then the intermediate coset is `g i u I`.
  have key {r : G ⧸ I} (hr : relPosition (g : G ⧸ I) r = DoubleCoset.mk I I u ∧
      relPosition r (g' : G ⧸ I) = DoubleCoset.mk I I v) : r = (g * (i * u) : G) := by
    induction r using QuotientGroup.induction_on with | _ k
    obtain ⟨a, ha, a', ha', he⟩ := mem_doubleCoset.mp (relPosition_mk_mk_eq_mk_iff.mp hr.1)
    obtain rfl : k = g * (a * u) * a' := by rw [mul_assoc, ← he, mul_inv_cancel_left]
    rw [QuotientGroup.mk_mul_of_mem _ ha', relPosition_mk_mk_eq_mk_iff,
      relPosition_mk_mk_eq_mk_iff] at hr
    rw [QuotientGroup.mk_mul_of_mem _ ha', QuotientGroup.eq]
    have hx := h.conj_mem (a⁻¹ * i) (mul_mem (inv_mem ha) hi) ?_
    · convert hx using 1
      group
    · rw [← mul_mem_doubleCoset_iff_right hj]
      convert hr.2 using 1
      rw [mul_inv_rev, mul_assoc _ g⁻¹, hij]
      group
  exact ⟨r₀, hr₀, fun r hr ↦ (key hr).trans (key hr₀).symm⟩

/-- The product of `I = I1I` and `IvI` is exact. -/
theorem one_left (I : Subgroup G) (v : G) : IsExactMul I 1 v where
  mul_subset := by
    rw [doubleCoset_one_self, one_mul, doubleCoset, mul_assoc, ← mul_assoc (I : Set G), coe_mul_coe]
  conj_mem x hx _ := by simpa using hx

/-- The product of `IuI` and `I = I1I` is exact. -/
theorem one_right (I : Subgroup G) (u : G) : IsExactMul I u 1 where
  mul_subset := by
    rw [doubleCoset_one_self, mul_one, doubleCoset, mul_assoc, coe_mul_coe]
  conj_mem x _ hx := by simpa [doubleCoset_one_self] using hx

/-- **Exactness and elements normalizing the subgroup.** Let `ι : G →* G'` be a homomorphism whose
kernel lies in `I`, and let `s` and `t` normalize `ι(I)`. If the product of `IuI` and `IvI` is
exact and `ι(v) = s ι(v') s⁻¹`, then the product of the double cosets of `ι(u) s` and `ι(v') t` with
respect to `ι(I)` is exact. -/
theorem map_mul_of_mem_normalizer (h : IsExactMul I u v) {G' : Type*} [Group G'] {ι : G →* G'}
    (hι : ι.ker ≤ I) {s t : G'} (hs : s ∈ Subgroup.normalizer (I.map ι : Set G'))
    (ht : t ∈ Subgroup.normalizer (I.map ι : Set G')) {v' : G} (hv : ι v = s * ι v' * s⁻¹) :
    IsExactMul (I.map ι) (ι u * s) (ι v' * t) where
  mul_subset := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨e, he, hes⟩ := (Subgroup.mem_normalizer_iff.mp hs _).mp
      (Subgroup.mem_map_of_mem ι (mul_mem hb hc))
    have hmem : a * u * e * (1 * v * 1) ∈ doubleCoset (u * v) I I :=
      h.mul_subset (Set.mul_mem_mul (mem_doubleCoset.mpr ⟨a, ha, e, he, rfl⟩)
        (mem_doubleCoset.mpr ⟨1, one_mem I, 1, one_mem I, rfl⟩))
    have := map_mem_doubleCoset ι (fun _ ↦ Subgroup.mem_map_of_mem ι)
      (fun _ ↦ Subgroup.mem_map_of_mem ι) hmem
    rw [← mul_mem_doubleCoset_mul_iff_of_mem_normalizer (mul_mem hs ht)] at this
    have hes' : ι e = s * (ι b * ι c) * s⁻¹ := by simpa using hes
    convert mul_mem_doubleCoset_of_mem_right this (Subgroup.mem_map_of_mem ι hd) using 1
    · simp only [map_mul, hv]
      group
    · simp only [map_mul, hes', hv, map_one]
      group
  conj_mem := by
    rintro _ ⟨x, hx, rfl⟩ hmem
    -- Remove `t` on the right and conjugate by `s`.
    have hmem' : ι (u⁻¹ * x * u * v) ∈ doubleCoset (ι v) (I.map ι : Set G') (I.map ι) := by
      rw [← conj_mem_doubleCoset_conj_iff_of_mem_normalizer hs hs,
        ← mul_mem_doubleCoset_mul_iff_of_mem_normalizer ht]
      convert hmem using 1
      · rw [hv]
        group
      · simp only [map_mul, map_inv, hv]
        group
    have hx' := h.conj_mem x hx ((map_mem_doubleCoset_map_iff hι).mp hmem')
    rw [show (ι u * s)⁻¹ * ι x * (ι u * s) = s⁻¹ * ι (u⁻¹ * x * u) * s by
      simp only [map_mul, map_inv]
      group]
    exact (Subgroup.mem_normalizer_iff''.mp hs _).mp (Subgroup.mem_map_of_mem ι hx')

/-- An isomorphism of groups carrying `I` onto `I'` carries exact products with respect to `I` to
exact products with respect to `I'`. -/
theorem map_mulEquiv (h : IsExactMul I u v) {G' : Type*} [Group G'] (e : G ≃* G')
    {I' : Subgroup G'} (he : I.map (e : G →* G') = I') : IsExactMul I' (e u) (e v) := by
  simpa [he] using h.map_mul_of_mem_normalizer (ι := (e : G →* G'))
    (((MonoidHom.ker_eq_bot_iff _).mpr e.injective).trans_le bot_le) (one_mem _) (one_mem _)
    (v' := v) (by simp)

end IsExactMul

end DoubleCoset
