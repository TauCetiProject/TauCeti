/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.Group.Subgroup.Map

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Normalizer

/-!
# Relative positions and products of double cosets

Let `H`, `K` and `L` be subgroups of a group `G`. The relative position
`DoubleCoset.relPosition p q` of two cosets `p = gH` and `q = g'K` is the double coset
`H g⁻¹ g' K`. This file describes the relative positions that occur in a triangle `p, r, q`. There
is an `r` such that `p, r` are in position `HuK` and `r, q` are in position `KvL` exactly when the
position of `p, q` is contained in the product `(HuK)(KvL)`.

The case where the product is as small as possible is singled out for one subgroup `I`. The
predicate `DoubleCoset.IsExactMul I u v` says that `(IuI)(IvI)` is the single double coset `IuvI`,
and that a factorization of an element of `IuvI` is unique up to the action of `I` on the two
factors. For two cosets in position `IuvI` it means that the intermediate coset is unique. The
main example is an Iwahori subgroup `I` and representatives `u`, `v` of elements of the
Iwahori–Weyl group whose lengths add.

## Main declarations

* `DoubleCoset.exists_relPosition_eq_iff`: the relative positions in a triangle.
* `DoubleCoset.relPosition_eq_of_mul_subset`: composition of two steps when `(HuK)(KvL) ⊆ HwL`.
* `DoubleCoset.IsExactMul`: the product `(IuI)(IvI) = IuvI` is exact.
* `DoubleCoset.IsExactMul.existsUnique_relPosition_eq`: the intermediate coset is unique.
* `DoubleCoset.IsExactMul.mk_eq_mk_of_mk_mul_eq_mk`: the coset of a product determines the coset of
  the first factor.
* `DoubleCoset.IsExactMul.of_mem_normalizer_left`, `DoubleCoset.IsExactMul.of_mem_normalizer_right`:
  the product is exact if one of the two factors normalizes `I`.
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

/-- **For an exact product, the coset of a product determines the coset of the first factor.** If
`y, y' ∈ IuI` and `z, z' ∈ IvI` satisfy `y z I = y' z' I`, then `y I = y' I`. -/
theorem mk_eq_mk_of_mk_mul_eq_mk (h : IsExactMul I u v) {y y' z z' : G}
    (hy : y ∈ doubleCoset u I I) (hy' : y' ∈ doubleCoset u I I) (hz : z ∈ doubleCoset v I I)
    (hz' : z' ∈ doubleCoset v I I) (hyz : ((y * z : G) : G ⧸ I) = ((y' * z' : G) : G ⧸ I)) :
    (y : G ⧸ I) = y' := by
  -- Both are the intermediate coset between `I` and `y z I`.
  have hmem {x w : G} (hx : x ∈ doubleCoset u I I) (hw : w ∈ doubleCoset v I I) :
      relPosition ((1 : G) : G ⧸ I) (x : G ⧸ I) = DoubleCoset.mk I I u ∧
        relPosition (x : G ⧸ I) ((x * w : G) : G ⧸ I) = DoubleCoset.mk I I v := by
    simpa only [relPosition_mk_mk_eq_mk_iff, inv_one, one_mul, inv_mul_cancel_left] using
      And.intro hx hw
  refine (h.existsUnique_relPosition_eq (relPosition_eq_of_mul_subset h.mul_subset (hmem hy hz).1
    (hmem hy hz).2)).unique (hmem hy hz) ?_
  rw [hyz]
  exact hmem hy' hz'

/-- If `u` normalizes `I`, the product of `IuI = Iu` with every double coset `IvI` is exact. -/
theorem of_mem_normalizer_left (hu : u ∈ Subgroup.normalizer (I : Set G)) : IsExactMul I u v where
  mul_subset := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨a * (u * (b * c) * u⁻¹),
      mul_mem ha ((Subgroup.mem_normalizer_iff.mp hu _).mp (mul_mem hb hc)), d, hd, by group⟩
  conj_mem x hx _ := (Subgroup.mem_normalizer_iff''.mp hu x).mp hx

/-- If `v` normalizes `I`, the product of every double coset `IuI` with `IvI = vI` is exact. -/
theorem of_mem_normalizer_right (hv : v ∈ Subgroup.normalizer (I : Set G)) : IsExactMul I u v where
  mul_subset := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨a, ha, v⁻¹ * (b * c) * v * d,
      mul_mem ((Subgroup.mem_normalizer_iff''.mp hv _).mp (mul_mem hb hc)) hd, by group⟩
  conj_mem x _ hxv := by
    obtain ⟨a, ha, b, hb, h⟩ := mem_doubleCoset.mp hxv
    rw [eq_mul_inv_of_mul_eq h, mul_assoc a, mul_assoc a]
    exact mul_mem ha ((Subgroup.mem_normalizer_iff.mp hv b).mp hb)

/-- The product of `I = I1I` and `IvI` is exact. -/
theorem one_left (I : Subgroup G) (v : G) : IsExactMul I 1 v :=
  .of_mem_normalizer_left (one_mem _)

/-- The product of `IuI` and `I = I1I` is exact. -/
theorem one_right (I : Subgroup G) (u : G) : IsExactMul I u 1 :=
  .of_mem_normalizer_right (one_mem _)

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
