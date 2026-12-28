/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# Index of a supremum of subgroups

A subgroup containing a subgroup of finite index has finite index (Mathlib's
`Subgroup.finiteIndex_of_le`), so `H ⊔ K` has finite index as soon as `H` or `K` does. Mathlib
registers the corresponding instance for `H ⊓ K`, which needs both; this file registers the two
for `H ⊔ K`. They let instance search supply hypotheses such as "every `G(t) ⊔ H` has finite
index", for the steps `G(t)` of a filtration, from `H` having finite index.

For a normal subgroup `N` and `A ≤ B`, the tower formula
`[B : (N ⊔ A) ⊓ B] · [G : N ⊔ B] = [G : N ⊔ A]` computes the relative factor inside `B`.
Taking `N = G_K^u` and letting `A` and `B` be fixing subgroups compares the indices of
`G_K^u ⊔ G_L` in a tower of fields.

Let a finite group `G` act by automorphisms on a commutative group `A`, with stable subgroups `R`
and `W` whose intersection is finitely generated, such that the fixed points contained in `R ⊔ W`
have finite index in `A^G`. Then the fixed points `R^G` and `W^G` together have finite index in
`A^G`. The obstruction to writing a fixed point `r w` as a product of fixed points is the class of
the cocycle `g ↦ (g • r) / r` in `H¹(G, R ⊓ W)`. So the quotient `A^G ⊓ (R ⊔ W)` modulo `R^G W^G`
is finitely generated, and it is killed by the order of `G`, because the norm of `r` is fixed. It is
therefore finite.

## Main results

* `Subgroup.finiteIndex_sup_left`, `Subgroup.finiteIndex_sup_right`: `H ⊔ K` has finite index
  when `H` or `K` does, with additive forms `AddSubgroup.finiteIndex_sup_left` and
  `AddSubgroup.finiteIndex_sup_right`.
* `Subgroup.relIndex_mul_index_sup` and `AddSubgroup.relIndex_mul_index_sup` give the tower
  formula after adjoining a normal subgroup.
* `Subgroup.relIndex_dvd_of_le_sup_zpowers`: if `T` is normal and `g ^ n ∈ T`, the relative index
  of `T` in any subgroup of `T ⊔ ⟨g⟩` divides `n`, with additive form
  `AddSubgroup.relIndex_dvd_of_le_sup_zmultiples`. In particular, adjoining `g` to `T` divides the
  index of `T`, when finite, by a divisor of `n`.
* `FixedPoints.relIndex_inf_sup_inf_subgroup_ne_zero`: for a finite group acting on a commutative
  group, the fixed points of `R` and of `W` together have finite index in all fixed points.
* `Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints`: the same for the preimages of
  `R` and `W` under a homomorphism whose range is the subgroup of fixed points.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- `H ⊔ K` has finite index when `H` does, since it contains `H`. -/
@[to_additive /-- `H ⊔ K` has finite index when `H` does, since it contains `H`. -/]
instance finiteIndex_sup_left [H.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_left

/-- `H ⊔ K` has finite index when `K` does, since it contains `K`. -/
@[to_additive /-- `H ⊔ K` has finite index when `K` does, since it contains `K`. -/]
instance finiteIndex_sup_right [K.FiniteIndex] : (H ⊔ K).FiniteIndex :=
  finiteIndex_of_le le_sup_right

/-- Index formula for a tower after adjoining a normal subgroup. The relative factor can
be computed inside the original upper subgroup `B`, even when `N` meets it nontrivially. -/
@[to_additive relIndex_mul_index_sup
  /-- Index formula for a tower after adjoining a normal additive subgroup. -/]
theorem relIndex_mul_index_sup (N : Subgroup G) [N.Normal] {A B : Subgroup G} (h : A ≤ B) :
    (N ⊔ A).relIndex B * (N ⊔ B).index = (N ⊔ A).index := by
  have heq : (N ⊔ A).relIndex B = (N ⊔ A).relIndex (N ⊔ B) := by
    calc
      _ = (A.map (QuotientGroup.mk' N)).relIndex (B.map (QuotientGroup.mk' N)) := by
        rw [← relIndex_comap, QuotientGroup.comap_map_mk']
      _ = _ := by rw [relIndex_map_map, QuotientGroup.ker_mk', sup_comm A, sup_comm B]
  rw [heq, relIndex_mul_index (sup_le_sup_left h N)]

/-- If `T` is normal and `g ^ n ∈ T`, then the relative index of `T` in any subgroup `L` of
`T ⊔ ⟨g⟩` divides `n`. For `L = T ⊔ ⟨g⟩` this says that adjoining `g` to `T` divides the index of
`T`, when finite, by a divisor of `n`. -/
@[to_additive
/-- If `T` is normal and `n • g ∈ T`, then the relative index of `T` in any additive subgroup `L` of
`T ⊔ ⟨g⟩` divides `n`. For `L = T ⊔ ⟨g⟩` this says that adjoining `g` to `T` divides the index of
`T`, when finite, by a divisor of `n`. -/]
theorem relIndex_dvd_of_le_sup_zpowers {T L : Subgroup G} [T.Normal] {g : G} {n : ℕ}
    (hL : L ≤ T ⊔ zpowers g) (hg : g ^ n ∈ T) : T.relIndex L ∣ n := by
  refine (relIndex_dvd_of_le_right hL).trans ?_
  rw [relIndex_sup_left, relIndex, ← pow_mem_iff_index_dvd _ (zpowers_mk_self_eq_top g),
    mem_subgroupOf, coe_pow]
  exact hg

/-! ### Fixed points of a finite group -/

section FixedPoints

variable {G A B : Type*} [Group G] [Finite G] [CommGroup A] [MulDistribMulAction G A] [Group B]
  {R W : Subgroup A}

/-- For stable subgroups `R` and `W` with `R ⊓ W` finitely generated, the intersection of
`(R ⊓ A^G) ⊔ W` with `R ⊓ (A^G ⊔ W)` has finite index in `R ⊓ (A^G ⊔ W)`. -/
private theorem relIndex_inf_fixedPoints_sup_ne_zero (hR : ∀ g : G, ∀ a ∈ R, g • a ∈ R)
    (hW : ∀ g : G, ∀ a ∈ W, g • a ∈ W) (hfg : IsMulFG ↥(R ⊓ W)) :
    (R ⊓ FixedPoints.subgroup G A ⊔ W).relIndex (R ⊓ (FixedPoints.subgroup G A ⊔ W)) ≠ 0 := by
  have := Fintype.ofFinite G
  set P : Subgroup A := R ⊓ (FixedPoints.subgroup G A ⊔ W)
  set M : Subgroup A := R ⊓ FixedPoints.subgroup G A ⊔ W
  have hP (p : P) : (p : A) ∈ R := p.property.left
  -- The cocycle `g ↦ (g • p) / p` of `p ∈ P` has values in `R ⊓ W`.
  have hδ (g : G) (p : P) : g • (p : A) / p ∈ R ⊓ W := by
    obtain ⟨i, hi, w, hw, hiw⟩ := Subgroup.mem_sup.1 p.property.right
    refine ⟨R.div_mem (hR g _ (hP p)) (hP p), ?_⟩
    rw [← hiw, smul_mul', hi g, mul_div_mul_left_eq_div]
    exact W.div_mem (hW g w hw) hw
  let δ : P →* (G → ↥(R ⊓ W)) :=
    { toFun := fun p g ↦ ⟨g • (p : A) / p, hδ g p⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext g; simp [smul_mul', mul_div_mul_comm] }
  have hker : δ.ker ≤ M.subgroupOf P := fun p hp ↦
    Subgroup.mem_subgroupOf.2 <| Subgroup.mem_sup_left
      ⟨hP p, fun g ↦ div_eq_one.1 (congrArg Subtype.val (congrFun hp g))⟩
  -- So `P / (P ⊓ M)` is finitely generated, as a quotient of the image of `p ↦ (g • p / p)_g`.
  have : IsMulFG (P ⧸ δ.ker) := .of_injective _ (QuotientGroup.kerLift_injective δ)
  have : IsMulFG (P ⧸ M.subgroupOf P) :=
    .of_surjective (QuotientGroup.map _ _ (.id P) hker) <|
      QuotientGroup.map_surjective_of_surjective _ _ _
        (QuotientGroup.mk_surjective.comp Function.surjective_id) _
  -- It is killed by the order of `G`: `p ^ #G` is the norm of `p` divided by an element of `W`.
  have : Finite (P ⧸ M.subgroupOf P) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun q ↦ ?_
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card G, Nat.card_pos, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hprod : (∏ g : G, g • (p : A)) / ∏ g : G, g • (p : A) / p = (p : A) ^ Nat.card G := by
      rw [← Finset.prod_div_distrib]; simp
    rw [Subgroup.coe_pow, ← hprod]
    refine M.div_mem (Subgroup.mem_sup_left ⟨R.prod_mem fun g _ ↦ hR g _ (hP p), fun g ↦ ?_⟩)
      (Subgroup.mem_sup_right (W.prod_mem fun g _ ↦ (hδ g p).right))
    exact Finset.smul_prod_perm (p : A) g
  exact Subgroup.index_ne_zero_of_finite

/-- Let a finite group `G` act by automorphisms on a commutative group `A`, and let `R` and `W` be
stable subgroups with `R ⊓ W` finitely generated. If the fixed points contained in `R ⊔ W` have
finite index in all fixed points, then so does the subgroup generated by the fixed points of `R`
and the fixed points of `W`. -/
theorem _root_.FixedPoints.relIndex_inf_sup_inf_subgroup_ne_zero
    (hR : ∀ g : G, ∀ a ∈ R, g • a ∈ R) (hW : ∀ g : G, ∀ a ∈ W, g • a ∈ W)
    (hRW : (R ⊔ W).relIndex (FixedPoints.subgroup G A) ≠ 0) (hfg : IsMulFG ↥(R ⊓ W)) :
    (R ⊓ FixedPoints.subgroup G A ⊔ W ⊓ FixedPoints.subgroup G A).relIndex
      (FixedPoints.subgroup G A) ≠ 0 := by
  have h1 := relIndex_inf_fixedPoints_sup_ne_zero hR hW hfg
  rw [← Subgroup.relIndex_sup_right] at h1
  have hle : (R ⊔ W) ⊓ FixedPoints.subgroup G A ≤
      R ⊓ (FixedPoints.subgroup G A ⊔ W) ⊔ (R ⊓ FixedPoints.subgroup G A ⊔ W) :=
    calc (R ⊔ W) ⊓ FixedPoints.subgroup G A
      _ ≤ (FixedPoints.subgroup G A ⊔ W) ⊓ (R ⊔ W) := le_inf (inf_le_right.trans le_sup_left)
          inf_le_left
      _ ≤ (FixedPoints.subgroup G A ⊔ W) ⊓ R ⊔ W := inf_sup_le_assoc_of_le R le_sup_right
      _ ≤ _ := by rw [inf_comm]; exact sup_le_sup_left le_sup_right _
  have h2 := Subgroup.relIndex_ne_zero_trans (L := FixedPoints.subgroup G A)
    (mt (Subgroup.relIndex_eq_zero_of_le_right hle) h1) (by rwa [Subgroup.inf_relIndex_right])
  rwa [← Subgroup.inf_relIndex_right, sup_inf_assoc_of_le _ inf_le_right] at h2

/-- Let a finite group `G` act by automorphisms on a commutative group `A`, and let `R` and `W` be
stable subgroups with `R ⊓ W` finitely generated. Let `f : B →* A` be a homomorphism whose range is
the subgroup of fixed points of `G`. If the preimage of `R ⊔ W` under `f` has finite index, then so
does the subgroup generated by the preimages of `R` and `W`. -/
theorem finiteIndex_comap_sup_comap_of_range_eq_fixedPoints {f : B →* A}
    (hR : ∀ g : G, ∀ a ∈ R, g • a ∈ R) (hW : ∀ g : G, ∀ a ∈ W, g • a ∈ W)
    [((R ⊔ W).comap f).FiniteIndex] (hfg : IsMulFG ↥(R ⊓ W))
    (hfix : f.range = FixedPoints.subgroup G A) : (R.comap f ⊔ W.comap f).FiniteIndex := by
  have h := FixedPoints.relIndex_inf_sup_inf_subgroup_ne_zero hR hW
    (by rw [← hfix, ← Subgroup.index_comap]; exact FiniteIndex.index_ne_zero) hfg
  rw [← hfix, ← Subgroup.index_comap] at h
  have : ((R ⊓ f.range ⊔ W ⊓ f.range).comap f).FiniteIndex := ⟨h⟩
  rw [← Subgroup.comap_sup_eq_of_le_range f inf_le_right inf_le_right] at this
  exact Subgroup.finiteIndex_of_le <| sup_le_sup (Subgroup.comap_mono (inf_le_left (b := f.range)))
    (Subgroup.comap_mono (inf_le_left (b := f.range)))

end FixedPoints

end Subgroup
