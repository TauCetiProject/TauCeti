/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Combinatorics.Additive.GeneralizedProgression

import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Coset progressions

A *coset progression* in an additive commutative group `G` is a set `H + P`, where `H` is a finite
subgroup of `G` and `P = {∑ i, nᵢ • vᵢ | |nᵢ| ≤ Nᵢ}` is a symmetric generalized arithmetic
progression. Its *rank* is the number of generators `vᵢ`. It is *proper* if distinct coefficient
vectors `n` give distinct cosets of `H`, that is, if the image of `P` in `G ⧸ H` is a proper
progression with the same dimensions.

Coset progressions are the structured sets of Freiman's theorem in a general commutative group:
in a torsion-free group the subgroup is trivial and they are the usual progressions, while in a
group of bounded exponent they are close to subgroups. The two facts that make them usable there
are the size formula for proper progressions and their transport along Freiman isomorphisms of
order `2`, which moves a progression found in a finite model back to the original group.

## Main definitions

* `TauCeti.CosetProgression G`: the data of a coset progression in `G`.
* `TauCeti.CosetProgression.carrier`: its underlying set.
* `TauCeti.CosetProgression.IsProper`: distinct coefficient vectors give distinct cosets.
* the action of `ℕ` on coset progressions by dilation of the lengths.
* `TauCeti.CosetProgression.map`: the image under an additive homomorphism.
* `TauCeti.CosetProgression.freimanMap`: the image under a Freiman homomorphism of order `2`,
  translated so as to contain `0`.

## Main results

* `TauCeti.CosetProgression.ncard_carrier_eq_iff`: a coset progression is proper if and only if
  it has `#H * ∏ i, (2 Nᵢ + 1)` elements.
* `TauCeti.CosetProgression.carrier_smul_add_carrier_smul`: dilates of a coset progression add up.
* `TauCeti.CosetProgression.ncard_carrier_smul_le`: dilation by `k ≥ 1` multiplies the size by at
  most `k ^ r`, where `r` is the rank.
* `TauCeti.CosetProgression.isProper_map_iff`: homomorphisms that are injective on a coset
  progression preserve and reflect its properness.
* `IsAddFreimanHom.map_add_sum_zsmul`: a Freiman homomorphism of order `2` is affine on a
  coset progression.
* `TauCeti.CosetProgression.IsProper.exists_eq_vadd_carrier`: the image of a proper coset
  progression under a Freiman isomorphism of order `2` is a translate of a proper coset progression
  of the same rank.

## References

* B. Green and I. Z. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, J. London Math.
  Soc. 75 (2007), 163–175.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Stud. Adv. Math. 105 (2006), Section 5.3.
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

/-- A **coset progression** in an additive commutative group `G`: a finite subgroup `H` together
with finitely many generators and a length for each of them. Its underlying set is
`TauCeti.CosetProgression.carrier`. -/
structure CosetProgression (G : Type*) [AddCommGroup G] where
  /-- The subgroup part. -/
  H : AddSubgroup G
  /-- The subgroup part is finite. -/
  finite_H : Finite H
  /-- The rank: the number of generators. -/
  rank : ℕ
  /-- The generators. -/
  gen : Fin rank → G
  /-- The lengths: the coefficient of the `i`-th generator ranges over `[-len i, len i]`. -/
  len : Fin rank → ℕ

namespace CosetProgression

attribute [instance] CosetProgression.finite_H

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

open scoped Classical in
/-- The underlying set `H + {∑ i, nᵢ • vᵢ | |nᵢ| ≤ Nᵢ}` of the coset progression with subgroup
part `H`, generators `v` and lengths `N`. -/
noncomputable def carrier (P : CosetProgression G) : Set G :=
  (P.H : Set G) + (symmetricGAP P.gen P.len : Set G)

/-- The underlying set of a coset progression is the sum of its subgroup part and of the symmetric
progression with the same generators and lengths. -/
theorem carrier_eq_add [DecidableEq G] (P : CosetProgression G) :
    P.carrier = (P.H : Set G) + (symmetricGAP P.gen P.len : Set G) := by
  rw [carrier]
  congr!

/-- An element lies in a coset progression if and only if it is `h + ∑ i, nᵢ • vᵢ` for some `h` in
the subgroup part and some integer vector `n` with `|nᵢ| ≤ Nᵢ` for every `i`. -/
theorem mem_carrier {P : CosetProgression G} {x : G} :
    x ∈ P.carrier ↔ ∃ h ∈ P.H, ∃ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ (P.len i : ℤ)) ∧
      h + ∑ i, n i • P.gen i = x := by
  simp [carrier, Set.mem_add, mem_symmetricGAP]

/-- A coset progression is the preimage of a symmetric progression in the quotient by its subgroup
part. -/
theorem carrier_eq_preimage (P : CosetProgression G) [DecidableEq (G ⧸ P.H)] :
    P.carrier = ((↑) : G → G ⧸ P.H) ⁻¹' symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len := by
  classical
  have h := (QuotientAddGroup.mk' P.H).image_symmetricGAP P.gen P.len
  rw [QuotientAddGroup.coe_mk'] at h
  rw [carrier_eq_add, ← Function.comp_def, ← h, coe_image,
    QuotientAddGroup.preimage_image_mk_eq_add, add_comm]

/-- A coset progression contains `0`. -/
@[simp]
theorem zero_mem_carrier (P : CosetProgression G) : 0 ∈ P.carrier :=
  mem_carrier.2 ⟨0, P.H.zero_mem, 0, by simp, by simp⟩

/-- A coset progression is symmetric. -/
@[simp]
theorem neg_carrier (P : CosetProgression G) : -P.carrier = P.carrier := by
  classical
  rw [carrier_eq_add, neg_add, ← coe_neg, neg_symmetricGAP, neg_coe_set]

/-- A coset progression is symmetric. -/
@[simp]
theorem neg_mem_carrier {P : CosetProgression G} {x : G} : -x ∈ P.carrier ↔ x ∈ P.carrier := by
  rw [← Set.mem_neg, neg_carrier]

/-- A coset progression contains its subgroup part. -/
theorem coe_H_subset_carrier (P : CosetProgression G) : (P.H : Set G) ⊆ P.carrier :=
  fun h hh ↦ mem_carrier.2 ⟨h, hh, 0, by simp, by simp⟩

/-- A coset progression is finite. -/
theorem finite_carrier (P : CosetProgression G) : P.carrier.Finite :=
  (Set.finite_coe_iff.1 P.finite_H).add (finite_toSet _)

/-- The size of a coset progression is the size of its subgroup part times the size of its image
in the quotient. -/
theorem ncard_carrier (P : CosetProgression G) [DecidableEq (G ⧸ P.H)] :
    P.carrier.ncard =
      Nat.card P.H * #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len) := by
  rw [carrier_eq_preimage, ← Nat.card_coe_set_eq,
    Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet _ _), Nat.card_prod]
  simp

/-- A coset progression with subgroup part `H` and lengths `N` has at most `#H * ∏ i, (2 Nᵢ + 1)`
elements. -/
theorem ncard_carrier_le (P : CosetProgression G) :
    P.carrier.ncard ≤ Nat.card P.H * ∏ i, (2 * P.len i + 1) := by
  classical
  rw [ncard_carrier]
  gcongr
  exact card_symmetricGAP_le _ _

/-! ### Proper coset progressions -/

/-- A coset progression is **proper** if distinct coefficient vectors `n` with `|nᵢ| ≤ Nᵢ` give
sums `∑ i, nᵢ • vᵢ` in distinct cosets of the subgroup part. -/
def IsProper (P : CosetProgression G) : Prop :=
  IsProperGAP (fun i ↦ (P.gen i : G ⧸ P.H)) P.len

/-- The defining condition of a proper coset progression. -/
theorem isProper_iff {P : CosetProgression G} :
    P.IsProper ↔ Set.InjOn (fun n : Fin P.rank → ℤ ↦ ((∑ i, n i • P.gen i : G) : G ⧸ P.H))
      {n | ∀ i, |n i| ≤ (P.len i : ℤ)} := by
  simp only [IsProper, isProperGAP_iff, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]

/-- A coset progression with subgroup part `H` and lengths `N` is proper if and only if it has
`#H * ∏ i, (2 Nᵢ + 1)` elements. -/
theorem ncard_carrier_eq_iff {P : CosetProgression G} :
    P.carrier.ncard = Nat.card P.H * ∏ i, (2 * P.len i + 1) ↔ P.IsProper := by
  classical
  rw [ncard_carrier, Nat.mul_right_inj Nat.card_pos.ne', card_symmetricGAP_eq_iff, IsProper]

/-- A proper coset progression with subgroup part `H` and lengths `N` has `#H * ∏ i, (2 Nᵢ + 1)`
elements. -/
theorem IsProper.ncard_carrier {P : CosetProgression G} (hP : P.IsProper) :
    P.carrier.ncard = Nat.card P.H * ∏ i, (2 * P.len i + 1) :=
  ncard_carrier_eq_iff.2 hP

/-! ### Dilation -/

/-- Natural numbers act on coset progressions by dilating the lengths. The subgroup part and the
generators do not change. -/
instance : SMul ℕ (CosetProgression G) where
  smul k P := { P with len := k • P.len }

/-- Dilation does not change the subgroup part. -/
@[simp]
theorem smul_H (k : ℕ) (P : CosetProgression G) : (k • P).H = P.H := (rfl)

/-- Dilation does not change the rank. -/
@[simp]
theorem smul_rank (k : ℕ) (P : CosetProgression G) : (k • P).rank = P.rank := (rfl)

/-- Dilation does not change the generators. -/
@[simp]
theorem smul_gen (k : ℕ) (P : CosetProgression G) : (k • P).gen = P.gen := (rfl)

/-- Dilation by `k` multiplies the lengths by `k`. -/
@[simp]
theorem smul_len (k : ℕ) (P : CosetProgression G) : (k • P).len = k • P.len := (rfl)

/-- Dilation by `1` is the identity, and dilating by `k` and then by `j` is dilating by `j * k`. -/
instance : MulAction ℕ (CosetProgression G) where
  -- Both equalities are between structures that differ only in `len`: by definition, `k • P` is `P`
  -- with `len` replaced by `k • P.len`.
  one_smul P := congrArg (CosetProgression.mk P.H P.finite_H P.rank P.gen) (one_smul ℕ P.len)
  mul_smul j k P :=
    congrArg (CosetProgression.mk P.H P.finite_H P.rank P.gen) (mul_smul j k P.len)

/-- The dilate of a coset progression by `0` is its subgroup part. -/
@[simp]
theorem carrier_zero_smul (P : CosetProgression G) : ((0 : ℕ) • P).carrier = P.H := by
  classical
  rw [carrier_eq_add, smul_len, zero_smul, symmetricGAP_zero, coe_singleton, Set.singleton_zero,
    add_zero, smul_H]

/-- A larger dilate of a coset progression contains the smaller ones. -/
theorem carrier_smul_subset_carrier_smul (P : CosetProgression G) {j k : ℕ} (h : j ≤ k) :
    (j • P).carrier ⊆ (k • P).carrier := by
  classical
  have hlen : j • P.len ≤ k • P.len := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h
  simp only [carrier_eq_add, smul_H, smul_gen, smul_len]
  -- Only the index types `Fin (j • P).rank` still mention dilates; they are `Fin P.rank` by
  -- definition.
  exact Set.add_subset_add_left (coe_subset.2 (symmetricGAP_mono P.gen hlen))

/-- If a dilate of a coset progression is proper, then so are the smaller dilates. -/
theorem IsProper.smul_of_le {P : CosetProgression G} {j k : ℕ} (hP : (k • P).IsProper)
    (h : j ≤ k) : (j • P).IsProper :=
  -- `IsProper` is properness of the progression in `G ⧸ P.H`, and dilation changes only `len`.
  IsProperGAP.mono hP fun i ↦ Nat.mul_le_mul_right (P.len i) h

/-- The sum of the dilates of a coset progression by `j` and `k` is its dilate by `j + k`. -/
theorem carrier_smul_add_carrier_smul (P : CosetProgression G) (j k : ℕ) :
    (j • P).carrier + (k • P).carrier = ((j + k) • P).carrier := by
  classical
  have h : symmetricGAP (j • P).gen (j • P).len + symmetricGAP (k • P).gen (k • P).len =
      symmetricGAP ((j + k) • P).gen ((j + k) • P).len := by
    simp only [smul_gen, smul_len, add_smul]
    -- Only the index types `Fin (j • P).rank` still mention dilates; they are `Fin P.rank` by
    -- definition.
    exact symmetricGAP_add P.gen _ _
  simp only [carrier_eq_add, smul_H]
  rw [add_add_add_comm, coe_add_coe, ← coe_add, h]

/-- The sum of a coset progression with itself is its dilate by `2`. -/
theorem carrier_add_carrier (P : CosetProgression G) :
    P.carrier + P.carrier = (2 • P).carrier := by
  simpa using P.carrier_smul_add_carrier_smul 1 1

/-- The difference set of a coset progression is its dilate by `2`. -/
theorem carrier_sub_carrier (P : CosetProgression G) :
    P.carrier - P.carrier = (2 • P).carrier := by
  rw [sub_eq_add_neg, neg_carrier, carrier_add_carrier]

/-- Dilating a coset progression of rank `r` by a factor `k ≥ 1` multiplies its size by at most
`k ^ r`. -/
theorem ncard_carrier_smul_le (P : CosetProgression G) {k : ℕ} (hk : 1 ≤ k) :
    (k • P).carrier.ncard ≤ k ^ P.rank * P.carrier.ncard := by
  classical
  -- Dilation changes only `len`, by definition, so the size formula for `k • P` involves the
  -- subgroup part and the generators of `P`.
  have hk' : (k • P).carrier.ncard =
      Nat.card P.H * #(symmetricGAP (fun i ↦ (P.gen i : G ⧸ P.H)) (k • P.len)) :=
    (k • P).ncard_carrier
  rw [hk', P.ncard_carrier, mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  have := card_symmetricGAP_smul_le_pow_mul_card (fun i ↦ (P.gen i : G ⧸ P.H)) P.len hk
  rwa [Fintype.card_fin] at this

/-! ### Images under homomorphisms -/

/-- If the elements of a subgroup `K` are the images of the elements of a subgroup `H` under a map
that is injective on `H`, then `K` and `H` have the same size. The map need not be a homomorphism on
the whole group. -/
private theorem card_eq_of_coe_eq_image {H : AddSubgroup G} {K : AddSubgroup G'} {g : G → G'}
    (hK : (K : Set G') = g '' H) (hg : Set.InjOn g H) : Nat.card K = Nat.card H := by
  rw [← SetLike.coe_sort_coe K, hK, Nat.card_image_of_injOn hg, SetLike.coe_sort_coe]

/-- The image of a coset progression under an additive homomorphism. -/
@[expose, simps H rank len]
def map (P : CosetProgression G) (f : G →+ G') : CosetProgression G' where
  H := P.H.map f
  finite_H := Set.Finite.image f (Set.finite_coe_iff.1 P.finite_H)
  rank := P.rank
  gen i := f (P.gen i)
  len := P.len

/-- The generators of the image of a coset progression are the images of its generators. -/
@[simp]
theorem map_gen (P : CosetProgression G) (f : G →+ G') : (P.map f).gen = f ∘ P.gen := rfl

/-- The underlying set of the image of a coset progression is the image of the underlying set. -/
@[simp]
theorem carrier_map (P : CosetProgression G) (f : G →+ G') :
    (P.map f).carrier = f '' P.carrier := by
  classical
  rw [carrier_eq_add, carrier_eq_add, Set.image_add, ← coe_image, f.image_symmetricGAP, map_H,
    AddSubgroup.coe_map]
  -- `P.map f` has the rank, generators and lengths used here by definition.
  rfl

/-- The image of a coset progression under the identity is the progression itself. -/
@[simp]
theorem map_id (P : CosetProgression G) : P.map (AddMonoidHom.id G) = P := by
  cases P
  simp [map]

/-- Taking the image under `f` and then under `g` is taking the image under `g.comp f`. -/
theorem map_map {G'' : Type*} [AddCommGroup G''] (P : CosetProgression G) (f : G →+ G')
    (g : G' →+ G'') : (P.map f).map g = P.map (g.comp f) := by
  simp [map, AddSubgroup.map_map]

/-- Images under homomorphisms commute with dilation. -/
theorem map_smul (k : ℕ) (P : CosetProgression G) (f : G →+ G') :
    (k • P).map f = k • P.map f := (rfl)

/-- The image of a coset progression under a homomorphism that is injective on the progression is
proper if and only if the progression is. -/
theorem isProper_map_iff {P : CosetProgression G} {f : G →+ G'} (hf : Set.InjOn f P.carrier) :
    (P.map f).IsProper ↔ P.IsProper := by
  have hH : Nat.card (P.H.map f) = Nat.card P.H :=
    card_eq_of_coe_eq_image (AddSubgroup.coe_map f P.H) (hf.mono P.coe_H_subset_carrier)
  rw [← ncard_carrier_eq_iff, ← ncard_carrier_eq_iff, carrier_map, hf.ncard_image, map_H, hH]
  -- The two products agree because `P.map f` has the rank and lengths of `P` by definition.
  rfl

/-! ### Images under Freiman homomorphisms -/

section Freiman

variable {P : CosetProgression G} {B : Set G'} {f : G → G'}

/-- A Freiman homomorphism of order `2` on a coset progression, translated so as to map `0` to
`0`, is additive on sums that stay in the progression. -/
private theorem map_add_sub (hf : IsAddFreimanHom 2 P.carrier B f) {x y : G} (hx : x ∈ P.carrier)
    (hy : y ∈ P.carrier) (hxy : x + y ∈ P.carrier) :
    f (x + y) - f 0 = (f x - f 0) + (f y - f 0) := by
  have := hf.add_eq_add hxy P.zero_mem_carrier hx hy (add_zero _)
  rw [sub_add_sub_comm, ← this]
  abel

/-- A Freiman homomorphism of order `2` on a coset progression, translated so as to map `0` to
`0`, commutes with the multiples of a generator that lie in the progression. -/
private theorem map_zsmul_gen_sub (hf : IsAddFreimanHom 2 P.carrier B f) (i : Fin P.rank) {k : ℤ}
    (hk : |k| ≤ P.len i) : f (k • P.gen i) - f 0 = k • (f (P.gen i) - f 0) := by
  classical
  have mem {k : ℤ} (hk : |k| ≤ P.len i) : k • P.gen i ∈ P.carrier := by
    rw [carrier_eq_add]
    exact ⟨0, P.H.zero_mem, _, zsmul_mem_symmetricGAP P.gen hk, zero_add _⟩
  have nat (k : ℕ) (hk : k ≤ P.len i) : f ((k : ℤ) • P.gen i) - f 0 =
      (k : ℤ) • (f (P.gen i) - f 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := mem (k := 1) (by rw [abs_one]; omega)
      have hk1 := mem (k := (k + 1 : ℕ)) (by rw [abs_le]; omega)
      rw [one_zsmul] at h1
      push_cast [add_smul, one_smul] at hk1 ⊢
      rw [map_add_sub hf (mem (by rw [abs_le]; omega)) h1 hk1, ih (by omega)]
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact nat k (by rwa [Nat.abs_cast, Nat.cast_le] at hk)
  · rw [abs_neg] at hk
    have hkm := mem hk
    rw [Nat.abs_cast, Nat.cast_le] at hk
    have := map_add_sub hf hkm (neg_mem_carrier.2 hkm) (by simp)
    rw [add_neg_cancel, sub_self, nat k hk] at this
    rw [neg_smul, neg_smul, eq_neg_of_add_eq_zero_right this.symm]

/-- A Freiman homomorphism `f` of order `2` is affine on a coset progression: it maps
`h + ∑ i, nᵢ • vᵢ` to `f h + ∑ i, nᵢ • (f vᵢ - f 0)`. -/
theorem _root_.IsAddFreimanHom.map_add_sum_zsmul (hf : IsAddFreimanHom 2 P.carrier B f) {h : G}
    (hh : h ∈ P.H) {n : Fin P.rank → ℤ} (hn : ∀ i, |n i| ≤ (P.len i : ℤ)) :
    f (h + ∑ i, n i • P.gen i) = f h + ∑ i, n i • (f (P.gen i) - f 0) := by
  classical
  have mem (g : G) (hg : g ∈ P.H) (s : Finset (Fin P.rank)) :
      g + ∑ i ∈ s, n i • P.gen i ∈ P.carrier := by
    refine mem_carrier.2 ⟨g, hg, fun i ↦ if i ∈ s then n i else 0, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [hn i, by simp]
    · simp [ite_smul, sum_ite_mem]
  suffices ∀ s : Finset (Fin P.rank), f (h + ∑ i ∈ s, n i • P.gen i) =
      f h + ∑ i ∈ s, n i • (f (P.gen i) - f 0) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hins : h + ∑ j ∈ insert i s, n j • P.gen j =
        (h + ∑ j ∈ s, n j • P.gen j) + n i • P.gen i := by
      rw [sum_insert hi]
      abel
    have key := map_add_sub hf (mem h hh s) (by simpa using mem 0 P.H.zero_mem {i})
      (hins ▸ mem h hh (insert i s))
    rw [hins, ← sub_left_inj (a := f 0), key, map_zsmul_gen_sub hf i (hn i), ih, sum_insert hi]
    abel

variable (P) in
/-- The image of a coset progression under a Freiman homomorphism `f` of order `2`, translated by
`-f 0` so as to contain `0`. It has subgroup part `{f h - f 0 | h ∈ H}`, generators `f vᵢ - f 0`
and the lengths of the original progression. -/
@[expose, simps rank len]
def freimanMap (hf : IsAddFreimanHom 2 P.carrier B f) : CosetProgression G' where
  H := (AddMonoidHom.mk' (fun h : P.H ↦ f h - f 0) fun x y ↦ by
    rw [AddSubgroup.coe_add]
    exact map_add_sub hf (P.coe_H_subset_carrier x.property) (P.coe_H_subset_carrier y.property)
      (P.coe_H_subset_carrier (P.H.add_mem x.property y.property))).range
  finite_H := Set.finite_range _
  rank := P.rank
  gen i := f (P.gen i) - f 0
  len := P.len

/-- The generators of the image of a coset progression under a Freiman homomorphism `f` are
`f vᵢ - f 0`, where the `vᵢ` are the original generators. -/
@[simp]
theorem freimanMap_gen (hf : IsAddFreimanHom 2 P.carrier B f) :
    (P.freimanMap hf).gen = fun i ↦ f (P.gen i) - f 0 := rfl

/-- The subgroup part of the image of a coset progression under a Freiman homomorphism `f` is
`{f h - f 0 | h ∈ H}`. -/
@[simp]
theorem coe_freimanMap_H (hf : IsAddFreimanHom 2 P.carrier B f) :
    ((P.freimanMap hf).H : Set G') = (fun h ↦ f h - f 0) '' P.H := by
  ext x
  simp [freimanMap]

/-- An element lies in the subgroup part of the image of a coset progression under a Freiman
homomorphism `f` if and only if it is `f h - f 0` for some `h` in the original subgroup part. -/
@[simp]
theorem mem_freimanMap_H (hf : IsAddFreimanHom 2 P.carrier B f) {x : G'} :
    x ∈ (P.freimanMap hf).H ↔ ∃ h ∈ P.H, f h - f 0 = x := by
  simp [← SetLike.mem_coe]

/-- The image of a coset progression under a Freiman homomorphism `f` of order `2` is the translate
by `f 0` of the coset progression `P.freimanMap hf`. -/
theorem vadd_carrier_freimanMap (hf : IsAddFreimanHom 2 P.carrier B f) :
    f 0 +ᵥ (P.freimanMap hf).carrier = f '' P.carrier := by
  -- `mem_carrier` for `P.freimanMap hf`, whose rank, generators and lengths are given by its
  -- definition.
  have hmem {x : G'} : x ∈ (P.freimanMap hf).carrier ↔ ∃ h ∈ (P.freimanMap hf).H,
      ∃ n : Fin P.rank → ℤ, (∀ i, |n i| ≤ (P.len i : ℤ)) ∧
        h + ∑ i, n i • (f (P.gen i) - f 0) = x := mem_carrier
  ext x
  simp only [Set.mem_vadd_set, hmem, mem_carrier, mem_freimanMap_H, Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨h, hh, rfl⟩, n, hn, rfl⟩, rfl⟩
    refine ⟨_, ⟨h, hh, n, hn, rfl⟩, ?_⟩
    rw [hf.map_add_sum_zsmul hh hn]
    abel
  · rintro ⟨_, ⟨h, hh, n, hn, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨h, hh, rfl⟩, n, hn, rfl⟩, ?_⟩
    rw [hf.map_add_sum_zsmul hh hn]
    abel

/-- The image of a coset progression under an injective Freiman homomorphism of order `2` is proper
if and only if the progression is. -/
theorem isProper_freimanMap_iff (hf : IsAddFreimanHom 2 P.carrier B f)
    (hinj : Set.InjOn f P.carrier) : (P.freimanMap hf).IsProper ↔ P.IsProper := by
  have hH : Nat.card (P.freimanMap hf).H = Nat.card P.H :=
    card_eq_of_coe_eq_image (coe_freimanMap_H hf) fun x hx y hy hxy ↦
      hinj (P.coe_H_subset_carrier hx) (P.coe_H_subset_carrier hy) (sub_left_injective hxy)
  have hcard : (P.freimanMap hf).carrier.ncard = P.carrier.ncard := by
    rw [← Set.InjOn.ncard_image hinj, ← vadd_carrier_freimanMap hf, Set.ncard_vadd_set]
  rw [← ncard_carrier_eq_iff, ← ncard_carrier_eq_iff, hH, hcard]
  -- The two products agree because `P.freimanMap hf` has the rank and lengths of `P` by definition.
  rfl

/-- The image of a proper coset progression under a Freiman isomorphism `f` of order `2` is the
translate by `f 0` of a proper coset progression of the same rank. In particular, if `f 0 = 0`, it
is itself a proper coset progression. -/
theorem IsProper.exists_eq_vadd_carrier (hP : P.IsProper) (hf : IsAddFreimanIso 2 P.carrier B f) :
    ∃ Q : CosetProgression G', Q.IsProper ∧ Q.rank = P.rank ∧ B = f 0 +ᵥ Q.carrier :=
  ⟨P.freimanMap hf.isAddFreimanHom,
    (isProper_freimanMap_iff hf.isAddFreimanHom hf.bijOn.injOn).2 hP, rfl, by
      rw [vadd_carrier_freimanMap, hf.bijOn.image_eq]⟩

end Freiman

end CosetProgression

end TauCeti
