/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Stabilizer chains

Let a group `G` act on `α`, let `H` be a subgroup of `G` and let `b 0, b 1, …` be points of `α`.
The *stabilizer chain* of `H` along these points is the descending sequence of subgroups
`H.stabilizerChain b i`, the elements of `H` fixing each of `b 0, …, b (i - 1)`; each member is
the stabilizer of `b i` in the previous one. Its *basic orbits* are the orbits
`orbit (H.stabilizerChain b i) (b i)`, and the points `b 0, …, b (k - 1)` form a *base* when the
`k`-th member is trivial.

These are the two basic facts that make a stabilizer chain a description of `H`:

* the order formula: `Nat.card H` is the product of the first `k` basic-orbit lengths times
  `Nat.card (H.stabilizerChain b k)`, and the product of the basic-orbit lengths when the points
  form a base. Neither side needs a finiteness hypothesis: when `H` is infinite both are `0`.
* the membership criterion by sifting: if `R i` is a subset of the `i`-th member whose images of
  `b i` exhaust the `i`-th basic orbit, then `g ∈ H` exactly when one can choose successively
  `r i ∈ R i` sending `b i` to the image of `b i` under the residue
  `(r 0 * ⋯ * r (i - 1))⁻¹ * g`, with final residue in the `k`-th member. Every admissible choice
  ends in the `k`-th member when `g ∈ H`, so a single sift decides membership; over a base the
  final condition reads `g = r 0 * ⋯ * r (k - 1)`.

For a `k`-transitive action and points `b 0, …, b (k - 1)` that are distinct, the basic orbits
are as large as possible: the `i`-th one is the complement of `{b 0, …, b (i - 1)}`, of size
`Nat.card α - i`. Conversely, a subgroup whose first `k` basic orbits are these complements is
`k`-transitive, which reads multiple transitivity off a stabilizer chain.

Applied to a subgroup of `Equiv.Perm (Fin n)`, these reduce the order of a permutation group and
membership in it to computations of orbits of explicit permutations.

## Main declarations

* `Subgroup.stabilizerChain`: the stabilizer chain of a subgroup along a sequence of points.
* `Subgroup.eq_of_forall_smul_eq_of_stabilizerChain_eq_bot`: over a base, an element of the
  subgroup is determined by its values at the base points.
* `Subgroup.prod_ncard_orbit_mul_card_stabilizerChain`: the stabilizer-chain order formula.
* `Subgroup.prod_ncard_orbit_stabilizerChain_eq_card`: the order formula along a base.
* `Subgroup.ncard_orbit_stabilizerChain_eq_of_natCard_le`,
  `Subgroup.stabilizerChain_eq_bot_of_natCard_le`: lower bounds for the basic orbits whose product
  bounds the order are their lengths, and the points form a base.
* `Subgroup.mem_iff_inv_mul_mem_stabilizerChain`: any sift decides membership.
* `Subgroup.mem_iff_exists_inv_mul_mem_stabilizerChain`: the membership criterion.
* `Subgroup.mem_iff_exists_prod_eq`: the membership criterion along a base.
* `Subgroup.orbit_stabilizerChain_eq_compl`, `Subgroup.ncard_orbit_stabilizerChain`: the basic
  orbits of distinct points under a multiply transitive subgroup.
* `Subgroup.isMultiplyPretransitive_of_compl_subset_orbit_stabilizerChain`,
  `Subgroup.isMultiplyPretransitive_iff_orbit_stabilizerChain_eq_compl`: conversely, a subgroup
  whose first `k` basic orbits are as large as possible is `k`-transitive.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, §1.4, Theorem 1.4A.
* Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics 152, Cambridge
  University Press, 2003, §4.1.
-/

public section

open MulAction

namespace Subgroup

variable {G α : Type*} [Group G] [MulAction G α]

/-- The stabilizer chain of `H` along the points `b 0, b 1, …`: its `i`-th member consists of the
elements of `H` that fix each of `b 0, …, b (i - 1)`. -/
def stabilizerChain (H : Subgroup G) (b : ℕ → α) (i : ℕ) : Subgroup G :=
  H ⊓ fixingSubgroup G (b '' Set.Iio i)

variable (H : Subgroup G) (b : ℕ → α)

theorem stabilizerChain_def (i : ℕ) :
    H.stabilizerChain b i = H ⊓ fixingSubgroup G (b '' Set.Iio i) :=
  (rfl)

@[simp]
theorem mem_stabilizerChain_iff {i : ℕ} {g : G} :
    g ∈ H.stabilizerChain b i ↔ g ∈ H ∧ ∀ j < i, g • b j = b j := by
  simp [stabilizerChain_def, mem_fixingSubgroup_iff]

@[simp]
theorem stabilizerChain_zero : H.stabilizerChain b 0 = H := by
  ext g
  simp

/-- Each member of a stabilizer chain is the stabilizer of the next point in the previous
member. -/
theorem stabilizerChain_succ (i : ℕ) :
    H.stabilizerChain b (i + 1) = H.stabilizerChain b i ⊓ stabilizer G (b i) := by
  ext g
  simp only [mem_stabilizerChain_iff, mem_inf, mem_stabilizer_iff, Nat.lt_succ_iff_lt_or_eq]
  grind

theorem stabilizerChain_le (i : ℕ) : H.stabilizerChain b i ≤ H :=
  inf_le_left

/-- The orbits of a member of a stabilizer chain are the orbits of the stabilizer of the previous
base point in the previous member. -/
theorem orbit_stabilizerChain_succ (i : ℕ) (x : α) :
    orbit (H.stabilizerChain b (i + 1)) x = orbit (stabilizer (H.stabilizerChain b i) (b i)) x := by
  ext y
  rw [← orbitRel_apply, ← orbitRel_apply, ← stabilizer_subgroupOf, orbitRel_subgroupOf,
    stabilizerChain_succ, inf_comm]

/-- Each member of the stabilizer chain of a finite subgroup is finite. -/
instance [Finite H] (i : ℕ) : Finite (H.stabilizerChain b i) :=
  Finite.of_injective _ (inclusion_injective (H.stabilizerChain_le b i))

theorem stabilizerChain_antitone : Antitone (H.stabilizerChain b) := fun _ _ hij ↦
  inf_le_inf_left H <| fixingSubgroup_antitone G α <| Set.image_mono <| Set.Iio_subset_Iio hij

/-- The stabilizer chain is monotone in the subgroup. -/
theorem stabilizerChain_mono {H K : Subgroup G} (b : ℕ → α) (h : H ≤ K) (i : ℕ) :
    H.stabilizerChain b i ≤ K.stabilizerChain b i :=
  inf_le_inf_right _ h

/-- Over a base, an element of `H` is determined by its values at the base points: two elements
of `H` that agree at each of `b 0, …, b (k - 1)` are equal. -/
theorem eq_of_forall_smul_eq_of_stabilizerChain_eq_bot {k : ℕ}
    (hk : H.stabilizerChain b k = ⊥) {g h : G} (hg : g ∈ H) (hh : h ∈ H)
    (hgh : ∀ j < k, g • b j = h • b j) : g = h := by
  have hmem : h⁻¹ * g ∈ H.stabilizerChain b k :=
    (H.mem_stabilizerChain_iff b).mpr ⟨H.mul_mem (H.inv_mem hh) hg, fun j hj ↦ by
      rw [mul_smul, hgh j hj, inv_smul_smul]⟩
  rw [hk, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem.symm

/-! ### The order formula -/

/-- **Orbit–stabilizer along a stabilizer chain.** The order of the `i`-th member of the chain is
the length of the `i`-th basic orbit times the order of the next member. -/
theorem ncard_orbit_mul_card_stabilizerChain_succ (i : ℕ) :
    (orbit (H.stabilizerChain b i) (b i)).ncard * Nat.card (H.stabilizerChain b (i + 1)) =
      Nat.card (H.stabilizerChain b i) := by
  have h := relIndex_mul_card (stabilizer G (b i)) (H.stabilizerChain b i)
  rwa [relIndex, stabilizer_subgroupOf, index_stabilizer, inf_comm, ← stabilizerChain_succ] at h

/-- **The stabilizer-chain order formula.** The order of `H` is the product of the lengths of the
first `k` basic orbits times the order of the `k`-th member of the chain. No finiteness is
needed: when `H` is infinite, both sides are `0`. -/
theorem prod_ncard_orbit_mul_card_stabilizerChain (k : ℕ) :
    (∏ i ∈ Finset.range k, (orbit (H.stabilizerChain b i) (b i)).ncard) *
        Nat.card (H.stabilizerChain b k) = Nat.card H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, ncard_orbit_mul_card_stabilizerChain_succ, ih]

/-- **The order formula along a base.** If no element of `H` other than `1` fixes all of
`b 0, …, b (k - 1)`, the order of `H` is the product of the lengths of the first `k` basic
orbits. -/
theorem prod_ncard_orbit_stabilizerChain_eq_card {k : ℕ} (hk : H.stabilizerChain b k = ⊥) :
    ∏ i ∈ Finset.range k, (orbit (H.stabilizerChain b i) (b i)).ncard = Nat.card H := by
  simpa [hk] using H.prod_ncard_orbit_mul_card_stabilizerChain b k

private theorem ncard_orbit_stabilizerChain_eq_and_eq_bot [Finite H] {k : ℕ} {l : ℕ → ℕ}
    (hl : ∀ i < k, l i ≤ (orbit (H.stabilizerChain b i) (b i)).ncard)
    (h : Nat.card H ≤ ∏ i ∈ Finset.range k, l i) :
    (∀ i < k, (orbit (H.stabilizerChain b i) (b i)).ncard = l i) ∧ H.stabilizerChain b k = ⊥ := by
  have hle := Finset.prod_le_prod fun i hi ↦ hl i (Finset.mem_range.1 hi)
  have hcard : 1 ≤ Nat.card (H.stabilizerChain b k) := Nat.card_pos
  have hmul := (H.prod_ncard_orbit_mul_card_stabilizerChain b k).trans_le h
  have hprod := hle.antisymm ((Nat.le_mul_of_pos_right _ hcard).trans hmul)
  have hpos : 0 < ∏ i ∈ Finset.range k, l i := Nat.card_pos.trans_le h
  rw [← hprod] at hmul
  refine ⟨fun i hi ↦ ?_, card_eq_one.1 <| le_antisymm
    (Nat.le_of_mul_le_mul_left (hmul.trans_eq (mul_one _).symm) hpos) hcard⟩
  by_contra hne
  refine hprod.not_lt (Finset.prod_lt_prod₀ (fun j hj ↦ ?_)
    (fun j hj ↦ hl j (Finset.mem_range.1 hj)) ⟨i, Finset.mem_range.2 hi, (hl i hi).lt_of_ne' hne⟩)
  exact Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' (Finset.prod_eq_zero hj h0)

/-- **Lower bounds for the basic orbits are the lengths when their product bounds the order.** If
the `i`-th basic orbit has at least `l i` points for every `i < k`, and the order of `H` is at most
the product of these numbers, then the `i`-th basic orbit has `l i` points. The upper bound for the
order may come from another base. -/
theorem ncard_orbit_stabilizerChain_eq_of_natCard_le [Finite H] {k : ℕ} {l : ℕ → ℕ}
    (hl : ∀ i < k, l i ≤ (orbit (H.stabilizerChain b i) (b i)).ncard)
    (h : Nat.card H ≤ ∏ i ∈ Finset.range k, l i) {i : ℕ} (hi : i < k) :
    (orbit (H.stabilizerChain b i) (b i)).ncard = l i :=
  (ncard_orbit_stabilizerChain_eq_and_eq_bot H b hl h).1 i hi

/-- If the `i`-th basic orbit has at least `l i` points for every `i < k`, and the order of `H` is
at most the product of these numbers, then `b 0, …, b (k - 1)` form a base. -/
theorem stabilizerChain_eq_bot_of_natCard_le [Finite H] {k : ℕ} {l : ℕ → ℕ}
    (hl : ∀ i < k, l i ≤ (orbit (H.stabilizerChain b i) (b i)).ncard)
    (h : Nat.card H ≤ ∏ i ∈ Finset.range k, l i) : H.stabilizerChain b k = ⊥ :=
  (ncard_orbit_stabilizerChain_eq_and_eq_bot H b hl h).2

/-! ### Membership by sifting -/

variable {H b}

/-- **The sifting step.** If `r` lies in the `i`-th member of the chain and sends `b i` where `h`
does, then `r⁻¹ * h` lies in the next member exactly when `h` lies in the `i`-th member. -/
theorem inv_mul_mem_stabilizerChain_succ_iff {i : ℕ} {r h : G}
    (hr : r ∈ H.stabilizerChain b i) (hrh : r • b i = h • b i) :
    r⁻¹ * h ∈ H.stabilizerChain b (i + 1) ↔ h ∈ H.stabilizerChain b i := by
  rw [stabilizerChain_succ, mem_inf, mem_stabilizer_iff, mul_smul, ← hrh, inv_smul_smul,
    and_iff_left rfl]
  exact ⟨fun hh ↦ by simpa using mul_mem hr hh, fun hh ↦ mul_mem (inv_mem hr) hh⟩

/-- **A sift decides membership.** Let `r 0, …, r (k - 1)` be chosen successively, `r i` in the
`i`-th member of the chain and sending `b i` to the image of `b i` under the residue
`(r 0 * ⋯ * r (i - 1))⁻¹ * g`. Then `g ∈ H` exactly when the final residue
`(r 0 * ⋯ * r (k - 1))⁻¹ * g` lies in the `k`-th member. -/
theorem mem_iff_inv_mul_mem_stabilizerChain {k : ℕ} {r : ℕ → G} {g : G}
    (hr : ∀ i < k, r i ∈ H.stabilizerChain b i ∧
      r i • b i = ((List.range i).map r).prod⁻¹ • g • b i) :
    g ∈ H ↔ ((List.range k).map r).prod⁻¹ * g ∈ H.stabilizerChain b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hrk, hrkb⟩ := hr k k.lt_succ_self
    rw [ih fun i hi ↦ hr i (hi.trans k.lt_succ_self), List.prod_range_succ, mul_inv_rev, mul_assoc,
      inv_mul_mem_stabilizerChain_succ_iff hrk (by rw [hrkb, mul_smul])]

/-- If `g ∈ H` and each `R i` is a subset of the `i`-th member of the chain whose images of `b i`
exhaust the `i`-th basic orbit, then a sift of `g` through the `R i` exists. -/
private theorem exists_sift {k : ℕ} {R : ℕ → Set G}
    (hRle : ∀ i < k, R i ⊆ H.stabilizerChain b i)
    (hRorbit : ∀ i < k, orbit (H.stabilizerChain b i) (b i) ⊆ (· • b i) '' R i)
    {g : G} (hg : g ∈ H) :
    ∃ r : ℕ → G, ∀ i < k, r i ∈ R i ∧ r i • b i = ((List.range i).map r).prod⁻¹ • g • b i := by
  induction k with
  | zero => exact ⟨1, fun i hi ↦ absurd hi i.not_lt_zero⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (fun i hi ↦ hRle i (hi.trans k.lt_succ_self))
      (fun i hi ↦ hRorbit i (hi.trans k.lt_succ_self))
    -- The residue after `k` steps lies in the `k`-th member, so its image of `b k` lies in the
    -- `k`-th basic orbit and some `s ∈ R k` realizes it.
    have hres := (mem_iff_inv_mul_mem_stabilizerChain fun i hi ↦
      ⟨hRle i (hi.trans k.lt_succ_self) (hr i hi).1, (hr i hi).2⟩).1 hg
    obtain ⟨s, hs, hsb⟩ := hRorbit k k.lt_succ_self (mem_orbit (b k) ⟨_, hres⟩)
    have hprefix : ∀ i ≤ k, (List.range i).map (Function.update r k s) = (List.range i).map r :=
      fun i hi ↦ List.map_congr_left fun j hj ↦
        Function.update_of_ne (by grind) _ _
    refine ⟨Function.update r k s, fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with hi | rfl
    · rw [Function.update_of_ne hi.ne, hprefix i hi.le]
      exact hr i hi
    · rw [Function.update_self, hprefix i le_rfl, ← mul_smul]
      exact ⟨hs, hsb⟩

/-- **The membership criterion along a stabilizer chain.** Let each `R i`, `i < k`, be a subset of
the `i`-th member of the chain whose images of `b i` exhaust the `i`-th basic orbit. Then `g ∈ H`
exactly when there are `r i ∈ R i` with `r i • b i = (r 0 * ⋯ * r (i - 1))⁻¹ • g • b i` for every
`i < k` and with `(r 0 * ⋯ * r (k - 1))⁻¹ * g` in the `k`-th member. -/
theorem mem_iff_exists_inv_mul_mem_stabilizerChain {k : ℕ} {R : ℕ → Set G}
    (hRle : ∀ i < k, R i ⊆ H.stabilizerChain b i)
    (hRorbit : ∀ i < k, orbit (H.stabilizerChain b i) (b i) ⊆ (· • b i) '' R i) {g : G} :
    g ∈ H ↔ ∃ r : ℕ → G,
      (∀ i < k, r i ∈ R i ∧ r i • b i = ((List.range i).map r).prod⁻¹ • g • b i) ∧
        ((List.range k).map r).prod⁻¹ * g ∈ H.stabilizerChain b k := by
  refine ⟨fun hg ↦ ?_, fun ⟨r, hr, hres⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_sift hRle hRorbit hg
    exact ⟨r, hr, (mem_iff_inv_mul_mem_stabilizerChain fun i hi ↦
      ⟨hRle i hi (hr i hi).1, (hr i hi).2⟩).1 hg⟩
  · exact (mem_iff_inv_mul_mem_stabilizerChain fun i hi ↦
      ⟨hRle i hi (hr i hi).1, (hr i hi).2⟩).2 hres

/-- **The membership criterion along a base.** If no element of `H` other than `1` fixes all of
`b 0, …, b (k - 1)`, and each `R i`, `i < k`, is a subset of the `i`-th member of the chain whose
images of `b i` exhaust the `i`-th basic orbit, then `g ∈ H` exactly when
`g = r 0 * ⋯ * r (k - 1)` for some `r i ∈ R i` with
`r i • b i = (r 0 * ⋯ * r (i - 1))⁻¹ • g • b i` for every `i < k`. -/
theorem mem_iff_exists_prod_eq {k : ℕ} (hk : H.stabilizerChain b k = ⊥) {R : ℕ → Set G}
    (hRle : ∀ i < k, R i ⊆ H.stabilizerChain b i)
    (hRorbit : ∀ i < k, orbit (H.stabilizerChain b i) (b i) ⊆ (· • b i) '' R i) {g : G} :
    g ∈ H ↔ ∃ r : ℕ → G,
      (∀ i < k, r i ∈ R i ∧ r i • b i = ((List.range i).map r).prod⁻¹ • g • b i) ∧
        ((List.range k).map r).prod = g := by
  simp_rw [mem_iff_exists_inv_mul_mem_stabilizerChain hRle hRorbit, hk, mem_bot, inv_mul_eq_one]

/-! ### Basic orbits of a multiply transitive subgroup -/

/-- For a `k`-transitive subgroup `H` and points `b 0, …, b (k - 1)` that are distinct, the
`i`-th basic orbit, for `i < k`, is the complement of the set of earlier points. -/
theorem orbit_stabilizerChain_eq_compl {k : ℕ} [IsMultiplyPretransitive H α k]
    (hb : Set.InjOn b (Set.Iio k)) {i : ℕ} (hi : i < k) :
    orbit (H.stabilizerChain b i) (b i) = (b '' Set.Iio i)ᶜ := by
  set s := b '' Set.Iio i with hs
  have hbi : b i ∉ s := fun ⟨j, hj, hji⟩ ↦
    (Set.mem_Iio.mp hj).ne (hb ((Set.mem_Iio.mp hj).trans hi) hi hji)
  ext y
  constructor
  · intro hy ⟨j, hj, hjy⟩
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hy
    have hgj : (g : G) • b j = b j := ((mem_stabilizerChain_iff H b).mp g.property).2 j hj
    rw [Subgroup.smul_def] at hjy
    exact hbi ⟨j, hj, smul_left_cancel _ (hgj.trans hjy)⟩
  · intro hy
    have hsk : s.ncard + 1 ≤ k := by
      rw [hs, (hb.mono (Set.Iio_subset_Iio hi.le)).ncard_image,
        Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]
      exact hi
    have hkα : (k : ℕ∞) ≤ ENat.card α := by
      simpa using ENat.card_le_card_of_injective (f := fun j : Fin k ↦ b j)
        fun j j' h ↦ Fin.ext (hb j.isLt j'.isLt h)
    have : IsPretransitive (fixingSubgroup H s) (SubMulAction.ofFixingSubgroup H s) :=
      is_one_pretransitive_iff.mp
        (SubMulAction.ofFixingSubgroup.isMultiplyPretransitive' s hsk hkα)
    obtain ⟨g, hg⟩ := exists_smul_eq (fixingSubgroup H s)
      (⟨b i, hbi⟩ : SubMulAction.ofFixingSubgroup H s) ⟨y, hy⟩
    have hgi : ((g : H) : G) ∈ H.stabilizerChain b i :=
      (mem_stabilizerChain_iff H b).mpr ⟨(g : H).property, fun j hj ↦
        (mem_fixingSubgroup_iff H).mp g.property (b j) ⟨j, hj, rfl⟩⟩
    -- unfold the actions of `fixingSubgroup H s` on `SubMulAction.ofFixingSubgroup H s` and of
    -- `H` on `α` to see that `g` sends `b i` to `y` in `α`
    have hgy : ((g : H) : G) • b i = y := by
      have h := congrArg Subtype.val hg
      rwa [SubMulAction.val_smul_of_tower, Subgroup.smul_def, Subgroup.smul_def] at h
    exact mem_orbit_iff.mpr ⟨⟨_, hgi⟩, by rw [Subgroup.smul_def]; exact hgy⟩

/-- For a `k`-transitive subgroup `H` and points `b 0, …, b (k - 1)` that are distinct, the
`i`-th basic orbit, for `i < k`, has `Nat.card α - i` points, so the first `k` basic orbits have
lengths `n, n - 1, …, n - k + 1` where `n = Nat.card α`. -/
theorem ncard_orbit_stabilizerChain {k : ℕ} [IsMultiplyPretransitive H α k]
    (hb : Set.InjOn b (Set.Iio k)) {i : ℕ} (hi : i < k) :
    (orbit (H.stabilizerChain b i) (b i)).ncard = Nat.card α - i := by
  rw [orbit_stabilizerChain_eq_compl hb hi, Set.ncard_compl _ (Set.toFinite _),
    (hb.mono (Set.Iio_subset_Iio hi.le)).ncard_image, Set.ncard_eq_toFinset_card',
    Set.toFinset_Iio, Nat.card_Iio]

/-! ### Multiple transitivity from the basic orbits -/

/-- If, for each `i < k`, the `i`-th basic orbit of `H` contains every point other than
`b 0, …, b (i - 1)`, then any `k` distinct points `x 0, …, x (k - 1)` are the images of
`b 0, …, b (k - 1)` under a single element of `H`. -/
theorem exists_mem_forall_smul_eq_of_compl_subset_orbit_stabilizerChain {k : ℕ}
    (h : ∀ i < k, (b '' Set.Iio i)ᶜ ⊆ orbit (H.stabilizerChain b i) (b i))
    {x : Fin k → α} (hx : Function.Injective x) :
    ∃ g ∈ H, ∀ i : Fin k, g • b i = x i := by
  induction k with
  | zero => exact ⟨1, H.one_mem, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨g, hg, hgx⟩ := ih (fun i hi ↦ h i (hi.trans k.lt_succ_self))
      (hx.comp (Fin.castSucc_injective k))
    -- Pulled back by `g`, the last point avoids the earlier base points.
    have hy : g⁻¹ • x (Fin.last k) ∈ (b '' Set.Iio k)ᶜ := by
      rintro ⟨j, hj, hjk⟩
      have hjx : x (Fin.castSucc ⟨j, hj⟩) = x (Fin.last k) := by
        rw [← Function.comp_apply (f := x), ← hgx ⟨j, hj⟩, hjk, smul_inv_smul]
      exact (Fin.castSucc_lt_last _).ne (hx hjx)
    obtain ⟨⟨r, hr⟩, hrk⟩ := mem_orbit_iff.mp (h k k.lt_succ_self hy)
    obtain ⟨hrH, hrfix⟩ := (mem_stabilizerChain_iff H b).mp hr
    rw [Subgroup.mk_smul] at hrk
    refine ⟨g * r, H.mul_mem hg hrH, fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, mul_smul, hrk, smul_inv_smul]
    | cast i => rw [Fin.val_castSucc, mul_smul, hrfix i i.isLt, hgx i, Function.comp_apply]

/-- **A subgroup whose first `k` basic orbits are as large as possible is `k`-transitive**: if,
for each `i < k`, the `i`-th basic orbit of `H` contains every point other than
`b 0, …, b (i - 1)`, then `H` acts `k`-transitively. This is the converse of
`Subgroup.orbit_stabilizerChain_eq_compl`. -/
theorem isMultiplyPretransitive_of_compl_subset_orbit_stabilizerChain {k : ℕ}
    (h : ∀ i < k, (b '' Set.Iio i)ᶜ ⊆ orbit (H.stabilizerChain b i) (b i)) :
    IsMultiplyPretransitive H α k := by
  rw [isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨g, hg, hgx⟩ :=
    exists_mem_forall_smul_eq_of_compl_subset_orbit_stabilizerChain h x.injective
  obtain ⟨g', hg', hgy⟩ :=
    exists_mem_forall_smul_eq_of_compl_subset_orbit_stabilizerChain h y.injective
  refine ⟨⟨g' * g⁻¹, H.mul_mem hg' (H.inv_mem hg)⟩, ?_⟩
  ext i
  rw [smul_apply, Subgroup.mk_smul, ← hgx i, mul_smul, inv_smul_smul, hgy i]

/-- **Multiple transitivity in terms of the basic orbits**: for points `b 0, …, b (k - 1)` that
are distinct, `H` acts `k`-transitively exactly when, for each `i < k`, its `i`-th basic orbit is
the complement of `{b 0, …, b (i - 1)}`. -/
theorem isMultiplyPretransitive_iff_orbit_stabilizerChain_eq_compl {k : ℕ}
    (hb : Set.InjOn b (Set.Iio k)) :
    IsMultiplyPretransitive H α k ↔
      ∀ i < k, orbit (H.stabilizerChain b i) (b i) = (b '' Set.Iio i)ᶜ :=
  ⟨fun _ _ hi ↦ H.orbit_stabilizerChain_eq_compl hb hi, fun h ↦
    isMultiplyPretransitive_of_compl_subset_orbit_stabilizerChain fun i hi ↦ (h i hi).ge⟩

end Subgroup
