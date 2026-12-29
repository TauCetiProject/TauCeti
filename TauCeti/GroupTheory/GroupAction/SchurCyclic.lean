/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.GroupAction.ZModTranslation
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Schur's theorem on primitive groups containing a full cycle

A primitive group of permutations of a finite set that contains a cycle on all points is doubly
transitive, unless the number of points is prime (Schur, 1933). For a prime `p ≥ 5` the dihedral
group on `p` points is a counterexample; in prime degree Burnside's theorem applies
(`TauCeti.exists_affine_of_not_isMultiplyPretransitive`).

Numbering the points along the cycle, let a group `G` act primitively on `ℤ/n` so that some `c ∈ G`
acts as the translation `x ↦ x + 1`. Let `G₀` be the stabilizer of `0`. By
`TauCeti.ZModAction.closure_eq_top`, a `G₀`-invariant set with a nonzero element generates `ℤ/n`.

1. In the group algebra `𝔽_p[ℤ/n]`, products of `G₀`-invariant elements are `G₀`-invariant, and
   `(∑_{t ∈ T} t) ^ p = ∑_{t ∈ T} p t`. Hence for a `G₀`-invariant set `T` the number of `t ∈ T`
   with `p t = z` is, modulo `p`, a `G₀`-invariant function of `z`. For `p ∣ n` it vanishes at
   every `z ≠ 0`, because the points where it does not vanish are multiples of `p`.
2. Let `p` be a prime factor of `n`, `K` the kernel of multiplication by `p`, which has `p`
   elements, and `X` the `G₀`-orbit of some `m ≠ 0` in `K`. By step 1, `X \ K` is a union of
   cosets of `K`, and it is not empty because `K ≠ ℤ/n`.
3. The number of `u ∈ X` with `u - g ∉ X` is the same for all `g ∈ X`. For `g ∈ X \ K` it is at
   least `|K \ X|`; for `g ∈ X ∩ K` the map `u ↦ u - g` embeds these `u` into `K \ X`. So it is
   onto, which makes `K \ X` a subgroup of `K` without `m`, that is `{0}`. Hence the number is
   `1`: `u - g ∈ X` for all `u ≠ g` in `X`. Therefore `X ∪ {0}` is a subgroup, and it is `ℤ/n`.

## Main results

* `TauCeti.ZModAction.natCast_card_filter_nsmul_eq_smul`: Schur's congruence of step 1.
* `TauCeti.ZModAction.isMultiplyPretransitive_two_of_not_prime`: Schur's theorem for an action on
  `ℤ/n` containing the translation by `1`.
* `TauCeti.isMultiplyPretransitive_two_of_isCycle`: a primitive group of permutations of a finite
  set with a non-prime number of points that contains a cycle is doubly transitive.

## References

* I. Schur, *Zur Theorie der einfach transitiven Permutationsgruppen*, S.-B. Preuss. Akad. Wiss.,
  Phys.-Math. Kl. (1933), 598–623.
* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 25.3.
* S. Evdokimov and I. Ponomarenko, *A new look at the Burnside–Schur theorem*, Bull. London Math.
  Soc. 37 (2005), 535–546, Lemma 2.1 and Theorem 3.1.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press, 2000,
  Appendix C, Theorem 4, p. 496.

Steps 1 and 2 are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/Composition/SchurCyclic.lean`; the counting argument of step 3 is a shorter form of the
one there.
-/

public section

open Finset MulAction

namespace TauCeti

namespace ZModAction

variable {n : ℕ} {G : Type*} [Group G] [MulAction G (ZMod n)] {c : G}

section GroupAlgebra

open AddMonoidAlgebra

variable {R : Type*} [CommSemiring R]

/-- Products of `G₀`-invariant elements of the group algebra are `G₀`-invariant. -/
private theorem coeff_mul_smul (hc : ∀ x : ZMod n, c • x = x + 1)
    {F₁ F₂ : AddMonoidAlgebra R (ZMod n)}
    (h₁ : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F₁.coeff (h • z) = F₁.coeff z)
    (h₂ : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F₂.coeff (h • z) = F₂.coeff z) :
    ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, (F₁ * F₂).coeff (h • z) = (F₁ * F₂).coeff z := by
  intro h hh z
  rw [coeff_mul_apply_left, coeff_mul_apply_left, Finsupp.sum, Finsupp.sum]
  symm
  refine Finset.sum_equiv (MulAction.toPerm h) (fun b ↦ ?_) fun b _ ↦ ?_
  · rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, MulAction.toPerm_apply, h₁ h hh]
  · obtain ⟨k, hk, e⟩ := exists_mem_stabilizer_smul_sub_eq hc h b z
    rw [MulAction.toPerm_apply, h₁ h hh, neg_add_eq_sub, neg_add_eq_sub, ← e, h₂ k hk]

/-- Powers of `G₀`-invariant elements of the group algebra are `G₀`-invariant. -/
private theorem coeff_pow_smul (hc : ∀ x : ZMod n, c • x = x + 1)
    {F : AddMonoidAlgebra R (ZMod n)}
    (hF : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, F.coeff (h • z) = F.coeff z) (k : ℕ) :
    ∀ h ∈ stabilizer G (0 : ZMod n), ∀ z, (F ^ k).coeff (h • z) = (F ^ k).coeff z := by
  induction k with
  | zero =>
    intro h hh z
    have hz : h • z = 0 ↔ z = 0 := by
      rw [← smul_left_cancel_iff h (x := z), mem_stabilizer_iff.1 hh]
    simp only [pow_zero, one_def, coeff_single, Finsupp.single_apply, hz]
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_smul hc ih hF

/-- The coefficient of `∑ t ∈ T, f t` at `z` is the number of `t ∈ T` with `f t = z`. -/
private theorem coeff_sum_single_one (T : Finset (ZMod n)) (f : ZMod n → ZMod n) (z : ZMod n) :
    (∑ t ∈ T, single (f t) (1 : R)).coeff z = #{t ∈ T | f t = z} := by
  simp only [coeff_sum, sum_apply, coeff_single, Finsupp.single_apply, eq_comm (a := z),
    Finset.sum_boole]

/-- **Schur's congruence.** Let `c` act on `ℤ/n` as the translation by `1`, let `T` be a set that is
invariant under the stabilizer of `0`, and let `p` be a prime. Then the number of `t ∈ T` with
`p • t = z` is, modulo `p`, constant on the orbits of the stabilizer of `0`. -/
theorem natCast_card_filter_nsmul_eq_smul (hc : ∀ x : ZMod n, c • x = x + 1) (p : ℕ)
    [Fact p.Prime] {T : Finset (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
    (#{t ∈ T | p • t = h • z} : ZMod p) = #{t ∈ T | p • t = z} := by
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod n)) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (ZMod p) _) p
  have hpow : (∑ t ∈ T, single t (1 : ZMod p)) ^ p = ∑ t ∈ T, single (p • t) 1 := by
    simp only [sum_pow_char, single_pow, one_pow]
  have hinv (h : G) (hh : h ∈ stabilizer G (0 : ZMod n)) (z : ZMod n) :
      (∑ t ∈ T, single t (1 : ZMod p)).coeff (h • z) =
        (∑ t ∈ T, single t (1 : ZMod p)).coeff z := by
    have hz : h • z ∈ T ↔ z ∈ T :=
      ⟨fun hz ↦ by simpa only [inv_smul_smul] using hT h⁻¹ (inv_mem hh) _ hz, hT h hh z⟩
    have hcoeff := coeff_sum_single_one (R := ZMod p) T id
    simp only [id_eq] at hcoeff
    simp only [hcoeff, filter_eq', hz, apply_ite card, card_singleton]
  rw [← coeff_sum_single_one, ← coeff_sum_single_one, ← hpow]
  exact coeff_pow_smul hc hinv p h hh z

end GroupAlgebra

/-- For a divisor `p ≠ 1` of `n`, the points `w` for which the number of `t ∈ T` with `p • t = w` is
not divisible by `p` are multiples of `p`, so they do not generate `ℤ/n`. -/
private theorem closure_setOf_card_filter_nsmul_ne_zero_ne_top {p : ℕ} (hp : p ≠ 1) (hpn : p ∣ n)
    (T : Finset (ZMod n)) :
    AddSubgroup.closure {w : ZMod n | (#{t ∈ T | p • t = w} : ZMod p) ≠ 0} ≠ ⊤ := by
  intro htop
  have hle : AddSubgroup.closure {w : ZMod n | (#{t ∈ T | p • t = w} : ZMod p) ≠ 0} ≤
      (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.ker := by
    rw [AddSubgroup.closure_le]
    intro w hw
    obtain ⟨t, ht⟩ : {t ∈ T | p • t = w}.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h
      exact hw (by rw [h, card_empty, Nat.cast_zero])
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, ← (mem_filter.1 ht).2, map_nsmul,
      nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have h1 : ZMod.castHom hpn (ZMod p) 1 = 0 := hle (htop ▸ AddSubgroup.mem_top 1)
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 hp
  exact one_ne_zero ((map_one _).symm.trans h1)

private theorem eq_zero_of_nsmul_eq_zero {p : ℕ} (hp : p ≠ 0) {x : ZMod 0} (hx : p • x = 0) :
    x = 0 :=
  (smul_eq_zero.1 hx).resolve_left hp

/-- Let `K` be the kernel of multiplication by `p` on `ℤ/n`. If the number of points of `X` in a
coset `z + K` with `z ∈ X` is divisible by `p`, then the coset is contained in `X`. -/
private theorem add_mem_of_dvd_card_filter_nsmul_eq {p : ℕ} {X : Finset (ZMod n)}
    {z q : ZMod n} (hdvd : p ∣ #{t ∈ X | p • t = p • z}) (hz : z ∈ X) (hq : p • q = 0) :
    z + q ∈ X := by
  have hpos : 0 < #{t ∈ X | p • t = p • z} := card_pos.2 ⟨z, mem_filter.2 ⟨hz, rfl⟩⟩
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hdvd hpos
  rcases eq_zero_or_neZero n with rfl | _
  · rwa [eq_zero_of_nsmul_eq_zero hp.ne' hq, add_zero]
  have hsub : ({t ∈ X | p • t = p • z} : Finset _) ⊆
      ({x | p • x = 0} : Finset (ZMod n)).map (addLeftEmbedding z) := fun t ht ↦
    mem_map.2 ⟨t - z, mem_filter.2 ⟨mem_univ _, by rw [smul_sub, (mem_filter.1 ht).2, sub_self]⟩,
      add_sub_cancel z t⟩
  have hcard : #(({x | p • x = 0} : Finset (ZMod n)).map (addLeftEmbedding z)) ≤
      #{t ∈ X | p • t = p • z} := by
    rw [card_map]
    exact (IsAddCyclic.card_nsmul_eq_zero_le hp).trans (Nat.le_of_dvd hpos hdvd)
  have hmem : z + q ∈ ({x | p • x = 0} : Finset (ZMod n)).map (addLeftEmbedding z) :=
    mem_map.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
  exact (mem_filter.1 (eq_of_subset_of_card_le hsub hcard ▸ hmem)).1

/-- For a `G₀`-invariant set `X`, the number of `u ∈ X` with `u - g ∉ X` is constant on the
`G₀`-orbits of `g`. -/
private theorem card_filter_sub_smul_notMem (hc : ∀ x : ZMod n, c • x = x + 1)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {h : G}
    (hh : h ∈ stabilizer G (0 : ZMod n)) (g : ZMod n) :
    #{u ∈ X | u - h • g ∉ X} = #{u ∈ X | u - g ∉ X} := by
  have hmem (k : G) {x y : ZMod n} (hxy : x - y ∈ X) :
      k • x - k • y ∈ X := smul_sub_smul_mem (T := X) hc hX k hxy
  refine card_nbij' (h⁻¹ • ·) (h • ·) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    (fun u _ ↦ smul_inv_smul h u) (fun u _ ↦ inv_smul_smul h u) <;>
    simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
  · exact ⟨hX _ (inv_mem hh) u hu.1, fun H ↦ hu.2 (by simpa only [smul_inv_smul] using hmem h H)⟩
  · exact ⟨hX h hh u hu.1, fun H ↦
      hu.2 (by simpa only [inv_smul_smul] using hmem h⁻¹ H)⟩

/-- In a cyclic group, if a subgroup-like subset `W` of the kernel of multiplication by a prime `p`
misses an element `m` of that kernel, then `W` has no nonzero element. -/
private theorem eq_zero_of_sub_mem {p : ℕ} [hp : Fact p.Prime] {W : Set (ZMod n)}
    {m w : ZMod n}
    (hWp : ∀ x ∈ W, p • x = 0) (hW : ∀ a ∈ W, ∀ b ∈ W, a - b ∈ W) (hm : p • m = 0) (hmW : m ∉ W)
    (hw : w ∈ W) : w = 0 := by
  by_contra hw₀
  have hm₀ : m ≠ 0 := fun h ↦ hmW (h ▸ sub_self w ▸ hW w hw w hw)
  have hcard : Nat.card (AddSubgroup.zmultiples m) = p := by
    rw [Nat.card_zmultiples, addOrderOf_eq_prime hm hm₀]
  have : Finite (AddSubgroup.zmultiples m) :=
    Nat.finite_of_card_ne_zero (hcard ▸ hp.out.ne_zero)
  have hmw : AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples w := by
    rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, hcard, Nat.card_zmultiples,
      addOrderOf_eq_prime (hWp w hw) hw₀]
  have hle : AddSubgroup.zmultiples w ≤
      AddSubgroup.ofSub W ⟨w, hw⟩ (by simpa only [← sub_eq_add_neg] using hW) :=
    AddSubgroup.zmultiples_le.2 hw
  exact hmW (hle (hmw (AddSubgroup.mem_zmultiples m)))

/-- In a primitive action, for a divisor `p ≠ n` of `n`, a `G₀`-invariant set with a nonzero
element is not contained in the kernel of multiplication by `p`. -/
private theorem exists_mem_nsmul_ne_zero [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) {p : ℕ} (hpn : p ∣ n) (hne : p ≠ n)
    {X : Finset (ZMod n)} (hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X) {m : ZMod n}
    (hmX : m ∈ X) (hm₀ : m ≠ 0) : ∃ z ∈ X, p • z ≠ 0 := by
  by_contra! hall
  have hle := (AddSubgroup.closure_le (nsmulAddMonoidHom p : ZMod n →+ ZMod n).ker).2 hall
  rw [closure_eq_top hc (T := X) hX hmX hm₀] at hle
  have h1 : p • (1 : ZMod n) = 0 := hle (AddSubgroup.mem_top 1)
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h1
  exact hne (hpn.antisymm h1)

/-- The combinatorial core of Schur's theorem. Let `K` be the kernel of multiplication by a prime
`p` on `ℤ/n`, let `X` be a set such that `X \ K` is a nonempty union of cosets of `K`, and let `m ∈
K`. If the number of `u ∈ X` with `u - g ∉ X` is the same for all `g ∈ X` and for `g = m`, then `u -
g ∈ X` for all `u ≠ g` in `X`. -/
private theorem sub_mem_of_mem_of_ne {p : ℕ} [hp : Fact p.Prime] {X : Finset (ZMod n)}
    (hcoset : ∀ z ∈ X, p • z ≠ 0 → ∀ q, p • q = 0 → z + q ∈ X) {m : ZMod n}
    (hD : ∀ g ∈ X, #{u ∈ X | u - g ∉ X} = #{u ∈ X | u - m ∉ X}) (hm : p • m = 0) {z : ZMod n}
    (hz : z ∈ X) (hpz : p • z ≠ 0) {u g : ZMod n} (hu : u ∈ X) (hg : g ∈ X) (hug : u ≠ g) :
    u - g ∈ X := by
  by_contra hug'
  have hpos : #{u ∈ X | u - m ∉ X} ≠ 0 := hD g hg ▸ card_ne_zero_of_mem (mem_filter.2 ⟨hu, hug'⟩)
  have hzero : #{u ∈ X | u - 0 ∉ X} = 0 := by simp
  have h₀ : 0 ∉ X := fun h ↦ hpos (hD 0 h ▸ hzero)
  rcases eq_zero_or_neZero n with rfl | _
  · exact hpos (eq_zero_of_nsmul_eq_zero hp.out.ne_zero hm ▸ hzero)
  -- if `u ∈ X` and `u - g ∉ X` for some `g ∈ K`, then `u ∈ K`
  have hker {u g : ZMod n} (hu : u ∈ X) (hgp : p • g = 0) (hug : u - g ∉ X) : p • u = 0 := by
    by_contra hpu
    exact hug (sub_eq_add_neg u g ▸ hcoset u hu hpu _ (by rw [smul_neg, hgp, neg_zero]))
  let W : Finset (ZMod n) := {w | p • w = 0 ∧ w ∉ X}
  have hWmem {w : ZMod n} : w ∈ W ↔ p • w = 0 ∧ w ∉ X := by simp [W]
  -- translation by `z` embeds `K \ X` into the points `u ∈ X` with `u - z ∉ X`
  have hWz : #W ≤ #{u ∈ X | u - z ∉ X} :=
    card_le_card_of_injOn (z + ·) (fun w hw ↦ by
      have hw := hWmem.1 hw
      simpa [hw.2] using hcoset z hz hpz w hw.1) (add_right_injective z).injOn
  rw [hD z hz] at hWz
  -- hence `w + g ∈ X` for `w ∈ K \ X` and these `g ∈ K`, since `u ↦ u - g` is onto `K \ X`
  have hadd {g w : ZMod n} (hg : #W ≤ #{u ∈ X | u - g ∉ X}) (hgp : p • g = 0) (hw : w ∈ W) :
      w + g ∈ X := by
    have hmaps : Set.MapsTo (· - g) ({u ∈ X | u - g ∉ X} : Finset _) (W : Set (ZMod n)) :=
      fun u hu ↦ by
        have hu := mem_filter.1 hu
        exact hWmem.2 ⟨by rw [smul_sub, hker hu.1 hgp hu.2, hgp, sub_zero], hu.2⟩
    obtain ⟨u, hu, rfl⟩ := surjOn_of_injOn_of_card_le (· - g) hmaps sub_left_injective.injOn hg hw
    simpa using (mem_filter.1 hu).1
  have hmX : m ∈ X := by simpa using hadd hWz hm (hWmem.2 ⟨smul_zero p, h₀⟩)
  -- so `K \ X` is closed under subtraction, and it is `{0}`
  have hW₀ {w : ZMod n} (hw : w ∈ W) : w = 0 := by
    refine eq_zero_of_sub_mem (W := W) (m := m) (fun x hx ↦ (hWmem.1 hx).1) (fun a ha b hb ↦ ?_)
      hm (fun h ↦ (hWmem.1 h).2 hmX) hw
    have hab : p • (a - b) = 0 := by rw [smul_sub, (hWmem.1 ha).1, (hWmem.1 hb).1, sub_zero]
    exact hWmem.2 ⟨hab, fun h ↦ (hWmem.1 ha).2 (by simpa using hadd (hD _ h ▸ hWz) hab hb)⟩
  -- therefore `m` is the only `u ∈ X` with `u - m ∉ X`, so `g` is the only `u ∈ X` with `u - g ∉ X`
  have hone : #{u ∈ X | u - g ∉ X} ≤ 1 := by
    rw [hD g hg, ← card_singleton m]
    refine card_le_card fun u hu ↦ mem_singleton.2 (sub_eq_zero.1 (hW₀ (hWmem.2 ?_)))
    have hu := mem_filter.1 hu
    exact ⟨by rw [smul_sub, hker hu.1 hm hu.2, hm, sub_zero], hu.2⟩
  exact hug (card_le_one.1 hone u (mem_filter.2 ⟨hu, hug'⟩) g
    (mem_filter.2 ⟨hg, by rwa [sub_self]⟩))

/-- If `u - g ∈ X` for all `u ≠ g` in `X`, and `X` has two elements and generates `ℤ/n`, then `X`
contains every nonzero element. -/
private theorem mem_of_closure_eq_top {X : Finset (ZMod n)}
    (hsub : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a - b ∈ X) (hX : (X : Set (ZMod n)).Nontrivial)
    (htop : AddSubgroup.closure (X : Set (ZMod n)) = ⊤) {x : ZMod n} (hx : x ≠ 0) : x ∈ X := by
  have hneg {b : ZMod n} (hb : b ∈ X) : -b ∈ X := by
    rcases eq_or_ne b 0 with rfl | hb₀
    · rwa [neg_zero]
    obtain ⟨u, hu, hub⟩ := hX.exists_ne b
    simpa only [sub_sub_cancel_left] using
      hsub _ (hsub u hu b hb hub) u hu (by simpa using hb₀)
  -- `X ∪ {0}` is a subgroup
  let V : AddSubgroup (ZMod n) := AddSubgroup.ofSub (insert 0 (X : Set (ZMod n)))
    ⟨0, Set.mem_insert _ _⟩ fun a ha b hb ↦ by
      rw [← sub_eq_add_neg]
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl (sub_zero 0)
      · exact Or.inr (by simpa only [zero_sub, mem_coe] using hneg hb)
      · exact Or.inr (by rwa [sub_zero])
      · exact (eq_or_ne a b).imp sub_eq_zero.2 (hsub a ha b hb)
  have hV : AddSubgroup.closure (X : Set (ZMod n)) ≤ V :=
    (AddSubgroup.closure_le V).2 fun _ ↦ Or.inr
  exact (hV (htop ▸ AddSubgroup.mem_top x)).resolve_left hx

/-- **Schur's theorem** for an action on `ℤ/n`, `n ≠ 0`: if a group acts primitively, some element
acts as the translation `x ↦ x + 1`, and `n` is not prime, then the action is doubly transitive.
For `n = 1` the conclusion is vacuous. -/
theorem isMultiplyPretransitive_two_of_not_prime [NeZero n] [IsPreprimitive G (ZMod n)]
    (hc : ∀ x : ZMod n, c • x = x + 1) (hn : ¬ n.Prime) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  classical
  by_cases hn₁ : n = 1
  · subst hn₁
    exact is_two_pretransitive_iff.2 fun h ↦ absurd (Subsingleton.elim _ _) h
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn₁
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := exists_prime_addOrderOf_dvd_card (G := ZMod n) p (by rwa [ZMod.card])
  have hpm : p • m = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hm.dvd
  have hm₀ : m ≠ 0 := fun h ↦ hp.one_lt.ne' (by rw [← hm, h, addOrderOf_zero])
  -- `X` is the orbit of `m` under the stabilizer of `0`
  let X : Finset (ZMod n) := {x | ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x}
  have hXmem {x : ZMod n} : x ∈ X ↔ ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x := by simp [X]
  have hX : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ X, h • x ∈ X := fun h hh x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := hXmem.1 hx
    exact hXmem.2 ⟨h * k, mul_mem hh hk, mul_smul h k m⟩
  have hmX : m ∈ X := hXmem.2 ⟨1, one_mem _, one_smul G m⟩
  obtain ⟨z, hz, hpz⟩ := exists_mem_nsmul_ne_zero hc hpn (fun h ↦ hn (h ▸ hp)) hX hmX hm₀
  have hcoset (z : ZMod n) (hz : z ∈ X) (hpz : p • z ≠ 0) (q : ZMod n) (hq : p • q = 0) :
      z + q ∈ X := by
    refine add_mem_of_dvd_card_filter_nsmul_eq (not_not.1 fun hne ↦ ?_) hz hq
    rw [← ZMod.natCast_eq_zero_iff] at hne
    refine closure_setOf_card_filter_nsmul_ne_zero_ne_top hp.ne_one hpn X
      (closure_eq_top hc (fun h hh x hx ↦ ?_) hne hpz)
    rwa [Set.mem_ofPred_eq, natCast_card_filter_nsmul_eq_smul hc p hX hh]
  have hD (g : ZMod n) (hg : g ∈ X) : #{u ∈ X | u - g ∉ X} = #{u ∈ X | u - m ∉ X} := by
    obtain ⟨h, hh, rfl⟩ := hXmem.1 hg
    exact card_filter_sub_smul_notMem hc hX hh m
  exact isMultiplyPretransitive_two_of_forall hc (m := m) fun x hx ↦ hXmem.1 <|
    mem_of_closure_eq_top
      (fun a ha b hb hab ↦ sub_mem_of_mem_of_ne hcoset hD hpm hz hpz ha hb hab)
      ⟨m, hmX, z, hz, fun h ↦ hpz (h ▸ hpm)⟩ (closure_eq_top hc (T := X) hX hmX hm₀) hx

end ZModAction

variable {α : Type*} [Finite α]

/-- **Schur's theorem on primitive groups containing a cycle.** If the number of points of a finite
set is not prime, a primitive group of permutations of the set that contains a cycle on all points
is doubly transitive. For a cycle that fixes a point the conclusion holds as well, and it is due to
Jordan. -/
theorem isMultiplyPretransitive_two_of_isCycle (G : Subgroup (Equiv.Perm α)) [IsPreprimitive G α]
    {σ : Equiv.Perm α} (hσ : σ ∈ G) (hcyc : σ.IsCycle) (hn : ¬ (Nat.card α).Prime) :
    IsMultiplyPretransitive G α 2 := by
  classical
  have := Fintype.ofFinite α
  by_cases hsupp : σ.supportFinset.card = Fintype.card α
  · rw [Nat.card_eq_fintype_card] at hn
    have : NeZero (Fintype.card α) := ⟨fun h ↦ hcyc.ne_one <| by
      have := Fintype.card_eq_zero_iff.1 h
      exact Subsingleton.elim _ _⟩
    -- number the points along the cycle and transport the action to `ℤ/n`
    obtain ⟨e, hσe⟩ := hcyc.exists_equiv_zmod hsupp
    let _ : MulAction G (ZMod (Fintype.card α)) := e.mulAction G
    have he (g : G) (k : ZMod (Fintype.card α)) : e (g • k) = g • e k := by
      rw [Equiv.smul_def, Equiv.apply_symm_apply]
    let f : ZMod (Fintype.card α) →ₑ[@id G] α := ⟨e, he⟩
    have : IsPreprimitive G (ZMod (Fintype.card α)) :=
      (isPreprimitive_congr (f := f) Function.surjective_id e.bijective).2 inferInstance
    refine (IsPretransitive.of_embedding_congr (f := f) Function.surjective_id e.bijective).1
      (ZModAction.isMultiplyPretransitive_two_of_not_prime (c := ⟨σ, hσ⟩) (fun k ↦ ?_) hn)
    apply e.injective
    rw [he, Subgroup.mk_smul, Equiv.Perm.smul_def, hσe]
  · -- Jordan's theorem for the complement of the support
    have hlt : σ.supportFinset.card < Fintype.card α := (card_le_univ _).lt_of_ne hsupp
    have h2 := hcyc.two_le_card_supportFinset
    have hcard : ((σ.supportFinset : Set α)ᶜ).ncard =
        Fintype.card α - σ.supportFinset.card - 1 + 1 := by
      rw [Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
      omega
    exact IsPreprimitive.is_two_pretransitive inferInstance hcard
      (by rw [Nat.card_eq_fintype_card]; omega) (Equiv.Perm.isPretransitive_of_isCycle_mem hcyc hσ)

end TauCeti
