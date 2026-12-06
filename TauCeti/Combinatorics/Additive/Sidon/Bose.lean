/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Combinatorics.Additive.Sidon.Basic
import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Bose's Sidon sets

Let `k` be a field of size `q` and let `θ` have order `q² - 1` in a field extension of `k`.
The exponents of the `q` elements `θ + c` for `c ∈ k` give `q` residues modulo `q² - 1`. They form
a Sidon set, and every residue whose representative is not divisible by `q + 1` is the difference
of exactly one ordered pair of them. The key is that products of two elements `θ + c` are values
of monic polynomials of degree two, while `θ` does not lie in `k`.

* `TauCeti.boseSet` is the set of residues obtained from `θ`.
* `TauCeti.card_boseSet` and `TauCeti.isSidon_boseSet` give its cardinality and Sidon property.
* `TauCeti.not_dvd_val_sub_of_mem_boseSet`: differences of distinct elements avoid the multiples
  of `q + 1`.
* `TauCeti.existsUnique_sub_mem_boseSet` gives the unique differences.
* `TauCeti.boseSet_spec` combines these properties.

## References

* R. C. Bose, *An affine analogue of Singer's theorem*, J. Indian Math. Soc. (N.S.) 6 (1942),
  1–15.
* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*,
  Electron. J. Combin., Dynamic Survey DS11 (2004), §3.3 and the annotation of Bose (1942).
-/

public section

open Finset Polynomial

namespace TauCeti

variable (k : Type*) {L : Type*}

local notation "q" => Nat.card k
local notation "n" => q ^ 2 - 1

section

variable [CommSemiring k] [Ring L] [Algebra k L]

/-- Bose's set consists of the residues modulo `q² - 1` of the exponents `i < q² - 1` for which
`θ ^ i = θ + c` for some `c` in the base field. -/
noncomputable def boseSet (θ : L) : Finset (ZMod n) := by
  classical
  exact ((range n).filter fun i => ∃ c : k, θ ^ i = θ + algebraMap k L c).image
    fun i : ℕ => (i : ZMod n)

/-- A residue belongs to Bose's set exactly when it has a representative in the specified
exponent range whose power of `θ` lies in `θ + k`. -/
@[simp]
theorem mem_boseSet {θ : L} {x : ZMod n} :
    x ∈ boseSet k θ ↔
      ∃ i : ℕ, i < n ∧ (∃ c : k, θ ^ i = θ + algebraMap k L c) ∧ (i : ZMod n) = x := by
  classical
  simp only [boseSet, mem_image, mem_filter, mem_range, and_assoc]

end

private theorem bose_order_factor : n = (q + 1) * (q - 1) := by
  generalize q = r
  rcases r with _ | r
  · rfl
  · rw [Nat.add_sub_cancel, show (r + 1) ^ 2 = (r + 1 + 1) * r + 1 by ring, Nat.add_sub_cancel]

/-- At most `q (q - 1)` residues modulo `q² - 1` have a representative not divisible by
`q + 1`. -/
private theorem bose_card_filter_not_dvd [NeZero n] :
    #(univ.filter fun g : ZMod n => ¬q + 1 ∣ g.val) ≤ q * (q - 1) := by
  have hlt {t : ℕ} (ht : t < q - 1) : (q + 1) * t < n := by
    rw [bose_order_factor k]
    exact (Nat.mul_lt_mul_left (Nat.succ_pos _)).2 ht
  have hsub : (range (q - 1)).image (fun t : ℕ => (((q + 1) * t : ℕ) : ZMod n)) ⊆
      univ.filter fun g : ZMod n => q + 1 ∣ g.val := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    rw [mem_filter, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt (mem_range.1 ht))]
    exact ⟨mem_univ _, dvd_mul_right _ _⟩
  have hinj : Set.InjOn (fun t : ℕ => (((q + 1) * t : ℕ) : ZMod n)) (range (q - 1)) := by
    intro s hs t ht hst
    have := congrArg ZMod.val hst
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt (mem_range.1 hs)),
      Nat.mod_eq_of_lt (hlt (mem_range.1 ht))] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) this
  have hM := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at hM
  have htot := card_filter_add_card_filter_not (s := univ) (fun g : ZMod n => q + 1 ∣ g.val)
  rw [card_univ, ZMod.card] at htot
  have hn : n = q * (q - 1) + (q - 1) := by rw [bose_order_factor k, add_mul, one_mul]
  omega

variable [Field k] [CommRing L] [IsDomain L] [Algebra k L]

private theorem bose_order_pos [Finite k] : 0 < n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) Finite.one_lt_card)

variable {k} {θ : L}

/-- A generator of order `q² - 1` does not lie in the base field. -/
private theorem bose_not_mem_range [Finite k] (hθ : orderOf θ = n) :
    θ ∉ Set.range (algebraMap k L) := by
  rintro ⟨c, rfl⟩
  have h := (FiniteField.isIntegral_and_natDegree_minpoly_eq_of_orderOf_eq
    (by decide : 0 < 2) hθ).2
  rw [minpoly.eq_X_sub_C, natDegree_X_sub_C] at h
  omega

/-- Every element `θ + a` is a power of `θ` with exponent in the generator's period. -/
private theorem bose_exists_pow [Finite k] (hθ : orderOf θ = n) (a : k) :
    ∃ i < n, θ ^ i = θ + algebraMap k L a :=
  FiniteField.exists_pow_eq_add_algebraMap_of_orderOf_eq (by decide : 1 < 2) hθ a

/-- The residue of the exponent of `θ + a`. -/
private noncomputable def boseResidue [Finite k] (hθ : orderOf θ = n) (a : k) : ZMod n :=
  ((bose_exists_pow hθ a).choose : ℕ)

private theorem boseResidue_eq_iff [Finite k] (hθ : orderOf θ = n) {a : k} {i : ℕ} :
    boseResidue hθ a = i ↔ θ ^ i = θ + algebraMap k L a := by
  unfold boseResidue
  rw [← (IsPrimitiveRoot.iff_orderOf.2 hθ).pow_eq_pow_iff_natCast_eq (bose_order_pos k).ne',
    (bose_exists_pow hθ a).choose_spec.2, eq_comm]

private theorem boseResidue_injective [Finite k] (hθ : orderOf θ = n) :
    Function.Injective (boseResidue hθ) := by
  intro a b hab
  obtain ⟨i, -, hi⟩ := bose_exists_pow hθ b
  have ha := (boseResidue_eq_iff hθ).1 (hab.trans ((boseResidue_eq_iff hθ).2 hi))
  exact (algebraMap k L).injective (add_left_cancel (ha.symm.trans hi))

private theorem boseSet_eq_image [Fintype k] (hθ : orderOf θ = n) :
    boseSet k θ = univ.image (boseResidue hθ) := by
  classical
  ext x
  simp only [mem_boseSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, -, ⟨a, ha⟩, rfl⟩
    exact ⟨a, (boseResidue_eq_iff hθ).2 ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, hi, he⟩ := bose_exists_pow hθ a
    exact ⟨i, hi, ⟨a, he⟩, ((boseResidue_eq_iff hθ).2 he).symm⟩

/-- Two products of elements `θ + c` are equal only when their factors agree up to order. -/
private theorem bose_mul_eq_mul [Finite k] (hθ : orderOf θ = n) {a b c d : k}
    (h : (θ + algebraMap k L a) * (θ + algebraMap k L b) =
      (θ + algebraMap k L c) * (θ + algebraMap k L d)) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have hkey : algebraMap k L (a + b - c - d) * θ = algebraMap k L (c * d - a * b) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination h
  have hs : a + b - c - d = 0 := by
    by_contra hs
    refine bose_not_mem_range hθ ⟨(c * d - a * b) / (a + b - c - d),
      mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap k L)).2 hs) ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hs, hkey]
  have hp : c * d - a * b = 0 := by
    rw [hs, map_zero, zero_mul] at hkey
    exact (map_eq_zero_iff _ (algebraMap k L).injective).1 hkey.symm
  rcases mul_eq_zero.mp (by linear_combination a * hs + hp : (a - c) * (a - d) = 0) with h₁ | h₁
  · exact .inl ⟨by linear_combination h₁, by linear_combination hs - h₁⟩
  · exact .inr ⟨by linear_combination h₁, by linear_combination hs - h₁⟩

/-- If `θ + a` is a base-field multiple of `θ + b`, the multiplier is one. -/
private theorem bose_eq_one_of_add_eq_mul [Finite k] (hθ : orderOf θ = n) {a b c : k}
    (h : θ + algebraMap k L a = (θ + algebraMap k L b) * algebraMap k L c) : c = 1 := by
  have hkey : algebraMap k L (1 - c) * θ = algebraMap k L (b * c - a) := by
    simp only [map_sub, map_one, map_mul]
    linear_combination h
  by_contra hc
  have hc' : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  refine bose_not_mem_range hθ ⟨(b * c - a) / (1 - c),
    mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap k L)).2 hc') ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ hc', hkey]

omit [IsDomain L] in
/-- Over an infinite field `q = 0`, so the exponent range and Bose's set are empty. -/
private theorem boseSet_eq_empty_of_infinite [Infinite k] (θ : L) : boseSet k θ = ∅ := by
  simp [boseSet, Nat.card_eq_zero_of_infinite]

/-- Bose's set has `q` elements when `θ` has order `q² - 1`. -/
theorem card_boseSet (hθ : orderOf θ = n) : #(boseSet k θ) = q := by
  classical
  obtain _ | _ := finite_or_infinite k
  swap
  · rw [boseSet_eq_empty_of_infinite, card_empty, Nat.card_eq_zero_of_infinite]
  have : Fintype k := Fintype.ofFinite k
  rw [boseSet_eq_image hθ, card_image_of_injective _ (boseResidue_injective hθ), card_univ,
    Nat.card_eq_fintype_card]

/-- Bose's set is a Sidon set when `θ` has order `q² - 1`. -/
theorem isSidon_boseSet (hθ : orderOf θ = n) : (boseSet k θ).IsSidon := by
  classical
  obtain _ | _ := finite_or_infinite k
  swap
  · rw [boseSet_eq_empty_of_infinite]
    exact isSidon_empty
  have : Fintype k := Fintype.ofFinite k
  rw [boseSet_eq_image hθ, isSidon_iff]
  simp only [forall_mem_image, mem_univ, true_implies]
  intro a b c d h
  obtain ⟨i, -, hi⟩ := bose_exists_pow hθ a
  obtain ⟨j, -, hj⟩ := bose_exists_pow hθ b
  obtain ⟨r, -, hr⟩ := bose_exists_pow hθ c
  obtain ⟨s, -, hs⟩ := bose_exists_pow hθ d
  rw [(boseResidue_eq_iff hθ).2 hi, (boseResidue_eq_iff hθ).2 hj, (boseResidue_eq_iff hθ).2 hr,
    (boseResidue_eq_iff hθ).2 hs, ← Nat.cast_add, ← Nat.cast_add,
    ← (IsPrimitiveRoot.iff_orderOf.2 hθ).pow_eq_pow_iff_natCast_eq (bose_order_pos k).ne',
    pow_add, pow_add, hi, hj, hr, hs] at h
  rcases bose_mul_eq_mul hθ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- When `θ` has order `q² - 1`, the difference of two distinct elements of Bose's set is not
divisible by `q + 1`. -/
theorem not_dvd_val_sub_of_mem_boseSet (hθ : orderOf θ = n) {x y : ZMod n}
    (hx : x ∈ boseSet k θ) (hy : y ∈ boseSet k θ) (hxy : x ≠ y) : ¬q + 1 ∣ (x - y).val := by
  classical
  obtain _ | _ := finite_or_infinite k
  swap
  · rw [boseSet_eq_empty_of_infinite] at hx
    exact absurd hx (notMem_empty x)
  have : Fintype k := Fintype.ofFinite k
  have : NeZero n := ⟨(bose_order_pos k).ne'⟩
  rw [boseSet_eq_image hθ] at hx hy
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  obtain ⟨b, -, rfl⟩ := mem_image.1 hy
  rintro ⟨t, ht⟩
  obtain ⟨i, -, hi⟩ := bose_exists_pow hθ a
  obtain ⟨j, -, hj⟩ := bose_exists_pow hθ b
  rw [(boseResidue_eq_iff hθ).2 hi, (boseResidue_eq_iff hθ).2 hj] at hxy ht
  have he : (i : ZMod n) = ((j + (q + 1) * t : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ← ht, ZMod.natCast_zmod_val, add_sub_cancel]
  -- `θ ^ (q + 1)` lies in the base field
  obtain ⟨c, hc⟩ := FiniteField.pow_mem_range_algebraMap_of_orderOf_dvd (K := k) (a := θ)
    (m := q + 1) (by rw [hθ, bose_order_factor k])
  have hpow := (IsPrimitiveRoot.iff_orderOf.2 hθ).pow_eq_pow_iff_natCast_eq (bose_order_pos k).ne'
  have h₁ : θ ^ i = θ ^ j * algebraMap k L (c ^ t) := by
    rw [(hpow _ _).2 he, pow_add, pow_mul, ← hc, map_pow]
  have h₂ := h₁
  rw [hi, hj] at h₂
  rw [bose_eq_one_of_add_eq_mul hθ h₂, map_one, mul_one] at h₁
  exact hxy ((hpow _ _).1 h₁)

/-- When `θ` has order `q² - 1`, every residue modulo `q² - 1` whose representative is not
divisible by `q + 1` is the difference of a unique ordered pair from Bose's set. -/
theorem existsUnique_sub_mem_boseSet (hθ : orderOf θ = n) {g : ZMod n}
    (hg : ¬q + 1 ∣ g.val) : ∃! ab : ZMod n × ZMod n,
      ab.1 ∈ boseSet k θ ∧ ab.2 ∈ boseSet k θ ∧ ab.1 - ab.2 = g := by
  obtain _ | _ := finite_or_infinite k
  swap
  · -- over an infinite field `q = 0` and every residue is divisible by `q + 1 = 1`
    have hq : Nat.card k = 0 := Nat.card_eq_zero_of_infinite
    simp only [hq, zero_add] at hg
    exact absurd (one_dvd _) hg
  have : NeZero n := ⟨(bose_order_pos k).ne'⟩
  refine (isSidon_boseSet hθ).existsUnique_sub_of_card_le
    (T := univ.filter fun g : ZMod n => ¬q + 1 ∣ g.val)
    (fun x hx y hy hxy => ?_) ?_ (by simpa using hg)
  · simpa using not_dvd_val_sub_of_mem_boseSet hθ hx hy hxy
  · rw [card_boseSet hθ]
    exact bose_card_filter_not_dvd k

/-- **Bose's theorem.** For a generator of order `q² - 1`, Bose's set has `q` elements, is a
Sidon set, and represents each residue modulo `q² - 1` whose representative is not divisible by
`q + 1` as the difference of exactly one ordered pair. -/
theorem boseSet_spec (hθ : orderOf θ = n) :
    #(boseSet k θ) = q ∧ (boseSet k θ).IsSidon ∧
      ∀ g : ZMod n, ¬q + 1 ∣ g.val →
        #{x ∈ boseSet k θ ×ˢ boseSet k θ | x.1 - x.2 = g} = 1 := by
  refine ⟨card_boseSet hθ, isSidon_boseSet hθ, fun g hg => card_eq_one.2 ?_⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_sub_mem_boseSet hθ hg
  refine ⟨p, eq_singleton_iff_unique_mem.2 ⟨by simpa [and_assoc] using hp, fun x hx => ?_⟩⟩
  exact huniq x (by simpa [and_assoc] using hx)

end TauCeti
