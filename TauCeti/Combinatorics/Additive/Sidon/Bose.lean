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
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Bose's Sidon sets

Let `k` be a field with `q` elements and let `θ` have multiplicative order `q² - 1` in a
commutative domain `L` containing `k`. Each translate `θ + c` with `c ∈ k` is a power `θ ^ a`, and
the `q` exponents `a` obtained this way form a Sidon set modulo `q² - 1`. The point is that `1` and
`θ` are linearly independent over `k`, so an identity `(θ + a) (θ + b) = (θ + c) (θ + d)` between
products of two translates forces `a + b = c + d` and `a b = c d`, hence `{a, b} = {c, d}`.

The differences of distinct elements of Bose's set are exactly the residues whose representative
in `[0, q² - 1)` is not divisible by `q + 1`, each attained once: a multiple of `q + 1` is the
exponent of an element of the base field, and `(θ + a) / (θ + b)` lies in the base field only for
`a = b`.

For an infinite base field `Nat.card k = 0`, the exponent range is empty and so is Bose's set;
the statements below therefore need no finiteness hypothesis.

* `TauCeti.boseSet` is the set of residues obtained from `θ`, and `TauCeti.mem_boseSet_iff`
  describes its elements through their representatives.
* `TauCeti.card_boseSet` and `TauCeti.isSidon_boseSet` give its cardinality and Sidon property.
* `TauCeti.not_dvd_val_sub_of_mem_boseSet` and `TauCeti.existsUnique_sub_mem_boseSet` identify
  its differences.
* `TauCeti.boseSet_spec` combines the last three properties.

## References

* R. C. Bose, *An affine analogue of Singer's theorem*, J. Indian Math. Soc. (N.S.) 6 (1942),
  1–15.
* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*,
  Electron. J. Combin., Dynamic Survey DS11 (2004), §3.3 and the annotation of Bose (1942).
-/

public section

open Finset

namespace TauCeti

variable (k : Type*) {L : Type*}

local notation "q" => Nat.card k
local notation "n" => q ^ 2 - 1

section

variable [CommSemiring k] [Ring L] [Algebra k L]

/-- Bose's set consists of the residues modulo `q² - 1` of the exponents `i < q² - 1` for which
`θ ^ i - θ` belongs to the image of the base field. -/
noncomputable def boseSet (θ : L) : Finset (ZMod n) := by
  classical
  exact ((range n).filter fun i => θ ^ i - θ ∈ Set.range (algebraMap k L)).image
    fun i : ℕ => (i : ZMod n)

/-- A residue belongs to Bose's set exactly when it has a representative in the specified
exponent range whose power of `θ` lies in `θ + k`. -/
@[simp]
theorem mem_boseSet {θ : L} {x : ZMod n} :
    x ∈ boseSet k θ ↔
      ∃ i : ℕ, i < n ∧ θ ^ i - θ ∈ Set.range (algebraMap k L) ∧ (i : ZMod n) = x := by
  classical
  simp only [boseSet, mem_image, mem_filter, mem_range, and_assoc]

/-- When `q² - 1 ≠ 0`, a residue `x` belongs to Bose's set exactly when `θ ^ x.val` lies in
`θ + k`, where `x.val` is the representative of `x` in `[0, q² - 1)`. -/
theorem mem_boseSet_iff [NeZero n] {θ : L} {x : ZMod n} :
    x ∈ boseSet k θ ↔ θ ^ x.val - θ ∈ Set.range (algebraMap k L) := by
  rw [mem_boseSet]
  constructor
  · rintro ⟨i, hi, hθ, rfl⟩
    rwa [ZMod.val_cast_of_lt hi]
  · exact fun h => ⟨x.val, ZMod.val_lt x, h, ZMod.natCast_zmod_val x⟩

/-- Over an infinite base field `Nat.card k = 0`, so the exponent range is empty and so is Bose's
set. -/
private theorem boseSet_of_infinite [Infinite k] (θ : L) : boseSet k θ = ∅ := by
  ext x
  simp [Nat.card_eq_zero_of_infinite]

end

variable {k}

private theorem bose_order_eq : n = (q + 1) * (q - 1) := by rw [← Nat.sq_sub_sq, one_pow]

section Field

variable [Field k] [CommRing L] [IsDomain L] [Algebra k L] {θ : L}

private theorem bose_order_pos [Finite k] : 0 < n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) Finite.one_lt_card)

private theorem bose_neZero [Finite k] : NeZero n := ⟨bose_order_pos.ne'⟩

/-- An element of order `q² - 1` is not in the base field: its minimal polynomial has degree
two. -/
private theorem bose_not_mem_range [Finite k] (hθ : orderOf θ = n) :
    θ ∉ Set.range (algebraMap k L) := fun h => by
  have hdeg :=
    (FiniteField.isIntegral_and_natDegree_minpoly_eq_of_orderOf_eq (by decide : 0 < 2) hθ).2
  rw [minpoly.natDegree_eq_one_iff.2 (RingHom.mem_range.2 h)] at hdeg
  exact absurd hdeg (by decide)

/-- Since `θ` lies outside the base field, `1` and `θ` are linearly independent over it. -/
private theorem bose_eq_zero_of_mul_add [Finite k] (hθ : orderOf θ = n) {a b : k}
    (h : algebraMap k L a * θ + algebraMap k L b = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    refine bose_not_mem_range hθ ⟨-(a⁻¹ * b), ?_⟩
    have hinv : algebraMap k L a⁻¹ * algebraMap k L a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    rw [map_neg, map_mul]
    linear_combination -algebraMap k L a⁻¹ * h + θ * hinv
  subst ha
  exact ⟨rfl, by simpa using h⟩

/-- A product of two translates of `θ` by the base field determines the pair of translates. -/
private theorem bose_eq_of_mul_eq_mul [Finite k] (hθ : orderOf θ = n) {a b c d : k}
    (h : (θ + algebraMap k L a) * (θ + algebraMap k L b) =
      (θ + algebraMap k L c) * (θ + algebraMap k L d)) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  obtain ⟨hs, hp⟩ := bose_eq_zero_of_mul_add hθ (a := a + b - (c + d)) (b := a * b - c * d) (by
    simp only [map_sub, map_add, map_mul]
    linear_combination h)
  rw [sub_eq_zero] at hs hp
  have hprod : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
  rcases mul_eq_zero.1 hprod with hac | had
  · rw [sub_eq_zero] at hac
    subst hac
    exact .inl ⟨rfl, add_left_cancel hs⟩
  · rw [sub_eq_zero] at had
    subst had
    exact .inr ⟨rfl, add_left_cancel (hs.trans (add_comm _ _))⟩

omit [IsDomain L] [Algebra k L] in
/-- Powers of `θ` indexed by residue representatives turn addition of residues into
multiplication. -/
private theorem bose_pow_val_add [Finite k] (hθ : orderOf θ = n) (x y : ZMod n) :
    θ ^ (x + y).val = θ ^ x.val * θ ^ y.val := by
  have := bose_neZero (k := k)
  have hmod := pow_mod_orderOf θ (x.val + y.val)
  rw [hθ] at hmod
  rw [ZMod.val_add, hmod, pow_add]

omit [IsDomain L] [Algebra k L] in
/-- Powers of `θ` indexed by residue representatives distinguish the residues. -/
private theorem bose_pow_val_injective [Finite k] (hθ : orderOf θ = n) :
    Function.Injective fun x : ZMod n => θ ^ x.val := by
  have := bose_neZero (k := k)
  intro x y h
  have hfin : IsOfFinOrder θ := orderOf_pos_iff.1 (hθ ▸ bose_order_pos)
  have hmod := (hfin.pow_eq_pow_iff_modEq.1 h)
  rw [hθ] at hmod
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt x) (ZMod.val_lt y))

/-- Every translate of `θ` by the base field is `θ ^ x.val` for some residue `x`. -/
private theorem bose_exists_pow_val [Finite k] (hθ : orderOf θ = n) (c : k) :
    ∃ x : ZMod n, θ ^ x.val = θ + algebraMap k L c := by
  obtain ⟨i, hi, he⟩ :=
    FiniteField.exists_pow_eq_add_algebraMap_of_orderOf_eq (by decide : 1 < 2) hθ c
  exact ⟨i, by rwa [ZMod.val_cast_of_lt hi]⟩

/-- The residue of the exponent of `θ + c`. -/
private noncomputable def boseResidue [Finite k] (hθ : orderOf θ = n) (c : k) : ZMod n :=
  (bose_exists_pow_val hθ c).choose

private theorem boseResidue_spec [Finite k] (hθ : orderOf θ = n) (c : k) :
    θ ^ (boseResidue hθ c).val = θ + algebraMap k L c :=
  (bose_exists_pow_val hθ c).choose_spec

private theorem boseResidue_injective [Finite k] (hθ : orderOf θ = n) :
    Function.Injective (boseResidue hθ) := by
  intro a b hab
  have h := (boseResidue_spec hθ a).symm.trans (hab ▸ boseResidue_spec hθ b)
  exact (algebraMap k L).injective (add_left_cancel h)

private theorem boseSet_eq_image [Fintype k] (hθ : orderOf θ = n) :
    boseSet k θ = univ.image (boseResidue hθ) := by
  have := bose_neZero (k := k)
  ext x
  simp only [mem_boseSet_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, bose_pow_val_injective hθ ?_⟩
    simp only [boseResidue_spec, hc, add_sub_cancel]
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [boseResidue_spec, add_sub_cancel_left]⟩

/-- Bose's set has `q` elements when `θ` has order `q² - 1`. -/
theorem card_boseSet (hθ : orderOf θ = n) : #(boseSet k θ) = q := by
  cases finite_or_infinite k
  swap
  · simp [boseSet_of_infinite, Nat.card_eq_zero_of_infinite]
  have : Fintype k := Fintype.ofFinite k
  rw [boseSet_eq_image hθ, card_image_of_injective _ (boseResidue_injective hθ), card_univ,
    Nat.card_eq_fintype_card]

/-- Bose's set is a Sidon set when `θ` has order `q² - 1`. -/
theorem isSidon_boseSet (hθ : orderOf θ = n) : (boseSet k θ).IsSidon := by
  cases finite_or_infinite k
  swap
  · simp [boseSet_of_infinite]
  have : Fintype k := Fintype.ofFinite k
  rw [boseSet_eq_image hθ, isSidon_iff]
  simp only [forall_mem_image, mem_univ, true_implies]
  intro a b c d h
  have hpow := congrArg (fun x : ZMod n => θ ^ x.val) h
  simp only [bose_pow_val_add hθ, boseResidue_spec] at hpow
  rcases bose_eq_of_mul_eq_mul hθ hpow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- When `θ` has order `q² - 1`, the difference of two distinct elements of Bose's set has a
representative in `[0, q² - 1)` that is not divisible by `q + 1`. -/
theorem not_dvd_val_sub_of_mem_boseSet (hθ : orderOf θ = n) {x y : ZMod n}
    (hx : x ∈ boseSet k θ) (hy : y ∈ boseSet k θ) (hxy : x ≠ y) : ¬ q + 1 ∣ (x - y).val := by
  cases finite_or_infinite k
  swap
  · simp [boseSet_of_infinite] at hx
  have : Fintype k := Fintype.ofFinite k
  rw [boseSet_eq_image hθ, mem_image] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  rintro ⟨j, hj⟩
  -- `θ ^ (q + 1)` has order dividing `q - 1`, so its powers lie in the base field.
  have hdvd : orderOf θ ∣ (boseResidue hθ a - boseResidue hθ b).val * (q - 1) := by
    rw [hθ, hj, bose_order_eq]
    exact Dvd.intro j (by ring)
  obtain ⟨t, ht⟩ := FiniteField.pow_mem_range_algebraMap_of_orderOf_dvd hdvd
  have hpow := bose_pow_val_add hθ (boseResidue hθ a - boseResidue hθ b) (boseResidue hθ b)
  rw [sub_add_cancel, ← ht, boseResidue_spec, boseResidue_spec] at hpow
  obtain ⟨ht1, hab⟩ := bose_eq_zero_of_mul_add hθ (a := t - 1) (b := t * b - a) (by
    simp only [map_sub, map_mul, map_one]
    linear_combination -hpow)
  rw [sub_eq_zero] at ht1
  subst ht1
  rw [one_mul, sub_eq_zero] at hab
  exact hxy (congrArg _ hab.symm)

/-- When `θ` has order `q² - 1`, every residue modulo `q² - 1` whose representative in
`[0, q² - 1)` is not divisible by `q + 1` is the difference of a unique ordered pair from Bose's
set. -/
theorem existsUnique_sub_mem_boseSet (hθ : orderOf θ = n) {g : ZMod n}
    (hg : ¬ q + 1 ∣ g.val) : ∃! ab : ZMod n × ZMod n,
      ab.1 ∈ boseSet k θ ∧ ab.2 ∈ boseSet k θ ∧ ab.1 - ab.2 = g := by
  classical
  cases finite_or_infinite k
  swap
  · simp [Nat.card_eq_zero_of_infinite] at hg
  have := bose_neZero (k := k)
  have hq : 1 < q := Finite.one_lt_card
  refine (isSidon_boseSet hθ).existsUnique_sub_of_card_le
    (S := univ.filter fun g : ZMod n => ¬ q + 1 ∣ g.val)
    (fun x hx y hy hxy => mem_filter.2 ⟨mem_univ _, not_dvd_val_sub_of_mem_boseSet hθ hx hy hxy⟩)
    ?_ (mem_filter.2 ⟨mem_univ _, hg⟩)
  -- The `q - 1` multiples `(q + 1) j` with `j < q - 1` are residues divisible by `q + 1`.
  have hmul (j : ℕ) (hj : j < q - 1) : ((q + 1) * j : ℕ) < n := by
    calc (q + 1) * j < (q + 1) * (q - 1) := Nat.mul_lt_mul_of_pos_left hj (by omega)
      _ = n := bose_order_eq.symm
  have hmult : q - 1 ≤ #(univ.filter fun g : ZMod n => q + 1 ∣ g.val) := by
    simpa using card_le_card_of_injOn (s := range (q - 1))
      (fun j : ℕ => (((q + 1) * j : ℕ) : ZMod n))
      (fun j hj => by
        rw [mem_coe, mem_range] at hj
        rw [mem_coe, mem_filter, ZMod.val_cast_of_lt (hmul j hj)]
        exact ⟨mem_univ _, dvd_mul_right _ _⟩)
      (fun i hi j hj h => by
        rw [mem_coe, mem_range] at hi hj
        have h' := congrArg ZMod.val h
        simp only [ZMod.val_cast_of_lt (hmul i hi), ZMod.val_cast_of_lt (hmul j hj)] at h'
        exact Nat.eq_of_mul_eq_mul_left (by omega) h')
  have hsum := card_filter_add_card_filter_not (s := univ) (fun g : ZMod n => q + 1 ∣ g.val)
  rw [card_univ, ZMod.card] at hsum
  rw [card_boseSet hθ]
  have hn := bose_order_eq (k := k)
  have hqq : q * (q - 1) + (q - 1) = (q + 1) * (q - 1) := by ring
  omega

/-- For a generator of order `q² - 1`, Bose's set has size `q`, is a Sidon set, and represents
each residue modulo `q² - 1` whose representative in `[0, q² - 1)` is not divisible by `q + 1` as
a unique ordered difference. -/
theorem boseSet_spec (hθ : orderOf θ = n) :
    #(boseSet k θ) = q ∧ (boseSet k θ).IsSidon ∧
      ∀ g : ZMod n, ¬ q + 1 ∣ g.val → ∃! ab : ZMod n × ZMod n,
        ab.1 ∈ boseSet k θ ∧ ab.2 ∈ boseSet k θ ∧ ab.1 - ab.2 = g :=
  ⟨card_boseSet hθ, isSidon_boseSet hθ, fun _ hg => existsUnique_sub_mem_boseSet hθ hg⟩

end Field

end TauCeti
