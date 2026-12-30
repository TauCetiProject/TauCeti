/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Translation
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# A lower bound for the automorphism group of the Hermitian function field

Let `x, y` be Hermitian coordinates on `F / K` with parameter `q`: `F = K(x, y)` with `x`
transcendental and `y ^ q + y = x ^ (q + 1)`. Suppose that `K` contains a field `k₀` with `q²`
elements, for instance `K = 𝔽_{q²}` or `K` an algebraic closure of `𝔽_p`. Then `q = p ^ n` is a
power of the characteristic `p` of `K`, which the proofs recover. This file proves that `F / K` has
at least

`q³ (q³ + 1) (q² - 1)`

automorphisms, when it has finitely many (`TauCeti.IsHermitianCoordinates.le_natCard_algEquiv`).
This is the order of the projective unitary group `PGU₃(q)`, which is the full automorphism group
of the Hermitian function field over `𝔽_{q²}` (Stichtenoth, Section 6.4). For `q = 3`, the curve
`y ^ 3 + y = x ^ 4` of genus `3` has at least `6048` automorphisms
(`TauCeti.IsHermitianCoordinates.six_thousand_forty_eight_le_natCard_algEquiv`). The reverse
inequality is not proved here.

Let `P_∞` be the unique pole of `x`. The count is the orbit-stabilizer theorem at `P_∞`.

* The *scalings* `x ↦ c x`, `y ↦ c ^ (q + 1) y` for `c ^ (q ^ 2) = c ≠ 0`
  (`TauCeti.IsHermitianCoordinates.scaling`) and the translations
  `TauCeti.IsHermitianCoordinates.translation` fix `P_∞`, since they map `x` to a function whose
  only pole is `P_∞` (`TauCeti.Place.smul_eq_of_apply_eq`). Taking `c` among the `q² - 1`
  nonzero elements of `k₀` and the translations with parameters `(a, b)` in `k₀`, of which there
  are `q³`, the composites give `q³ (q² - 1)` distinct elements of the stabilizer of `P_∞`.
* The *inversion* `x ↦ x / y`, `y ↦ 1 / y` (`TauCeti.IsHermitianCoordinates.inversion`) maps
  `P_∞` to the common zero of `x` and `y`, and the translation `σ_{a,b}` maps that place to a
  place where `x + a` and `y + a ^ q x + b` vanish. These `q³` places and `P_∞` are pairwise
  distinct, so the orbit of `P_∞` has at least `q³ + 1` elements.

All three kinds of automorphism come from `TauCeti.IsHermitianCoordinates.algEquiv`: each is
determined by a second pair of Hermitian coordinates on `F`.

## Main definitions

* `TauCeti.IsHermitianCoordinates.scaling`: the automorphism `x ↦ c x`, `y ↦ c ^ (q + 1) y`,
  with `TauCeti.IsHermitianCoordinates.scaling_one`, `TauCeti.IsHermitianCoordinates.scaling_mul`
  and `TauCeti.IsHermitianCoordinates.scaling_inv` its group laws.
* `TauCeti.IsHermitianCoordinates.inversion`: the involution `x ↦ x / y`, `y ↦ 1 / y`.

## Main results

* `TauCeti.IsHermitianCoordinates.le_natCard_stabilizer`: the stabilizer of the pole of `x` has
  at least `q³ (q² - 1)` elements, if it is finite.
* `TauCeti.IsHermitianCoordinates.le_ncard_orbit`: the orbit of the pole of `x` has at least
  `q³ + 1` elements, if it is finite.
* `TauCeti.IsHermitianCoordinates.le_natCard_algEquiv`: `F / K` has at least
  `q³ (q² - 1) (q³ + 1)` automorphisms, if it has finitely many.
* `TauCeti.IsHermitianCoordinates.six_thousand_forty_eight_le_natCard_algEquiv`: the case
  `q = 3`, with at least `6048` automorphisms.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4.
-/

public section

open scoped IntermediateField

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x y : F}

section Automorphisms

variable {q : ℕ} (h : IsHermitianCoordinates K q x y)

include h in
/-- The scaled coordinates `c x` and `c ^ (q + 1) y` are again Hermitian coordinates when
`c ^ (q ^ 2) = c ≠ 0`. -/
private theorem scale {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    IsHermitianCoordinates K q (algebraMap K F c * x) (algebraMap K F (c ^ (q + 1)) * y) := by
  have hd : (c ^ (q + 1)) ^ q = c ^ (q + 1) := by
    rw [← pow_mul, show (q + 1) * q = q ^ 2 + q by ring, pow_add, hc, pow_succ, mul_comm]
  have hu := IntermediateField.mem_adjoin_pair_left K (algebraMap K F c * x)
    (algebraMap K F (c ^ (q + 1)) * y)
  have hw := IntermediateField.mem_adjoin_pair_right K (algebraMap K F c * x)
    (algebraMap K F (c ^ (q + 1)) * y)
  refine h.of_mem_adjoin ?_ ?_ ?_
  · rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hd]
    linear_combination algebraMap K F (c ^ (q + 1)) * h.equation
  · convert mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) hu using 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  · convert mul_mem (IntermediateField.algebraMap_mem _ (c ^ (q + 1))⁻¹) hw using 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hc0), map_one, one_mul]

include h in
/-- `x / y` and `1 / y` are again Hermitian coordinates. -/
private theorem invert : IsHermitianCoordinates K q (x / y) y⁻¹ := by
  have hy0 := h.transcendental_y.ne_zero
  have hu := IntermediateField.mem_adjoin_pair_left K (x / y) y⁻¹
  have hw := IntermediateField.mem_adjoin_pair_right K (x / y) y⁻¹
  refine h.of_mem_adjoin ?_ ?_ ?_
  · rw [div_pow, inv_pow, ← h.equation]
    field_simp
    ring
  · convert mul_mem hu (inv_mem hw) using 1
    field_simp
  · convert inv_mem hw using 1
    rw [inv_inv]

variable (hq : 1 < q)

/-- **The scaling `x ↦ c x`, `y ↦ c ^ (q + 1) y`** of the Hermitian function field, for
`c ^ (q ^ 2) = c ≠ 0`. -/
noncomputable def scaling {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) : F ≃ₐ[K] F :=
  h.algEquiv (h.scale hc hc0) hq

/-- The scaling by `c` maps `x` to `c x`. -/
@[simp]
theorem scaling_apply_x {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    h.scaling hq hc hc0 x = algebraMap K F c * x :=
  h.algEquiv_apply_x _ hq

/-- The scaling by `c` maps `y` to `c ^ (q + 1) y`. -/
@[simp]
theorem scaling_apply_y {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    h.scaling hq hc hc0 y = algebraMap K F (c ^ (q + 1)) * y :=
  h.algEquiv_apply_y _ hq

/-- The scaling by `1` is the identity. -/
@[simp]
theorem scaling_one (hc : (1 : K) ^ q ^ 2 = 1) (hc0 : (1 : K) ≠ 0) : h.scaling hq hc hc0 = 1 :=
  ((h.eq_algEquiv_iff h hq).mpr ⟨by simp, by simp⟩).trans (h.algEquiv_self hq)

/-- The composite of the scalings by `c` and `c'` is the scaling by `c c'`. -/
theorem scaling_mul {c c' : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) (hc' : c' ^ q ^ 2 = c')
    (hc0' : c' ≠ 0) :
    h.scaling hq hc hc0 * h.scaling hq hc' hc0' =
      h.scaling hq (by rw [mul_pow, hc, hc']) (mul_ne_zero hc0 hc0') := by
  refine (h.eq_algEquiv_iff _ hq).mpr ⟨?_, ?_⟩ <;>
    simp only [AlgEquiv.mul_apply, scaling_apply_x, scaling_apply_y, map_mul, AlgEquiv.commutes,
      mul_pow] <;> ring

/-- The inverse of the scaling by `c` is the scaling by `c⁻¹`. -/
theorem scaling_inv {c : K} (hc : c ^ q ^ 2 = c) (hc0 : c ≠ 0) :
    (h.scaling hq hc hc0)⁻¹ = h.scaling hq (by rw [inv_pow, hc]) (inv_ne_zero hc0) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [h.scaling_mul hq]
  exact ((h.eq_algEquiv_iff h hq).mpr ⟨by simp [hc0], by simp [hc0]⟩).trans (h.algEquiv_self hq)

/-- **The inversion `x ↦ x / y`, `y ↦ 1 / y`** of the Hermitian function field: since
`y⁻¹ ^ q + y⁻¹ = (y + y ^ q) / y ^ (q + 1) = (x / y) ^ (q + 1)`, the pair `(x / y, 1 / y)` again
consists of Hermitian coordinates. -/
noncomputable def inversion : F ≃ₐ[K] F :=
  h.algEquiv h.invert hq

/-- The inversion maps `x` to `x / y`. -/
@[simp]
theorem inversion_apply_x : h.inversion hq x = x / y :=
  h.algEquiv_apply_x _ hq

/-- The inversion maps `y` to `1 / y`. -/
@[simp]
theorem inversion_apply_y : h.inversion hq y = y⁻¹ :=
  h.algEquiv_apply_y _ hq

/-- **The inversion is an involution.** -/
@[simp]
theorem inversion_mul_self : h.inversion hq * h.inversion hq = 1 := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl) <;> simp [h.transcendental_y.ne_zero]

end Automorphisms

section Place

variable {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q)
include h hq

/-- At the image of `P_∞` under the inversion, `x` vanishes to order `1` and `y` to order
`q + 1`. -/
private theorem ord_inversion_smul {P : Place K F} (hP : P.ord x < 0) :
    (h.inversion hq • P).ord x = 1 ∧ (h.inversion hq • P).ord y = q + 1 := by
  have hx0 := h.transcendental_x.ne_zero
  have hy0 := h.transcendental_y.ne_zero
  have hs : (h.inversion hq).symm = h.inversion hq :=
    inv_eq_of_mul_eq_one_right (h.inversion_mul_self hq)
  rw [Place.ord_smul, Place.ord_smul, hs, inversion_apply_x, inversion_apply_y, P.ord_div hx0 hy0,
    P.ord_inv, h.ord_x_eq_of_ord_x_neg hq hP, h.ord_y_eq_of_ord_x_neg hq hP]
  constructor <;> ring

end Place

section Count

variable {q : ℕ} (h : IsHermitianCoordinates K q x y)
variable {k₀ : Type*} [Field k₀] [Algebra k₀ K]

/-- If `K` contains a field `k₀` with `q²` elements, `q ≠ 0`, then `q = p ^ n` is a power of the
characteristic `p` of `k₀`, which is the exponential characteristic of `K`. -/
private theorem exists_expChar_pow_eq (hq : q ≠ 0) (hk₀ : Nat.card k₀ = q ^ 2) :
    ∃ p n : ℕ, ExpChar K p ∧ q = p ^ n := by
  obtain ⟨p, n, hp, _, rfl⟩ := FiniteField.exists_prime_charP_eq_pow hq two_ne_zero hk₀
  have := ExpChar.prime (R := k₀) hp
  exact ⟨p, n, expChar_of_injective_algebraMap (algebraMap k₀ K).injective p, rfl⟩

include h

/-- **The stabilizer of the pole of `x`** has at least `q³ (q² - 1)` elements when it is finite
and `K` contains a field `k₀` with `q²` elements: the scalings by the `q² - 1` nonzero elements of
`k₀`, composed with the `q³` translations with parameters in `k₀`, are pairwise distinct and fix
the pole. -/
theorem le_natCard_stabilizer {P : Place K F} [Finite (MulAction.stabilizer (F ≃ₐ[K] F) P)]
    (hk₀ : Nat.card k₀ = q ^ 2) (hP : P.ord x < 0) :
    q ^ 3 * (q ^ 2 - 1) ≤ Nat.card (MulAction.stabilizer (F ≃ₐ[K] F) P) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq : 1 < q := one_lt_of_natCard_eq_pow hq0 hk₀
  have := finite_of_natCard_eq_pow hq0 hk₀
  obtain ⟨p, n, _, rfl⟩ := exists_expChar_pow_eq (K := K) hq0 hk₀
  -- The parameters in `k₀` are parameters in `K`.
  have hpow (a : k₀) : algebraMap k₀ K a ^ (p ^ n) ^ 2 = algebraMap k₀ K a :=
    hk₀ ▸ map_pow_natCard _ a
  have hab (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      algebraMap k₀ K ab.val.2 ^ p ^ n + algebraMap k₀ K ab.val.2 =
        algebraMap k₀ K ab.val.1 ^ (p ^ n + 1) := by
    simpa using congrArg (algebraMap k₀ K) ab.property
  -- The automorphism `x ↦ c x + a`, `y ↦ c ^ (q + 1) y + a ^ q c x + b`.
  let σ (c : k₀ˣ) (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      F ≃ₐ[K] F :=
    h.scaling hq (hpow c) (by simp) * h.translation hq (hpow ab.val.1) (hab ab)
  have hσx (c ab) : σ c ab x =
      algebraMap K F (algebraMap k₀ K c) * x + algebraMap K F (algebraMap k₀ K ab.val.1) := by
    simp [σ]
  let f (cab : k₀ˣ × {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      MulAction.stabilizer (F ≃ₐ[K] F) P :=
    ⟨σ cab.1 cab.2,
      Place.smul_eq_of_apply_eq (h.existsUnique_ord_x_neg hq) hP (hσx cab.1 cab.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨c, ⟨a, b⟩, hab⟩ ⟨c', ⟨a', b'⟩, hab'⟩ heq
    have heq' : σ c ⟨(a, b), hab⟩ = σ c' ⟨(a', b'), hab'⟩ := congrArg Subtype.val heq
    -- The values on `x` determine `c`, and then the translations determine `a` and `b`.
    have hx := hσx c ⟨(a, b), hab⟩
    rw [heq', hσx] at hx
    obtain rfl := Units.ext ((algebraMap k₀ K).injective
      (h.transcendental_x.eq_and_eq_of_mul_add_eq hx).1)
    obtain ⟨ha, hb⟩ := (h.translation_inj hq _ _ _ _).mp (mul_left_cancel heq')
    obtain rfl := (algebraMap k₀ K).injective ha
    obtain rfl := (algebraMap k₀ K).injective hb
    rfl
  calc (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1)
    _ = Nat.card (k₀ˣ × {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) := by
      rw [Nat.card_prod, Nat.card_units, hk₀, FiniteField.natCard_pow_add_self_eq_pow_succ hk₀,
        mul_comm]
    _ ≤ _ := Nat.card_le_card_of_injective f hf

/-- **The orbit of the pole of `x`** has at least `q³ + 1` elements when it is finite and `K`
contains a field `k₀` with `q²` elements: besides the pole itself, it contains, for each of the
`q³` translations `σ_{a,b}` with parameters in `k₀`, the image under `σ_{a,b}` and the inversion,
at which `x + a` and `y + a ^ q x + b` vanish. -/
theorem le_ncard_orbit {P : Place K F} [Finite (MulAction.orbit (F ≃ₐ[K] F) P)]
    (hk₀ : Nat.card k₀ = q ^ 2) (hP : P.ord x < 0) :
    q ^ 3 + 1 ≤ (MulAction.orbit (F ≃ₐ[K] F) P).ncard := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, MulAction.mem_orbit_self P⟩
  have hq : 1 < q := one_lt_of_natCard_eq_pow hq0 hk₀
  have := finite_of_natCard_eq_pow hq0 hk₀
  obtain ⟨p, n, _, rfl⟩ := exists_expChar_pow_eq (K := K) hq0 hk₀
  -- The translation `σ_{a,b}`, for parameters in `k₀`.
  let σ (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) : F ≃ₐ[K] F :=
    h.translation hq (hk₀ ▸ map_pow_natCard _ ab.val.1)
      (by simpa using congrArg (algebraMap k₀ K) ab.property)
  let τ (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) : F ≃ₐ[K] F :=
    σ ab * h.inversion hq
  -- At `τ_{a,b} • P`, both `x + a` and `y + a ^ q x + b` vanish.
  have hτ (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      0 < (τ ab • P).ord (x + algebraMap K F (algebraMap k₀ K ab.val.1)) ∧
        0 < (τ ab • P).ord (y + algebraMap K F (algebraMap k₀ K ab.val.1 ^ p ^ n) * x +
          algebraMap K F (algebraMap k₀ K ab.val.2)) := by
    obtain ⟨hx, hy⟩ := h.ord_inversion_smul hq hP
    have htx := Place.ord_smul_apply (σ ab) (h.inversion hq • P) x
    have hty := Place.ord_smul_apply (σ ab) (h.inversion hq • P) y
    rw [translation_apply_x, ← mul_smul] at htx
    rw [translation_apply_y, ← mul_smul] at hty
    exact ⟨htx ▸ hx ▸ one_pos, by rw [hty, hy]; positivity⟩
  let g (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      MulAction.orbit (F ≃ₐ[K] F) P :=
    ⟨τ ab • P, MulAction.mem_orbit P (τ ab)⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ heq
    have hQ : τ ⟨(a, b), hab⟩ • P = τ ⟨(a', b'), hab'⟩ • P := congrArg Subtype.val heq
    obtain ⟨hxa, hyb⟩ := hτ ⟨(a, b), hab⟩
    obtain ⟨hxa', hyb'⟩ := hτ ⟨(a', b'), hab'⟩
    rw [← hQ] at hxa' hyb'
    obtain rfl := (algebraMap k₀ K).injective (Place.eq_of_ord_add_pos _ hxa hxa')
    obtain rfl := (algebraMap k₀ K).injective (Place.eq_of_ord_add_pos _ hyb hyb')
    rfl
  -- The pole itself is not among these places, since `x + a` has a pole there.
  have hP' : (⟨P, MulAction.mem_orbit_self P⟩ : MulAction.orbit (F ≃ₐ[K] F) P) ∉ Set.range g := by
    rintro ⟨ab, hab⟩
    have := (hτ ab).1
    rw [show τ ab • P = P from congrArg Subtype.val hab] at this
    exact (P.ord_add_algebraMap_neg hP _).not_gt this
  calc (p ^ n) ^ 3 + 1
    _ = Nat.card {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)} + 1 := by
      rw [FiniteField.natCard_pow_add_self_eq_pow_succ hk₀]
    _ ≤ Nat.card (MulAction.orbit (F ≃ₐ[K] F) P) :=
      Nat.card_lt_card_of_injective_of_notMem g hg hP'
    _ = _ := Nat.card_coe_set_eq _

/-- **A lower bound for the automorphism group of the Hermitian function field**: if `K`
contains a field `k₀` with `q²` elements and `F / K` has finitely many automorphisms, it has at
least `q³ (q² - 1) (q³ + 1)` of them, the order of `PGU₃(q)`. By the orbit-stabilizer theorem
this is `TauCeti.IsHermitianCoordinates.le_natCard_stabilizer` times
`TauCeti.IsHermitianCoordinates.le_ncard_orbit`. -/
theorem le_natCard_algEquiv [Finite (F ≃ₐ[K] F)] (hk₀ : Nat.card k₀ = q ^ 2) :
    q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) ≤ Nat.card (F ≃ₐ[K] F) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  obtain ⟨P, hP, -⟩ := h.existsUnique_ord_x_neg (one_lt_of_natCard_eq_pow hq0 hk₀)
  have := (Finite.finite_mulAction_orbit (M := F ≃ₐ[K] F) P).to_subtype
  rw [← (MulAction.stabilizer (F ≃ₐ[K] F) P).card_mul_index, MulAction.index_stabilizer]
  exact Nat.mul_le_mul (h.le_natCard_stabilizer hk₀ hP) (h.le_ncard_orbit hk₀ hP)

end Count

/-- **The Hermitian curve `y ^ 3 + y = x ^ 4` has at least `6048` automorphisms**, the order of
`PGU₃(3)`, when `K` contains a field `k₀` with `9` elements, so that `K` has characteristic `3`,
and `F / K` has finitely many automorphisms. This is
`TauCeti.IsHermitianCoordinates.le_natCard_algEquiv` for `q = 3`. -/
theorem six_thousand_forty_eight_le_natCard_algEquiv [Finite (F ≃ₐ[K] F)]
    {k₀ : Type*} [Field k₀] [Algebra k₀ K] (h : IsHermitianCoordinates K 3 x y)
    (hk₀ : Nat.card k₀ = 9) : 6048 ≤ Nat.card (F ≃ₐ[K] F) := by
  simpa using h.le_natCard_algEquiv (by rw [hk₀]; norm_num)

end TauCeti.IsHermitianCoordinates
