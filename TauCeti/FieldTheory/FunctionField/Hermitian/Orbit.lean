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
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.SetTheory.Cardinal.Finite

/-!
# A lower bound for the automorphism group of the Hermitian function field

Let `K` have exponential characteristic `p`, let `q = p ^ n > 1`, and let `x, y` be Hermitian
coordinates on `F / K`: `F = K(x, y)` with `x` transcendental and `y ^ q + y = x ^ (q + 1)`.
Suppose that `K` contains a field `k₀` with `q²` elements, for instance `K = 𝔽_{q²}` or `K` an
algebraic closure of `𝔽_p`. This file proves that `F / K` has at least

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
  only pole is `P_∞`. Taking `c` among the `q² - 1` nonzero elements of `k₀` and the
  translations with parameters `(a, b)` in `k₀`, of which there are `q³`, the composites give
  `q³ (q² - 1)` distinct elements of the stabilizer of `P_∞`.
* The *inversion* `x ↦ x / y`, `y ↦ 1 / y` (`TauCeti.IsHermitianCoordinates.inversion`) maps
  `P_∞` to the common zero of `x` and `y`, and the translation `σ_{a,b}` maps that place to a
  place where `x + a` and `y + a ^ q x + b` vanish. These `q³` places and `P_∞` are pairwise
  distinct, so the orbit of `P_∞` has at least `q³ + 1` elements.

All three kinds of automorphism come from `TauCeti.IsHermitianCoordinates.algEquiv`: each is
determined by a second pair of Hermitian coordinates on `F`.

## Main definitions

* `TauCeti.IsHermitianCoordinates.scaling`: the automorphism `x ↦ c x`, `y ↦ c ^ (q + 1) y`.
* `TauCeti.IsHermitianCoordinates.inversion`: the involution `x ↦ x / y`, `y ↦ 1 / y`.

## Main results

* `TauCeti.IsHermitianCoordinates.smul_eq_of_apply_x_eq`: an automorphism mapping `x` to
  `c x + a` fixes the pole of `x`.
* `TauCeti.IsHermitianCoordinates.le_natCard_stabilizer`: the stabilizer of the pole of `x` has
  at least `q³ (q² - 1)` elements.
* `TauCeti.IsHermitianCoordinates.le_ncard_orbit`: the orbit of the pole of `x` has at least
  `q³ + 1` elements.
* `TauCeti.IsHermitianCoordinates.le_natCard_algEquiv`: `F / K` has at least
  `q³ (q² - 1) (q³ + 1)` automorphisms.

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
  have hu := IntermediateField.subset_adjoin K
    {algebraMap K F c * x, algebraMap K F (c ^ (q + 1)) * y} (Set.mem_insert _ _)
  have hw := IntermediateField.subset_adjoin K
    {algebraMap K F c * x, algebraMap K F (c ^ (q + 1)) * y} (Set.mem_insert_of_mem _ rfl)
  refine h.of_mem_adjoin (fun halg ↦ h.transcendental_x ?_) ?_ ?_ ?_
  · exact IsAlgebraic.of_smul (z := x) (mem_nonZeroDivisors_of_ne_zero hc0)
      (by rwa [Algebra.smul_def])
  · rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hd]
    linear_combination algebraMap K F (c ^ (q + 1)) * h.equation
  · convert mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) hu using 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  · convert mul_mem (IntermediateField.algebraMap_mem _ (c ^ (q + 1))⁻¹) hw using 1
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hc0), map_one, one_mul]

include h in
/-- `x / y` and `1 / y` are again Hermitian coordinates. -/
private theorem invert (hq : 1 < q) : IsHermitianCoordinates K q (x / y) y⁻¹ := by
  have hx0 := h.transcendental_x.ne_zero
  have hy0 := h.transcendental_y.ne_zero
  have hu := IntermediateField.subset_adjoin K {x / y, y⁻¹} (Set.mem_insert _ _)
  have hw := IntermediateField.subset_adjoin K {x / y, y⁻¹} (Set.mem_insert_of_mem _ rfl)
  refine h.of_mem_adjoin ?_ ?_ ?_ ?_
  · -- `x / y` has order `-q + (q + 1) = 1` at the pole of `x`, so it is not a constant.
    obtain ⟨P, hP, -⟩ := h.existsUnique_ord_x_neg hq
    refine P.transcendental_of_ord_ne_zero ?_
    rw [P.ord_div hx0 hy0, h.ord_x_eq_of_ord_x_neg hq hP, h.ord_y_eq_of_ord_x_neg hq hP]
    omega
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

/-- **The inversion `x ↦ x / y`, `y ↦ 1 / y`** of the Hermitian function field: since
`y⁻¹ ^ q + y⁻¹ = (y + y ^ q) / y ^ (q + 1) = (x / y) ^ (q + 1)`, the pair `(x / y, 1 / y)` again
consists of Hermitian coordinates. -/
noncomputable def inversion : F ≃ₐ[K] F :=
  h.algEquiv (h.invert hq) hq

/-- The inversion maps `x` to `x / y`. -/
@[simp]
theorem inversion_apply_x : h.inversion hq x = x / y :=
  h.algEquiv_apply_x _ hq

/-- The inversion maps `y` to `1 / y`. -/
@[simp]
theorem inversion_apply_y : h.inversion hq y = y⁻¹ :=
  h.algEquiv_apply_y _ hq

/-- The inversion maps `x / y` back to `x`. -/
theorem inversion_apply_div : h.inversion hq (x / y) = x := by
  rw [map_div₀, inversion_apply_x, inversion_apply_y, div_inv_eq_mul,
    div_mul_cancel₀ _ h.transcendental_y.ne_zero]

/-- The inversion maps `1 / y` back to `y`. -/
theorem inversion_apply_inv : h.inversion hq y⁻¹ = y := by
  rw [map_inv₀, inversion_apply_y, inv_inv]

/-- **The inversion is an involution.** -/
@[simp]
theorem inversion_mul_self : h.inversion hq * h.inversion hq = 1 := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl)
  · rw [AlgEquiv.mul_apply, inversion_apply_x, inversion_apply_div, AlgEquiv.one_apply]
  · rw [AlgEquiv.mul_apply, inversion_apply_y, inversion_apply_inv, AlgEquiv.one_apply]

end Automorphisms

section Place

variable {q : ℕ} (h : IsHermitianCoordinates K q x y) (hq : 1 < q)
include h hq

/-- **Automorphisms fixing the pole of `x`**: an automorphism mapping `x` to `c x + a` fixes the
place `P_∞` at which `x` has its pole, since `c x + a` has no other pole. -/
theorem smul_eq_of_apply_x_eq {P : Place K F} (hP : P.ord x < 0) {σ : F ≃ₐ[K] F} {a c : K}
    (hσ : σ x = algebraMap K F c * x + algebraMap K F a) : σ • P = P := by
  refine (h.existsUnique_ord_x_neg hq).unique (not_le.mp fun hx ↦ ?_) hP
  -- If `x` were regular at `σ • P`, so would be `σ x = c x + a`, whose order there is that of `x`
  -- at `P`.
  have hσx := (σ • P).mem_integers_iff_ord_nonneg.mp <| add_mem
    (mul_mem ((σ • P).algebraMap_mem_integers c) ((σ • P).mem_integers_iff_ord_nonneg.mpr hx))
    ((σ • P).algebraMap_mem_integers a)
  rw [← hσ, Place.ord_smul_apply] at hσx
  omega

/-- At the image of `P_∞` under the inversion, `x` vanishes to order `1` and `y` to order
`q + 1`. -/
private theorem ord_inversion_smul {P : Place K F} (hP : P.ord x < 0) :
    (h.inversion hq • P).ord x = 1 ∧ (h.inversion hq • P).ord y = q + 1 := by
  have hx0 := h.transcendental_x.ne_zero
  have hy0 := h.transcendental_y.ne_zero
  have hdiv := Place.ord_smul_apply (h.inversion hq) P (x / y)
  have hinv := Place.ord_smul_apply (h.inversion hq) P y⁻¹
  rw [inversion_apply_div] at hdiv
  rw [inversion_apply_inv] at hinv
  rw [hdiv, hinv, P.ord_div hx0 hy0, P.ord_inv, h.ord_x_eq_of_ord_x_neg hq hP,
    h.ord_y_eq_of_ord_x_neg hq hP]
  constructor <;> ring

end Place

/-- If `f + a` and `f + a'` both vanish at a place, for constants `a` and `a'`, then `a = a'`. This
is `TauCeti.Place.eq_of_valuation_sub_lt_one`, stated with orders. -/
private theorem eq_of_ord_add_pos {Q : Place K F} {f : F} {a a' : K}
    (ha : 0 < Q.ord (f + algebraMap K F a)) (ha' : 0 < Q.ord (f + algebraMap K F a')) : a = a' := by
  have hv {b : K} (hb : 0 < Q.ord (f + algebraMap K F b)) :
      Q.valuation (f - algebraMap K F (-b)) < 1 := by
    rw [map_neg, sub_neg_eq_add]
    exact (Q.valuation_lt_one_iff_ord_pos fun h0 ↦ by simp [h0] at hb).mpr hb
  exact neg_inj.mp (Q.eq_of_valuation_sub_lt_one (hv ha) (hv ha'))

/-- A function `c x + a` determines `c` and `a`, since `x` is transcendental. -/
private theorem eq_and_eq_of_mul_add_eq (hx : Transcendental K x) {a c a' c' : K}
    (he : algebraMap K F c * x + algebraMap K F a = algebraMap K F c' * x + algebraMap K F a') :
    c = c' ∧ a = a' := by
  obtain rfl : c = c' := by
    by_contra hne
    have hne' : algebraMap K F c - algebraMap K F c' ≠ 0 :=
      sub_ne_zero.mpr ((algebraMap K F).injective.ne hne)
    apply hx
    have hxe : x = algebraMap K F ((a' - a) / (c - c')) := by
      rw [map_div₀, map_sub, map_sub, eq_div_iff hne']
      linear_combination he
    rw [hxe]
    exact isAlgebraic_algebraMap _
  exact ⟨rfl, (algebraMap K F).injective (add_left_cancel he)⟩

section Count

variable {p n : ℕ} [ExpChar K p] (h : IsHermitianCoordinates K (p ^ n) x y)
variable {k₀ : Type*} [Field k₀] [Algebra k₀ K]

/-- The elements of a field `k₀` with `q²` elements satisfy `a ^ (q ^ 2) = a` in `K`. -/
private theorem algebraMap_pow_eq_self (hk₀ : Nat.card k₀ = (p ^ n) ^ 2) (a : k₀) :
    algebraMap k₀ K a ^ (p ^ n) ^ 2 = algebraMap k₀ K a := by
  have := finite_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hk₀
  rw [← map_pow, ← hk₀, pow_natCard]

omit [ExpChar K p] in
/-- Translation parameters in `k₀` are translation parameters in `K`. -/
private theorem algebraMap_pow_add_self {a b : k₀} (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    algebraMap k₀ K b ^ p ^ n + algebraMap k₀ K b = algebraMap k₀ K a ^ (p ^ n + 1) := by
  rw [← map_pow, ← map_pow, ← map_add, hab]

omit [ExpChar K p] in
/-- `x + a` has a pole at the pole of `x`. -/
private theorem ord_add_algebraMap_neg {P : Place K F} (hP : P.ord x < 0) (a : K) :
    P.ord (x + algebraMap K F a) < 0 := by
  refine not_le.mp fun hxa ↦ ?_
  have := P.mem_integers_iff_ord_nonneg.mp
    (sub_mem (P.mem_integers_iff_ord_nonneg.mpr hxa) (P.algebraMap_mem_integers a))
  rw [add_sub_cancel_right] at this
  omega

include h

/-- **The stabilizer of the pole of `x`** has at least `q³ (q² - 1)` elements when `K` contains a
field `k₀` with `q²` elements: the scalings by the `q² - 1` nonzero elements of `k₀`, composed
with the `q³` translations with parameters in `k₀`, are pairwise distinct and fix the pole. -/
theorem le_natCard_stabilizer [Finite (F ≃ₐ[K] F)] (hk₀ : Nat.card k₀ = (p ^ n) ^ 2)
    {P : Place K F} (hP : P.ord x < 0) :
    (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) ≤ Nat.card (MulAction.stabilizer (F ≃ₐ[K] F) P) := by
  have hq : 1 < p ^ n := one_lt_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hk₀
  -- The automorphism `x ↦ c x + a`, `y ↦ c ^ (q + 1) y + a ^ q c x + b`.
  let σ (c : k₀ˣ) (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      F ≃ₐ[K] F :=
    h.scaling hq (algebraMap_pow_eq_self hk₀ c) (by simp) *
      h.translation hq (algebraMap_pow_eq_self hk₀ ab.val.1) (algebraMap_pow_add_self ab.property)
  have hσx (c ab) : σ c ab x =
      algebraMap K F (algebraMap k₀ K c) * x + algebraMap K F (algebraMap k₀ K ab.val.1) := by
    simp [σ]
  let f (cab : k₀ˣ × {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      MulAction.stabilizer (F ≃ₐ[K] F) P :=
    ⟨σ cab.1 cab.2, h.smul_eq_of_apply_x_eq hq hP (hσx cab.1 cab.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨c, ⟨a, b⟩, hab⟩ ⟨c', ⟨a', b'⟩, hab'⟩ heq
    have heq' : σ c ⟨(a, b), hab⟩ = σ c' ⟨(a', b'), hab'⟩ := congrArg Subtype.val heq
    -- The values on `x` determine `c` and `a`, and then the values on `y` determine `b`.
    have hx := hσx c ⟨(a, b), hab⟩
    rw [heq', hσx] at hx
    obtain ⟨hc, ha⟩ := eq_and_eq_of_mul_add_eq h.transcendental_x hx
    obtain rfl := Units.ext ((algebraMap k₀ K).injective hc)
    obtain rfl := (algebraMap k₀ K).injective ha
    have hy := congrArg (· y) heq'
    simp only [σ, AlgEquiv.mul_apply, translation_apply_y, map_add, map_mul, AlgEquiv.commutes,
      scaling_apply_x, scaling_apply_y, add_right_inj] at hy
    rw [(algebraMap K F).injective.eq_iff, (algebraMap k₀ K).injective.eq_iff] at hy
    subst hy
    rfl
  calc (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1)
    _ = Nat.card (k₀ˣ × {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) := by
      rw [Nat.card_prod, Nat.card_units, hk₀, FiniteField.natCard_pow_add_self_eq_pow_succ hk₀,
        mul_comm]
    _ ≤ _ := Nat.card_le_card_of_injective f hf

/-- **The orbit of the pole of `x`** has at least `q³ + 1` elements when `K` contains a field
`k₀` with `q²` elements: besides the pole itself, it contains, for each of the `q³` translations
`σ_{a,b}` with parameters in `k₀`, the image under `σ_{a,b}` and the inversion, at which `x + a`
and `y + a ^ q x + b` vanish. -/
theorem le_ncard_orbit [Finite (F ≃ₐ[K] F)] (hk₀ : Nat.card k₀ = (p ^ n) ^ 2)
    {P : Place K F} (hP : P.ord x < 0) :
    (p ^ n) ^ 3 + 1 ≤ (MulAction.orbit (F ≃ₐ[K] F) P).ncard := by
  have := finite_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hk₀
  have hq : 1 < p ^ n := one_lt_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hk₀
  have := (Finite.finite_mulAction_orbit (M := F ≃ₐ[K] F) P).to_subtype
  let τ (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) : F ≃ₐ[K] F :=
    h.translation hq (algebraMap_pow_eq_self hk₀ ab.val.1) (algebraMap_pow_add_self ab.property) *
      h.inversion hq
  -- At `τ_{a,b} • P`, both `x + a` and `y + a ^ q x + b` vanish.
  have hτ (ab : {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      0 < (τ ab • P).ord (x + algebraMap K F (algebraMap k₀ K ab.val.1)) ∧
        0 < (τ ab • P).ord (y + algebraMap K F (algebraMap k₀ K ab.val.1 ^ p ^ n) * x +
          algebraMap K F (algebraMap k₀ K ab.val.2)) := by
    obtain ⟨hx, hy⟩ := h.ord_inversion_smul hq hP
    have htx := Place.ord_smul_apply (h.translation hq (algebraMap_pow_eq_self hk₀ ab.val.1)
      (algebraMap_pow_add_self ab.property)) (h.inversion hq • P) x
    have hty := Place.ord_smul_apply (h.translation hq (algebraMap_pow_eq_self hk₀ ab.val.1)
      (algebraMap_pow_add_self ab.property)) (h.inversion hq • P) y
    rw [translation_apply_x, ← mul_smul] at htx
    rw [translation_apply_y, ← mul_smul] at hty
    exact ⟨htx ▸ hx ▸ one_pos, by rw [hty, hy]; positivity⟩
  let g (o : Option {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) :
      MulAction.orbit (F ≃ₐ[K] F) P :=
    o.elim ⟨P, MulAction.mem_orbit_self P⟩ fun ab ↦ ⟨τ ab • P, MulAction.mem_orbit P (τ ab)⟩
  have hg : Function.Injective g := by
    rintro (_ | ⟨⟨a, b⟩, hab⟩) (_ | ⟨⟨a', b'⟩, hab'⟩) heq
    · rfl
    · have hQ : P = τ ⟨(a', b'), hab'⟩ • P := congrArg Subtype.val heq
      have := (hτ ⟨(a', b'), hab'⟩).1
      rw [← hQ] at this
      exact absurd this (ord_add_algebraMap_neg hP _).not_gt
    · have hQ : τ ⟨(a, b), hab⟩ • P = P := congrArg Subtype.val heq
      have := (hτ ⟨(a, b), hab⟩).1
      rw [hQ] at this
      exact absurd this (ord_add_algebraMap_neg hP _).not_gt
    · have hQ : τ ⟨(a, b), hab⟩ • P = τ ⟨(a', b'), hab'⟩ • P := congrArg Subtype.val heq
      obtain ⟨hxa, hyb⟩ := hτ ⟨(a, b), hab⟩
      obtain ⟨hxa', hyb'⟩ := hτ ⟨(a', b'), hab'⟩
      rw [← hQ] at hxa' hyb'
      obtain rfl := (algebraMap k₀ K).injective (eq_of_ord_add_pos hxa hxa')
      obtain rfl := (algebraMap k₀ K).injective (eq_of_ord_add_pos hyb hyb')
      rfl
  calc (p ^ n) ^ 3 + 1
    _ = Nat.card (Option {ab : k₀ × k₀ // ab.2 ^ p ^ n + ab.2 = ab.1 ^ (p ^ n + 1)}) := by
      rw [Finite.card_option, FiniteField.natCard_pow_add_self_eq_pow_succ hk₀]
    _ ≤ Nat.card (MulAction.orbit (F ≃ₐ[K] F) P) := Nat.card_le_card_of_injective g hg
    _ = _ := Nat.card_coe_set_eq _

/-- **A lower bound for the automorphism group of the Hermitian function field**: if `K`
contains a field `k₀` with `q²` elements and `F / K` has finitely many automorphisms, it has at
least `q³ (q² - 1) (q³ + 1)` of them, the order of `PGU₃(q)`. By the orbit-stabilizer theorem
this is `TauCeti.IsHermitianCoordinates.le_natCard_stabilizer` times
`TauCeti.IsHermitianCoordinates.le_ncard_orbit`. -/
theorem le_natCard_algEquiv [Finite (F ≃ₐ[K] F)] (hk₀ : Nat.card k₀ = (p ^ n) ^ 2) :
    (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) * ((p ^ n) ^ 3 + 1) ≤ Nat.card (F ≃ₐ[K] F) := by
  obtain ⟨P, hP, -⟩ := h.existsUnique_ord_x_neg
    (one_lt_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hk₀)
  rw [← (MulAction.stabilizer (F ≃ₐ[K] F) P).card_mul_index, MulAction.index_stabilizer]
  exact Nat.mul_le_mul (h.le_natCard_stabilizer hk₀ hP) (h.le_ncard_orbit hk₀ hP)

end Count


end TauCeti.IsHermitianCoordinates
