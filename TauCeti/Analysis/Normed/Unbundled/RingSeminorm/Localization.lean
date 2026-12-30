/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Localization.Defs

/-!
# Extending a ring seminorm to a localization

Let `p` be a ring seminorm on a commutative ring `R` and `M` a submonoid of `R` whose elements
scale `p`: for every `m ∈ M` there is `c > 0` with `p (m a) = c p(a)` for all `a`. Then `p` extends
to a ring seminorm `RingSeminorm.localization p S H` on the localization `S` of `R` at `M`, with
value `p a / c` at `a / m`. The extension is nonarchimedean, power-multiplicative or definite if
`p` is.

For a multiplicative seminorm that does not vanish on `M` this is
`MulRingSeminorm.localization`. The version here applies to seminorms that are only
submultiplicative, such as the maximum of two Gauss norms, for which some elements are nevertheless
multiplicative. The scaling factors are part of the hypothesis, rather than being the values `p m`,
so that the zero seminorm, for instance on the zero ring, is allowed.

## Main definitions and results

* `RingSeminorm.localization`: the extension of `p` to the localization.
* `RingSeminorm.localization_eq_div`: its value at a fraction, which characterizes it.
* `RingSeminorm.localization_algebraMap`: it restricts to `p`.
* `RingSeminorm.localization_algebraMap_mul`: an element that scales `p` scales the extension.
* `RingSeminorm.map_units_inv_pow_mul_of_forall_map_mul_eq`: if a unit scales the seminorm by `c`,
  then the powers of its inverse scale it by the powers of `c⁻¹`.
* `RingSeminorm.exists_forall_map_mul_eq_of_mem_powers`: the hypothesis on `M` holds for the powers
  of an element that scales `p`.
-/

public section

namespace RingSeminorm

variable {R : Type*} [CommRing R] (p : RingSeminorm R)

variable {p} in
/-- If `x` scales the seminorm `p` by `c`, then `x ^ n` scales it by `c ^ n`. -/
theorem map_pow_mul_of_forall_map_mul_eq {x : R} {c : ℝ} (h : ∀ a, p (x * a) = c * p a) (n : ℕ)
    (a : R) : p (x ^ n * a) = c ^ n * p a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, ih, h, pow_succ, mul_assoc]

variable {p} in
/-- If a unit `u` scales the seminorm `p` by `c`, then `u⁻¹ ^ n` scales it by `c⁻¹ ^ n`. -/
theorem map_units_inv_pow_mul_of_forall_map_mul_eq {u : Rˣ} {c : ℝ}
    (h : ∀ a, p (u * a) = c * p a) (n : ℕ) (a : R) :
    p (((u⁻¹ ^ n : Rˣ) : R) * a) = c⁻¹ ^ n * p a := by
  rw [Units.val_pow_eq_pow_val]
  refine map_pow_mul_of_forall_map_mul_eq (fun b ↦ ?_) n a
  have hb (b : R) : p b = c * p ((u⁻¹ : Rˣ) * b) := by rw [← h, Units.mul_inv_cancel_left]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [hb (_ * b), zero_mul, inv_zero, zero_mul]
  · rw [hb b, inv_mul_cancel_left₀ hc]

variable {p} in
/-- If `x` scales the seminorm `p` by a positive factor, so does every power of `x`. This is the
hypothesis of `RingSeminorm.localization` for the localization away from `x`. -/
theorem exists_forall_map_mul_eq_of_mem_powers {x : R} {c : ℝ} (hc : 0 < c)
    (h : ∀ a, p (x * a) = c * p a) :
    ∀ m ∈ Submonoid.powers x, ∃ c : ℝ, 0 < c ∧ ∀ a, p (m * a) = c * p a := by
  rintro _ ⟨n, rfl⟩
  exact ⟨c ^ n, pow_pos hc n, map_pow_mul_of_forall_map_mul_eq h n⟩

variable {M : Submonoid R} (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The function underlying `RingSeminorm.localization`. The factor `p 1` is `1` for a
power-multiplicative nonzero `p`; in general, `m` scales `p` by `p m / p 1` if `p ≠ 0`. -/
private noncomputable def localizationFun (M : Submonoid R) [IsLocalization M S] (x : S) : ℝ :=
  p (IsLocalization.sec M x).1 * p 1 / p (IsLocalization.sec M x).2

variable {S}

private theorem localizationFun_eq_div (H : ∀ m ∈ M, ∃ c : ℝ, 0 < c ∧ ∀ a, p (m * a) = c * p a)
    {x : S} {a m : R} {c : ℝ} (hc : c ≠ 0) (h : ∀ b, p (m * b) = c * p b)
    (hx : x * algebraMap R S m = algebraMap R S a) : localizationFun p S M x = p a / c := by
  have hsec := IsLocalization.sec_spec M x
  rw [localizationFun]
  generalize IsLocalization.sec M x = y at hsec ⊢
  obtain ⟨b, n⟩ := y
  obtain ⟨d, hd, hn⟩ := H n n.property
  obtain ⟨⟨k, hk⟩, hkab⟩ := IsLocalization.exists_of_eq (M := M) (S := S) (x := m * b)
    (y := n * a) (by rw [map_mul, map_mul, ← hsec, ← hx]; ring)
  obtain ⟨e, he, hk⟩ := H k hk
  have key : c * p b = d * p a := by
    have := congrArg p hkab
    rwa [hk, hk, h, hn, mul_right_inj' he.ne'] at this
  have h1 : p (n : R) = d * p 1 := by simpa using hn 1
  rcases eq_or_ne (p 1) 0 with h0 | h0
  · have hz (z : R) : p z = 0 :=
      (by simpa [h0] using map_mul_le_mul p z 1 : p z ≤ 0).antisymm (apply_nonneg p z)
    simp [hz]
  · rw [h1, mul_div_mul_right _ _ h0, div_eq_div_iff hd.ne' hc, mul_comm, key, mul_comm]

variable (S) in
/-- **The extension of a ring seminorm to a localization.** Suppose that every `m ∈ M` scales the
ring seminorm `p` on `R` by some `c > 0`, that is, `p (m a) = c p(a)` for all `a`. The extension of
`p` to the localization `S` of `R` at `M` has value `p a / c` at `a / m`
(`RingSeminorm.localization_eq_div`). -/
noncomputable def localization
    (H : ∀ m ∈ M, ∃ c : ℝ, 0 < c ∧ ∀ a, p (m * a) = c * p a) : RingSeminorm S where
  toFun := localizationFun p S M
  map_zero' := by
    simpa using localizationFun_eq_div p H (x := (0 : S)) (a := 0) (m := 1) one_ne_zero (by simp)
      (by simp)
  add_le' x y := by
    obtain ⟨a, b, d, hx, hy⟩ := IsLocalization.surj₂ M S x y
    obtain ⟨c, hc, h⟩ := H d d.property
    rw [localizationFun_eq_div p H hc.ne' h hx, localizationFun_eq_div p H hc.ne' h hy,
      localizationFun_eq_div p H hc.ne' h (by rw [add_mul, hx, hy, map_add]), ← add_div]
    gcongr
    exact map_add_le_add p a b
  neg' x := by
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
    obtain ⟨c, hc, h⟩ := H d d.property
    rw [localizationFun_eq_div p H hc.ne' h hx,
      localizationFun_eq_div p H hc.ne' h (by rw [neg_mul, hx, map_neg]), map_neg_eq_map]
  mul_le' x y := by
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
    obtain ⟨⟨b, e⟩, hy⟩ := IsLocalization.surj M y
    obtain ⟨c, hc, h⟩ := H d d.property
    obtain ⟨c', hc', h'⟩ := H e e.property
    rw [localizationFun_eq_div p H hc.ne' h hx, localizationFun_eq_div p H hc'.ne' h' hy,
      localizationFun_eq_div p H (m := d * e) (a := a * b) (mul_pos hc hc').ne'
        (fun z ↦ by rw [mul_assoc, h, h', mul_assoc])
        (by rw [map_mul, map_mul, ← hx, ← hy]; ring), div_mul_div_comm]
    gcongr
    exact map_mul_le_mul p a b

variable (H : ∀ m ∈ M, ∃ c : ℝ, 0 < c ∧ ∀ a, p (m * a) = c * p a)

/-- **The value of the extended seminorm at a fraction**: if `x m = a` in the localization, and `m`
scales `p` by `c`, then the value at `x` is `p a / c`. -/
theorem localization_eq_div {x : S} {a m : R} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ b, p (m * b) = c * p b) (hx : x * algebraMap R S m = algebraMap R S a) :
    p.localization S H x = p a / c :=
  localizationFun_eq_div p H hc h hx

/-- The extension of `p` to the localization restricts to `p`. -/
@[simp]
theorem localization_algebraMap (a : R) : p.localization S H (algebraMap R S a) = p a := by
  simpa using localization_eq_div p H (x := algebraMap R S a) (a := a) (m := 1) one_ne_zero
    (by simp) (by simp)

/-- The extension of `p` to the localization has value `p a / c` at `a / m`, if `m` scales `p`
by `c`. -/
theorem localization_mk' {a : R} {m : M} {c : ℝ} (h : ∀ b, p (m * b) = c * p b) :
    p.localization S H (IsLocalization.mk' S a m) = p a / c := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨d, hd, hm⟩ := H m m.property
    have ha : p a = 0 := by simpa [hd.ne'] using (hm a).symm.trans (h a)
    simp [localization_eq_div p H hd.ne' hm (IsLocalization.mk'_spec S a m), ha]
  · exact localization_eq_div p H hc h (IsLocalization.mk'_spec S a m)

/-- An element of `R` that scales `p` by `c` scales the extension of `p` to the localization
by `c`. -/
theorem localization_algebraMap_mul {b : R} {c : ℝ} (h : ∀ a, p (b * a) = c * p a) (x : S) :
    p.localization S H (algebraMap R S b * x) = c * p.localization S H x := by
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨c', hc', h'⟩ := H d d.property
  rw [localization_eq_div p H hc'.ne' h' hx, localization_eq_div p H (a := b * a) hc'.ne' h'
    (by rw [mul_assoc, hx, map_mul]), h, mul_div_assoc]

/-- The extension of a nonarchimedean ring seminorm to a localization is nonarchimedean. -/
theorem isNonarchimedean_localization (hp : IsNonarchimedean p) :
    IsNonarchimedean (p.localization S H) := fun x y ↦ by
  obtain ⟨a, b, d, hx, hy⟩ := IsLocalization.surj₂ M S x y
  obtain ⟨c, hc, h⟩ := H d d.property
  rw [localization_eq_div p H hc.ne' h hx, localization_eq_div p H hc.ne' h hy,
    localization_eq_div p H hc.ne' h (by rw [add_mul, hx, hy, map_add]), max_div_div_right hc.le]
  gcongr
  exact hp a b

/-- The extension of a power-multiplicative ring seminorm to a localization is
power-multiplicative. -/
theorem isPowMul_localization (hp : IsPowMul p) : IsPowMul (p.localization S H) := fun x n hn ↦ by
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨c, hc, h⟩ := H d d.property
  rw [localization_eq_div p H hc.ne' h hx, localization_eq_div p H (a := a ^ n) (pow_pos hc n).ne'
    (map_pow_mul_of_forall_map_mul_eq h n) (by rw [map_pow, ← mul_pow, hx, map_pow]), hp a hn,
    div_pow]

/-- If `p` is a norm, so is its extension to a localization. -/
theorem localization_eq_zero_iff (hp : ∀ a, p a = 0 → a = 0) {x : S} :
    p.localization S H x = 0 ↔ x = 0 := by
  refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ by rw [hx0, map_zero]⟩
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨c, hc, h⟩ := H d d.property
  rw [localization_eq_div p H hc.ne' h hx, div_eq_zero_iff, or_iff_left hc.ne'] at hx0
  rw [hp a hx0, map_zero] at hx
  exact (IsLocalization.map_units S d).mul_left_eq_zero.1 hx

end RingSeminorm
