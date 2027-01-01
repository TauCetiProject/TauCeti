/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moderate growth with respect to a height

The bound for an automorphic form is a constant times a nonnegative real power of
the chosen height. For a nonnegative height, bounds with a common exponent for a
family of derivatives are expressed by `∀ i, f i =O[⊤] fun x ↦ H x ^ n`. The
constant can depend on the derivative. No smoothness or
bounds on derivatives are part of the single-function condition.

* `TauCeti.HasModerateGrowth.iff_nat` allows natural exponents for heights at least one,
  in the form used for adelic unitary groups, and `TauCeti.HasModerateGrowth.exists_nonneg_nat`
  gives them with a nonnegative constant.
* `TauCeti.HasModerateGrowth.height_change` compares polynomially equivalent heights.
* `TauCeti.HasModerateGrowth.exists_rpow_isBigO_pow` bounds every real power of a height by a
  power of a height which bounds it polynomially.
* `Asymptotics.IsBigO.comp_mul_right_rpow` keeps the exponent for submultiplicative
  heights. A polynomial multiplication bound may increase it.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601,
  §§2.5.7–2.5.8, p. 18, for uniform moderate growth on adelic quotients
  and the action by right translation.
-/

public section

open Asymptotics Filter

variable {X Y V W U : Type*} {H H' : X → ℝ} {F : Y → ℝ}
  {f : X → V} {g : X → W} {u : X → U} {n m : ℝ}

namespace Asymptotics.IsBigO

section Norm

variable [Norm V]

/-- If translation raises the height by at most a power `m`, it takes a bound of
order `n` to one of order `m * n`. The constant may depend on the translating element. -/
theorem comp_mul_right_rpow_of_le [Mul X] (hf : f =O[⊤] fun x ↦ H x ^ n)
    (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (y : X) {D : ℝ} (hy : ∀ x, H (x * y) ≤ D * H x ^ m) :
    (fun x ↦ f (x * y)) =O[⊤] fun x ↦ H x ^ (m * n) := by
  refine hf.comp_rpow (φ := fun x ↦ x * y) hn tendsto_top
    (isBigO_of_le' ⊤ (c := D) fun x ↦ ?_) (.of_forall hH)
  simpa only [Function.comp_apply, Real.norm_of_nonneg (hH _),
    Real.norm_of_nonneg (Real.rpow_nonneg (hH _) _)] using hy x

/-- Right translation preserves the exponent for a nonnegative submultiplicative height. -/
theorem comp_mul_right_rpow [Mul X] (hf : f =O[⊤] fun x ↦ H x ^ n)
    (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    (fun x ↦ f (x * y)) =O[⊤] fun x ↦ H x ^ n := by
  simpa using hf.comp_mul_right_rpow_of_le (m := 1) hn hH y (D := H y)
    (fun x ↦ by simpa [mul_comm] using hmul x y)

end Norm

end Asymptotics.IsBigO

namespace TauCeti

section Norm

variable [Norm V]

/-- A bound by a nonnegative constant times a nonnegative real power of the height.
For arbitrary real-valued `H` this uses the signed real power itself. For nonnegative
heights it is equivalent to a big-O estimate on the whole domain. -/
def HasModerateGrowth (H : X → ℝ) (f : X → V) : Prop :=
  ∃ n : ℝ, 0 ≤ n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n

/-- Moderate growth means that a single nonnegative real exponent and a nonnegative
constant give the growth inequality at every point. -/
theorem hasModerateGrowth_iff :
    HasModerateGrowth H f ↔ ∃ n : ℝ, 0 ≤ n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n :=
  Iff.rfl

namespace HasModerateGrowth

/-- A moderate growth bound gives a global big-O estimate even for a signed height. -/
theorem isBigO (hf : HasModerateGrowth H f) :
    ∃ n : ℝ, 0 ≤ n ∧ f =O[⊤] fun x ↦ H x ^ n := by
  obtain ⟨n, hn, C, hC, h⟩ := hf
  exact ⟨n, hn, isBigO_of_le' ⊤ (c := C) fun x ↦
    (h x).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC)⟩

/-- For a nonnegative height, moderate growth is a global big-O bound by some
nonnegative real power of the height. -/
theorem iff_isBigO (hH : ∀ x, 0 ≤ H x) :
    HasModerateGrowth H f ↔ ∃ n : ℝ, 0 ≤ n ∧ f =O[⊤] fun x ↦ H x ^ n := by
  refine ⟨isBigO, ?_⟩
  rintro ⟨n, hn, h⟩
  obtain ⟨C, hC, hc⟩ := h.exists_nonneg
  refine ⟨n, hn, C, hC, fun x ↦ ?_⟩
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hH x) n)] using eventually_top.mp hc.bound x

/-- For heights at least one, moderate growth amounts to a bound with a natural
exponent. The bounding constant can be any real number. -/
theorem iff_nat (hH : ∀ x, 1 ≤ H x) :
    HasModerateGrowth H f ↔ ∃ (C : ℝ) (n : ℕ), ∀ x, ‖f x‖ ≤ C * H x ^ n := by
  have h₀ x := zero_le_one.trans (hH x)
  rw [iff_isBigO h₀]
  constructor
  · rintro ⟨m, _, hm⟩
    obtain ⟨n, hn⟩ := exists_nat_ge m
    obtain ⟨C, h⟩ := isBigO_top.mp (hm.rpow_right_of_le (.of_forall hH) hn)
    exact ⟨C, n, fun x ↦ by
      simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (h₀ x) n)] using h x⟩
  · rintro ⟨C, n, h⟩
    refine ⟨n, Nat.cast_nonneg _, isBigO_of_le' ⊤ (c := C) fun x ↦ ?_⟩
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (h₀ x) n)] using h x

/-- For heights at least one, moderate growth gives a bound with a natural exponent and a
nonnegative constant. -/
theorem exists_nonneg_nat (hf : HasModerateGrowth H f) (hH : ∀ x, 1 ≤ H x) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n := by
  obtain ⟨C, n, h⟩ := (iff_nat hH).1 hf
  exact ⟨max C 0, n, le_max_right _ _, fun x ↦ (h x).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans (hH x)) _)⟩

/-- A map of moderate height growth pulls back functions of moderate growth when
the source height is nonnegative. -/
theorem comp (hf : HasModerateGrowth H f)
    {φ : Y → X} (hφ : HasModerateGrowth F (H ∘ φ)) (hF : ∀ y, 0 ≤ F y) :
    HasModerateGrowth F (f ∘ φ) := by
  obtain ⟨n, hn, hf⟩ := hf.isBigO
  obtain ⟨m, hm, hφ⟩ := hφ.isBigO
  exact (iff_isBigO hF).mpr ⟨m * n, mul_nonneg hm hn,
    hf.comp_rpow hn tendsto_top hφ (.of_forall hF)⟩

/-- Moderate growth can be tested after composing the height and the function with a surjective
map. -/
theorem comp_surjective_iff {φ : Y → X} (hφ : Function.Surjective φ) :
    HasModerateGrowth (H ∘ φ) (f ∘ φ) ↔ HasModerateGrowth H f := by
  simp only [hasModerateGrowth_iff, Function.comp_apply]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    (hφ.forall (p := fun x ↦ ‖f x‖ ≤ C * H x ^ n)).symm

/-- Polynomially equivalent nonnegative heights give the same growth condition. -/
theorem height_change (hH : ∀ x, 0 ≤ H x) (hH' : ∀ x, 0 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    HasModerateGrowth H f ↔ HasModerateGrowth H' f :=
  ⟨fun hf ↦ hf.comp (φ := id) h hH', fun hf ↦ hf.comp (φ := id) h' hH⟩

/-- If a height `H` which is at least one is polynomially bounded by `H'`, every real power of `H`
is bounded by a natural power of `H'`. No sign condition on `H'` is needed. -/
theorem exists_rpow_isBigO_pow (hH : ∀ x, 1 ≤ H x) (h : HasModerateGrowth H' H) (r : ℝ) :
    ∃ k : ℕ, (fun x ↦ H x ^ r) =O[⊤] fun x ↦ H' x ^ k := by
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 h
  -- An even integer exponent for `H'` does not see the sign of `H'`.
  obtain ⟨j, k, hrj, hj, hk⟩ : ∃ (j : ℝ) (k : ℕ), r ≤ j ∧ 0 ≤ j ∧ n * j = (2 * k : ℕ) := by
    rcases hn.eq_or_lt with rfl | hn
    · exact ⟨max r 0, 0, le_max_left _ _, le_max_right _ _, by simp⟩
    · obtain ⟨k, hk⟩ := exists_nat_ge (r * n)
      refine ⟨2 * k / n, k, (le_div_iff₀ hn).2 ?_, by positivity, ?_⟩
      · linarith [k.cast_nonneg (α := ℝ)]
      push_cast
      field_simp
  have hO : H =O[⊤] fun x ↦ |H' x| ^ n := isBigO_of_le' ⊤ (c := C) fun x ↦ (h x).trans <|
    mul_le_mul_of_nonneg_left (((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)).trans
      (Real.le_norm_self _)) hC
  refine ⟨2 * k, ((isBigO_refl _ _).rpow_right_of_le (.of_forall hH) hrj).trans ?_⟩
  have := (isBigO_refl (fun x ↦ H x ^ j) ⊤).comp_rpow (φ := id) hj tendsto_top hO
    (.of_forall fun x ↦ abs_nonneg _)
  simpa only [Function.comp_id, hk, Real.rpow_natCast, (even_two_mul k).pow_abs] using this

/-- Right translation preserves moderate growth if it raises the nonnegative height
by at most a nonnegative power, up to a constant. -/
theorem comp_mul_right_of_le [Mul X] (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) (y : X) {D : ℝ} (hm : 0 ≤ m) (hy : ∀ x, H (x * y) ≤ D * H x ^ m) :
    HasModerateGrowth H (fun x ↦ f (x * y)) := by
  obtain ⟨n, hn, hf⟩ := hf.isBigO
  exact (iff_isBigO hH).mpr ⟨m * n, mul_nonneg hm hn, hf.comp_mul_right_rpow_of_le hn hH y hy⟩

/-- Right translation preserves moderate growth for a nonnegative submultiplicative height. -/
theorem comp_mul_right [Mul X] (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    HasModerateGrowth H (fun x ↦ f (x * y)) := by
  obtain ⟨n, hn, hf⟩ := hf.isBigO
  exact (iff_isBigO hH).mpr ⟨n, hn, hf.comp_mul_right_rpow hn hH hmul y⟩

/-- Domination in norm by a function of moderate growth implies moderate growth. -/
theorem of_norm_le [Norm W] (hf : HasModerateGrowth H f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    HasModerateGrowth H g := by
  obtain ⟨n, hn, C, hC, h'⟩ := hf
  exact ⟨n, hn, C, hC, fun x ↦ (h x).trans (h' x)⟩

/-- A function dominated by a product of two functions of moderate growth
has moderate growth for any nonnegative height. -/
theorem of_norm_le_mul [SeminormedAddGroup W] [Norm U]
    (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g) (hH : ∀ x, 0 ≤ H x)
    (h : ∀ x, ‖u x‖ ≤ ‖f x‖ * ‖g x‖) : HasModerateGrowth H u := by
  obtain ⟨n, hn, hf⟩ := hf.isBigO
  obtain ⟨m, hm, hg⟩ := hg.isBigO
  exact (iff_isBigO hH).mpr ⟨n + m, add_nonneg hn hm,
    hf.rpow_of_norm_le_mul hg (.of_forall hH) (.of_forall h)⟩

/-- Every bounded function has moderate growth for every height. -/
theorem of_bounded {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : HasModerateGrowth H f :=
  ⟨0, le_rfl, max C 0, le_max_right _ _, fun x ↦ by simpa using (h x).trans (le_max_left C 0)⟩

/-- All constant functions have moderate growth. -/
@[simp] theorem const (v : V) : HasModerateGrowth H (fun _ ↦ v) :=
  of_bounded (C := ‖v‖) fun _ ↦ le_rfl

/-- The zero function has moderate growth for every height, even if the norm
of the zero element is not zero. -/
@[simp] theorem zero [Zero V] : HasModerateGrowth H (0 : X → V) :=
  .const 0

/-- A nonnegative height has moderate growth in itself. -/
theorem height (hH : ∀ x, 0 ≤ H x) : HasModerateGrowth H H :=
  ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ by simp [Real.norm_of_nonneg (hH x)]⟩

/-- For a nonnegative height, a nonnegative real power of a real function of moderate growth has
moderate growth. -/
theorem rpow_const {a : X → ℝ} (ha : HasModerateGrowth H a) (hH : ∀ x, 0 ≤ H x) {r : ℝ}
    (hr : 0 ≤ r) : HasModerateGrowth H fun x ↦ a x ^ r := by
  have h : HasModerateGrowth (fun x ↦ |a x|) fun x ↦ a x ^ r := ⟨r, hr, 1, zero_le_one, fun x ↦ by
    simpa using Real.abs_rpow_le_abs_rpow (a x) r⟩
  exact h.comp (φ := id) (ha.of_norm_le fun x ↦ by simp) hH

end HasModerateGrowth

end Norm

namespace HasModerateGrowth

section SeminormedAddGroup

variable [SeminormedAddGroup V] {g : X → V}
  {R : Type*} [SeminormedAddGroup R] [SMulZeroClass R V] [IsBoundedSMul R V]

/-- For heights at least one the sum has moderate growth, even when the
exponents for the two functions differ. -/
theorem add (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g)
    (hH : ∀ x, 1 ≤ H x) : HasModerateGrowth H (f + g) := by
  obtain ⟨n, hn, hf⟩ := (hf.of_norm_le (g := fun x ↦ ‖f x‖) (by simp)).isBigO
  obtain ⟨m, _, hg⟩ := (hg.of_norm_le (g := fun x ↦ ‖g x‖) (by simp)).isBigO
  refine (iff_isBigO (fun x ↦ zero_le_one.trans (hH x))).mpr ⟨max n m,
    hn.trans (le_max_left _ _), ?_⟩
  exact (IsBigO.of_norm_le (fun x ↦ norm_add_le (f x) (g x))).trans
    ((hf.rpow_right_of_le (.of_forall hH) (le_max_left _ _)).add
      (hg.rpow_right_of_le (.of_forall hH) (le_max_right _ _)))

/-- Negation preserves moderate growth for any height. -/
theorem neg (hf : HasModerateGrowth H f) : HasModerateGrowth H (-f) :=
  hf.of_norm_le fun x ↦ (norm_neg (f x)).le

/-- For heights at least one, moderate growth is closed under subtraction. -/
theorem sub (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g)
    (hH : ∀ x, 1 ≤ H x) : HasModerateGrowth H (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hH

/-- Multiplying by a fixed scalar preserves moderate growth. -/
theorem const_smul (hf : HasModerateGrowth H f) (r : R) :
    HasModerateGrowth H (r • f) := by
  obtain ⟨n, hn, C, hC, hf⟩ := hf
  refine ⟨n, hn, ‖r‖ * C, mul_nonneg (norm_nonneg _) hC, fun x ↦ ?_⟩
  rw [mul_assoc]
  exact (norm_smul_le r (f x)).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))

/-- A scalar function of moderate growth times a function of moderate growth has
moderate growth for a nonnegative height. -/
theorem smul {a : X → R} (ha : HasModerateGrowth H a) (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) : HasModerateGrowth H (a • f) :=
  ha.of_norm_le_mul hf hH fun x ↦ norm_smul_le (a x) (f x)

end SeminormedAddGroup

/-- Products preserve moderate growth for a nonnegative height. -/
theorem mul {R : Type*} [NonUnitalSeminormedRing R] {a b : X → R}
    (ha : HasModerateGrowth H a) (hb : HasModerateGrowth H b) (hH : ∀ x, 0 ≤ H x) :
    HasModerateGrowth H (a * b) :=
  ha.of_norm_le_mul hb hH fun x ↦ norm_mul_le (a x) (b x)

end HasModerateGrowth

end TauCeti
