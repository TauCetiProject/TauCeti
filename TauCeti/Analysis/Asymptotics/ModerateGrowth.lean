/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moderate growth with respect to a height

The bound for an automorphic form is a constant times a nonnegative real power of
the chosen height. Keeping track of the exponent lets one use the same exponent
for a family of derivatives while allowing different constants. No smoothness or
bounds on derivatives are part of the single-function condition.

* `TauCeti.HasModerateGrowth.iff_nat` allows natural exponents for heights at least one,
  in the form used for adelic unitary groups.
* `TauCeti.HasModerateGrowth.height_change` compares polynomially equivalent heights.
* `TauCeti.HasModerateGrowthOfOrder.comp_mul_right` keeps the exponent for submultiplicative
  heights. A polynomial multiplication bound may increase it.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601,
  §§2.5.7–2.5.8, p. 18, for uniform moderate growth on adelic quotients
  and the action by right translation.
-/

public section

open Asymptotics Filter

namespace TauCeti

variable {X Y V : Type*}

section Norm

variable [Norm V] {H H' : X → ℝ} {F : Y → ℝ} {f : X → V} {n m : ℝ}

/-- A uniform bound of order `n` in the height `H`. The intended heights are
nonnegative. At negative values the formula uses `Real.rpow`, which can have
either sign and loses the usual polynomial interpretation. -/
def HasModerateGrowthOfOrder (H : X → ℝ) (n : ℝ) (f : X → V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n

/-- A bound of some nonnegative real order. For heights at least one this
is a polynomial growth condition. Negative values use the signed convention
of `Real.rpow` as in `HasModerateGrowthOfOrder`. -/
def HasModerateGrowth (H : X → ℝ) (f : X → V) : Prop :=
  ∃ n : ℝ, 0 ≤ n ∧ HasModerateGrowthOfOrder H n f

/-- The defining inequality, with a nonnegative constant independent of `x`. -/
theorem hasModerateGrowthOfOrder_iff :
    HasModerateGrowthOfOrder H n f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n :=
  Iff.rfl

/-- The order in the growth condition may be any nonnegative real number. -/
theorem hasModerateGrowth_iff :
    HasModerateGrowth H f ↔ ∃ n : ℝ, 0 ≤ n ∧ HasModerateGrowthOfOrder H n f :=
  Iff.rfl

/-- A bound of a prescribed nonnegative order gives moderate growth. -/
theorem HasModerateGrowthOfOrder.hasModerateGrowth (hf : HasModerateGrowthOfOrder H n f)
    (hn : 0 ≤ n) : HasModerateGrowth H f :=
  hasModerateGrowth_iff.mpr ⟨n, hn, hf⟩

/-- For heights at least one, a bound of any larger order also holds. -/
theorem HasModerateGrowthOfOrder.mono (hf : HasModerateGrowthOfOrder H n f)
    (hH : ∀ x, 1 ≤ H x) (hnm : n ≤ m) : HasModerateGrowthOfOrder H m f := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, fun x ↦ (h x).trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hH x) hnm) hC⟩

/-- For nonnegative heights the sign of a supplied bounding constant is immaterial. -/
theorem HasModerateGrowthOfOrder.of_bound (hH : ∀ x, 0 ≤ H x)
    {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C * H x ^ n) : HasModerateGrowthOfOrder H n f :=
  ⟨max C 0, le_max_right _ _, fun x ↦ (h x).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hH x) _)⟩

/-- A bound of order `n` implies a global big-O estimate, even for signed heights. -/
theorem HasModerateGrowthOfOrder.isBigO (hf : HasModerateGrowthOfOrder H n f) :
    f =O[⊤] fun x ↦ H x ^ n := by
  obtain ⟨C, hC, h⟩ := hasModerateGrowthOfOrder_iff.mp hf
  exact isBigO_top.mpr ⟨C, fun x ↦ (h x).trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC)⟩

/-- For nonnegative heights, the bound at every point is big-O at the top filter. -/
theorem HasModerateGrowthOfOrder.iff_isBigO (hH : ∀ x, 0 ≤ H x) :
    HasModerateGrowthOfOrder H n f ↔ f =O[⊤] fun x ↦ H x ^ n := by
  refine ⟨fun h ↦ h.isBigO, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBigO_top.mp h
  exact .of_bound hH (C := C) fun x ↦ by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hH x) n)] using hC x

/-- For heights at least one, moderate growth is equivalent to a bound
`‖f x‖ ≤ C * H x ^ n` with a natural exponent and an arbitrary real constant. -/
theorem HasModerateGrowth.iff_nat (hH : ∀ x, 1 ≤ H x) :
    HasModerateGrowth H f ↔ ∃ (C : ℝ) (n : ℕ), ∀ x, ‖f x‖ ≤ C * H x ^ n := by
  constructor
  · rintro ⟨m, _, hm⟩
    obtain ⟨n, hn⟩ := exists_nat_ge m
    obtain ⟨C, _, h⟩ := hm.mono hH hn
    exact ⟨C, n, by simpa using h⟩
  · rintro ⟨C, n, h⟩
    exact ⟨n, Nat.cast_nonneg _, .of_bound (fun x ↦ zero_le_one.trans (hH x))
      (C := C) (by simpa using h)⟩

/-- Pulling back along a map with a polynomial bound on the height multiplies exponents. -/
theorem HasModerateGrowthOfOrder.comp (hf : HasModerateGrowthOfOrder H n f) (hn : 0 ≤ n)
    {φ : Y → X} (hφ : HasModerateGrowthOfOrder F m (H ∘ φ)) (hF : ∀ y, 0 ≤ F y) :
    HasModerateGrowthOfOrder F (m * n) (f ∘ φ) := by
  apply (iff_isBigO hF).mpr
  have hp := hφ.isBigO.rpow hn (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hF y) m)
  exact ((hf.isBigO.comp_tendsto (tendsto_top (f := φ) (l := ⊤))).trans hp).congr_right
    fun y ↦ (Real.rpow_mul (hF y) m n).symm

/-- A map of moderate height growth pulls back functions of moderate growth
when the source height is nonnegative. -/
theorem HasModerateGrowth.comp (hf : HasModerateGrowth H f)
    {φ : Y → X} (hφ : HasModerateGrowth F (H ∘ φ)) (hF : ∀ y, 0 ≤ F y) :
    HasModerateGrowth F (f ∘ φ) := by
  obtain ⟨n, hn, hf⟩ := hf
  obtain ⟨m, hm, hφ⟩ := hφ
  exact ⟨m * n, mul_nonneg hm hn, hf.comp hn hφ hF⟩

/-- Polynomially equivalent nonnegative heights give the same growth condition. -/
theorem HasModerateGrowth.height_change (hH : ∀ x, 0 ≤ H x) (hH' : ∀ x, 0 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    HasModerateGrowth H f ↔ HasModerateGrowth H' f :=
  ⟨fun hf ↦ hf.comp (φ := id) h hH', fun hf ↦ hf.comp (φ := id) h' hH⟩

/-- For fixed `y`, a bound `H(xy) ≤ D H(x)^m` on a nonnegative height takes
order `n` to order `m * n`. The constant can depend on the translating element. -/
theorem HasModerateGrowthOfOrder.comp_mul_right_of_le [Mul X]
    (hf : HasModerateGrowthOfOrder H n f) (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (y : X)
    {D : ℝ} (hy : ∀ x, H (x * y) ≤ D * H x ^ m) :
    HasModerateGrowthOfOrder H (m * n) (fun x ↦ f (x * y)) := by
  refine hf.comp (φ := fun x ↦ x * y) hn (.of_bound hH (C := D) fun x ↦ ?_) hH
  simpa [Real.norm_eq_abs, abs_of_nonneg (hH _)] using hy x

/-- A submultiplicative height preserves the order of growth under right translation. -/
theorem HasModerateGrowthOfOrder.comp_mul_right [Mul X] (hf : HasModerateGrowthOfOrder H n f)
    (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    HasModerateGrowthOfOrder H n (fun x ↦ f (x * y)) := by
  simpa using hf.comp_mul_right_of_le (m := 1) hn hH y (D := H y)
    (fun x ↦ by simpa [mul_comm] using hmul x y)

/-- Right translation preserves moderate growth if it raises the nonnegative height
by at most a nonnegative power, up to a constant. -/
theorem HasModerateGrowth.comp_mul_right_of_le [Mul X] (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) (y : X) {D : ℝ} (hm : 0 ≤ m) (hy : ∀ x, H (x * y) ≤ D * H x ^ m) :
    HasModerateGrowth H (fun x ↦ f (x * y)) := by
  obtain ⟨n, hn, hf⟩ := hf
  exact (hf.comp_mul_right_of_le hn hH y hy).hasModerateGrowth (mul_nonneg hm hn)

/-- Right translation preserves moderate growth for a nonnegative submultiplicative height. -/
theorem HasModerateGrowth.comp_mul_right [Mul X] (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    HasModerateGrowth H (fun x ↦ f (x * y)) := by
  obtain ⟨n, hn, hf⟩ := hf
  exact ⟨n, hn, hf.comp_mul_right hn hH hmul y⟩

/-- A pointwise smaller norm satisfies the same bound, even with a different codomain. -/
theorem HasModerateGrowthOfOrder.of_norm_le {W : Type*} [Norm W] {g : X → W}
    (hf : HasModerateGrowthOfOrder H n f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    HasModerateGrowthOfOrder H n g := by
  obtain ⟨C, hC, h'⟩ := hf
  exact ⟨C, hC, fun x ↦ (h x).trans (h' x)⟩

/-- Domination in norm by a function of moderate growth implies moderate growth. -/
theorem HasModerateGrowth.of_norm_le {W : Type*} [Norm W] {g : X → W}
    (hf : HasModerateGrowth H f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) : HasModerateGrowth H g := by
  obtain ⟨n, hn, hf⟩ := hf
  exact (hf.of_norm_le h).hasModerateGrowth hn

/-- A uniform bound gives order zero for every height. -/
theorem HasModerateGrowthOfOrder.of_bounded {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    HasModerateGrowthOfOrder H 0 f := by
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  simpa using (h x).trans (le_max_left C 0)

/-- Constant functions have a bound of order zero. -/
@[simp] theorem HasModerateGrowthOfOrder.const (v : V) :
    HasModerateGrowthOfOrder H 0 (fun _ ↦ v) :=
  .of_bounded (C := ‖v‖) fun _ ↦ le_rfl

/-- Every bounded function has moderate growth for every height. -/
theorem HasModerateGrowth.of_bound {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : HasModerateGrowth H f :=
  (HasModerateGrowthOfOrder.of_bounded h).hasModerateGrowth le_rfl

/-- All constant functions have moderate growth. -/
@[simp] theorem HasModerateGrowth.const (v : V) : HasModerateGrowth H (fun _ ↦ v) :=
  (HasModerateGrowthOfOrder.const v).hasModerateGrowth le_rfl

/-- The zero function is constant, with no conditions on its norm. -/
@[simp] theorem HasModerateGrowth.zero [Zero V] : HasModerateGrowth H (0 : X → V) :=
  .const 0

/-- A nonnegative height has a bound of order one in itself. -/
theorem HasModerateGrowthOfOrder.height (hH : ∀ x, 0 ≤ H x) :
    HasModerateGrowthOfOrder H 1 H :=
  ⟨1, zero_le_one, fun x ↦ by simp [Real.norm_of_nonneg (hH x)]⟩

/-- A nonnegative height has moderate growth in itself. -/
theorem HasModerateGrowth.height (hH : ∀ x, 0 ≤ H x) : HasModerateGrowth H H :=
  (HasModerateGrowthOfOrder.height hH).hasModerateGrowth zero_le_one

end Norm

section SeminormedAddGroup

variable [SeminormedAddGroup V] {H : X → ℝ} {f g : X → V} {n : ℝ}
  {R : Type*} [SeminormedAddGroup R] [SMulZeroClass R V] [IsBoundedSMul R V]

/-- The zero function satisfies a bound of every real order. -/
@[simp] theorem HasModerateGrowthOfOrder.zero : HasModerateGrowthOfOrder H n (0 : X → V) :=
  ⟨0, le_rfl, fun x ↦ by simp⟩

/-- Adding functions of the same order preserves the bound. -/
theorem HasModerateGrowthOfOrder.add (hf : HasModerateGrowthOfOrder H n f)
    (hg : HasModerateGrowthOfOrder H n g) : HasModerateGrowthOfOrder H n (f + g) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun x ↦ ?_⟩
  rw [add_mul]
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hf x) (hg x))

/-- Negation preserves the order of growth. -/
theorem HasModerateGrowthOfOrder.neg (hf : HasModerateGrowthOfOrder H n f) :
    HasModerateGrowthOfOrder H n (-f) :=
  hf.of_norm_le fun x ↦ (norm_neg (f x)).le

/-- Subtracting functions of the same order preserves the bound. -/
theorem HasModerateGrowthOfOrder.sub (hf : HasModerateGrowthOfOrder H n f)
    (hg : HasModerateGrowthOfOrder H n g) : HasModerateGrowthOfOrder H n (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplying by a fixed scalar preserves the order of growth. -/
theorem HasModerateGrowthOfOrder.const_smul (hf : HasModerateGrowthOfOrder H n f)
    (r : R) :
    HasModerateGrowthOfOrder H n (r • f) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨‖r‖ * C, mul_nonneg (norm_nonneg _) hC, fun x ↦ ?_⟩
  rw [mul_assoc]
  exact (norm_smul_le r (f x)).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))

/-- For heights at least one, the sum has moderate growth even when
the exponents for the two functions differ. -/
theorem HasModerateGrowth.add (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g)
    (hH : ∀ x, 1 ≤ H x) : HasModerateGrowth H (f + g) := by
  obtain ⟨n, hn, hf⟩ := hf
  obtain ⟨m, _, hg⟩ := hg
  exact ⟨max n m, hn.trans (le_max_left _ _),
    (hf.mono hH (le_max_left _ _)).add (hg.mono hH (le_max_right _ _))⟩

/-- Negation preserves moderate growth for any height. -/
theorem HasModerateGrowth.neg (hf : HasModerateGrowth H f) : HasModerateGrowth H (-f) :=
  hf.of_norm_le fun x ↦ (norm_neg (f x)).le

/-- For heights at least one, moderate growth is closed under subtraction. -/
theorem HasModerateGrowth.sub (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g)
    (hH : ∀ x, 1 ≤ H x) : HasModerateGrowth H (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hH

/-- Multiplying by a fixed scalar preserves moderate growth. -/
theorem HasModerateGrowth.const_smul (hf : HasModerateGrowth H f)
    (r : R) :
    HasModerateGrowth H (r • f) := by
  obtain ⟨n, hn, hf⟩ := hf
  exact ⟨n, hn, hf.const_smul r⟩

end SeminormedAddGroup

end TauCeti
