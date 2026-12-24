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
the chosen height. For a nonnegative height, bounds with a common exponent for a
family of derivatives are expressed by `∀ i, f i =O[⊤] fun x ↦ H x ^ n`. The
constant can depend on the derivative. No smoothness or
bounds on derivatives are part of the single-function condition.

* `TauCeti.HasModerateGrowth.iff_nat` allows natural exponents for heights at least one,
  in the form used for adelic unitary groups.
* `TauCeti.HasModerateGrowth.height_change` compares polynomially equivalent heights.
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

/-- Raising the exponent preserves a power bound if the height is eventually at least one. -/
theorem rpow_right_of_le {l : Filter X} (hf : f =O[l] fun x ↦ H x ^ n)
    (hH : ∀ᶠ x in l, 1 ≤ H x) (hnm : n ≤ m) : f =O[l] fun x ↦ H x ^ m := by
  refine hf.trans (.of_norm_eventuallyLE (hH.mono fun x hx ↦ ?_))
  exact (Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) n)).le.trans
    (Real.rpow_le_rpow_of_exponent_le hx hnm)

/-- Pullback along a map tending to the filter of the original bound multiplies the
exponents when the map itself satisfies a power bound on heights. -/
theorem comp_rpow {l' : Filter X} (hf : f =O[l'] fun x ↦ H x ^ n) (hn : 0 ≤ n)
    {φ : Y → X} {l : Filter Y} (hφl : Tendsto φ l l') (hφ : (H ∘ φ) =O[l] fun y ↦ F y ^ m)
    (hF : ∀ᶠ y in l, 0 ≤ F y) : (f ∘ φ) =O[l] fun y ↦ F y ^ (m * n) := by
  have hp := hφ.rpow hn (hF.mono fun y hy ↦ Real.rpow_nonneg hy m)
  exact ((hf.comp_tendsto hφl).trans hp).congr' .rfl
    (hF.mono fun _ hy ↦ (Real.rpow_mul hy m n).symm)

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

/-- A norm bounded by a product of two power bounds has order the sum of their exponents.
The exponents may be negative, even when the height can vanish. -/
theorem rpow_of_norm_le_mul [Norm V] [SeminormedAddGroup W] [Norm U]
    {l : Filter X} (hf : f =O[l] fun x ↦ H x ^ n) (hg : g =O[l] fun x ↦ H x ^ m)
    (hH : ∀ᶠ x in l, 0 ≤ H x) (h : ∀ᶠ x in l, ‖u x‖ ≤ ‖f x‖ * ‖g x‖) :
    u =O[l] fun x ↦ H x ^ (n + m) := by
  obtain ⟨C, hC, hc⟩ := hf.exists_nonneg
  obtain ⟨D, hD, hd⟩ := hg.exists_nonneg
  refine isBigO_iff.mpr ⟨C * D, ?_⟩
  filter_upwards [hc.bound, hd.bound, hH, h] with x hx hy hHx hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hHx n)] at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hHx m)] at hy
  refine hu.trans ((mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hC
    (Real.rpow_nonneg hHx n))).trans ?_)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.le_rpow_add hHx n m).trans (Real.le_norm_self _))
    (mul_nonneg hC hD)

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

/-- A map of moderate height growth pulls back functions of moderate growth when
the source height is nonnegative. -/
theorem comp (hf : HasModerateGrowth H f)
    {φ : Y → X} (hφ : HasModerateGrowth F (H ∘ φ)) (hF : ∀ y, 0 ≤ F y) :
    HasModerateGrowth F (f ∘ φ) := by
  obtain ⟨n, hn, hf⟩ := hf.isBigO
  obtain ⟨m, hm, hφ⟩ := hφ.isBigO
  exact (iff_isBigO hF).mpr ⟨m * n, mul_nonneg hm hn,
    hf.comp_rpow hn tendsto_top hφ (.of_forall hF)⟩

/-- Polynomially equivalent nonnegative heights give the same growth condition. -/
theorem height_change (hH : ∀ x, 0 ≤ H x) (hH' : ∀ x, 0 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    HasModerateGrowth H f ↔ HasModerateGrowth H' f :=
  ⟨fun hf ↦ hf.comp (φ := id) h hH', fun hf ↦ hf.comp (φ := id) h' hH⟩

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
