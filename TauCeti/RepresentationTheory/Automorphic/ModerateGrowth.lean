/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moderate growth with respect to a height

The bound for an automorphic form is a constant times a nonnegative real power of
the chosen height. Keeping track of the exponent lets one use the same exponent
for a family of derivatives while allowing different constants. No smoothness or
bounds on derivatives are part of the single-function condition.

* `TauCeti.HasModerateGrowth.iff_nat` allows natural exponents for heights at least one,
  in the form used for adelic unitary groups.
* `TauCeti.HasModerateGrowth.height_change` compares polynomially equivalent heights.
* `TauCeti.HasModerateGrowthOfOrder.rightTranslate` keeps the exponent for submultiplicative
  heights. A polynomial multiplication bound may increase it.

See the AutomorphicFormsOnReductiveGroups roadmap, §0.4.
-/

public section

namespace TauCeti

variable {X Y V : Type*}

section Norm

variable [Norm V] {H H' : X → ℝ} {F : Y → ℝ} {f : X → V} {n m : ℝ}

/-- A bound by a nonnegative multiple of the `n`-th power of `H`. -/
@[expose]
def HasModerateGrowthOfOrder (H : X → ℝ) (n : ℝ) (f : X → V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ n

/-- A function has moderate growth with respect to `H` if it satisfies a global
polynomial bound in `H` with some nonnegative real exponent. -/
@[expose]
def HasModerateGrowth (H : X → ℝ) (f : X → V) : Prop :=
  ∃ n : ℝ, 0 ≤ n ∧ HasModerateGrowthOfOrder H n f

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

/-- For heights at least one, rounding the exponent up preserves a bound. -/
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
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hφ⟩ := hφ
  refine ⟨C * D ^ n, mul_nonneg hC (Real.rpow_nonneg hD _), fun y ↦ (hf (φ y)).trans ?_⟩
  rw [mul_assoc, Real.rpow_mul (hF y), ← Real.mul_rpow hD (Real.rpow_nonneg (hF y) _)]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (le_abs_self _).trans ((Real.abs_rpow_le_abs_rpow _ _).trans ?_)
  exact Real.rpow_le_rpow (abs_nonneg _) (by simpa using hφ y) hn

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
theorem HasModerateGrowthOfOrder.rightTranslate_of_le [Mul X]
    (hf : HasModerateGrowthOfOrder H n f) (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (y : X)
    {D : ℝ} (hy : ∀ x, H (x * y) ≤ D * H x ^ m) :
    HasModerateGrowthOfOrder H (m * n) (fun x ↦ f (x * y)) := by
  refine hf.comp (φ := fun x ↦ x * y) hn (.of_bound hH (C := D) fun x ↦ ?_) hH
  simpa [Real.norm_eq_abs, abs_of_nonneg (hH _)] using hy x

/-- A submultiplicative height preserves the order of growth under right translation. -/
theorem HasModerateGrowthOfOrder.rightTranslate [Mul X] (hf : HasModerateGrowthOfOrder H n f)
    (hn : 0 ≤ n) (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    HasModerateGrowthOfOrder H n (fun x ↦ f (x * y)) := by
  simpa using hf.rightTranslate_of_le (m := 1) hn hH y (D := H y)
    (fun x ↦ by simpa [mul_comm] using hmul x y)

theorem HasModerateGrowth.rightTranslate [Mul X] (hf : HasModerateGrowth H f)
    (hH : ∀ x, 0 ≤ H x) (hmul : ∀ x y, H (x * y) ≤ H x * H y) (y : X) :
    HasModerateGrowth H (fun x ↦ f (x * y)) := by
  obtain ⟨n, hn, hf⟩ := hf
  exact ⟨n, hn, hf.rightTranslate hn hH hmul y⟩

/-- Every bounded function has moderate growth, even for an arbitrary height. -/
theorem HasModerateGrowth.of_bound {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : HasModerateGrowth H f := by
  refine ⟨0, le_rfl, max C 0, le_max_right _ _, fun x ↦ ?_⟩
  simpa using (h x).trans (le_max_left C 0)

theorem HasModerateGrowth.const (v : V) : HasModerateGrowth H (fun _ ↦ v) :=
  of_bound (C := ‖v‖) fun _ ↦ le_rfl

theorem HasModerateGrowth.zero [Zero V] : HasModerateGrowth H (0 : X → V) :=
  .const 0

end Norm

section SeminormedAddGroup

variable [SeminormedAddGroup V] {H : X → ℝ} {f g : X → V} {n : ℝ}
  {R : Type*} [SeminormedAddGroup R] [SMulZeroClass R V] [IsBoundedSMul R V]

theorem HasModerateGrowthOfOrder.zero : HasModerateGrowthOfOrder H n (0 : X → V) :=
  ⟨0, le_rfl, fun x ↦ by simp⟩

theorem HasModerateGrowthOfOrder.add (hf : HasModerateGrowthOfOrder H n f)
    (hg : HasModerateGrowthOfOrder H n g) : HasModerateGrowthOfOrder H n (f + g) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun x ↦ ?_⟩
  rw [add_mul]
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hf x) (hg x))

theorem HasModerateGrowthOfOrder.smul (hf : HasModerateGrowthOfOrder H n f) (r : R) :
    HasModerateGrowthOfOrder H n (r • f) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨‖r‖ * C, mul_nonneg (norm_nonneg _) hC, fun x ↦ ?_⟩
  rw [mul_assoc]
  exact (norm_smul_le r (f x)).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))

theorem HasModerateGrowth.add (hf : HasModerateGrowth H f) (hg : HasModerateGrowth H g)
    (hH : ∀ x, 1 ≤ H x) : HasModerateGrowth H (f + g) := by
  obtain ⟨n, hn, hf⟩ := hf
  obtain ⟨m, _, hg⟩ := hg
  exact ⟨max n m, hn.trans (le_max_left _ _),
    (hf.mono hH (le_max_left _ _)).add (hg.mono hH (le_max_right _ _))⟩

theorem HasModerateGrowth.smul (hf : HasModerateGrowth H f) (r : R) :
    HasModerateGrowth H (r • f) := by
  obtain ⟨n, hn, hf⟩ := hf
  exact ⟨n, hn, hf.smul r⟩

end SeminormedAddGroup

end TauCeti
