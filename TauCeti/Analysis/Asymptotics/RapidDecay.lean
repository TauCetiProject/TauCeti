/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Order.Field

/-!
# Rapid decay with respect to a height

A function `f` on a type `X` has *rapid decay* with respect to a height `H : X → ℝ` if
`H x ^ r * ‖f x‖` is bounded for every natural number `r`. This is the decay condition matching
`TauCeti.HasModerateGrowth`. It is the condition on a rapidly decreasing function on a topological
group with a height (`TauCeti.GroupHeight.rapidlyDecreasing`) and on an adelic unitary group.

## Main definitions

* `TauCeti.HasRapidDecay H f`: `H x ^ r * ‖f x‖` is bounded for every `r`.

## Main results

* `TauCeti.HasRapidDecay.of_norm_le_mul`: for a height at least one, a function bounded by a
  function of rapid decay times a function of moderate growth has rapid decay.
* `TauCeti.HasRapidDecay.comp`: composition with a map along which the height is polynomially
  bounded. The case of the identity is a change of the height.
* `TauCeti.HasRapidDecay.of_hasCompactSupport`: continuous functions with compact support have rapid
  decay if the height is bounded on compact sets.
* `TauCeti.HasRapidDecay.tendsto_zero`: a function of rapid decay tends to zero along every filter
  along which the height tends to infinity.
* `TauCeti.hasRapidDecay_const_iff`: if the height is unbounded, the only constant function of rapid
  decay is zero.
-/

public section

open Filter Topology

namespace TauCeti

variable {X Y V W U : Type*} {H : X → ℝ} {F : Y → ℝ}

section Norm

variable [Norm V] {f : X → V}

/-- A function `f` has **rapid decay** with respect to the height `H` if `H x ^ r * ‖f x‖` is
bounded for every natural number `r`. -/
def HasRapidDecay (H : X → ℝ) (f : X → V) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, ∀ x, H x ^ r * ‖f x‖ ≤ C

/-- The defining property of rapid decay. -/
theorem hasRapidDecay_iff : HasRapidDecay H f ↔ ∀ r : ℕ, ∃ C : ℝ, ∀ x, H x ^ r * ‖f x‖ ≤ C :=
  Iff.rfl

namespace HasRapidDecay

/-- Functions of rapid decay have moderate growth: they are bounded. -/
theorem hasModerateGrowth (hf : HasRapidDecay H f) : HasModerateGrowth H f := by
  obtain ⟨C, hC⟩ := hf 0
  exact .of_bounded fun x ↦ by simpa using hC x

/-- A function bounded in norm by a function of rapid decay has rapid decay. -/
theorem of_norm_le [Norm W] {g : X → W} (hf : HasRapidDecay H f) (hH : ∀ x, 0 ≤ H x)
    (h : ∀ x, ‖g x‖ ≤ ‖f x‖) : HasRapidDecay H g := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  exact ⟨C, fun x ↦ (mul_le_mul_of_nonneg_left (h x) (pow_nonneg (hH x) r)).trans (hC x)⟩

end HasRapidDecay

end Norm

section SeminormedAddGroup

variable [SeminormedAddGroup V] {f g : X → V}

/-- The zero function has rapid decay. -/
@[simp]
theorem hasRapidDecay_zero : HasRapidDecay H (0 : X → V) :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩

namespace HasRapidDecay

/-- **Composition.** If a function `F` has moderate growth with respect to the nonnegative height
`H ∘ φ`, then `f ∘ φ` has rapid decay with respect to `F` for every `f` of rapid decay with respect
to `H`. The case of the identity `φ` is a change of the height. -/
theorem comp (hf : HasRapidDecay H f) (hH : ∀ x, 0 ≤ H x) {φ : Y → X}
    (hφ : HasModerateGrowth (H ∘ φ) F) : HasRapidDecay F (f ∘ φ) := fun r ↦ by
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 hφ
  obtain ⟨D, hD⟩ := hf 0
  obtain ⟨D', hD'⟩ := hf ⌈n * r⌉₊
  refine ⟨C ^ r * (D + D'), fun y ↦ ?_⟩
  have hpow : H (φ y) ^ (n * r) ≤ H (φ y) ^ 0 + H (φ y) ^ ⌈n * r⌉₊ := by
    rcases le_total (H (φ y)) 1 with h1 | h1
    · rw [pow_zero]
      exact (Real.rpow_le_one (hH _) h1 (by positivity)).trans
        (le_add_of_nonneg_right (pow_nonneg (hH _) _))
    · rw [← Real.rpow_natCast _ ⌈n * r⌉₊]
      exact (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)).trans
        (le_add_of_nonneg_left (by positivity))
  calc F y ^ r * ‖f (φ y)‖ ≤ (C * H (φ y) ^ n) ^ r * ‖f (φ y)‖ := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _)
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h y) r
    _ = C ^ r * (H (φ y) ^ (n * r) * ‖f (φ y)‖) := by
        rw [mul_pow, Real.rpow_mul_natCast (hH _), mul_assoc]
    _ ≤ C ^ r * (D + D') := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC r)
        exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
          (by rw [add_mul]; exact add_le_add (hD _) (hD' _))

/-- **Products.** For a height at least one, a function bounded in norm by the product of a function
of rapid decay and a function of moderate growth has rapid decay. -/
theorem of_norm_le_mul [Norm W] [Norm U] {a : X → W} {u : X → U} (hf : HasRapidDecay H f)
    (ha : HasModerateGrowth H a) (hH : ∀ x, 1 ≤ H x) (h : ∀ x, ‖u x‖ ≤ ‖f x‖ * ‖a x‖) :
    HasRapidDecay H u := fun r ↦ by
  have hH0 x : 0 ≤ H x := zero_le_one.trans (hH x)
  obtain ⟨A, n, hA⟩ := (HasModerateGrowth.iff_nat hH).1 ha
  obtain ⟨C, hC⟩ := hf (r + n)
  refine ⟨max A 0 * C, fun x ↦ ?_⟩
  have hx : ‖a x‖ ≤ max A 0 * H x ^ n :=
    (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hH0 x) n))
  calc H x ^ r * ‖u x‖ ≤ H x ^ r * (‖f x‖ * (max A 0 * H x ^ n)) :=
        mul_le_mul_of_nonneg_left ((h x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
          (pow_nonneg (hH0 x) r)
    _ = max A 0 * (H x ^ (r + n) * ‖f x‖) := by rw [pow_add]; ring
    _ ≤ max A 0 * C := mul_le_mul_of_nonneg_left (hC x) (le_max_right _ _)

/-- Sums of functions of rapid decay have rapid decay. -/
theorem add (hf : HasRapidDecay H f) (hg : HasRapidDecay H g) (hH : ∀ x, 0 ≤ H x) :
    HasRapidDecay H (f + g) := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  obtain ⟨D, hD⟩ := hg r
  refine ⟨C + D, fun x ↦ ?_⟩
  calc H x ^ r * ‖(f + g) x‖ ≤ H x ^ r * (‖f x‖ + ‖g x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (hH x) r)
    _ ≤ C + D := by rw [mul_add]; exact add_le_add (hC x) (hD x)

/-- Negation preserves rapid decay. -/
theorem neg (hf : HasRapidDecay H f) : HasRapidDecay H (-f) := fun r ↦ by
  simpa only [Pi.neg_apply, norm_neg] using hf r

/-- Differences of functions of rapid decay have rapid decay. -/
theorem sub (hf : HasRapidDecay H f) (hg : HasRapidDecay H g) (hH : ∀ x, 0 ≤ H x) :
    HasRapidDecay H (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hH

/-- **Continuous functions with compact support have rapid decay** if the height is bounded on
compact sets. -/
theorem of_hasCompactSupport [TopologicalSpace X] (hH0 : ∀ x, 0 ≤ H x)
    (hH : ∀ K : Set X, IsCompact K → BddAbove (H '' K)) (hf : Continuous f)
    (hc : HasCompactSupport f) : HasRapidDecay H f := fun r ↦ by
  obtain ⟨B, hB⟩ := hH _ hc.isCompact
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hf.norm.continuousOn
  refine ⟨max B 0 ^ r * max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact mul_le_mul (pow_le_pow_left₀ (hH0 x)
      ((hB (Set.mem_image_of_mem H hx)).trans (le_max_left _ _)) r)
      ((by simpa using hM x hx : ‖f x‖ ≤ M).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
    positivity

section SMul

variable {R : Type*} [SeminormedAddGroup R] [SMulZeroClass R V] [IsBoundedSMul R V] {a : X → R}

/-- A scalar function of rapid decay times a function of moderate growth has rapid decay, for a
height at least one. -/
theorem smul (ha : HasRapidDecay H a) (hf : HasModerateGrowth H f) (hH : ∀ x, 1 ≤ H x) :
    HasRapidDecay H (a • f) :=
  ha.of_norm_le_mul hf hH fun x ↦ norm_smul_le (a x) (f x)

/-- A scalar function of moderate growth times a function of rapid decay has rapid decay, for a
height at least one. -/
theorem _root_.TauCeti.HasModerateGrowth.smul_hasRapidDecay (ha : HasModerateGrowth H a)
    (hf : HasRapidDecay H f) (hH : ∀ x, 1 ≤ H x) : HasRapidDecay H (a • f) :=
  hf.of_norm_le_mul ha hH fun x ↦ (norm_smul_le (a x) (f x)).trans_eq (mul_comm _ _)

/-- Scalar multiples of functions of rapid decay have rapid decay. -/
theorem const_smul (hf : HasRapidDecay H f) (hH : ∀ x, 0 ≤ H x) (c : R) :
    HasRapidDecay H (c • f) := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  refine ⟨‖c‖ * C, fun x ↦ ?_⟩
  calc H x ^ r * ‖(c • f) x‖ ≤ H x ^ r * (‖c‖ * ‖f x‖) :=
        mul_le_mul_of_nonneg_left (norm_smul_le c (f x)) (pow_nonneg (hH x) r)
    _ = ‖c‖ * (H x ^ r * ‖f x‖) := mul_left_comm _ _ _
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

end SMul

/-- A function of rapid decay tends to zero along every filter along which the height tends to
infinity. -/
theorem tendsto_zero (hf : HasRapidDecay H f) {l : Filter X} (hl : Tendsto H l atTop) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf 1
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl : Tendsto (C / H ·) l _)
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  rw [le_div_iff₀' hx]
  simpa using hC x

end HasRapidDecay

end SeminormedAddGroup

section Mul

variable {R : Type*} [NonUnitalSeminormedRing R] {a b : X → R}

/-- A function of rapid decay times a function of moderate growth has rapid decay, for a height at
least one. -/
theorem HasRapidDecay.mul (ha : HasRapidDecay H a) (hb : HasModerateGrowth H b)
    (hH : ∀ x, 1 ≤ H x) : HasRapidDecay H (a * b) :=
  ha.of_norm_le_mul hb hH fun x ↦ norm_mul_le (a x) (b x)

/-- A function of moderate growth times a function of rapid decay has rapid decay, for a height at
least one. -/
theorem HasModerateGrowth.mul_hasRapidDecay (ha : HasModerateGrowth H a) (hb : HasRapidDecay H b)
    (hH : ∀ x, 1 ≤ H x) : HasRapidDecay H (a * b) :=
  hb.of_norm_le_mul ha hH fun x ↦ (norm_mul_le (a x) (b x)).trans_eq (mul_comm _ _)

end Mul

/-- **Nonzero constants do not have rapid decay** with respect to an unbounded height. -/
theorem hasRapidDecay_const_iff [NormedAddGroup V] (hH : ¬ BddAbove (Set.range H)) {c : V} :
    HasRapidDecay H (fun _ ↦ c) ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra h0
    obtain ⟨C, hC⟩ := hc 1
    refine hH ⟨C / ‖c‖, Set.forall_mem_range.2 fun x ↦ ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 h0)]
    simpa using hC x
  · rintro rfl
    exact hasRapidDecay_zero

end TauCeti
