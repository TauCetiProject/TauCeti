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
`TauCeti.HasModerateGrowth`. It is the condition on a rapidly decreasing function on an adelic
unitary group (`TauCeti.FramedHermitianSpace.HasRapidDecay`) and on the coefficients of
an element of the smooth noncommutative torus (`TauCeti.SmoothNoncommutativeTorus.IsRapidDecay`).

## Main definitions

* `TauCeti.HasRapidDecay H f`: `H x ^ r * ‖f x‖` is bounded for every `r`.
* `TauCeti.rapidDecaySubmodule 𝕜 E H`: the space of functions `X → E` of rapid decay.

## Main results

* `TauCeti.HasRapidDecay.of_norm_le_mul`: a function bounded by a function of rapid decay times a
  function of moderate growth has rapid decay.
* `TauCeti.HasRapidDecay.exists_rpow_mul_norm_le`: the products with nonnegative real powers of the
  absolute value of the height are bounded as well.
* `TauCeti.HasRapidDecay.comp`: if `f` has rapid decay with respect to `H`, then `f ∘ φ` has rapid
  decay with respect to every height `F` that is polynomially bounded by `H ∘ φ`. The case of the
  identity `φ` is a change of the height.
* `TauCeti.rapidDecaySubmodule_le_of_hasModerateGrowth`: if `H'` has moderate growth with
  respect to `H`, then functions of rapid decay with respect to `H` have rapid decay with respect to
  `H'`. For two heights of moderate growth with respect to each other the spaces are thus equal.
* `TauCeti.HasRapidDecay.of_hasCompactSupport`: continuous functions with compact support have rapid
  decay if `|H|` is bounded on compact sets.
* `TauCeti.HasRapidDecay.iInf_smul`: if `‖f‖` is invariant under an action and `f` has rapid decay
  on a set that meets every orbit, then `f` has rapid decay with respect to the infimum of the
  height over the orbits.
* `TauCeti.HasRapidDecay.tendsto_zero`: a function of rapid decay tends to zero along every filter
  along which `|H|` tends to infinity.
* `TauCeti.exists_mul_mul_pow_le_of_forall`: rapid decay in `x` up to powers of `y`, and in `y` up
  to a fixed power of `x y`, gives rapid decay in the product `x y`.
* `TauCeti.hasRapidDecay_const_iff`: if `|H|` is unbounded, the only constant function of rapid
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

/-- A pointwise larger nonnegative function passes on its bounds after multiplication by a power of
the height, also where that power is negative. -/
private theorem pow_mul_le_max {r : ℕ} {C : ℝ} {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hab : ∀ x, a x ≤ b x) (hb : ∀ x, H x ^ r * b x ≤ C) (x : X) : H x ^ r * a x ≤ max C 0 := by
  rcases le_total 0 (H x ^ r) with h | h
  · exact (mul_le_mul_of_nonneg_left (hab x) h).trans ((hb x).trans (le_max_left _ _))
  · exact (mul_nonpos_of_nonpos_of_nonneg h (ha x)).trans (le_max_right _ _)

namespace HasRapidDecay

/-- Functions of rapid decay have moderate growth: they are bounded. -/
theorem hasModerateGrowth (hf : HasRapidDecay H f) : HasModerateGrowth H f := by
  obtain ⟨C, hC⟩ := hf 0
  exact .of_bounded fun x ↦ by simpa using hC x

/-- A function bounded in norm by a function of rapid decay has rapid decay. -/
theorem of_norm_le [SeminormedAddGroup W] {g : X → W} (hf : HasRapidDecay H f)
    (h : ∀ x, ‖g x‖ ≤ ‖f x‖) : HasRapidDecay H g := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  exact ⟨max C 0, pow_mul_le_max (fun x ↦ norm_nonneg (g x)) h hC⟩

end HasRapidDecay

end Norm

section SeminormedAddGroup

variable [SeminormedAddGroup V] {f g : X → V}

/-- The zero function has rapid decay. -/
@[simp]
theorem hasRapidDecay_zero : HasRapidDecay H (0 : X → V) :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩

namespace HasRapidDecay

/-- Rapid decay bounds the products with all nonnegative real powers of the absolute value of the
height. -/
theorem exists_rpow_mul_norm_le (hf : HasRapidDecay H f) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ x, |H x| ^ s * ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf 0
  obtain ⟨D, hD⟩ := hf (2 * ⌈s⌉₊)
  refine ⟨C + D, fun x ↦ ?_⟩
  -- The power `|H x| ^ s` is at most `1` or at most the even power `H x ^ (2 * ⌈s⌉₊)`.
  have hpow : |H x| ^ s ≤ H x ^ 0 + H x ^ (2 * ⌈s⌉₊) := by
    rw [← (even_two_mul ⌈s⌉₊).pow_abs, pow_zero]
    rcases le_total |H x| 1 with h1 | h1
    · exact (Real.rpow_le_one (abs_nonneg _) h1 hs).trans (le_add_of_nonneg_right (by positivity))
    · rw [← Real.rpow_natCast _ (2 * ⌈s⌉₊)]
      refine (Real.rpow_le_rpow_of_exponent_le h1 ((Nat.le_ceil s).trans ?_)).trans
        (le_add_of_nonneg_left zero_le_one)
      exact_mod_cast Nat.le_mul_of_pos_left _ two_pos
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add (hC x) (hD x))

/-- **Composition.** If a function `F` has moderate growth with respect to the height `H ∘ φ`, then
`f ∘ φ` has rapid decay with respect to `F` for every `f` of rapid decay with respect to `H`. The
case of the identity `φ` is a change of the height. -/
theorem comp (hf : HasRapidDecay H f) {φ : Y → X} (hφ : HasModerateGrowth (H ∘ φ) F) :
    HasRapidDecay F (f ∘ φ) := fun r ↦ by
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 hφ
  obtain ⟨D, hD⟩ := hf.exists_rpow_mul_norm_le (mul_nonneg hn r.cast_nonneg)
  refine ⟨C ^ r * D, fun y ↦ ?_⟩
  have hF : |F y| ≤ C * |H (φ y)| ^ n := (h y).trans <|
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)) hC
  calc F y ^ r * ‖f (φ y)‖ ≤ (C * |H (φ y)| ^ n) ^ r * ‖f (φ y)‖ := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _)
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hF r
    _ = C ^ r * (|H (φ y)| ^ (n * r) * ‖f (φ y)‖) := by
        rw [mul_pow, Real.rpow_mul_natCast (abs_nonneg _), mul_assoc]
    _ ≤ C ^ r * D := mul_le_mul_of_nonneg_left (hD _) (pow_nonneg hC r)

/-- **Products.** A function bounded in norm by the product of a function of rapid decay and a
function of moderate growth has rapid decay. -/
theorem of_norm_le_mul [Norm W] [SeminormedAddGroup U] {a : X → W} {u : X → U}
    (hf : HasRapidDecay H f) (ha : HasModerateGrowth H a) (h : ∀ x, ‖u x‖ ≤ ‖f x‖ * ‖a x‖) :
    HasRapidDecay H u := fun r ↦ by
  obtain ⟨n, hn, A, hA, hAx⟩ := hasModerateGrowth_iff.1 ha
  obtain ⟨D, hD⟩ := hf.exists_rpow_mul_norm_le (add_nonneg r.cast_nonneg hn)
  refine ⟨A * D, fun x ↦ ?_⟩
  have hu : ‖u x‖ ≤ ‖f x‖ * (A * |H x| ^ n) := (h x).trans <|
    mul_le_mul_of_nonneg_left ((hAx x).trans <| mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)) hA) (norm_nonneg _)
  calc H x ^ r * ‖u x‖ ≤ |H x| ^ r * (‖f x‖ * (A * |H x| ^ n)) :=
        mul_le_mul ((le_abs_self _).trans (abs_pow _ _).le) hu (norm_nonneg _) (by positivity)
    _ = A * (|H x| ^ (r + n) * ‖f x‖) := by
        rw [Real.rpow_add_of_nonneg (abs_nonneg _) r.cast_nonneg hn, Real.rpow_natCast]; ring
    _ ≤ A * D := mul_le_mul_of_nonneg_left (hD x) hA

/-- Sums of functions of rapid decay have rapid decay. -/
theorem add (hf : HasRapidDecay H f) (hg : HasRapidDecay H g) : HasRapidDecay H (f + g) :=
  fun r ↦ by
    obtain ⟨C, hC⟩ := hf r
    obtain ⟨D, hD⟩ := hg r
    exact ⟨max (C + D) 0, pow_mul_le_max (fun x ↦ norm_nonneg _) (fun x ↦ norm_add_le (f x) (g x))
      fun x ↦ by rw [mul_add]; exact add_le_add (hC x) (hD x)⟩

/-- Negation preserves rapid decay. -/
theorem neg (hf : HasRapidDecay H f) : HasRapidDecay H (-f) := fun r ↦ by
  simpa only [Pi.neg_apply, norm_neg] using hf r

/-- Differences of functions of rapid decay have rapid decay. -/
theorem sub (hf : HasRapidDecay H f) (hg : HasRapidDecay H g) : HasRapidDecay H (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **Continuous functions with compact support have rapid decay** if the absolute value of the
height is bounded on compact sets. -/
theorem of_hasCompactSupport [TopologicalSpace X]
    (hH : ∀ K : Set X, IsCompact K → BddAbove ((fun x ↦ |H x|) '' K)) (hf : Continuous f)
    (hc : HasCompactSupport f) : HasRapidDecay H f := fun r ↦ by
  obtain ⟨B, hB⟩ := hH _ hc.isCompact
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hf.norm.continuousOn
  refine ⟨max B 0 ^ r * max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hHx : H x ^ r ≤ max B 0 ^ r := (le_abs_self _).trans <| (abs_pow _ _).trans_le <|
      pow_le_pow_left₀ (abs_nonneg _)
        ((hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)) r
    exact mul_le_mul hHx ((by simpa using hM x hx : ‖f x‖ ≤ M).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
    positivity

/-- **Descent to a quotient.** Let `‖f‖` be invariant under an action and let `S` be a set that
meets every orbit. If `f` has rapid decay on `S` with respect to a nonnegative height `H`, then `f`
has rapid decay with respect to the infimum of `H` over the orbits. -/
theorem iInf_smul {Δ : Type*} [SMul Δ X] {S : Set X}
    (hf : HasRapidDecay (fun x : S ↦ H x) (S.domRestrict f)) (hH : ∀ x, 0 ≤ H x)
    (hinv : ∀ (δ : Δ) x, ‖f (δ • x)‖ = ‖f x‖) (hS : ∀ x, ∃ δ : Δ, δ • x ∈ S) :
    HasRapidDecay (fun x ↦ ⨅ δ : Δ, H (δ • x)) f := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  refine ⟨C, fun x ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := hS x
  have h0 : ∀ δ : Δ, 0 ≤ H (δ • x) := fun δ ↦ hH _
  calc (⨅ δ : Δ, H (δ • x)) ^ r * ‖f x‖ ≤ H (δ • x) ^ r * ‖f (δ • x)‖ := by
        rw [hinv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.iInf_nonneg h0)
          (ciInf_le ⟨0, Set.forall_mem_range.2 h0⟩ δ) r) (norm_nonneg _)
    _ ≤ C := hC ⟨_, hδ⟩

section SMul

variable {R : Type*} [SeminormedAddGroup R] [SMulZeroClass R V] [IsBoundedSMul R V] {a : X → R}

/-- A scalar function of rapid decay times a function of moderate growth has rapid decay. -/
theorem smul (ha : HasRapidDecay H a) (hf : HasModerateGrowth H f) : HasRapidDecay H (a • f) :=
  ha.of_norm_le_mul hf fun x ↦ norm_smul_le (a x) (f x)

/-- A scalar function of moderate growth times a function of rapid decay has rapid decay. -/
theorem _root_.TauCeti.HasModerateGrowth.smul_hasRapidDecay (ha : HasModerateGrowth H a)
    (hf : HasRapidDecay H f) : HasRapidDecay H (a • f) :=
  hf.of_norm_le_mul ha fun x ↦ (norm_smul_le (a x) (f x)).trans_eq (mul_comm _ _)

/-- Scalar multiples of functions of rapid decay have rapid decay. -/
theorem const_smul (hf : HasRapidDecay H f) (c : R) : HasRapidDecay H (c • f) := fun r ↦ by
  obtain ⟨C, hC⟩ := hf r
  exact ⟨max (‖c‖ * C) 0, pow_mul_le_max (fun x ↦ norm_nonneg _) (fun x ↦ norm_smul_le c (f x))
    fun x ↦ (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c))⟩

end SMul

/-- A function of rapid decay tends to zero along every filter along which the absolute value of the
height tends to infinity. -/
theorem tendsto_zero (hf : HasRapidDecay H f) {l : Filter X}
    (hl : Tendsto (fun x ↦ |H x|) l atTop) : Tendsto f l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.exists_rpow_mul_norm_le zero_le_one
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl : Tendsto (C / |H ·|) l _)
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  rw [le_div_iff₀' hx]
  simpa using hC x

end HasRapidDecay

end SeminormedAddGroup

section Submodule

variable (𝕜 E : Type*) [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]

/-- The functions `f : X → E` of **rapid decay** with respect to the height `H`, as a submodule of
all functions. -/
def rapidDecaySubmodule (H : X → ℝ) : Submodule 𝕜 (X → E) where
  carrier := {f | HasRapidDecay H f}
  add_mem' hf hg := hf.add hg
  zero_mem' := hasRapidDecay_zero
  smul_mem' c _ hf := hf.const_smul c

variable {𝕜 E}

@[simp]
theorem mem_rapidDecaySubmodule {f : X → E} :
    f ∈ rapidDecaySubmodule 𝕜 E H ↔ HasRapidDecay H f :=
  Iff.rfl

/-- **A larger height has fewer functions of rapid decay**: if `H'` has moderate growth with respect
to `H`, the functions of rapid decay with respect to `H` have rapid decay with respect to `H'`. -/
theorem rapidDecaySubmodule_le_of_hasModerateGrowth {H' : X → ℝ} (h : HasModerateGrowth H H') :
    rapidDecaySubmodule 𝕜 E H ≤ rapidDecaySubmodule 𝕜 E H' :=
  fun _ hf ↦ HasRapidDecay.comp (φ := id) hf h

end Submodule

section Mul

variable {R : Type*} [NonUnitalSeminormedRing R] {a b : X → R}

/-- A function of rapid decay times a function of moderate growth has rapid decay. -/
theorem HasRapidDecay.mul (ha : HasRapidDecay H a) (hb : HasModerateGrowth H b) :
    HasRapidDecay H (a * b) :=
  ha.of_norm_le_mul hb fun x ↦ norm_mul_le (a x) (b x)

/-- A function of moderate growth times a function of rapid decay has rapid decay. -/
theorem HasModerateGrowth.mul_hasRapidDecay (ha : HasModerateGrowth H a) (hb : HasRapidDecay H b) :
    HasRapidDecay H (a * b) :=
  hb.of_norm_le_mul ha fun x ↦ (norm_mul_le (a x) (b x)).trans_eq (mul_comm _ _)

end Mul

/-- **Nonzero constants do not have rapid decay** with respect to a height whose absolute value is
unbounded. -/
theorem hasRapidDecay_const_iff [NormedAddGroup V] (hH : ¬ BddAbove (Set.range fun x ↦ |H x|))
    {c : V} : HasRapidDecay H (fun _ ↦ c) ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra h0
    obtain ⟨C, hC⟩ := hc.exists_rpow_mul_norm_le zero_le_one
    refine hH ⟨C / ‖c‖, Set.forall_mem_range.2 fun x ↦ ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 h0)]
    simpa using hC x
  · rintro rfl
    exact hasRapidDecay_zero

/-- **Combining rapid decay in two variables.** Let `x, y ≥ 0` and `z ≥ 1`, and suppose that `a` is
at most a constant times `x⁻ᴺ` for every `N`, up to powers of `y` and `z`, and at most a constant
times `y⁻ᴺ` for every `N`, up to powers of `z` and a *fixed* power of `x y`. Then `a` is at most a
constant times `(x y)⁻ᴿ` for every `R`, up to powers of `z`. -/
theorem exists_mul_mul_pow_le_of_forall {a x y z : X → ℝ} (hx : ∀ s, 0 ≤ x s) (hy : ∀ s, 0 ≤ y s)
    (hz : ∀ s, 1 ≤ z s) {B : ℕ}
    (h₁ : ∀ N : ℕ, ∃ (C : ℝ) (A : ℕ), ∀ s, a s * x s ^ N ≤ C * (y s * z s) ^ A)
    (h₂ : ∀ N : ℕ, ∃ (C : ℝ) (A : ℕ), ∀ s, a s * y s ^ N ≤ C * z s ^ A * (x s * y s) ^ B)
    (R : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ s, a s * (x s * y s) ^ R ≤ C * z s ^ A := by
  obtain ⟨C₀, A₀, h₀⟩ := h₂ 0
  obtain ⟨C₁, A₁, h₁⟩ := h₁ (2 * R + B)
  obtain ⟨C₂, A₂, h₂⟩ := h₂ (2 * R + B + A₁)
  refine ⟨|C₀| + (|C₁| + |C₂|), A₀ + (A₁ + A₂), by positivity, fun s ↦ ?_⟩
  have hz0 := zero_lt_one.trans_le (hz s)
  have hxy := mul_nonneg (hx s) (hy s)
  rcases le_total (a s) 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)).trans (by positivity)
  rcases hxy.eq_or_lt with h0 | h0
  · -- if `x y = 0`, the second bound for `N = 0` suffices
    calc a s * (x s * y s) ^ R ≤ a s * 1 := by
          gcongr; exact pow_le_one₀ hxy (h0.symm.le.trans zero_le_one)
      _ ≤ C₀ * z s ^ A₀ * (x s * y s) ^ B := by simpa using h₀ s
      _ ≤ |C₀| * z s ^ A₀ * 1 := by
          gcongr
          exacts [le_abs_self _, pow_le_one₀ hxy (h0.symm.le.trans zero_le_one)]
      _ ≤ _ := by
          rw [mul_one]
          gcongr
          exacts [le_add_of_nonneg_right (by positivity), hz s, Nat.le_add_right _ _]
  have hx0 := pos_of_mul_pos_left h0 (hy s)
  have hy0 := pos_of_mul_pos_right h0 (hx s)
  suffices a s * (x s * y s) ^ R ≤ (|C₁| + |C₂|) * z s ^ (A₁ + A₂) from this.trans <|
    mul_le_mul (le_add_of_nonneg_left (abs_nonneg C₀))
      (pow_le_pow_right₀ (hz s) (Nat.le_add_left _ _)) (by positivity) (by positivity)
  have h₁ : a s * x s ^ (2 * R + B) ≤ |C₁| * (y s * z s) ^ A₁ :=
    (h₁ s).trans (by gcongr; exact le_abs_self _)
  have h₂ : a s * y s ^ (2 * R + B + A₁) ≤ |C₂| * z s ^ A₂ * (x s * y s) ^ B :=
    (h₂ s).trans (by gcongr; exact le_abs_self _)
  -- the square of the left hand side
  have key : (a s * (x s * y s) ^ R) ^ 2 * (x s ^ B * y s ^ (B + A₁)) ≤
      (|C₁| * |C₂| * z s ^ (A₁ + A₂)) * (x s ^ B * y s ^ (B + A₁)) := by
    calc _ = (a s * x s ^ (2 * R + B)) * (a s * y s ^ (2 * R + B + A₁)) := by ring
      _ ≤ (|C₁| * (y s * z s) ^ A₁) * (|C₂| * z s ^ A₂ * (x s * y s) ^ B) := by gcongr
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  refine (le_of_mul_le_mul_right key (by positivity)).trans ?_
  have hz1 : z s ^ (A₁ + A₂) ≤ (z s ^ (A₁ + A₂)) ^ 2 :=
    le_self_pow₀ (one_le_pow₀ (hz s)) two_ne_zero
  rw [mul_pow]
  exact mul_le_mul (by nlinarith [abs_nonneg C₁, abs_nonneg C₂]) hz1 (by positivity)
    (by positivity)

end TauCeti
