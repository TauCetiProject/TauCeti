/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Dynamics.LyapunovStableSet
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Examples of stable sets

These examples separate the three forms of stability of `TauCeti.IsLyapunovStableSet`,
`TauCeti.IsLipschitzStableSet` and `TauCeti.IsComparisonStableSet`, and show that the time range
and the admissible data matter. In each, `edist` is both distances, every point is admissible
unless stated otherwise, and the solutions are the restrictions of explicit curves to arbitrary
time sets.

* **The twist of `ℂ`**, `t ↦ z * exp (‖z‖ * t * I)`, turns the circle of radius `r` at angular
  speed `r`. Each circle `‖z‖ = r` is Lipschitz stable for every time range, with `C = 1`, since
  the distance to it is constant along solutions. For `r > 0` and a time range containing
  `[0, ∞)` it is not stable with comparison solutions in itself: a solution starting at radius
  `r + η` turns faster than every solution on the circle, and becomes antipodal to each of them,
  at distance `2 r + η`. For the rotation `t ↦ z * exp (t * I)`, the circles are stable with
  comparison solutions in themselves. For both, a single point `z₀ ≠ 0` is unstable, since by the
  invariance of stable sets the solution starting at `z₀` would stay at `z₀`.
* **The flows `t ↦ exp (c * t) * x` of `ℝ`.** For `c ≤ 0` the origin is Lipschitz stable forward
  in time; it is unstable whenever `c * t` is unbounded above on the time range, in particular for
  `c = -1` on all of `ℝ`, and for `c = 1` forward in time. Each such flow is stable with
  comparison solutions in `ℝ`, about any set, because the comparison solution can be the solution
  itself: stability with comparison solutions in a set larger than `A` does not make `A` stable.
* **The saddle `(a, b) ↦ (exp (-t) * a, exp t * b)` of `ℝ × ℝ`.** Forward in time, the origin is
  unstable when every point is admissible, and Lipschitz stable for data on the axis `ℝ × {0}`.

## References

* T. Cazenave, *Semilinear Schrödinger equations*, Courant Lecture Notes 10, AMS, 2003, §8.3.
-/

public section

open Complex Metric Set
open scoped ENNReal NNReal Real

namespace TauCeti.Examples.LyapunovStableSet

/-! ### The twist and the rotation of `ℂ` -/

/-- The solutions of the twist of `ℂ`: on the time set `I`, `u` is the restriction of
`t ↦ u 0 * exp (‖u 0‖ * t * I)`, which turns the circle through `u 0` at angular speed `‖u 0‖`. -/
def IsTwistSolution (I : Set ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t ∈ I, u t = u 0 * exp ((‖u 0‖ * t : ℝ) * Complex.I)

/-- The solutions of the rotation of `ℂ`: on the time set `I`, `u` is the restriction of
`t ↦ u 0 * exp (t * I)`. -/
def IsRotationSolution (I : Set ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t ∈ I, u t = u 0 * exp ((t : ℝ) * Complex.I)

/-- The twist starting at `z` is a twist solution on every time set. -/
theorem isTwistSolution_twist (I : Set ℝ) (z : ℂ) :
    IsTwistSolution I fun t ↦ z * exp ((‖z‖ * t : ℝ) * Complex.I) := by
  intro t _
  simp

/-- The rotation starting at `z` is a rotation solution on every time set. -/
theorem isRotationSolution_rotation (I : Set ℝ) (z : ℂ) :
    IsRotationSolution I fun t ↦ z * exp ((t : ℝ) * Complex.I) := by
  intro t _
  simp

/-- Every point of `ℂ` has a nearest point on the circle of radius `r`, at distance `|‖z‖ - r|`. -/
private theorem exists_mem_sphere_norm_sub_eq (z : ℂ) (r : ℝ≥0) :
    ∃ p ∈ sphere (0 : ℂ) r, ‖z - p‖ = |‖z‖ - r| := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨(r : ℂ), by simp, by simp⟩
  · have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨((r / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hz'.ne']
    · have : z - ((r / ‖z‖ : ℝ) : ℂ) * z = ((1 - r / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast
        ring
      rw [this, norm_mul, norm_real, Real.norm_eq_abs]
      calc |1 - r / ‖z‖| * ‖z‖ = |(1 - r / ‖z‖) * ‖z‖| := by rw [abs_mul, abs_of_pos hz']
        _ = |‖z‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hz'.ne']

/-- The distance of `z` to the circle of radius `r` is `|‖z‖ - r|`. -/
private theorem iInf_edist_sphere (z : ℂ) (r : ℝ≥0) :
    (⨅ a ∈ sphere (0 : ℂ) r, edist z a) = ENNReal.ofReal |‖z‖ - r| := by
  refine le_antisymm ?_ (le_iInf₂ fun a ha ↦ ?_)
  · obtain ⟨p, hp, hzp⟩ := exists_mem_sphere_norm_sub_eq z r
    refine (biInf_le _ hp).trans_eq ?_
    rw [edist_dist, dist_eq_norm, hzp]
  · rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [mem_sphere_zero_iff_norm.mp ha] using abs_norm_sub_norm_le z a

/-- Each circle `‖z‖ = r` is Lipschitz stable for the twist, for every time range, with
constant `1`: the distance of a solution to the circle does not change. -/
theorem isLipschitzStableSet_twist (T : Set ℝ) (r : ℝ≥0) :
    IsLipschitzStableSet IsTwistSolution T univ edist edist (sphere 0 r) := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isTwistSolution_twist T x, by simp⟩, fun I _ u hu hu0 t ht ↦ ?_⟩⟩
  rw [hu t ht, hu0, iInf_edist_sphere, iInf_edist_sphere, norm_mul_exp_ofReal_mul_I,
    ENNReal.coe_one, one_mul]

/-- The twist starting at radius `r + η`, compared with any twist on the circle of radius `r`,
becomes antipodal to it at some positive time, at distance `2 r + η`. -/
private theorem exists_pos_norm_twist_sub_eq {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {p : ℂ}
    (hp : ‖p‖ = r) : ∃ t > 0,
      ‖((r + η : ℝ) : ℂ) * exp (((r + η) * t : ℝ) * Complex.I) -
        p * exp ((r * t : ℝ) * Complex.I)‖ = 2 * r + η := by
  set w : ℂ := -p / r
  have hw : ‖w‖ = 1 := by
    rw [norm_div, norm_neg, hp, norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  refine ⟨(arg w + 2 * π) / η, div_pos (by linarith [neg_pi_lt_arg w, Real.pi_pos]) hη, ?_⟩
  have hexp : exp ((η * ((arg w + 2 * π) / η) : ℝ) * Complex.I) = w := by
    rw [mul_div_cancel₀ _ hη.ne']
    push_cast
    rw [add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
    simpa [hw] using norm_mul_exp_arg_mul_I w
  set t := (arg w + 2 * π) / η
  have hsplit : exp (((r + η) * t : ℝ) * Complex.I) =
      exp ((r * t : ℝ) * Complex.I) * exp ((η * t : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [hsplit, hexp]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have : ((r + η : ℝ) : ℂ) * (exp ((r * t : ℝ) * Complex.I) * w) -
      p * exp ((r * t : ℝ) * Complex.I) =
      -(((2 * r + η) / r : ℝ) : ℂ) * (p * exp ((r * t : ℝ) * Complex.I)) := by
    simp only [w]
    push_cast
    field_simp
    ring
  rw [this, norm_mul, norm_neg, norm_mul_exp_ofReal_mul_I, hp, norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ hr.ne']

/-- For `r > 0` and a time range containing `[0, ∞)`, the circle `‖z‖ = r` is not stable for the
twist with comparison solutions in the circle itself, although it is Lipschitz stable
(`isLipschitzStableSet_twist`). -/
theorem not_isComparisonStableSet_twist {T : Set ℝ} (hT : Ici 0 ⊆ T) {r : ℝ≥0} (hr : 0 < r) :
    ¬ IsComparisonStableSet IsTwistSolution T univ edist edist (sphere 0 r) (sphere 0 r) := by
  intro h
  obtain ⟨C, -, δ, hδ, H⟩ := isComparisonStableSet_iff.mp h
  have hr' : (0 : ℝ) < r := hr
  -- Choose a perturbation of size `η` with `η < δ` and `C * η < r`.
  obtain ⟨η₁, -, hη₁, hη₁δ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  set η := min η₁ (r / (C + 1))
  have hη : 0 < η := lt_min (ENNReal.ofReal_pos.mp hη₁) (by positivity)
  have hηδ : ENNReal.ofReal η < δ :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hη₁δ
  have hCη : C * η < r := by
    calc (C : ℝ) * η ≤ C * (r / (C + 1)) := by gcongr; exact min_le_right _ _
      _ < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  set x : ℂ := ((r + η : ℝ) : ℂ)
  have hx : ‖x‖ = r + η := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hxA : (⨅ a ∈ sphere (0 : ℂ) r, edist x a) = ENNReal.ofReal η := by
    rw [iInf_edist_sphere, hx, add_sub_cancel_left, abs_of_pos hη]
  obtain ⟨-, U, hU, hUA, hle⟩ := H x (mem_univ x) (hxA ▸ hηδ)
  have hU0 : ‖U 0‖ = r := mem_sphere_zero_iff_norm.mp (hUA 0 (hT self_mem_Ici))
  obtain ⟨t, ht, hdist⟩ := exists_pos_norm_twist_sub_eq hr' hη hU0
  have hbound := hle T subset_rfl _ (isTwistSolution_twist T x) (by simp) t (hT ht.le)
  rw [hU t (hT ht.le), hU0, hx, hxA, edist_dist, dist_eq_norm, hdist, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
  linarith

/-- Each circle `‖z‖ = r` is stable for the rotation with comparison solutions in itself, for
every time range: the comparison solution is the rotation of a nearest point on the circle. -/
theorem isComparisonStableSet_rotation (T : Set ℝ) (r : ℝ≥0) :
    IsComparisonStableSet IsRotationSolution T univ edist edist (sphere 0 r) (sphere 0 r) := by
  refine isComparisonStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := exists_mem_sphere_norm_sub_eq x r
  refine ⟨⟨_, isRotationSolution_rotation T x, by simp⟩, _, isRotationSolution_rotation T p,
    fun t _ ↦ ?_, fun I _ u hu hu0 t ht ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_mul_exp_ofReal_mul_I, mem_sphere_zero_iff_norm.mp hp]
  · rw [hu t ht, hu0, iInf_edist_sphere, ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm,
      ← sub_mul, norm_mul_exp_ofReal_mul_I, hxp]

/-- For the twist and a time range containing `[0, ∞)`, a single point `z₀ ≠ 0` is unstable:
the solution starting at `z₀` reaches `-z₀`. -/
theorem not_isLyapunovStableSet_twist_singleton {T : Set ℝ} (hT : Ici 0 ⊆ T) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) : ¬ IsLyapunovStableSet IsTwistSolution T univ edist edist {z₀} := by
  intro h
  have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have ht : π / ‖z₀‖ ∈ T := hT (div_nonneg Real.pi_pos.le hpos.le)
  have hmem := h.mem_closure rfl (mem_univ z₀) (edist_self z₀) subset_rfl
    (isTwistSolution_twist T z₀) (by simp) ht
  rw [closure_singleton, mem_singleton_iff, mul_div_cancel₀ _ hpos.ne', exp_pi_mul_I] at hmem
  exact hz₀ (by linear_combination -hmem / 2)

/-- For the rotation and a time range containing `[0, ∞)`, a single point `z₀ ≠ 0` is unstable:
the solution starting at `z₀` reaches `-z₀`. -/
theorem not_isLyapunovStableSet_rotation_singleton {T : Set ℝ} (hT : Ici 0 ⊆ T) {z₀ : ℂ}
    (hz₀ : z₀ ≠ 0) : ¬ IsLyapunovStableSet IsRotationSolution T univ edist edist {z₀} := by
  intro h
  have hmem := h.mem_closure rfl (mem_univ z₀) (edist_self z₀) subset_rfl
    (isRotationSolution_rotation T z₀) (by simp) (hT Real.pi_pos.le)
  rw [closure_singleton, mem_singleton_iff, exp_pi_mul_I] at hmem
  exact hz₀ (by linear_combination -hmem / 2)

/-! ### The flows `t ↦ exp (c * t) * x` of `ℝ` -/

/-- The solutions of `x′ = c * x` on `ℝ`: on the time set `I`, `u` is the restriction of
`t ↦ exp (c * t) * u 0`. -/
def IsExpSolution (c : ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u t = Real.exp (c * t) * u 0

/-- The flow starting at `x` is a solution on every time set. -/
theorem isExpSolution_exp (c : ℝ) (I : Set ℝ) (x : ℝ) :
    IsExpSolution c I fun t ↦ Real.exp (c * t) * x := by
  intro t _
  simp

/-- For `c ≤ 0`, the origin is Lipschitz stable forward in time for `x′ = c * x`, with
constant `1`. -/
theorem isLipschitzStableSet_exp_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    IsLipschitzStableSet (IsExpSolution c) (Ici 0) univ edist edist {0} := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isExpSolution_exp c _ x, by simp⟩, fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  simp only [iInf_singleton, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hu t ht, hu0, abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_left (abs_nonneg x)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc (hI ht)))

/-- The origin is unstable for `x′ = c * x` whenever `c * t` is unbounded above on the time
range `T`. -/
theorem not_isLyapunovStableSet_exp {c : ℝ} {T : Set ℝ} (hT : ∀ R : ℝ, ∃ t ∈ T, R ≤ c * t) :
    ¬ IsLyapunovStableSet (IsExpSolution c) T univ edist edist {0} := by
  rw [isLyapunovStableSet_edist_iff (singleton_nonempty 0)]
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  obtain ⟨t, ht, hct⟩ := hT (2 / δ)
  have hx : infDist (δ / 2) {(0 : ℝ)} < δ := by
    rw [infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hlt := (H (δ / 2) (mem_univ _) hx).2 T subset_rfl _ (isExpSolution_exp c T (δ / 2))
    (by simp) t ht
  rw [infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
  have hexp : 2 / δ ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
  have : 1 ≤ Real.exp (c * t) * (δ / 2) := by
    calc (1 : ℝ) = 2 / δ * (δ / 2) := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-- Forward and backward times: the origin is unstable for all real times for `x′ = -x`, although
it is Lipschitz stable forward in time (`isLipschitzStableSet_exp_of_nonpos`). -/
theorem not_isLyapunovStableSet_exp_neg_one_univ :
    ¬ IsLyapunovStableSet (IsExpSolution (-1)) univ univ edist edist {0} :=
  not_isLyapunovStableSet_exp fun R ↦ ⟨-R, mem_univ _, by linarith⟩

/-- The origin is unstable forward in time for `x′ = x`. -/
theorem not_isLyapunovStableSet_exp_one :
    ¬ IsLyapunovStableSet (IsExpSolution 1) (Ici 0) univ edist edist {0} :=
  not_isLyapunovStableSet_exp fun R ↦ ⟨max R 0, le_max_right _ _, by simp⟩

/-- Every set `A` is stable for `x′ = c * x` with comparison solutions in `ℝ`, with any time
range and admissible data: the solution itself is a comparison solution. For `c = 1` and
`A = {0}` this holds although `{0}` is unstable (`not_isLyapunovStableSet_exp_one`). -/
theorem isComparisonStableSet_exp_univ (c : ℝ) (T : Set ℝ) (X₀ A : Set ℝ) :
    IsComparisonStableSet (IsExpSolution c) T X₀ edist edist A univ := by
  refine isComparisonStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isExpSolution_exp c T x, by simp⟩, _, isExpSolution_exp c T x, fun _ _ ↦ mem_univ _,
      fun I _ u hu hu0 t ht ↦ ?_⟩⟩
  rw [hu t ht, hu0, edist_self]
  exact zero_le

/-! ### The saddle of `ℝ × ℝ` -/

/-- The solutions of the saddle `(a, b)′ = (-a, b)` on `ℝ × ℝ`: on the time set `I`, `u` is the
restriction of `t ↦ (exp (-t) * a, exp t * b)` with `(a, b) = u 0`. -/
def IsSaddleSolution (I : Set ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ I, u t = (Real.exp (-t) * (u 0).1, Real.exp t * (u 0).2)

/-- The saddle flow starting at `x` is a solution on every time set. -/
theorem isSaddleSolution_saddle (I : Set ℝ) (x : ℝ × ℝ) :
    IsSaddleSolution I fun t ↦ (Real.exp (-t) * x.1, Real.exp t * x.2) := by
  intro t _
  simp

/-- Admissible data matter: with data on the stable axis `ℝ × {0}`, the origin is Lipschitz
stable forward in time for the saddle, with constant `1`. -/
theorem isLipschitzStableSet_saddle :
    IsLipschitzStableSet IsSaddleSolution (Ici 0) {x | x.2 = 0} edist edist {0} := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x hx _ ↦
    ⟨⟨_, isSaddleSolution_saddle _ x, by simp⟩, fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  have hx2 : x.2 = 0 := hx
  simp only [iInf_singleton, ENNReal.coe_one, one_mul, edist_dist, dist_zero_right]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hu t ht, hu0, hx2, Prod.norm_mk, Prod.norm_def, hx2, mul_zero, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hI ht)))) le_rfl

/-- With all of `ℝ × ℝ` as admissible data, the origin is unstable forward in time for the
saddle, although it is Lipschitz stable for data on the stable axis
(`isLipschitzStableSet_saddle`). -/
theorem not_isLyapunovStableSet_saddle :
    ¬ IsLyapunovStableSet IsSaddleSolution (Ici 0) univ edist edist {0} := by
  rw [isLyapunovStableSet_edist_iff (singleton_nonempty 0)]
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  have hδ2 : 0 ≤ 2 / δ := by positivity
  have hx : infDist ((0 : ℝ), δ / 2) {0} < δ := by
    rw [infDist_singleton, dist_zero_right, Prod.norm_mk, norm_zero,
      Real.norm_of_nonneg (by positivity), max_eq_right (by positivity)]
    linarith
  have hlt := (H _ (mem_univ _) hx).2 (Ici 0) subset_rfl _
    (isSaddleSolution_saddle _ ((0 : ℝ), δ / 2)) (by simp) (2 / δ) hδ2
  rw [infDist_singleton, dist_zero_right, Prod.norm_mk, mul_zero, norm_zero,
    Real.norm_of_nonneg (by positivity), max_eq_right (by positivity)] at hlt
  have hexp : 2 / δ ≤ Real.exp (2 / δ) := by linarith [Real.add_one_le_exp (2 / δ)]
  have : 1 ≤ Real.exp (2 / δ) * (δ / 2) := by
    calc (1 : ℝ) = 2 / δ * (δ / 2) := by field_simp
      _ ≤ _ := by gcongr
  linarith

end TauCeti.Examples.LyapunovStableSet
