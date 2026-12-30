/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Dynamics.LyapunovStableSet
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.Sphere
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Examples of stable sets

These examples show that Lipschitz stability of a set `A` (`TauCeti.IsLipschitzStableSet`) does not
imply stability with comparison solutions in `A` itself (`TauCeti.IsComparisonStableSet`), that
comparison solutions in a larger set do not even give stability (`TauCeti.IsLyapunovStableSet`), and
that the time range and the admissible data matter. In each, `edist` is both distances, every point
is admissible unless stated otherwise, and the solutions are the restrictions of explicit curves to
arbitrary time sets.

* **The twist of `ℂ`**, `t ↦ z * exp (‖z‖ * t * I)`, turns the circle of radius `r` at angular
  speed `r`. Each circle `‖z‖ = r` is Lipschitz stable for every time range, with `C = 1`, since
  the distance to it is constant along solutions. For `r > 0` and a time range containing
  `[0, ∞)` it is not stable with comparison solutions in itself: a solution starting at radius
  `r + η` turns faster than every solution on the circle, and becomes antipodal to each of them,
  at distance `2 r + η`. For the rotation `t ↦ z * exp (t * I)`, the circles are stable with
  comparison solutions in themselves, for every time range. For both, a single point `z₀ ≠ 0` is
  unstable when the time range contains the time at which the solution starting at `z₀` reaches
  `-z₀`, which is `π / ‖z₀‖` for the twist and `π` for the rotation: by the invariance of stable
  sets this solution would stay at `z₀`.
* **The flows `t ↦ exp (c * t) * x` of `ℝ`.** For `c ≤ 0` the origin is Lipschitz stable forward
  in time; it is unstable whenever `c * t` is unbounded above on the time range, in particular for
  `c = -1` on all of `ℝ`, and for `c = 1` forward in time. Each such flow is stable with
  comparison solutions in `ℝ`, about any set, because the comparison solution can be the solution
  itself. For `c = 1`, forward in time with every point admissible, the origin is nevertheless
  unstable: stability with comparison solutions in a set larger than `A` does not make `A` stable.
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

/-- `u` is a twist solution on `I` exactly when `u t = u 0 * exp (‖u 0‖ * t * I)` for `t ∈ I`. -/
theorem isTwistSolution_iff {I : Set ℝ} {u : ℝ → ℂ} :
    IsTwistSolution I u ↔ ∀ t ∈ I, u t = u 0 * exp ((‖u 0‖ * t : ℝ) * Complex.I) :=
  Iff.rfl

/-- `u` is a rotation solution on `I` exactly when `u t = u 0 * exp (t * I)` for `t ∈ I`. -/
theorem isRotationSolution_iff {I : Set ℝ} {u : ℝ → ℂ} :
    IsRotationSolution I u ↔ ∀ t ∈ I, u t = u 0 * exp ((t : ℝ) * Complex.I) :=
  Iff.rfl

/-- The twist starting at `z` is a twist solution on every time set. -/
theorem isTwistSolution_twist (I : Set ℝ) (z : ℂ) :
    IsTwistSolution I fun t ↦ z * exp ((‖z‖ * t : ℝ) * Complex.I) :=
  isTwistSolution_iff.mpr fun t _ ↦ by simp

/-- The rotation starting at `z` is a rotation solution on every time set. -/
theorem isRotationSolution_rotation (I : Set ℝ) (z : ℂ) :
    IsRotationSolution I fun t ↦ z * exp ((t : ℝ) * Complex.I) :=
  isRotationSolution_iff.mpr fun t _ ↦ by simp

/-- Twist solutions have constant norm. -/
theorem IsTwistSolution.norm_eq {I : Set ℝ} {u : ℝ → ℂ} (hu : IsTwistSolution I u) {t : ℝ}
    (ht : t ∈ I) : ‖u t‖ = ‖u 0‖ := by
  rw [isTwistSolution_iff.mp hu t ht, norm_mul_exp_ofReal_mul_I]

/-- The distance of a twist solution to the circle of radius `r` around `0` is constant. -/
theorem IsTwistSolution.infEDist_sphere_eq {I : Set ℝ} {u : ℝ → ℂ} (hu : IsTwistSolution I u)
    {t : ℝ} (ht : t ∈ I) (r : ℝ≥0) :
    infEDist (u t) (sphere 0 r) = infEDist (u 0) (sphere 0 r) := by
  simp only [Complex.infEDist_sphere _ _ r.coe_nonneg, dist_zero_right, hu.norm_eq ht]

/-- Each circle `‖z‖ = r` is Lipschitz stable for the twist, for every time range, with
constant `1`: the distance of a solution to the circle does not change
(`IsTwistSolution.infEDist_sphere_eq`). -/
theorem isLipschitzStableSet_twist (T : Set ℝ) (r : ℝ≥0) :
    IsLipschitzStableSet IsTwistSolution T univ edist edist (sphere 0 r) := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isTwistSolution_twist T x, by simp⟩, fun I _ u hu hu0 t ht ↦ ?_⟩⟩
  simpa only [infEDist, hu0, ENNReal.coe_one, one_mul] using (hu.infEDist_sphere_eq ht r).le

/-- The twist starting at radius `r + η`, compared with any twist on the circle of radius `r`,
becomes antipodal to it at some positive time, at distance `2 r + η`. -/
private theorem exists_pos_norm_twist_sub_eq {r η : ℝ} (hr : 0 < r) (hη : 0 < η) {p : ℂ}
    (hp : ‖p‖ = r) : ∃ t > 0,
      ‖((r + η : ℝ) : ℂ) * exp (((r + η) * t : ℝ) * Complex.I) -
        p * exp ((r * t : ℝ) * Complex.I)‖ = 2 * r + η := by
  -- Write `-p = r * exp (θ * I)` with `θ > 0`; the angle between the two twists is `θ` at `θ / η`.
  have hmem : -p ∈ circleMap 0 r '' Ioc 0 (2 * π) := by
    simp [image_circleMap_Ioc, hp, abs_of_pos hr]
  obtain ⟨θ, hθ, hθp⟩ := hmem
  refine ⟨θ / η, div_pos hθ.1 hη, ?_⟩
  have hp' : p = -(r * exp (θ * Complex.I)) := by rw [← circleMap_zero, hθp, neg_neg]
  have hangle : (r + η) * (θ / η) = θ + r * (θ / η) := by field_simp; ring
  have hdiff : ((r + η : ℝ) : ℂ) * exp (((r + η) * (θ / η) : ℝ) * Complex.I) -
      p * exp ((r * (θ / η) : ℝ) * Complex.I) =
      ((2 * r + η : ℝ) : ℂ) * exp ((θ + r * (θ / η) : ℝ) * Complex.I) := by
    rw [hangle, hp', ofReal_add θ, add_mul, Complex.exp_add]
    push_cast
    ring
  rw [hdiff, norm_mul_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg (by positivity)]

/-- For `r > 0` and a time range containing `[0, ∞)`, the circle `‖z‖ = r` is not stable for the
twist with comparison solutions in the circle itself, although it is Lipschitz stable
(`isLipschitzStableSet_twist`). -/
theorem not_isComparisonStableSet_twist {T : Set ℝ} (hT : Ici 0 ⊆ T) {r : ℝ≥0} (hr : 0 < r) :
    ¬ IsComparisonStableSet IsTwistSolution T univ edist edist (sphere 0 r) (sphere 0 r) := by
  intro h
  obtain ⟨C, -, δ, hδ, H⟩ := isComparisonStableSet_iff.mp h
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  -- Choose a perturbation of size `η` with `η < δ` and `C * η < r`.
  obtain ⟨η, -, hη₀, hηlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp <|
    lt_min hδ (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hr.ne') (ENNReal.coe_ne_top (r := C)))
  obtain ⟨hηδ, hηC⟩ := lt_min_iff.mp hηlt
  have hη : 0 < η := ENNReal.ofReal_pos.mp hη₀
  set x : ℂ := ((r + η : ℝ) : ℂ)
  have hx : ‖x‖ = r + η := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hxA : (⨅ a ∈ sphere (0 : ℂ) r, edist x a) = ENNReal.ofReal η := by
    simpa [infEDist, hx, abs_of_pos hη] using Complex.infEDist_sphere x 0 r.coe_nonneg
  obtain ⟨-, U, hU, hUA, hle⟩ := H x (mem_univ x) (hxA ▸ hηδ)
  have hU0 : ‖U 0‖ = r := mem_sphere_zero_iff_norm.mp (hUA 0 (hT self_mem_Ici))
  obtain ⟨t, ht, hdist⟩ := exists_pos_norm_twist_sub_eq hr' hη hU0
  -- At time `t` the distance to the comparison solution is `2 r + η`, but the bound is below `r`.
  have hUt : dist (x * exp ((‖x‖ * t : ℝ) * Complex.I)) (U t) = 2 * r + η := by
    rw [isTwistSolution_iff.mp hU t (hT ht.le), hU0, hx, dist_eq_norm, hdist]
  have hbound : ENNReal.ofReal (2 * r + η) < ENNReal.ofReal r := by
    calc ENNReal.ofReal (2 * r + η) = edist (x * exp ((‖x‖ * t : ℝ) * Complex.I)) (U t) := by
          rw [edist_dist, hUt]
      _ ≤ C * ENNReal.ofReal η :=
          hxA ▸ hle T subset_rfl _ (isTwistSolution_twist T x) (by simp) t (hT ht.le)
      _ < r := ENNReal.mul_lt_of_lt_div' hηC
      _ = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
  linarith [(ENNReal.ofReal_lt_ofReal_iff hr').mp hbound]

/-- The distance between two rotation solutions is constant. -/
theorem IsRotationSolution.edist_eq {I J : Set ℝ} {u v : ℝ → ℂ} (hu : IsRotationSolution I u)
    (hv : IsRotationSolution J v) {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J) :
    edist (u t) (v t) = edist (u 0) (v 0) := by
  simp only [edist_dist, dist_eq_norm, isRotationSolution_iff.mp hu t htI,
    isRotationSolution_iff.mp hv t htJ, ← sub_mul, norm_mul_exp_ofReal_mul_I]

/-- For every `z` there is a rotation on the circle `‖z‖ = r`, defined for all times, whose distance
to every rotation solution starting at `z` is always the distance of `z` to the circle. -/
theorem exists_isRotationSolution_edist_eq (z : ℂ) (r : ℝ≥0) :
    ∃ U, IsRotationSolution univ U ∧ (∀ t, U t ∈ sphere 0 r) ∧
      ∀ I u, IsRotationSolution I u → u 0 = z → ∀ t ∈ I,
        edist (u t) (U t) = infEDist z (sphere 0 r) := by
  obtain ⟨p, hp, hzp⟩ := Complex.exists_mem_sphere_dist_eq z 0 r.coe_nonneg
  refine ⟨_, isRotationSolution_rotation univ p, fun t ↦ ?_, fun I u hu hu0 t ht ↦ ?_⟩
  · simpa only [mem_sphere_zero_iff_norm, norm_mul_exp_ofReal_mul_I] using hp
  · rw [hu.edist_eq (isRotationSolution_rotation univ p) ht (mem_univ t), hu0,
      Complex.infEDist_sphere _ _ r.coe_nonneg, ← hzp, ← edist_dist]
    simp

/-- Each circle `‖z‖ = r` is stable for the rotation with comparison solutions in itself, for
every time range, with constant `1`: the comparison solution is the rotation of a nearest point on
the circle (`exists_isRotationSolution_edist_eq`). -/
theorem isComparisonStableSet_rotation (T : Set ℝ) (r : ℝ≥0) :
    IsComparisonStableSet IsRotationSolution T univ edist edist (sphere 0 r) (sphere 0 r) := by
  refine isComparisonStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦ ?_⟩
  obtain ⟨U, hU, hUr, hle⟩ := exists_isRotationSolution_edist_eq x r
  refine ⟨⟨_, isRotationSolution_rotation T x, by simp⟩, U,
    isRotationSolution_iff.mpr fun t _ ↦ isRotationSolution_iff.mp hU t (mem_univ t),
    fun t _ ↦ hUr t, fun I _ u hu hu0 t ht ↦ ?_⟩
  simpa only [infEDist, ENNReal.coe_one, one_mul] using (hle I u hu hu0 t ht).le

/-- For the twist, a single point `z₀ ≠ 0` is unstable for every time range containing
`π / ‖z₀‖`, the time at which the solution starting at `z₀` reaches `-z₀`. -/
theorem not_isLyapunovStableSet_twist_singleton {T : Set ℝ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hT : π / ‖z₀‖ ∈ T) : ¬ IsLyapunovStableSet IsTwistSolution T univ edist edist {z₀} := by
  intro h
  have heq := h.eq_of_singleton (mem_univ z₀) (edist_self z₀) subset_rfl
    (isTwistSolution_twist T z₀) (by simp) hT
  have hπ : ‖z₀‖ * (π / ‖z₀‖) = π := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₀)
  exact hz₀ (by simpa [hπ, neg_eq_self] using heq)

/-- For the rotation, a single point `z₀ ≠ 0` is unstable for every time range containing `π`, the
time at which the solution starting at `z₀` reaches `-z₀`. -/
theorem not_isLyapunovStableSet_rotation_singleton {T : Set ℝ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hT : π ∈ T) : ¬ IsLyapunovStableSet IsRotationSolution T univ edist edist {z₀} := by
  intro h
  have heq := h.eq_of_singleton (mem_univ z₀) (edist_self z₀) subset_rfl
    (isRotationSolution_rotation T z₀) (by simp) hT
  exact hz₀ (by simpa [neg_eq_self] using heq)

/-! ### The flows `t ↦ exp (c * t) * x` of `ℝ` -/

/-- The solutions of `x′ = c * x` on `ℝ`: on the time set `I`, `u` is the restriction of
`t ↦ exp (c * t) * u 0`. -/
def IsExpSolution (c : ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u t = Real.exp (c * t) * u 0

/-- `u` is a solution of `x′ = c * x` on `I` exactly when `u t = exp (c * t) * u 0` for `t ∈ I`. -/
theorem isExpSolution_iff {c : ℝ} {I : Set ℝ} {u : ℝ → ℝ} :
    IsExpSolution c I u ↔ ∀ t ∈ I, u t = Real.exp (c * t) * u 0 :=
  Iff.rfl

/-- The flow starting at `x` is a solution on every time set. -/
theorem isExpSolution_exp (c : ℝ) (I : Set ℝ) (x : ℝ) :
    IsExpSolution c I fun t ↦ Real.exp (c * t) * x :=
  isExpSolution_iff.mpr fun t _ ↦ by simp

/-- A solution of `x′ = c * x` is no farther from the origin than its initial value at the times `t`
with `c * t ≤ 0`. -/
theorem IsExpSolution.edist_zero_le {c : ℝ} {I : Set ℝ} {u : ℝ → ℝ} (hu : IsExpSolution c I u)
    {t : ℝ} (ht : t ∈ I) (hct : c * t ≤ 0) : edist (u t) 0 ≤ edist (u 0) 0 := by
  simp only [edist_dist, dist_zero_right]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [isExpSolution_iff.mp hu t ht, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hct)

/-- Two solutions of `x′ = c * x` with the same initial value are at distance `0` at every common
time. -/
theorem IsExpSolution.edist_eq_zero {c : ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} (hu : IsExpSolution c I u)
    (hv : IsExpSolution c J v) (h₀ : u 0 = v 0) {t : ℝ} (htI : t ∈ I) (htJ : t ∈ J) :
    edist (u t) (v t) = 0 := by
  rw [isExpSolution_iff.mp hu t htI, isExpSolution_iff.mp hv t htJ, h₀, edist_self]

/-- For `c ≤ 0`, the origin is Lipschitz stable forward in time for `x′ = c * x`, with
constant `1` (`IsExpSolution.edist_zero_le`). -/
theorem isLipschitzStableSet_exp_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    IsLipschitzStableSet (IsExpSolution c) (Ici 0) univ edist edist {0} := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isExpSolution_exp c _ x, by simp⟩, fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  simpa only [iInf_singleton, ENNReal.coe_one, one_mul, hu0] using
    hu.edist_zero_le ht (mul_nonpos_of_nonpos_of_nonneg hc (hI ht))

/-- The origin is unstable for `x′ = c * x` whenever `c * t` is unbounded above on the time
range `T`. -/
theorem not_isLyapunovStableSet_exp {c : ℝ} {T : Set ℝ} (hT : ∀ R : ℝ, ∃ t ∈ T, R ≤ c * t) :
    ¬ IsLyapunovStableSet (IsExpSolution c) T univ edist edist {0} := by
  rw [isLyapunovStableSet_edist_iff (singleton_nonempty 0)]
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  obtain ⟨t, ht, hct⟩ := hT (2 / δ)
  have hx : infDist (δ / 2) {(0 : ℝ)} < δ := by
    rw [infDist_singleton, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    linarith
  have hlt := (H (δ / 2) (mem_univ _) hx).2 T subset_rfl _ (isExpSolution_exp c T (δ / 2))
    (by simp) t ht
  rw [infDist_singleton, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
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
range and admissible data: the solution itself is a comparison solution, at distance `0`
(`IsExpSolution.edist_eq_zero`). In particular this holds for `c = 1` and `A = {0}` forward in time
with every point admissible, although `{0}` is then unstable (`not_isLyapunovStableSet_exp_one`). -/
theorem isComparisonStableSet_exp_univ (c : ℝ) (T : Set ℝ) (X₀ A : Set ℝ) :
    IsComparisonStableSet (IsExpSolution c) T X₀ edist edist A univ := by
  refine isComparisonStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x _ _ ↦
    ⟨⟨_, isExpSolution_exp c T x, by simp⟩, _, isExpSolution_exp c T x, fun _ _ ↦ mem_univ _,
      fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  exact (hu.edist_eq_zero (isExpSolution_exp c T x) (by simp [hu0]) ht (hI ht)).trans_le zero_le

/-! ### The saddle of `ℝ × ℝ` -/

/-- The solutions of the saddle `(a, b)′ = (-a, b)` on `ℝ × ℝ`: on the time set `I`, `u` is the
restriction of `t ↦ (exp (-t) * a, exp t * b)` with `(a, b) = u 0`. -/
def IsSaddleSolution (I : Set ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ I, u t = (Real.exp (-t) * (u 0).1, Real.exp t * (u 0).2)

/-- `u` is a saddle solution on `I` exactly when `u t = (exp (-t) * (u 0).1, exp t * (u 0).2)` for
`t ∈ I`. -/
theorem isSaddleSolution_iff {I : Set ℝ} {u : ℝ → ℝ × ℝ} :
    IsSaddleSolution I u ↔ ∀ t ∈ I, u t = (Real.exp (-t) * (u 0).1, Real.exp t * (u 0).2) :=
  Iff.rfl

/-- The saddle flow starting at `x` is a solution on every time set. -/
theorem isSaddleSolution_saddle (I : Set ℝ) (x : ℝ × ℝ) :
    IsSaddleSolution I fun t ↦ (Real.exp (-t) * x.1, Real.exp t * x.2) :=
  isSaddleSolution_iff.mpr fun t _ ↦ by simp

/-- A solution of `x′ = x` gives a saddle solution on the unstable axis `{0} × ℝ`. -/
theorem IsExpSolution.isSaddleSolution {I : Set ℝ} {u : ℝ → ℝ} (hu : IsExpSolution 1 I u) :
    IsSaddleSolution I fun t ↦ (0, u t) :=
  isSaddleSolution_iff.mpr fun t ht ↦ by simpa using isExpSolution_iff.mp hu t ht

/-- A saddle solution starting on the stable axis `ℝ × {0}` is no farther from the origin than its
initial value at the times `t ≥ 0`. -/
theorem IsSaddleSolution.edist_zero_le {I : Set ℝ} {u : ℝ → ℝ × ℝ} (hu : IsSaddleSolution I u)
    (hu0 : (u 0).2 = 0) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) : edist (u t) 0 ≤ edist (u 0) 0 := by
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
  have hut : u t = (Real.exp (-t) * (u 0).1, 0) := by
    simpa [hu0] using isSaddleSolution_iff.mp hu t ht
  simp only [edist_dist, dist_zero_right]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖u t‖ = Real.exp (-t) * ‖(u 0).1‖ := by
        rw [hut, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_mul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖(u 0).1‖ := mul_le_of_le_one_left (norm_nonneg _) hexp
    _ ≤ ‖u 0‖ := norm_fst_le _

/-- Admissible data matter: with data on the stable axis `ℝ × {0}`, the origin is Lipschitz
stable forward in time for the saddle, with constant `1` (`IsSaddleSolution.edist_zero_le`). -/
theorem isLipschitzStableSet_saddle :
    IsLipschitzStableSet IsSaddleSolution (Ici 0) {x | x.2 = 0} edist edist {0} := by
  refine isLipschitzStableSet_iff.mpr ⟨1, one_pos, 1, one_pos, fun x hx _ ↦
    ⟨⟨_, isSaddleSolution_saddle _ x, by simp⟩, fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  simpa only [iInf_singleton, ENNReal.coe_one, one_mul, hu0] using
    hu.edist_zero_le (hu0 ▸ hx) ht (hI ht)

/-- With all of `ℝ × ℝ` as admissible data, the origin is unstable forward in time for the
saddle, although it is Lipschitz stable for data on the stable axis
(`isLipschitzStableSet_saddle`). -/
theorem not_isLyapunovStableSet_saddle :
    ¬ IsLyapunovStableSet IsSaddleSolution (Ici 0) univ edist edist {0} := by
  -- On the unstable axis the saddle is the flow of `x′ = x`, whose origin is unstable.
  refine fun h ↦ not_isLyapunovStableSet_exp_one (isLyapunovStableSet_iff.mpr fun ε hε ↦ ?_)
  have hdist (y : ℝ) : edist ((0 : ℝ), y) 0 = edist y 0 := by
    rw [← Prod.mk_zero_zero, edist_dist, edist_dist, dist_prod_same_left]
  obtain ⟨δ, hδ, H⟩ := isLyapunovStableSet_iff.mp h ε hε
  simp only [iInf_singleton] at H ⊢
  refine ⟨δ, hδ, fun x _ hx ↦ ⟨⟨_, isExpSolution_exp 1 _ x, by simp⟩, fun I hI u hu hu0 t ht ↦ ?_⟩⟩
  simpa only [hdist] using (H (0, x) (mem_univ _) (by rwa [hdist])).2 I hI _ hu.isSaddleSolution
    (by simp only [hu0]) t ht

end TauCeti.Examples.LyapunovStableSet
