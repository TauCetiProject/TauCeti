/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Topology.UnitInterval.Rotate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Constructions.UnitInterval.Rotate
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Weighted anchored and unanchored kernels on the unit cube

The weighted Sobolev spaces of quasi-Monte Carlo integration on the unit cube `[0, 1]^s` are the
reproducing kernel Hilbert spaces of two families of kernels, both built from a kernel in one
variable.

* The *anchored* kernel with anchor `c` and product weights `γⱼ` is
  `K(x, y) = ∏ⱼ (1 + γⱼ η_c(xⱼ, yⱼ))`, where `η_c(x, y)` is `min(x, y) − c` if `x, y > c`, is
  `c − max(x, y)` if `x, y < c`, and is `0` otherwise.
* The *unanchored* kernel with general weights `γ_u` is `K(x, y) = ∑_u γ_u ∏_{j ∈ u} η(xⱼ, yⱼ)`,
  the sum over the subsets `u` of the coordinates, where
  `η(x, y) = B₂(|x − y|)/2 + (x − 1/2)(y − 1/2)` and `B₂(x) = x² − x + 1/6` is the second
  Bernoulli polynomial.

Both kernels are positive semidefinite for nonnegative weights. The one-variable kernels are Gram
kernels of square integrable functions: `η_c(x, y)` is the length of the intersection of the
intervals between `c` and `x` and between `c` and `y`, the inner product of their indicator
functions, and for `x, y ∈ [0, 1]`, `η(x, y) = ∫₀¹ k_x k_y` with `k_x(t) = t` for `t ≤ x` and
`k_x(t) = t − 1` for `t > x`. The kernels on the cube are sums of Schur products of these.

## Main definitions

* `TauCeti.Cube s`: the unit cube `[0, 1]^s`, as the type `Fin s → unitInterval`.
* `TauCeti.anchoredEta c`, `TauCeti.anchoredKernel s γ c`: the anchored kernel in one variable
  and on the cube.
* `TauCeti.bernoulliTwo`: the Bernoulli polynomial `B₂`, as a real function.
* `TauCeti.unanchoredEta`, `TauCeti.unanchoredKernel s γ`: the unanchored kernel in one variable
  and on the cube.
* `TauCeti.productWeights γ s`: the product weights `γ_u = ∏_{j ∈ u} γⱼ`.

## Main results

* `TauCeti.anchoredEta_eq_volume_real`: `η_c(x, y)` is the length of the intersection of the
  intervals between `c` and `x` and between `c` and `y`.
* `TauCeti.posSemidef_anchoredEta`, `TauCeti.posSemidef_anchoredKernel`: the anchored kernels
  are positive semidefinite, for every real anchor and nonnegative weights.
* `TauCeti.unanchoredEta_of_le`: `η(x, y) = 1/3 − y + (x² + y²)/2` for `x ≤ y`.
* `TauCeti.posSemidef_unanchoredEta`, `TauCeti.posSemidef_unanchoredKernel`: the unanchored
  kernels are positive semidefinite on the unit interval and the unit cube, for nonnegative
  weights.
* `TauCeti.unanchoredKernel_productWeights`: for product weights the unanchored kernel is the
  product `∏ⱼ (1 + γⱼ η(xⱼ, yⱼ))`.
* `TauCeti.integral_unanchoredEta`, `TauCeti.integral_unanchoredKernel`: `∫₀¹ η(x, y) dy = 0`, so
  the integral of the unanchored kernel over its second argument is the weight `γ_∅`.
* `TauCeti.integral_unanchoredEta_rotate`: `∫₀¹ η({x + t}, {y + t}) dt = B₂({x − y})`.

## References

* J. Dick, F. Y. Kuo, I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288: (4.1), p. 179, §4.2, p. 180, (4.3), p. 180, and (4.7),
  p. 182.
-/

public section

open Finset Matrix MeasureTheory Set

namespace TauCeti

/-! ### The anchored kernel -/

/-- The anchored kernel `η_c` in one variable, with anchor `c`: `η_c(x, y)` is `min(x, y) − c`
if `x` and `y` are greater than `c`, it is `c − max(x, y)` if both are less than `c`, and it is
`0` otherwise. -/
noncomputable def anchoredEta (c x y : ℝ) : ℝ :=
  if c < x ∧ c < y then min x y - c else if x < c ∧ y < c then c - max x y else 0

/-- The defining formula of the anchored kernel in one variable. -/
theorem anchoredEta_def (c x y : ℝ) : anchoredEta c x y =
    if c < x ∧ c < y then min x y - c else if x < c ∧ y < c then c - max x y else 0 := (rfl)

/-- The anchored kernel `η_c(x, y)` is the length of the intersection of the intervals between
`c` and `x` and between `c` and `y`. -/
theorem anchoredEta_eq_volume_real (c x y : ℝ) :
    anchoredEta c x y = volume.real (uIoc c x ∩ uIoc c y) := by
  rw [uIoc, uIoc, Set.Ioc_inter_Ioc, Measure.real, Real.volume_Ioc, anchoredEta_def]
  split_ifs with h1 h2
  · rw [ENNReal.toReal_ofReal (by grind)]
    grind
  · rw [ENNReal.toReal_ofReal (by grind)]
    grind
  · rw [ENNReal.toReal_ofReal_eq_iff.mpr (by grind)]
    grind

/-- The anchored kernel in one variable is symmetric. -/
theorem anchoredEta_comm (c x y : ℝ) : anchoredEta c x y = anchoredEta c y x := by
  rw [anchoredEta_eq_volume_real, anchoredEta_eq_volume_real, Set.inter_comm]

/-- The anchored kernel in one variable is positive semidefinite on the real line, for every
real anchor `c`: it is the Gram kernel of the indicator functions of the intervals between `c`
and `x`. -/
theorem posSemidef_anchoredEta (c : ℝ) : Matrix.PosSemidef (anchoredEta c) := by
  have hfin (x : ℝ) : volume (uIoc c x) ≠ ⊤ := by
    rw [uIoc]
    exact measure_Ioc_lt_top.ne
  have h : anchoredEta c = Matrix.of fun x y ↦ volume.real (uIoc c x ∩ uIoc c y) := by
    ext x y
    exact anchoredEta_eq_volume_real c x y
  rw [h]
  exact posSemidef_matrix_measure_inter (fun _ ↦ measurableSet_uIoc) hfin

/-- The unit cube `[0, 1]^s`, as a type. -/
abbrev Cube (s : ℕ) : Type := Fin s → unitInterval

/-- The anchored kernel `K(x, y) = ∏ⱼ (1 + γⱼ η_c(xⱼ, yⱼ))` on the unit cube, with anchor `c`
and product weights `γⱼ`. -/
noncomputable def anchoredKernel (s : ℕ) (γ : ℕ → ℝ) (c : ℝ) (x y : Cube s) : ℝ :=
  ∏ j : Fin s, (1 + γ j * anchoredEta c (x j) (y j))

/-- The defining formula of the anchored kernel. -/
theorem anchoredKernel_def (s : ℕ) (γ : ℕ → ℝ) (c : ℝ) (x y : Cube s) :
    anchoredKernel s γ c x y = ∏ j : Fin s, (1 + γ j * anchoredEta c (x j) (y j)) := (rfl)

/-- The anchored kernel on the unit cube is positive semidefinite, for nonnegative weights and
every real anchor. -/
theorem posSemidef_anchoredKernel (s : ℕ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γ j) (c : ℝ) :
    Matrix.PosSemidef (anchoredKernel s γ c) := by
  have h : anchoredKernel s γ c = fun x y : Cube s ↦
      ∏ j : Fin s, (1 + γ j * anchoredEta c (x j) (y j)) := by
    ext x y
    rw [anchoredKernel_def]
  rw [h]
  refine posSemidef_schur_finset_prod fun j _ ↦ ?_
  -- The factor `1 + γⱼ η_c(xⱼ, yⱼ)`, a function of `x` and `y`, is entrywise the all-ones
  -- matrix plus `γⱼ` times the matrix `η_c` reindexed by `x ↦ xⱼ`.
  refine (congrArg Matrix.PosSemidef ?_).mp (posSemidef_const_one.add
    (((posSemidef_anchoredEta c).submatrix fun x : Cube s ↦ (x j : ℝ)).smul (hγ j)))
  refine Matrix.ext fun x y ↦ (Matrix.add_apply _ _ x y).trans ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact congrArg (fun t ↦ 1 + γ j * t) (Matrix.submatrix_apply _ _ _ _ _)

/-- On the diagonal the anchored kernel in one variable is the distance to the anchor. -/
@[simp]
theorem anchoredEta_self (c x : ℝ) : anchoredEta c x x = |x - c| := by
  rw [anchoredEta_eq_volume_real, Set.inter_self, measureReal_def, Real.volume_uIoc,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The anchored kernel in one variable is
`η_c(x, y) = max(min(x, y) - c, 0) + max(c - max(x, y), 0)` for all `x`, `y` and `c`. -/
theorem anchoredEta_eq_max_add_max (c x y : ℝ) :
    anchoredEta c x y = max (min x y - c) 0 + max (c - max x y) 0 := by
  rw [anchoredEta_def]
  grind

/-- The anchored kernel in one variable is jointly continuous. -/
@[fun_prop]
theorem continuous_anchoredEta (c : ℝ) : Continuous fun p : ℝ × ℝ ↦ anchoredEta c p.1 p.2 := by
  simp only [anchoredEta_eq_max_add_max]
  fun_prop

/-- The anchored kernel on the unit cube is jointly continuous, for all real weights. -/
@[fun_prop]
theorem continuous_anchoredKernel (s : ℕ) (γ : ℕ → ℝ) (c : ℝ) :
    Continuous fun p : Cube s × Cube s ↦ anchoredKernel s γ c p.1 p.2 := by
  simp only [anchoredKernel_def]
  refine continuous_finsetProd _ fun j _ ↦ continuous_const.add (continuous_const.mul ?_)
  exact (continuous_anchoredEta c).comp (f := fun p : Cube s × Cube s ↦ ((p.1 j : ℝ), (p.2 j : ℝ)))
    (by fun_prop)

/-- On the diagonal the anchored kernel with nonnegative weights is at most
`exp (max |c| |1 - c| * ∑_{j < s} γⱼ)`. -/
theorem anchoredKernel_self_le {s : ℕ} {γ : ℕ → ℝ} (hγ : ∀ j < s, 0 ≤ γ j) (c : ℝ) (x : Cube s) :
    anchoredKernel s γ c x x ≤ Real.exp (max |c| |1 - c| * ∑ j ∈ Finset.range s, γ j) := by
  have hdist (j : Fin s) : |(x j : ℝ) - c| ≤ max |c| |1 - c| := by
    have := unitInterval.nonneg (x j)
    have := unitInterval.le_one (x j)
    grind
  simp only [anchoredKernel_def, anchoredEta_self]
  refine (Real.prod_one_add_le_exp_sum _ fun j : Fin s ↦
    mul_nonneg (hγ j j.isLt) (abs_nonneg _)).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ ↦ (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hdist j) (hγ j j.isLt))

/-- If the anchored kernel reproduces in every positive dimension, all weights are nonnegative. -/
theorem nonneg_of_kernel_eq_anchoredKernel {γ : ℕ → ℝ} {c : ℝ}
    {H : ℕ → Type*} [∀ s, NormedAddCommGroup (H s)]
    [∀ s, InnerProductSpace ℝ (H s)] [∀ s, CompleteSpace (H s)] [∀ s, RKHS ℝ (H s) (Cube s) ℝ]
    (hK : ∀ s, 1 ≤ s →
      RKHS.kernel (H s) = positiveDefiniteKernelOperator (anchoredKernel s γ c)) (j : ℕ) :
    0 ≤ γ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- Two points that differ by `1` in coordinate `j` have kernel vectors at squared distance
  -- `γ j` times a positive product over the earlier coordinates.
  let P : ℝ := ∏ i : Fin j, (1 + γ i * |0 - c|)
  have hP : 0 < P := prod_pos fun i _ ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (ih i i.isLt) (abs_nonneg _))
  let x (t : unitInterval) : Cube (j + 1) := Fin.snoc (α := fun _ ↦ unitInterval) 0 t
  have hval (t u : unitInterval) : RKHS.kernel (H (j + 1)) (x t) (x u) 1 =
      P * (1 + γ j * anchoredEta c t u) := by
    simp [hK (j + 1) (Nat.succ_pos j), anchoredKernel_def, Fin.prod_univ_castSucc, x, P]
  have h := real_inner_self_nonneg
    (x := RKHS.kerFun (H (j + 1)) (x 1) (1 : ℝ) - RKHS.kerFun (H (j + 1)) (x 0) (1 : ℝ))
  simp only [inner_sub_left, inner_sub_right, RKHS.inner_kerFun_one_kerFun_one, hval] at h
  have h01 : anchoredEta c 1 1 - anchoredEta c 1 0 -
      (anchoredEta c 0 1 - anchoredEta c 0 0) = 1 := by
    simp only [anchoredEta_def]
    grind
  have hγP : 0 ≤ P * γ j := by
    calc 0 ≤ _ := h
      _ = P * γ j * (anchoredEta c 1 1 - anchoredEta c 1 0 -
          (anchoredEta c 0 1 - anchoredEta c 0 0)) := by
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
        ring
      _ = P * γ j := by rw [h01, mul_one]
  exact nonneg_of_mul_nonneg_right hγP hP

/-! ### The unanchored kernel -/

/-- The Bernoulli polynomial `B₂(x) = x² − x + 1/6`, as a real function. -/
noncomputable def bernoulliTwo (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- The defining formula of the Bernoulli polynomial `B₂`. -/
theorem bernoulliTwo_def (x : ℝ) : bernoulliTwo x = x ^ 2 - x + 1 / 6 := (rfl)

/-- The function `bernoulliTwo` is the Bernoulli function `bernoulliFun 2` of Mathlib. -/
theorem bernoulliTwo_eq_bernoulliFun (x : ℝ) : bernoulliTwo x = bernoulliFun 2 x := by
  rw [bernoulliTwo_def, bernoulliFun_two, one_div]

/-- The unanchored kernel `η(x, y) = B₂(|x − y|)/2 + (x − 1/2)(y − 1/2)` in one variable. -/
noncomputable def unanchoredEta (x y : ℝ) : ℝ :=
  bernoulliTwo |x - y| / 2 + (x - 1 / 2) * (y - 1 / 2)

/-- The defining formula of the unanchored kernel in one variable. -/
theorem unanchoredEta_def (x y : ℝ) :
    unanchoredEta x y = bernoulliTwo |x - y| / 2 + (x - 1 / 2) * (y - 1 / 2) := (rfl)

/-- The unanchored kernel in one variable is symmetric. -/
theorem unanchoredEta_comm (x y : ℝ) : unanchoredEta x y = unanchoredEta y x := by
  rw [unanchoredEta_def, unanchoredEta_def, abs_sub_comm, mul_comm]

/-- For `x ≤ y`, the unanchored kernel is `η(x, y) = 1/3 − y + (x² + y²)/2`. -/
theorem unanchoredEta_of_le {x y : ℝ} (hxy : x ≤ y) :
    unanchoredEta x y = 1 / 3 - y + (x ^ 2 + y ^ 2) / 2 := by
  rw [unanchoredEta_def, bernoulliTwo_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  ring

/-- The function `k_x` on `(0, 1]` with `η(x, y) = ∫₀¹ k_x k_y`: it is `t` for `t ≤ x` and
`t − 1` for `t > x`. -/
private noncomputable def unanchoredFactor (x t : ℝ) : ℝ := if t ≤ x then t else t - 1

/-- The functions `k_x` are square integrable on `(0, 1]`, since they are measurable and bounded
by `1` there. -/
private theorem memLp_unanchoredFactor (x : ℝ) :
    MemLp (unanchoredFactor x) 2 (volume.restrict (Ioc 0 1)) := by
  refine MemLp.of_bound (Measurable.ite measurableSet_Iic measurable_id
    (measurable_id.sub_const 1)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [unanchoredFactor, Real.norm_eq_abs]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]

/-- The integral `∫₀¹ k_x k_y = η(x, y)` for `x` and `y` in the unit interval: for `x ≤ y` the
integrand is `t²` on `(0, x]`, `(t − 1) t` on `(x, y]` and `(t − 1)²` on `(y, 1]`. -/
private theorem integral_unanchoredFactor_mul {x y : ℝ} (hx' : x ∈ Icc (0 : ℝ) 1)
    (hy' : y ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioc 0 1, unanchoredFactor x t * unanchoredFactor y t = unanchoredEta x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [unanchoredEta_comm, ← this hy' hx' (le_of_not_ge hxy)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
  obtain ⟨hx, hy⟩ : 0 ≤ x ∧ y ≤ 1 := ⟨hx'.1, hy'.2⟩
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable
      (fun t ↦ unanchoredFactor x t * unanchoredFactor y t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (IntegrableOn.mono_set
      ((memLp_unanchoredFactor x).integrable_mul (memLp_unanchoredFactor y))
      (Ioc_subset_Ioc ha hb))
  have h1 : ∫ t in 0..x, unanchoredFactor x t * unanchoredFactor y t = ∫ t in 0..x, t * t :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hx] at ht
      simp [unanchoredFactor, ht.2, ht.2.trans hxy])
  have h2 : ∫ t in x..y, unanchoredFactor x t * unanchoredFactor y t =
      ∫ t in x..y, (t - 1) * t :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hxy] at ht
      simp [unanchoredFactor, not_le.mpr ht.1, ht.2])
  have h3 : ∫ t in y..1, unanchoredFactor x t * unanchoredFactor y t =
      ∫ t in y..1, (t - 1) * (t - 1) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hy] at ht
      simp [unanchoredFactor, not_le.mpr ht.1, not_le.mpr (hxy.trans_lt ht.1)])
  have e1 : ∫ t in 0..x, t * t = x ^ 3 / 3 := by
    norm_num [← pow_two, integral_pow]
  have e2 : ∫ t in x..y, (t - 1) * t = (y ^ 3 - x ^ 3) / 3 - (y ^ 2 - x ^ 2) / 2 := by
    norm_num [sub_mul, ← pow_two, integral_pow]
  have e3 : ∫ t in y..1, (t - 1) * (t - 1) = -(y - 1) ^ 3 / 3 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t ↦ t * t) 1]
    norm_num [← pow_two, integral_pow]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 y le_rfl (hx.trans hxy) hy) (hint y 1 (hx.trans hxy) hy le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 x le_rfl hx (hxy.trans hy)) (hint x y hx hxy hy), h1, h2, h3, e1, e2, e3,
    unanchoredEta_of_le hxy]
  ring

/-- The unanchored kernel in one variable is positive semidefinite on the unit interval: it is
the Gram kernel of the functions `k_x` in `L²(0, 1)`, where `k_x(t)` is `t` for `t ≤ x` and
`t − 1` for `t > x`. -/
theorem posSemidef_unanchoredEta :
    Matrix.PosSemidef fun x y : unitInterval ↦ unanchoredEta x y := by
  have h : (fun x y : unitInterval ↦ unanchoredEta x y) =
      gram ℝ fun x : unitInterval ↦ (memLp_unanchoredFactor x).toLp (unanchoredFactor x) := by
    ext x y
    rw [gram_apply, L2.inner_def]
    have hae : (fun t ↦ inner ℝ ((memLp_unanchoredFactor x).toLp (unanchoredFactor x) t)
        ((memLp_unanchoredFactor y).toLp (unanchoredFactor y) t)) =ᵐ[volume.restrict (Ioc 0 1)]
        fun t ↦ unanchoredFactor y t * unanchoredFactor x t := by
      filter_upwards [(memLp_unanchoredFactor x).coeFn_toLp,
        (memLp_unanchoredFactor y).coeFn_toLp] with t hxt hyt
      rw [hxt, hyt, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hae, integral_unanchoredFactor_mul y.property x.property,
      unanchoredEta_comm]
  rw [h]
  exact posSemidef_gram ℝ _

/-- The unanchored kernel `K(x, y) = ∑_u γ_u ∏_{j ∈ u} η(xⱼ, yⱼ)` on the unit cube, with general
weights `γ_u`; the sum is over all sets `u` of coordinates. -/
noncomputable def unanchoredKernel (s : ℕ) (γ : Finset (Fin s) → ℝ) (x y : Cube s) : ℝ :=
  ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, unanchoredEta (x j) (y j)

/-- The defining formula of the unanchored kernel. -/
theorem unanchoredKernel_def (s : ℕ) (γ : Finset (Fin s) → ℝ) (x y : Cube s) :
    unanchoredKernel s γ x y =
      ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, unanchoredEta (x j) (y j) := (rfl)

/-- The product weights `γ_u = ∏_{j ∈ u} γⱼ` of a sequence `γ` of weights of the coordinates. -/
def productWeights (γ : ℕ → ℝ) (s : ℕ) : Finset (Fin s) → ℝ :=
  fun u ↦ ∏ j ∈ u, γ j

/-- The defining formula of the product weights. -/
@[simp] theorem productWeights_apply (γ : ℕ → ℝ) (s : ℕ) (u : Finset (Fin s)) :
    productWeights γ s u = ∏ j ∈ u, γ j := (rfl)

/-- For product weights, the unanchored kernel is the product of the kernels
`1 + γⱼ η(xⱼ, yⱼ)` in one variable each. -/
theorem unanchoredKernel_productWeights (s : ℕ) (γ : ℕ → ℝ) (x y : Cube s) :
    unanchoredKernel s (productWeights γ s) x y =
      ∏ j : Fin s, (1 + γ j * unanchoredEta (x j) (y j)) := by
  simp only [unanchoredKernel_def, productWeights_apply, ← Finset.prod_mul_distrib,
    Finset.prod_one_add, Finset.powerset_univ]

/-- The unanchored kernel on the unit cube is positive semidefinite, for nonnegative weights. -/
theorem posSemidef_unanchoredKernel (s : ℕ) {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, 0 ≤ γ u) :
    Matrix.PosSemidef (unanchoredKernel s γ) := by
  have h : unanchoredKernel s γ = ∑ u : Finset (Fin s),
      γ u • fun x y : Cube s ↦ ∏ j ∈ u, unanchoredEta (x j) (y j) := by
    ext x y
    simp only [unanchoredKernel_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  refine Matrix.posSemidef_sum _ fun u _ ↦ (posSemidef_schur_finset_prod fun j _ ↦ ?_).smul (hγ u)
  -- The factor `η(xⱼ, yⱼ)`, a function of `x` and `y`, is entrywise the matrix `η` reindexed
  -- by `x ↦ xⱼ`.
  refine (congrArg Matrix.PosSemidef ?_).mp
    (posSemidef_unanchoredEta.submatrix fun x : Cube s ↦ x j)
  exact Matrix.ext fun x y ↦ Matrix.submatrix_apply _ _ _ _ _

/-! ### Integrals of the unanchored kernel -/

/-- The unanchored kernel in one variable is jointly continuous. -/
@[fun_prop]
theorem continuous_unanchoredEta : Continuous fun p : ℝ × ℝ ↦ unanchoredEta p.1 p.2 := by
  simp only [unanchoredEta_def, bernoulliTwo_def]
  fun_prop

/-- The unanchored kernel on the unit cube is jointly continuous. -/
@[fun_prop]
theorem continuous_unanchoredKernel (s : ℕ) (γ : Finset (Fin s) → ℝ) :
    Continuous fun p : Cube s × Cube s ↦ unanchoredKernel s γ p.1 p.2 := by
  simp only [unanchoredKernel_def, unanchoredEta_def, bernoulliTwo_def]
  fun_prop

/-- The integral of the unanchored kernel in one variable over its second argument is zero. -/
@[simp]
theorem integral_unanchoredEta (x : unitInterval) :
    ∫ y : unitInterval, unanchoredEta x y = 0 := by
  have hc : Continuous (unanchoredEta x) :=
    continuous_unanchoredEta.comp (Continuous.prodMk_right (x : ℝ))
  have h1 : ∫ y in 0..(x : ℝ), unanchoredEta x y =
      ∫ y in 0..(x : ℝ), (1 / 3 - x + (x : ℝ) ^ 2 / 2 + y ^ 2 / 2) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le x.property.1] at hy
      rw [unanchoredEta_comm, unanchoredEta_of_le hy.2]
      ring
  have h2 : ∫ y in (x : ℝ)..1, unanchoredEta x y =
      ∫ y in (x : ℝ)..1, (1 / 3 + (x : ℝ) ^ 2 / 2 + y * (-1) + y ^ 2 / 2) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le x.property.2] at hy
      rw [unanchoredEta_of_le hy.1]
      ring
  rw [← intervalIntegral_eq_integral_unitInterval (unanchoredEta x),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x 1), h1, h2]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id,
      integral_pow, smul_eq_mul]
  ring

/-- The integral of the unanchored kernel over its second argument is the weight `γ_∅` of the empty
set of coordinates. -/
@[simp]
theorem integral_unanchoredKernel (s : ℕ) (γ : Finset (Fin s) → ℝ) (x : Cube s) :
    ∫ y : Cube s, unanchoredKernel s γ x y = γ ∅ := by
  have hterm (u : Finset (Fin s)) :
      ∫ y : Cube s, ∏ j ∈ u, unanchoredEta (x j) (y j) = if u = ∅ then 1 else 0 := by
    rw [integral_finset_prod_volume_eq_prod u fun j (t : unitInterval) ↦ unanchoredEta (x j) t]
    simp [Finset.prod_const, Finset.card_eq_zero, zero_pow_eq]
  simp only [unanchoredKernel_def]
  rw [integral_finsetSum _ fun u _ ↦ Continuous.integrable_of_compactSpace
    (by simp only [unanchoredEta_def, bernoulliTwo_def]; fun_prop)]
  simp [integral_const_mul, hterm]

/-- The function `x ↦ B₂({x})` is even. -/
theorem bernoulliTwo_fract_neg (x : ℝ) :
    bernoulliTwo (Int.fract (-x)) = bernoulliTwo (Int.fract x) := by
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h, bernoulliTwo_def, bernoulliTwo_def]
    ring

/-- The average of the unanchored kernel over a common rotation of its two arguments:
`∫₀¹ η({x + t}, {y + t}) dt = B₂({x - y})`. -/
theorem integral_unanchoredEta_rotate (x y : unitInterval) :
    ∫ t : unitInterval, unanchoredEta (unitInterval.rotate x t) (unitInterval.rotate y t) =
      bernoulliTwo (Int.fract ((x : ℝ) - y)) := by
  -- By invariance under the rotation by `x`, only the difference `c = {y - x}` matters.
  set c : ℝ := Int.fract ((y : ℝ) - x) with hc
  have hc0 : 0 ≤ c := Int.fract_nonneg _
  have hc1 : c < 1 := Int.fract_lt_one _
  have hrot : ∫ t : unitInterval, unanchoredEta (unitInterval.rotate x t)
      (unitInterval.rotate y t) = ∫ t : unitInterval, unanchoredEta t (Int.fract (c + t)) := by
    rw [← (unitInterval.measurePreserving_rotate x).hasLaw.integral_comp
      (f := fun t : unitInterval ↦ unanchoredEta t (Int.fract (c + t)))
      (continuous_unanchoredEta.measurable.comp (measurable_subtypeVal.prodMk
        (measurable_subtypeVal.const_add c).fract)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Function.comp_apply, unitInterval.coe_rotate, hc, Int.fract_fract_add,
      Int.fract_add_fract]
    congr 2
    ring
  have e1 : EqOn (fun t ↦ 1 / 3 - c + c ^ 2 / 2 + t * (c - 1) + t ^ 2)
      (fun t ↦ unanchoredEta t (Int.fract (c + t))) (uIoo 0 (1 - c)) := fun t ht ↦ by
    rw [uIoo_of_le (by linarith)] at ht
    have hf : Int.fract (c + t) = c + t :=
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only
    rw [hf, unanchoredEta_of_le (by linarith)]
    ring
  have e2 : EqOn (fun t ↦ 1 / 3 + (c - 1) ^ 2 / 2 + t * (c - 2) + t ^ 2)
      (fun t ↦ unanchoredEta t (Int.fract (c + t))) (uIoo (1 - c) 1) := fun t ht ↦ by
    rw [uIoo_of_le (by linarith)] at ht
    have hf : Int.fract (c + t) = c + t - 1 := by
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only
    rw [hf, unanchoredEta_comm, unanchoredEta_of_le (by linarith)]
    ring
  rw [hrot, ← bernoulliTwo_fract_neg, neg_sub, ← hc,
    ← intervalIntegral_eq_integral_unitInterval fun t ↦ unanchoredEta t (Int.fract (c + t)),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((Continuous.intervalIntegrable (by fun_prop) _ _).congr_uIoo e1)
      ((Continuous.intervalIntegrable (by fun_prop) _ _).congr_uIoo e2),
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2,
    bernoulliTwo_def]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_id, integral_pow, smul_eq_mul]
  ring

end TauCeti
