/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Generic.Example
public import TauCeti.Analysis.Calculus.Morse.Prod
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Prod
import TauCeti.Analysis.Calculus.Morse.OneDimensional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finitely many critical points are needed for Morse–Smale perturbations

The genericity theorem `TauCeti.exists_isMorseSmale_perturb` makes a function `f` Morse–Smale by a
compactly supported perturbation when `f` is `C^r` with `r ≥ dim E + 2`, has globally Lipschitz
gradient, nondegenerate critical points and compact sublevel sets, and has finitely many critical
points. This file shows that the last hypothesis cannot be dropped: there is a smooth function on
a three-dimensional Euclidean space satisfying all the other hypotheses, with infinitely many
critical points, such that `f + g` is not Morse–Smale for any compactly supported `C²` function
`g` (`TauCeti.not_isMorseSmale_add_saddlePairChainPotential`). Its sublevel sets are compact, so
the band form `TauCeti.exists_ae_transverse_perturb_below` still applies to it below every level.

* **A trajectory that a perturbation misses survives it.** If `g` agrees with `f` on an open set
  `U` containing a trajectory of `f` between nondegenerate critical points `p ≠ q` with
  `ind p ≤ ind q`, together with `p` and `q`, then this is a trajectory of `g` too, and `g` is not
  Morse–Smale (`TauCeti.not_isMorseSmale_of_eqOn`).
* **The function.** `TauCeti.logPeriodicWell x = (1 + x²) (2 + sin (3 log (1 + x²)))` is a smooth
  function on `ℝ` with second derivative bounded by `60`, at least `1 + x²`, whose critical points
  are all nondegenerate and unbounded: they are `0` and the points where
  `2 + sin u + 3 cos u = 0` for `u = 3 log (1 + x²)`, and each interval `[2πn, 2πn + π]` contains
  such a `u`. The function `TauCeti.saddlePairChainPotential` on `ℝ × ℝ²` is the separated sum of
  it and the planar potential `TauCeti.saddlePairPotential`, whose saddles `(0, 0)` and `(1, 0)`,
  both of Morse index `1`, are joined by a trajectory along the axis. Over each critical point `a`
  of the first summand this gives a trajectory from `(a, (0, 0))` to `(a, (1, 0))`, two critical
  points of the same Morse index, and it lies in the slice `{a} × ℝ²`. A compactly supported `g`
  vanishes on the slices over the critical points `a` with `|a|` large.

The separated sum is used so that its critical points, their nondegeneracy and their Morse indices
reduce to those of the two summands (`TauCeti.Analysis.Calculus.Morse.Prod`).

## Main results

* `TauCeti.not_isMorseSmale_of_eqOn`: a function agreeing with `f` near a trajectory between two
  nondegenerate critical points whose Morse index does not drop is not Morse–Smale.
* `TauCeti.contDiff_saddlePairChainPotential`,
  `TauCeti.lipschitzWith_gradient_saddlePairChainPotential`,
  `TauCeti.hasNondegenerateCriticalPointsOn_saddlePairChainPotential`,
  `TauCeti.isCompact_sublevel_saddlePairChainPotential`: the hypotheses of the genericity theorem
  other than finiteness.
* `TauCeti.infinite_setOf_fderiv_saddlePairChainPotential_eq_zero`: there are infinitely many
  critical points.
* `TauCeti.mem_unstableSet_inter_stableSet_saddlePairChainPotential` and
  `TauCeti.fst_negativeGradientFlow_saddlePairChainPotential`: over each critical point `a` of
  `logPeriodicWell`, a trajectory joins the saddles `(a, (0, 0))` and `(a, (1, 0))` inside the
  slice `{a} × ℝ²`.
* `TauCeti.not_isMorseSmale_add_saddlePairChainPotential`: no compactly supported `C²`
  perturbation is Morse–Smale.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5 and Lemma 2.2.8 (the genericity of the Smale condition, for functions with
  finitely many critical points).
-/

public section

open Set Filter Topology
open scoped Gradient NNReal

namespace TauCeti

/-! ### Trajectories away from a perturbation -/

section EqOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f g : E → ℝ} {K K' : ℝ≥0}

/-- **A trajectory that a perturbation misses obstructs the Morse–Smale condition.** Let `y` lie
on a trajectory of the negative-gradient flow of `f` from a nondegenerate critical point `p` to a
different nondegenerate critical point `q` with `ind p ≤ ind q`. If a `C²` function `g` with
Lipschitz gradient agrees with `f` on an open set containing `p`, `q` and the whole orbit of `y`,
then `g` is not Morse–Smale. -/
theorem not_isMorseSmale_of_eqOn (hf : LipschitzWith K (∇ f)) (hgs : ContDiff ℝ 2 g)
    (hg : LipschitzWith K' (∇ g)) {U : Set E} (hU : IsOpen U) (hfg : EqOn g f U) {p q y : E}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q) (hpq : p ≠ q)
    (hind : morseIndex f p ≤ morseIndex f q)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q)
    (hpU : p ∈ U) (hqU : q ∈ U) (hyU : ∀ t, negativeGradientFlow f hf t y ∈ U) :
    ¬IsMorseSmale g hg := by
  have hev : ∀ x ∈ U, g =ᶠ[𝓝 x] f := fun x hx ↦ eventually_of_mem (hU.mem_nhds hx) hfg
  have hgrad : ∀ τ, ∇ g (negativeGradientFlow f hf τ y) = ∇ f (negativeGradientFlow f hf τ y) :=
    fun τ ↦ (hev _ (hyU τ)).gradient_eq
  have hyu := (mem_unstableSet_negativeGradientFlow_iff_of_gradient_eq hg hf
    fun τ _ ↦ hgrad τ).2 hy.1
  have hys := (mem_stableSet_negativeGradientFlow_iff_of_gradient_eq hg hf
    fun τ _ ↦ hgrad τ).2 hy.2
  intro hMS
  have hind' : morseIndex g p ≤ morseIndex g q := by
    rwa [morseIndex_congr_of_eventuallyEq (hev p hpU),
      morseIndex_congr_of_eventuallyEq (hev q hqU)]
  have h := hMS.unstableSet_inter_stableSet_eq_empty
    (hp.congr_of_eventuallyEq (hev p hpU).symm) (hq.congr_of_eventuallyEq (hev q hqU).symm) hgs
    hpq hind'
  exact (eq_empty_iff_forall_notMem.1 h) y ⟨hyu, hys⟩

end EqOn

/-! ### A function of one variable with infinitely many critical points -/

/-- The function `x ↦ (1 + x²) (2 + sin (3 log (1 + x²)))`: a well of quadratic growth whose
oscillation in `log (1 + x²)` gives it infinitely many critical points, with bounded second
derivative. -/
noncomputable def logPeriodicWell (x : ℝ) : ℝ :=
  (1 + x ^ 2) * (2 + Real.sin (3 * Real.log (1 + x ^ 2)))

private theorem hasDerivAt_one_add_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).const_add 1

/-- The phase `u = 3 log (1 + x²)` has derivative `6 x / (1 + x²)`. -/
private theorem hasDerivAt_phase (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 * Real.log (1 + x ^ 2)) (6 * x / (1 + x ^ 2)) x := by
  refine (((hasDerivAt_one_add_sq x).log (by positivity)).const_mul 3).congr_deriv ?_
  ring

/-- The derivative of `logPeriodicWell` at `x` is `2 x (2 + sin u + 3 cos u)`, where
`u = 3 log (1 + x²)`. -/
theorem hasDerivAt_logPeriodicWell (x : ℝ) :
    HasDerivAt logPeriodicWell (2 * x * (2 + Real.sin (3 * Real.log (1 + x ^ 2)) +
      3 * Real.cos (3 * Real.log (1 + x ^ 2)))) x := by
  have h := (hasDerivAt_one_add_sq x).mul ((hasDerivAt_phase x).sin.const_add 2)
  refine h.congr_deriv ?_
  have : (1 + x ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- The derivative of `logPeriodicWell`, as a function. -/
theorem deriv_logPeriodicWell : deriv logPeriodicWell = fun x ↦
    2 * x * (2 + Real.sin (3 * Real.log (1 + x ^ 2)) + 3 * Real.cos (3 * Real.log (1 + x ^ 2))) :=
  funext fun x ↦ (hasDerivAt_logPeriodicWell x).deriv

/-- The second derivative of `logPeriodicWell` is
`2 (2 + sin u + 3 cos u) + 12 x² / (1 + x²) (cos u - 3 sin u)` with `u = 3 log (1 + x²)`. -/
theorem iteratedDeriv_two_logPeriodicWell (x : ℝ) :
    iteratedDeriv 2 logPeriodicWell x =
      2 * (2 + Real.sin (3 * Real.log (1 + x ^ 2)) + 3 * Real.cos (3 * Real.log (1 + x ^ 2))) +
        12 * x ^ 2 / (1 + x ^ 2) *
          (Real.cos (3 * Real.log (1 + x ^ 2)) - 3 * Real.sin (3 * Real.log (1 + x ^ 2))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_logPeriodicWell]
  have hu := hasDerivAt_phase x
  have h := ((hasDerivAt_id x).const_mul 2).mul ((hu.sin.const_add 2).add (hu.cos.const_mul 3))
  refine (h.congr_deriv ?_).deriv
  have : (1 + x ^ 2) ≠ 0 := by positivity
  simp only [Pi.add_apply, id_eq, mul_one]
  field_simp
  ring

/-- The function is smooth. -/
theorem contDiff_logPeriodicWell {n : WithTop ℕ∞} : ContDiff ℝ n logPeriodicWell := by
  unfold logPeriodicWell
  have h1 : ContDiff ℝ n fun x : ℝ ↦ 1 + x ^ 2 := by fun_prop
  exact h1.mul (contDiff_const.add (Real.contDiff_sin.comp
    (contDiff_const.mul (h1.log fun x ↦ by positivity))))

/-- **The gradient is `60`-Lipschitz**, since the second derivative is at most `60` in absolute
value. -/
theorem lipschitzWith_gradient_logPeriodicWell : LipschitzWith 60 (∇ logPeriodicWell) := by
  have hg : ∇ logPeriodicWell = deriv logPeriodicWell := funext fun _ ↦ gradient_eq_deriv'
  rw [hg]
  refine lipschitzWith_of_nnNorm_deriv_le
    (contDiff_logPeriodicWell (n := 2)).differentiable_deriv_two fun x ↦ ?_
  have h2 : deriv (deriv logPeriodicWell) x = iteratedDeriv 2 logPeriodicWell x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, h2, iteratedDeriv_two_logPeriodicWell]
  set s := Real.sin (3 * Real.log (1 + x ^ 2))
  set c := Real.cos (3 * Real.log (1 + x ^ 2))
  have hr0 : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  have hr1 : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs := Real.neg_one_le_sin (3 * Real.log (1 + x ^ 2))
  have hs' := Real.sin_le_one (3 * Real.log (1 + x ^ 2))
  have hc := Real.neg_one_le_cos (3 * Real.log (1 + x ^ 2))
  have hc' := Real.cos_le_one (3 * Real.log (1 + x ^ 2))
  rw [mul_div_assoc]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ c - 3 * s + 4),
    mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 4 - (c - 3 * s))]

/-- **The critical points** are `0` and the points where `2 + sin u + 3 cos u = 0`, for
`u = 3 log (1 + x²)`. -/
theorem deriv_logPeriodicWell_eq_zero_iff {x : ℝ} :
    deriv logPeriodicWell x = 0 ↔ x = 0 ∨
      2 + Real.sin (3 * Real.log (1 + x ^ 2)) + 3 * Real.cos (3 * Real.log (1 + x ^ 2)) = 0 := by
  rw [deriv_logPeriodicWell]
  simp

/-- **The critical points are nondegenerate.** At `0` the second derivative is `10`. At the other
critical points it is `12 x² / (1 + x²) (cos u - 3 sin u)`, and `cos u = 3 sin u` together with
`sin u + 3 cos u = -2` would give `sin u = -1/5`, `cos u = -3/5`, which do not satisfy
`sin² u + cos² u = 1`. -/
theorem isNondegenerateCriticalPoint_logPeriodicWell {x : ℝ}
    (hx : deriv logPeriodicWell x = 0) : IsNondegenerateCriticalPoint logPeriodicWell x := by
  refine (isNondegenerateCriticalPoint_real_iff contDiff_logPeriodicWell.contDiffAt).2
    ⟨hx, ?_⟩
  rw [iteratedDeriv_two_logPeriodicWell]
  rcases deriv_logPeriodicWell_eq_zero_iff.1 hx with rfl | hφ
  · norm_num
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hφ
    rw [hφ, mul_zero, zero_add]
    refine mul_ne_zero (div_ne_zero (by positivity) (by positivity)) fun h ↦ ?_
    have := Real.sin_sq_add_cos_sq (3 * Real.log (1 + x ^ 2))
    nlinarith

private theorem fderiv_logPeriodicWell_eq_zero_iff {x : ℝ} :
    fderiv ℝ logPeriodicWell x = 0 ↔ deriv logPeriodicWell x = 0 := by
  rw [← toSpanSingleton_deriv]
  exact ⟨fun h ↦ by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h,
    fun h ↦ by rw [h, ContinuousLinearMap.toSpanSingleton_zero]⟩

/-- **The function has nondegenerate critical points.** -/
theorem hasNondegenerateCriticalPointsOn_logPeriodicWell :
    HasNondegenerateCriticalPointsOn logPeriodicWell univ :=
  hasNondegenerateCriticalPointsOn_iff.2 fun _ _ hx ↦
    isNondegenerateCriticalPoint_logPeriodicWell (fderiv_logPeriodicWell_eq_zero_iff.1 hx)

/-- **The sublevel sets are compact**, since the function is at least `1 + x²`. -/
theorem isCompact_sublevel_logPeriodicWell (c : ℝ) :
    IsCompact {x | logPeriodicWell x ≤ c} := by
  refine (isCompact_Icc (a := -(|c| + 1)) (b := |c| + 1)).of_isClosed_subset
    (isClosed_le (contDiff_logPeriodicWell (n := 0)).continuous continuous_const) fun x hx ↦ ?_
  have hx' : logPeriodicWell x ≤ c := hx
  have hge : 1 + x ^ 2 ≤ logPeriodicWell x := by
    unfold logPeriodicWell
    nlinarith [Real.neg_one_le_sin (3 * Real.log (1 + x ^ 2)), sq_nonneg x]
  constructor <;> nlinarith [abs_nonneg c, le_abs_self c]

/-- **The critical points are unbounded.** In `[2πn, 2πn + π]` the function `2 + sin u + 3 cos u`
runs from `5` to `-1`, so it vanishes at some `u ≥ 2πn`, and `x = √(exp (u / 3) - 1)` is then a
critical point with `x² ≥ u / 3`. -/
theorem exists_lt_abs_deriv_logPeriodicWell_eq_zero (R : ℝ) :
    ∃ a, R < |a| ∧ deriv logPeriodicWell a = 0 := by
  set n : ℕ := ⌈R ^ 2⌉₊ + 1
  have hcont : Continuous fun u : ℝ ↦ 2 + Real.sin u + 3 * Real.cos u := by fun_prop
  have hle : (n : ℝ) * (2 * Real.pi) ≤ n * (2 * Real.pi) + Real.pi := by
    linarith [Real.pi_pos]
  obtain ⟨u, ⟨hu₁, -⟩, hu⟩ := intermediate_value_Icc' hle hcont.continuousOn (by
    rw [Real.sin_add_pi, Real.cos_nat_mul_two_pi_add_pi, Real.cos_nat_mul_two_pi, ← mul_assoc,
      show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.sin_nat_mul_pi]
    constructor <;> norm_num : (0 : ℝ) ∈ Icc _ _)
  have hu0 : 0 ≤ u := le_trans (by positivity) hu₁
  have hexp : u / 3 + 1 ≤ Real.exp (u / 3) := Real.add_one_le_exp _
  set a := √(Real.exp (u / 3) - 1)
  have ha : a ^ 2 = Real.exp (u / 3) - 1 := Real.sq_sqrt (by linarith)
  have hlog : 3 * Real.log (1 + a ^ 2) = u := by
    rw [ha, add_sub_cancel, Real.log_exp]
    ring
  refine ⟨a, ?_, deriv_logPeriodicWell_eq_zero_iff.2 (Or.inr (by rw [hlog]; exact hu))⟩
  have hn : R ^ 2 + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (R ^ 2)
    push_cast [n]
    linarith
  have hu' : (n : ℝ) * 6 ≤ u := le_trans (by nlinarith [Real.pi_gt_three]) hu₁
  refine (le_abs_self R).trans_lt (sq_lt_sq.1 ?_)
  nlinarith

/-! ### The function on `ℝ × ℝ²` -/

/-- The separated sum `(x, z) ↦ logPeriodicWell x + saddlePairPotential z` on the Euclidean space
`ℝ × ℝ²`. Over each of the infinitely many critical points `a` of `logPeriodicWell` it has a
trajectory from `(a, (0, 0))` to `(a, (1, 0))`, two critical points of Morse index
`ind a + 1`. -/
noncomputable def saddlePairChainPotential : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ :=
  separatedSum logPeriodicWell saddlePairPotential

/-- The function is smooth. -/
theorem contDiff_saddlePairChainPotential {n : WithTop ℕ∞} :
    ContDiff ℝ n saddlePairChainPotential :=
  contDiff_logPeriodicWell.separatedSum contDiff_saddlePairPotential

/-- **The gradient is Lipschitz.** -/
theorem lipschitzWith_gradient_saddlePairChainPotential :
    LipschitzWith 102 (∇ saddlePairChainPotential) :=
  (lipschitzWith_gradient_separatedSum (contDiff_logPeriodicWell.differentiable one_ne_zero)
    (contDiff_saddlePairPotential.differentiable one_ne_zero)
    lipschitzWith_gradient_logPeriodicWell lipschitzWith_gradient_saddlePairPotential).weaken
    (by norm_num)

/-- **The critical points are nondegenerate.** -/
theorem hasNondegenerateCriticalPointsOn_saddlePairChainPotential :
    HasNondegenerateCriticalPointsOn saddlePairChainPotential univ :=
  hasNondegenerateCriticalPointsOn_logPeriodicWell.separatedSum
    hasNondegenerateCriticalPointsOn_saddlePairPotential

/-- **The sublevel sets are compact.** -/
theorem isCompact_sublevel_saddlePairChainPotential (c : ℝ) :
    IsCompact {z | saddlePairChainPotential z ≤ c} :=
  isCompact_sublevel_separatedSum (contDiff_logPeriodicWell (n := 0)).continuous
    (contDiff_saddlePairPotential (n := 0)).continuous isCompact_sublevel_logPeriodicWell
    isCompact_sublevel_saddlePairPotential c

/-- **There are infinitely many critical points**: the pairs `(a, (0, 0))` for the unboundedly
many critical points `a` of `logPeriodicWell`. -/
theorem infinite_setOf_fderiv_saddlePairChainPotential_eq_zero :
    {z | fderiv ℝ saddlePairChainPotential z = 0}.Infinite := by
  intro hfin
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (hfin.image fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst).isBounded
  obtain ⟨a, hRa, ha⟩ := exists_lt_abs_deriv_logPeriodicWell_eq_zero R
  have hmem : WithLp.toLp 2 (a, !₂[0, 0]) ∈ {z | fderiv ℝ saddlePairChainPotential z = 0} :=
    (fderiv_separatedSum_eq_zero_iff (contDiff_logPeriodicWell.differentiable one_ne_zero _)
      (contDiff_saddlePairPotential.differentiable one_ne_zero _)).2
      ⟨fderiv_logPeriodicWell_eq_zero_iff.2 ha,
        fderiv_saddlePairPotential_eq_zero_iff.2 (Or.inl ⟨by simp, by simp⟩)⟩
  have := hR (mem_image_of_mem _ hmem)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact (this.trans_lt hRa).false

/-- The negative-gradient flow of `saddlePairChainPotential` is the product of the flows of its two
summands. -/
private theorem negativeGradientFlow_saddlePairChainPotential_apply (t : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    negativeGradientFlow saddlePairChainPotential lipschitzWith_gradient_saddlePairChainPotential t
        z = WithLp.toLp 2
      (negativeGradientFlow logPeriodicWell lipschitzWith_gradient_logPeriodicWell t z.fst,
        negativeGradientFlow saddlePairPotential lipschitzWith_gradient_saddlePairPotential t
          z.snd) :=
  negativeGradientFlow_separatedSum_apply
    (contDiff_logPeriodicWell.differentiable (n := 1) one_ne_zero)
    (contDiff_saddlePairPotential.differentiable (n := 1) one_ne_zero)
    lipschitzWith_gradient_logPeriodicWell lipschitzWith_gradient_saddlePairPotential _ t z

private theorem negativeGradientFlow_logPeriodicWell_apply {a : ℝ}
    (ha : deriv logPeriodicWell a = 0) (t : ℝ) :
    negativeGradientFlow logPeriodicWell lipschitzWith_gradient_logPeriodicWell t a = a :=
  (forall_negativeGradientFlow_eq_self_iff _ _ a).2 (by rw [gradient_eq_deriv', ha]) t

/-- **The slices over the critical points are invariant.** If the first coordinate of `z` is a
critical point of `logPeriodicWell`, then the whole orbit of `z` under the negative-gradient flow
of `saddlePairChainPotential` has that first coordinate. -/
theorem fst_negativeGradientFlow_saddlePairChainPotential
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))} (hz : deriv logPeriodicWell z.fst = 0)
    (t : ℝ) :
    (negativeGradientFlow saddlePairChainPotential lipschitzWith_gradient_saddlePairChainPotential
      t z).fst = z.fst := by
  rw [negativeGradientFlow_saddlePairChainPotential_apply, WithLp.toLp_fst,
    negativeGradientFlow_logPeriodicWell_apply hz]

/-- **The saddle connection over a critical point.** For a critical point `a` of
`logPeriodicWell`, the point `(a, (2 / (1 + √5), 0))` lies on a trajectory from `(a, (0, 0))` to
`(a, (1, 0))`. -/
theorem mem_unstableSet_inter_stableSet_saddlePairChainPotential {a : ℝ}
    (ha : deriv logPeriodicWell a = 0) :
    WithLp.toLp 2 (a, !₂[2 / (1 + √5), 0]) ∈
      Flow.unstableSet (negativeGradientFlow saddlePairChainPotential
          lipschitzWith_gradient_saddlePairChainPotential) (WithLp.toLp 2 (a, !₂[0, 0])) ∩
        Flow.stableSet (negativeGradientFlow saddlePairChainPotential
          lipschitzWith_gradient_saddlePairChainPotential) (WithLp.toLp 2 (a, !₂[1, 0])) := by
  have hAd := contDiff_logPeriodicWell.differentiable (n := 1) one_ne_zero
  have hsd := contDiff_saddlePairPotential.differentiable (n := 1) one_ne_zero
  have hfix := negativeGradientFlow_logPeriodicWell_apply ha
  have hconn := mem_unstableSet_inter_stableSet_saddlePairPotential
  exact ⟨(mem_unstableSet_separatedSum hAd hsd lipschitzWith_gradient_logPeriodicWell
      lipschitzWith_gradient_saddlePairPotential _).2
      ⟨Flow.self_mem_unstableSet_iff.2 hfix, hconn.1⟩,
    (mem_stableSet_separatedSum hAd hsd lipschitzWith_gradient_logPeriodicWell
      lipschitzWith_gradient_saddlePairPotential _).2
      ⟨Flow.self_mem_stableSet_iff.2 hfix, hconn.2⟩⟩

/-- **No compactly supported perturbation is Morse–Smale.** For every compactly supported `C²`
function `g` with `f + g` of Lipschitz gradient, where `f = saddlePairChainPotential`, the function
`f + g` is not Morse–Smale. The support of `g` misses the slice `{a} × ℝ²` over a critical point
`a` of `logPeriodicWell` with `|a|` large, and the trajectory of `f` in that slice from the saddle
`(a, (0, 0))` to the saddle `(a, (1, 0))`, of the same Morse index, is a trajectory of `f + g`. So
the genericity theorem `TauCeti.exists_isMorseSmale_perturb` fails without its finiteness
hypothesis, although `f` satisfies all the others. -/
theorem not_isMorseSmale_add_saddlePairChainPotential
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ} (hgs : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) {K : ℝ≥0}
    (hfg : LipschitzWith K (∇ (saddlePairChainPotential + g))) :
    ¬IsMorseSmale (saddlePairChainPotential + g) hfg := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hgc.isCompact.isBounded
  obtain ⟨a, hRa, ha⟩ := exists_lt_abs_deriv_logPeriodicWell_eq_zero R
  -- The perturbation vanishes where the first coordinate exceeds `R` in absolute value.
  set U := {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) | R < |z.fst|}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_abs.comp (WithLp.continuous_fst 2 ℝ _))
  have hgU : EqOn (saddlePairChainPotential + g) saddlePairChainPotential U := fun z hz ↦ by
    have hz' : z ∉ tsupport g := fun hmem ↦ by
      have h := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact (show R < |z.fst| from hz).not_ge ((WithLp.norm_fst_le (x := z)).trans h)
    simp [image_eq_zero_of_notMem_tsupport hz']
  -- The two saddles over `a`, of Morse index `ind a + 1`.
  have hpA := isNondegenerateCriticalPoint_logPeriodicWell ha
  have hp0 := isNondegenerateCriticalPoint_saddlePairPotential (z := !₂[0, 0])
    (fderiv_saddlePairPotential_eq_zero_iff.2 (Or.inl ⟨by simp, by simp⟩))
  have hq0 := isNondegenerateCriticalPoint_saddlePairPotential (z := !₂[1, 0])
    (fderiv_saddlePairPotential_eq_zero_iff.2 (Or.inr (Or.inl ⟨by simp, by simp⟩)))
  have hpq : (WithLp.toLp 2 (a, !₂[0, 0]) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) ≠
      WithLp.toLp 2 (a, !₂[1, 0]) := fun h ↦ by
    simpa using congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.snd 0) h
  have hidx (b : EuclideanSpace ℝ (Fin 2)) : morseIndex saddlePairChainPotential
      (WithLp.toLp 2 (a, b)) = morseIndex logPeriodicWell a + morseIndex saddlePairPotential b :=
    morseIndex_separatedSum contDiff_logPeriodicWell.contDiffAt
      contDiff_saddlePairPotential.contDiffAt
  have hind : morseIndex saddlePairChainPotential (WithLp.toLp 2 (a, !₂[0, 0])) ≤
      morseIndex saddlePairChainPotential (WithLp.toLp 2 (a, !₂[1, 0])) := by
    rw [hidx, hidx, morseIndex_saddlePairPotential_zero_zero,
      morseIndex_saddlePairPotential_one_zero]
  -- The trajectory joining them stays in the slice over `a`.
  refine not_isMorseSmale_of_eqOn lipschitzWith_gradient_saddlePairChainPotential
    (contDiff_saddlePairChainPotential.add hgs) hfg hU hgU (hpA.separatedSum hp0)
    (hpA.separatedSum hq0) hpq hind
    (mem_unstableSet_inter_stableSet_saddlePairChainPotential ha) (by simpa [U] using hRa)
    (by simpa [U] using hRa) fun t ↦ ?_
  have hfst := fst_negativeGradientFlow_saddlePairChainPotential
    (z := WithLp.toLp 2 (a, !₂[2 / (1 + √5), 0])) ha t
  simp only [WithLp.toLp_fst] at hfst
  simpa [U, hfst] using hRa

end TauCeti
