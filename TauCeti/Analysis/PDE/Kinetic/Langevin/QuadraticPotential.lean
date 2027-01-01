/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kinetic.Langevin.Generator
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Restrict
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Semigroups.Generator.Eigenvalue
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Langevin dynamics in a quadratic potential: no rate is uniform in the friction

For the potential `Φ(x) = κ ‖x‖² / 2`, with `κ > 0`, at inverse temperature `β > 0`, the generator
`L` of the Langevin dynamics maps the functions `(x, ω) ↦ a xᵢ + b ωᵢ` to functions of the same
form, since `L xᵢ = ωᵢ` and `L ωᵢ = -(κ / β) xᵢ - α ωᵢ`. On their plane `L` is the generator of a
damped oscillator, with the eigenvalues `λ` that satisfy `λ² + α λ + κ / β = 0`. The largest real
part of an eigenvalue is `-r`, where `r = α / 2 - √(α² / 4 - κ / β)` is the *friction rate*, and the
square root of a negative number is `0`.

These functions have mean zero for the invariant measure. So, in dimension at least one, if the
semigroup preserves the mean-zero subspace of `L²`, then no exponential decay of its restriction to
that subspace can be faster than `exp (-r t)`. As a function of the friction `α` the friction rate
is `α / 2` for weak friction and at most `2 (κ / β) / α` for strong friction, and it tends to zero
in both limits. A rate of convergence to equilibrium that is uniform in the friction is therefore
impossible, and the dependence on `α` of the rates given by the hypocoercivity method, of order `α`
at zero and `1 / α` at infinity, has the right order.

## Main definitions

* `TauCeti.frictionRate k α`: the number `α / 2 - √(α² / 4 - k)`.

## Main results

* `TauCeti.frictionRate_le`: `frictionRate k α ≤ (5 / 2) k α / (k + α²)` for `k ≥ 0` and `α ≥ 0`.
* `TauCeti.tendsto_frictionRate_atTop`, `TauCeti.tendsto_frictionRate_zero`: the friction rate tends
  to zero for strong friction and, if `k ≥ 0`, for weak friction.
* `TauCeti.GeneratesLangevin.mem_graph_coord`: the functions `a xᵢ + b ωᵢ` lie in the domain of the
  generator.
* `TauCeti.GeneratesLangevin.le_frictionRate`: for `κ > 0` and `β > 0`, in dimension at least one,
  if the semigroup preserves the mean-zero subspace, then every rate of exponential decay of its
  restriction to that subspace is at most `frictionRate (κ / β) α`.

## References

* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), Theorem 1.1, for the rates that are compared
  with the friction rate here.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Semigroups (StronglyContinuousSemigroup)
open scoped ENNReal Gradient NNReal Topology

namespace TauCeti

/-! ### The friction rate -/

/-- The friction rate `α / 2 - √(α² / 4 - k)` of the damped oscillator `x'' + α x' + k x = 0`: the
negative of the spectral abscissa, that is, of the largest real part of a root `λ` of
`λ² + α λ + k`. For `α² ≤ 4 k` the square root is `0` and the friction rate is `α / 2`. A bound
`M exp (-r t)` for the solutions, with `r` the friction rate, need not hold: at critical damping
`α² = 4 k` the root is double, and `t exp (-r t)` is a solution. -/
noncomputable def frictionRate (k α : ℝ) : ℝ := α / 2 - √(α ^ 2 / 4 - k)

/-- The defining formula of the friction rate. -/
theorem frictionRate_def (k α : ℝ) : frictionRate k α = α / 2 - √(α ^ 2 / 4 - k) := (rfl)

/-- For weak friction the friction rate is half the friction. -/
theorem frictionRate_of_sq_le {k α : ℝ} (h : α ^ 2 ≤ 4 * k) : frictionRate k α = α / 2 := by
  rw [frictionRate_def, Real.sqrt_eq_zero_of_nonpos (by linarith), sub_zero]

/-- For strong friction the friction rate is `k / (α / 2 + √(α² / 4 - k))`. -/
theorem frictionRate_of_le_sq {k α : ℝ} (hα : 0 ≤ α) (h : 4 * k ≤ α ^ 2) :
    frictionRate k α = k / (α / 2 + √(α ^ 2 / 4 - k)) := by
  rcases hα.eq_or_lt with rfl | hα
  · have := Real.div_sqrt (x := -k)
    rw [neg_div] at this
    simp only [frictionRate_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_sub, zero_add]
    linarith
  have := Real.sqrt_nonneg (α ^ 2 / 4 - k)
  rw [frictionRate_def, eq_div_iff (by positivity)]
  linear_combination -Real.sq_sqrt (show 0 ≤ α ^ 2 / 4 - k by linarith)

/-- Without friction there is no decay. -/
@[simp]
theorem frictionRate_zero_right {k : ℝ} (hk : 0 ≤ k) : frictionRate k 0 = 0 := by
  simp [frictionRate_of_sq_le (k := k) (α := 0) (by simpa using hk)]

/-- The friction rate depends continuously on the friction. -/
@[fun_prop]
theorem continuous_frictionRate (k : ℝ) : Continuous (frictionRate k) := by
  simp only [funext (frictionRate_def k)]
  fun_prop

/-- **The friction rate degenerates for weak and for strong friction**: for `k ≥ 0` and `α ≥ 0` it
is at most `(5 / 2) k α / (k + α²)`. -/
theorem frictionRate_le {k α : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) :
    frictionRate k α ≤ 5 / 2 * (k * α / (k + α ^ 2)) := by
  rcases hα.eq_or_lt with rfl | hα
  · simp [hk]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total (α ^ 2) (4 * k) with h | h
  · rw [frictionRate_of_sq_le h]
    nlinarith
  · have hs := Real.sqrt_nonneg (α ^ 2 / 4 - k)
    have hr : frictionRate k α ≤ 2 * k / α := by
      rw [frictionRate_of_le_sq hα.le h, div_le_div_iff₀ (by positivity) hα]
      nlinarith
    calc frictionRate k α * (k + α ^ 2) ≤ 2 * k / α * (5 / 4 * α ^ 2) := by
          gcongr
          linarith
      _ = 5 / 2 * (k * α) := by field_simp; ring

/-- For `k ≥ 0` the friction rate tends to zero for weak friction. -/
theorem tendsto_frictionRate_zero {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (frictionRate k) (𝓝 0) (𝓝 0) := by
  simpa [hk] using (continuous_frictionRate k).tendsto 0

/-- The friction rate tends to zero for strong friction. -/
theorem tendsto_frictionRate_atTop (k : ℝ) : Tendsto (frictionRate k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun α : ℝ ↦ k / (α / 2 + √(α ^ 2 / 4 - k))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| tendsto_atTop_mono
      (fun α ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) (tendsto_id.atTop_div_const two_pos)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (4 * k)] with α hα h
  exact (frictionRate_of_le_sq hα.le h).symm

/-- The number `-r + s i`, where `r` is the friction rate and `s = √(k - α² / 4)`, is a root of
`λ² + α λ + k`. The two equations are the real part and, up to sign, the imaginary part. -/
private theorem exists_frictionRate_root (k α : ℝ) : ∃ s : ℝ,
    frictionRate k α * (α - frictionRate k α) + s ^ 2 = k ∧ s * (α - 2 * frictionRate k α) = 0 := by
  refine ⟨√(k - α ^ 2 / 4), ?_⟩
  rw [frictionRate_def]
  rcases le_total (α ^ 2 / 4) k with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h), Real.sq_sqrt (sub_nonneg.2 h)]
    constructor <;> ring
  · have := Real.sq_sqrt (sub_nonneg.2 h)
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)]
    exact ⟨by linear_combination -this, by ring⟩

/-! ### The invariant plane of the coordinate functions -/

variable {ι : Type*} [Fintype ι] {κ α β : ℝ}

variable [DecidableEq ι]

/-- The functions `a xᵢ + b ωᵢ` have finite moments of every order `p < ∞`. -/
theorem memLp_coord_langevinMeasure_div_two_mul_norm_sq (κ β a b : ℝ) (i : ι)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a * z.1 i + b * z.2 i) p
      (langevinMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) β) := by
  have hx := (memLp_id_gibbsMeasure_div_two_mul_norm_sq (E := EuclideanSpace ℝ ι) κ
    hp).eval_piLp i
  have hω := (IsGaussian.memLp_id (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) p
    hp).eval_piLp i
  simp only [id_eq] at hx hω
  rw [langevinMeasure_def]
  exact ((hx.comp_fst _).const_mul a).add ((hω.comp_snd _).const_mul b)

/-- The functions `a xᵢ + b ωᵢ` have mean zero. -/
theorem integral_coord_langevinMeasure_div_two_mul_norm_sq (κ β a b : ℝ) (i : ι) :
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, a * z.1 i + b * z.2 i
      ∂langevinMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) β = 0 := by
  have hx : ∫ x : EuclideanSpace ℝ ι, x i ∂gibbsMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) = 0 := by
    rw [integral_gibbsMeasure]
    exact integral_eq_zero_of_odd (.of_forall fun x ↦ by simp)
  have h₁ := (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a 0 i
    ENNReal.one_ne_top).integrable le_rfl
  have h₂ := (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β 0 b i
    ENNReal.one_ne_top).integrable le_rfl
  simp only [zero_mul, add_zero, zero_add] at h₁ h₂
  rw [integral_add h₁ h₂, langevinMeasure_def, integral_const_mul,
    integral_const_mul, integral_fun_fst (fun x : EuclideanSpace ℝ ι ↦ x i),
    integral_fun_snd (fun x : EuclideanSpace ℝ ι ↦ x i), hx]
  simp

/-- The classes of the functions `a xᵢ + b ωᵢ` in `Lᵖ` depend linearly on the coefficients. -/
private theorem smul_toLp_coord_add (κ β a b a' b' c d : ℝ) (i : ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    c • (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a b i hp).toLp +
        d • (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a' b' i hp).toLp =
      (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β (c * a + d * a') (c * b + d * b') i
        hp).toLp := by
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The function `a xᵢ + ωᵢ` is not zero almost everywhere: at every position the Gaussian velocity
almost surely avoids the value `-a xᵢ`. -/
private theorem toLp_coord_ne_zero (hκ : 0 < κ) (hβ : 0 < β) (a : ℝ) (i : ι)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a 1 i hp).toLp ≠ 0 := by
  intro h
  have h0 := (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a 1 i
    hp).coeFn_toLp.symm.trans (h ▸ Lp.coeFn_zero ..)
  have : IsProbabilityMeasure (gibbsMeasure fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) :=
    (convex_univ.strongConvexOn_div_two_mul_norm_sq κ).isProbabilityMeasure_gibbsMeasure hκ
  rw [langevinMeasure_def] at h0
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h0).exists
  obtain ⟨v, hv, hv'⟩ := (hx.and (Probability.ae_eval_ne_multivariateGaussian
    (Matrix.PosSemidef.one.smul (inv_nonneg.2 hβ.le)) 0 (i := i) (by simp [hβ.ne'])
    (-(a * x i)))).exists
  exact hv' (by simpa using eq_neg_of_add_eq_zero_right hv)

namespace GeneratesLangevin

variable {T : StronglyContinuousSemigroup
  (Lp ℝ 2 (langevinMeasure (ι := ι) (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) β))}

/-- For the potential `κ ‖x‖² / 2`, the function `a xᵢ + b ωᵢ` lies in the domain of the generator,
which sends it to `-(κ / β) b xᵢ + (a - α b) ωᵢ`. -/
theorem mem_graph_coord
    (hT : GeneratesLangevin (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) α β T)
    (a b : ℝ) (i : ι) :
    ((memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a b i ENNReal.ofNat_ne_top).toLp,
      (memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β (-(κ / β * b)) (a - α * b) i
        ENNReal.ofNat_ne_top).toLp) ∈
        T.generator.graph := by
  have hΦ : LocallyLipschitz fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).locallyLipschitz
  refine hT.mem_graph_of_contDiff (fun _ hK ↦ hΦ.exists_forall_norm_fderiv_le_of_isCompact hK) ?_
    (MemLp.coeFn_toLp _) ?_ ?_
  · exact (contDiff_const.mul ((contDiff_piLp_apply 2).comp contDiff_fst)).add
      (contDiff_const.mul ((contDiff_piLp_apply 2).comp contDiff_snd))
  · filter_upwards [(memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β (-(κ / β * b))
      (a - α * b) i (p := 2) ENNReal.ofNat_ne_top).coeFn_toLp] with z hz
    have hΦ := gradient_mul_norm_sq_add κ 0 z.1
    simp only [add_zero] at hΦ
    rw [hz, langevinOp_coord, hΦ, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [gradient_const_add, gradient_const_mul, gradient_euclideanSpace_apply]
    exact memLp_const _

/-- **No exponential decay of the Langevin dynamics is faster than the friction rate.** Let `T` be
generated by the Langevin operator with the potential `κ ‖x‖² / 2`, `κ > 0`, friction `α` and
inverse temperature `β > 0`, in dimension at least one. Suppose that every `T t` maps the mean-zero
subspace of `L²` of the invariant measure to itself. If the restriction of `T` to this subspace
satisfies `‖T t‖ ≤ M exp (-ν t)`, then `ν ≤ frictionRate (κ / β) α`. -/
theorem le_frictionRate [Nonempty ι]
    (hT : GeneratesLangevin (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) α β T)
    (hκ : 0 < κ) (hβ : 0 < β)
    (hK : ∀ t : ℝ≥0,
      ∀ g ∈ (langevinMeasure (ι := ι)
        (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) β).meanZeroL2 ℝ (E := ℝ),
        T t g ∈ (langevinMeasure (ι := ι)
          (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) β).meanZeroL2 ℝ)
    {ν M : ℝ} (hb : (T.restrict hK).HasGrowthBound (-ν) M) : ν ≤ frictionRate (κ / β) α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s, hs₁, hs₂⟩ := exists_frictionRate_root (κ / β) α
  set r := frictionRate (κ / β) α
  -- The functions `a xᵢ + b ωᵢ` as elements of the mean-zero subspace.
  let F (a b : ℝ) : (langevinMeasure (ι := ι)
      (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) β).meanZeroL2 ℝ (E := ℝ) :=
    ⟨(memLp_coord_langevinMeasure_div_two_mul_norm_sq κ β a b i ENNReal.ofNat_ne_top).toLp, by
      rw [Measure.mem_meanZeroL2_iff, integral_congr_ae (MemLp.coeFn_toLp _)]
      exact integral_coord_langevinMeasure_div_two_mul_norm_sq κ β a b i⟩
  have hF (a b a' b' c d : ℝ) : c • F a b + d • F a' b' = F (c * a + d * a') (c * b + d * b') :=
    Subtype.ext (smul_toLp_coord_add κ β a b a' b' c d i ENNReal.ofNat_ne_top)
  have hgraph (a b : ℝ) :
      (F a b, F (-(κ / β * b)) (a - α * b)) ∈ (T.restrict hK).generator.graph :=
    (T.mem_graph_generator_restrict_iff hK).2 (hT.mem_graph_coord a b i)
  -- The eigenvector is `(α - r + s i) xᵢ + ωᵢ`.
  have hp : (F (α - r) 1, -r • F (α - r) 1 - s • F s 0) ∈ (T.restrict hK).generator.graph := by
    have h₁ : -r * (α - r) + -s * s = -(κ / β * 1) := by linear_combination -hs₁
    have h₂ : -r * 1 + -s * 0 = α - r - α * 1 := by ring
    rw [sub_eq_add_neg (-r • _), show -(s • F s 0) = -s • F s 0 from (neg_smul s _).symm, hF,
      h₁, h₂]
    exact hgraph (α - r) 1
  have hq : (F s 0, s • F (α - r) 1 + -r • F s 0) ∈ (T.restrict hK).generator.graph := by
    have h₁ : s * (α - r) + -r * s = -(κ / β * 0) := by linear_combination hs₂
    have h₂ : s * 1 + -r * 0 = s - α * 0 := by ring
    rw [hF, h₁, h₂]
    exact hgraph s 0
  exact neg_le_neg_iff.1 (hb.le_of_mem_graph_generator hp hq (.inl fun h ↦
    toLp_coord_ne_zero hκ hβ (α - r) i ENNReal.ofNat_ne_top (congrArg Subtype.val h)))

end GeneratesLangevin

end TauCeti
