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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Semigroups.Generator.Eigenvalue
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Langevin dynamics in a quadratic potential: no rate is uniform in the friction

For the potential `Φ(x) = κ ‖x‖² / 2` the generator `L` of the Langevin dynamics maps the functions
`(x, ω) ↦ a xᵢ + b ωᵢ` to functions of the same form, since `L xᵢ = ωᵢ` and
`L ωᵢ = -(κ / β) xᵢ - α ωᵢ`. On their plane `L` is the generator of a damped oscillator, with the
eigenvalues `λ` that satisfy `λ² + α λ + κ / β = 0`. The largest real part of an eigenvalue is `-r`,
where `r = α / 2 - √(α² / 4 - κ / β)` is the *friction rate*, and the square root of a negative
number is `0`.

These functions have mean zero for the invariant measure. So no exponential decay of the semigroup
on the mean-zero subspace of `L²` can be faster than `exp (-r t)`. As a function of the friction `α`
the friction rate is `α / 2` for weak friction and at most `2 (κ / β) / α` for strong friction, and
it tends to zero in both limits. A rate of convergence to equilibrium that is uniform in the
friction is therefore impossible, and the dependence on `α` of the rates given by the hypocoercivity
method, of order `α` at zero and `1 / α` at infinity, has the right order.

## Main definitions

* `TauCeti.frictionRate k α`: the number `α / 2 - √(α² / 4 - k)`.

## Main results

* `TauCeti.frictionRate_le`: `frictionRate k α ≤ (5 / 2) k α / (k + α²)`.
* `TauCeti.tendsto_frictionRate_atTop`, `TauCeti.tendsto_frictionRate_zero`: the friction rate tends
  to zero for strong and for weak friction.
* `TauCeti.GeneratesLangevin.mem_graph_coord`: the functions `a xᵢ + b ωᵢ` lie in the domain of the
  generator.
* `TauCeti.GeneratesLangevin.le_frictionRate`: every rate of exponential decay on the mean-zero
  subspace is at most `frictionRate (κ / β) α`.

## References

* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), Theorem 1.1, for the rates that are compared
  with the friction rate here.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Semigroups (StronglyContinuousSemigroup)
open scoped ContDiff Gradient NNReal Topology

namespace TauCeti

/-! ### The friction rate -/

/-- The friction rate `α / 2 - √(α² / 4 - k)` of the damped oscillator `x'' + α x' + k x = 0`: the
slowest rate of exponential decay of its solutions, that is, the negative of the largest real part
of a root of `λ² + α λ + k`. For `α² ≤ 4 k` the square root is `0` and the friction rate is
`α / 2`. -/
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

/-- **The friction rate degenerates for weak and for strong friction**: it is at most
`(5 / 2) k α / (k + α²)`. There is equality for `α = 2 √k`. -/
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

/-- The friction rate tends to zero for weak friction. -/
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

/-- The Langevin generator on a combination of the coordinates `xᵢ` and `ωᵢ`:
`L (a xᵢ + b ωᵢ) = (a - α b) ωᵢ - β⁻¹ b ∂ᵢΦ(x)`. -/
theorem langevinOp_coord (Φ : EuclideanSpace ℝ ι → ℝ) (α β a b : ℝ) (i : ι)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    langevinOp Φ α β (fun z ↦ a * z.1 i + b * z.2 i) z =
      (a - α * b) * z.2 i - β⁻¹ * (b * ∇ Φ z.1 i) := by
  classical
  let ℓ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    a • (EuclideanSpace.proj i).comp (.fst ℝ _ _) + b • (EuclideanSpace.proj i).comp (.snd ℝ _ _)
  have hℓ (y) : ℓ y = a * y.1 i + b * y.2 i := rfl
  have hD : fderiv ℝ ℓ = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
  rw [show (fun z ↦ a * z.1 i + b * z.2 i) = ℓ from (funext hℓ).symm, langevinOp_def,
    langevinSym_eq_sum α β ℓ.contDiff.contDiffAt, langevinAnti_eq_fderiv ℓ.differentiableAt, hD,
    fderiv_fun_const]
  simp only [zero_apply, Finset.sum_const_zero, hℓ, PiLp.zero_apply]
  ring

/-- The coordinates have finite second moment for the Gibbs law of a quadratic potential. For
`κ ≤ 0` the Gibbs weight is not integrable and the Gibbs law is the zero measure. -/
private theorem memLp_coord_gibbsMeasure (κ : ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (gibbsMeasure fun x ↦ κ / 2 * ‖x‖ ^ 2) := by
  rcases lt_or_ge 0 κ with hκ | hκ
  · have h : MemLp (id : EuclideanSpace ℝ ι → _) 2 (gibbsMeasure fun x ↦ κ / 2 * ‖x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
        ((convex_univ.strongConvexOn_div_two_mul_norm_sq κ).integrable_norm_pow_gibbsMeasure hκ 2)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' h
  · have : Nonempty ι := ⟨i⟩
    have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ ι)
    rw [gibbsMeasure_of_not_integrable fun h ↦ ?_]
    · exact memLp_measure_zero
    have h1 : Integrable fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ) := by
      refine h.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [norm_one, Real.one_le_exp_iff]
      nlinarith [sq_nonneg ‖x‖]
    simp [integrable_const_iff, isFiniteMeasure_iff] at h1

variable [DecidableEq ι]

private theorem memLp_coord_gaussian (β : ℝ) (i : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ v i) 2
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_id _ 2 ENNReal.ofNat_ne_top)

private theorem memLp_norm_mul_coord_gaussian (β : ℝ) (i : ι) :
    MemLp (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ * v i) 2
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) := by
  have h := (IsGaussian.memLp_id (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) 4
    ENNReal.ofNat_ne_top).integrable_norm_pow (by norm_num)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2
    (h.mono' (by fun_prop) (.of_forall fun v ↦ ?_))
  have hv : |v i| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v i
  calc ‖(‖v‖ * v i) ^ 2‖ = ‖v‖ ^ 2 * |v i| ^ 2 := by simp [mul_pow]
    _ ≤ ‖v‖ ^ 2 * ‖v‖ ^ 2 := by gcongr
    _ = ‖id v‖ ^ 4 := by rw [id]; ring

/-- The functions `a xᵢ + b ωᵢ` are square-integrable. -/
theorem memLp_coord (κ β a b : ℝ) (i : ι) :
    MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a * z.1 i + b * z.2 i) 2
      (langevinMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) β) := by
  rw [langevinMeasure_def]
  exact (((memLp_coord_gibbsMeasure κ i).comp_fst _).const_mul a).add
    (((memLp_coord_gaussian β i).comp_snd _).const_mul b)

/-- The functions `a xᵢ + b ωᵢ` have mean zero. -/
theorem integral_coord (κ β a b : ℝ) (i : ι) :
    ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, a * z.1 i + b * z.2 i
      ∂langevinMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) β = 0 := by
  have hx : ∫ x : EuclideanSpace ℝ ι, x i ∂gibbsMeasure (fun x ↦ κ / 2 * ‖x‖ ^ 2) = 0 := by
    rw [integral_gibbsMeasure]
    exact integral_eq_zero_of_odd (.of_forall fun x ↦ by simp)
  have h₁ := ((memLp_coord_gibbsMeasure κ i).comp_fst
    (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))).integrable one_le_two
  have h₂ := ((memLp_coord_gaussian β i).comp_snd
    (gibbsMeasure fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2)).integrable one_le_two
  rw [langevinMeasure_def, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul,
    integral_const_mul, integral_fun_fst (fun x : EuclideanSpace ℝ ι ↦ x i),
    integral_fun_snd (fun x : EuclideanSpace ℝ ι ↦ x i), hx]
  simp

/-- The classes of the functions `a xᵢ + b ωᵢ` in `L²` depend linearly on the coefficients. -/
private theorem smul_toLp_coord_add (κ β a b a' b' c d : ℝ) (i : ι) :
    c • (memLp_coord κ β a b i).toLp + d • (memLp_coord κ β a' b' i).toLp =
      (memLp_coord κ β (c * a + d * a') (c * b + d * b') i).toLp := by
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The function `a xᵢ + ωᵢ` is not zero almost everywhere: at every position the Gaussian velocity
almost surely avoids the value `-a xᵢ`. -/
private theorem toLp_coord_ne_zero (hκ : 0 < κ) (hβ : 0 < β) (a : ℝ) (i : ι) :
    (memLp_coord κ β a 1 i).toLp ≠ 0 := by
  intro h
  have h0 := (memLp_coord κ β a 1 i).coeFn_toLp.symm.trans (h ▸ Lp.coeFn_zero ..)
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
    ((memLp_coord κ β a b i).toLp,
      (memLp_coord κ β (-(κ / β * b)) (a - α * b) i).toLp) ∈ T.generator.graph := by
  refine hT.mem_graph_of_contDiff ?_ ?_ (MemLp.coeFn_toLp _) ?_ ?_ ?_
  · exact (contDiff_const.mul (contDiff_norm_sq ℝ)).locallyLipschitz
  · exact (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst)).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd))
  · filter_upwards [(memLp_coord κ β (-(κ / β * b)) (a - α * b) i).coeFn_toLp] with z hz
    have hΦ := gradient_mul_norm_sq_add κ 0 z.1
    simp only [add_zero] at hΦ
    rw [hz, langevinOp_coord, hΦ, PiLp.smul_apply, smul_eq_mul]
    ring
  · have h₁ := (memLp_coord_gibbsMeasure (ι := ι) κ i).mul_prod
      (IsGaussian.memLp_id (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) 2
        ENNReal.ofNat_ne_top).norm
    have h₂ := (memLp_norm_mul_coord_gaussian β i).comp_snd
      (gibbsMeasure fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2)
    rw [langevinMeasure_def]
    refine ((h₁.const_mul a).add (h₂.const_mul b)).ae_eq (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, id]
    ring
  · have h (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
        ∇ (fun w : EuclideanSpace ℝ ι ↦ a * z.1 i + b * w i) z.2 =
          (InnerProductSpace.toDual ℝ _).symm (b • EuclideanSpace.proj i) := by
      rw [gradient_const_add, gradient]
      exact congrArg _ (b • EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).fderiv
    simp only [h]
    exact memLp_const _

/-- **No exponential decay of the Langevin dynamics is faster than the friction rate.** Let `T` be
generated by the Langevin operator with the potential `κ ‖x‖² / 2`, friction `α` and inverse
temperature `β`, in dimension at least one. If `‖T t‖ ≤ M exp (-ν t)` on the mean-zero subspace of
`L²` of the invariant measure, then `ν ≤ frictionRate (κ / β) α`. -/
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
    ⟨(memLp_coord κ β a b i).toLp, by
      rw [Measure.mem_meanZeroL2_iff, integral_congr_ae (MemLp.coeFn_toLp _)]
      exact integral_coord κ β a b i⟩
  have hF (a b a' b' c d : ℝ) : c • F a b + d • F a' b' = F (c * a + d * a') (c * b + d * b') :=
    Subtype.ext (smul_toLp_coord_add κ β a b a' b' c d i)
  have hgraph (a b : ℝ) :
      (F a b, F (-(κ / β * b)) (a - α * b)) ∈ (T.restrict hK).generator.graph :=
    (T.mem_graph_generator_restrict_iff hK).2 (hT.mem_graph_coord a b i)
  -- The eigenvector is `(α - r + s i) xᵢ + ωᵢ`.
  have hp : (F (α - r) 1, -r • F (α - r) 1 - s • F s 0) ∈ (T.restrict hK).generator.graph := by
    rw [sub_eq_add_neg (-r • _), show -(s • F s 0) = -s • F s 0 from (neg_smul s _).symm, hF]
    convert hgraph (α - r) 1 using 3
    · linear_combination -hs₁
    · ring
  have hq : (F s 0, s • F (α - r) 1 + -r • F s 0) ∈ (T.restrict hK).generator.graph := by
    rw [hF]
    convert hgraph s 0 using 3
    · linear_combination hs₂
    · ring
  exact neg_le_neg_iff.1 (hb.le_of_mem_graph_generator hp hq fun h ↦
    toLp_coord_ne_zero hκ hβ (α - r) i (congrArg Subtype.val h))

end GeneratesLangevin

end TauCeti
