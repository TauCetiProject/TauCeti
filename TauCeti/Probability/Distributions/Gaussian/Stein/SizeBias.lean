/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Normal approximation by size-bias couplings

Let `X` be a real random variable with mean `μ` and variance `s² > 0`, and let `Xˢ` satisfy the
*size-bias identity* `E[X f(X)] = μ E[f(Xˢ)]` for every bounded continuous `f`. For `X ≥ 0` with
`μ > 0` this says that `Xˢ` has the size-biased law of `X`, the law with density `x / μ` with
respect to the law of `X`. If `E(Xˢ - X)² < ∞`, then the law of `W = (X - μ)/s` is within

  `|μ| s⁻² √(2/π) √(Var E[Xˢ - X | X]) + |μ| s⁻³ E(Xˢ - X)²`

of the standard normal law in the `1`-Wasserstein distance. For `X ≥ 0` the factor `|μ|` is `μ`,
and this is the bound of Goldstein and Rinott in the form of Ross, Theorem 3.13. The bound is
small when the coupling moves `X` little and the conditional mean of the increment is nearly
constant.

The proof is Stein's method. For `f` in the Stein class and `g(x) = f((x - μ)/s)`, the size-bias
identity for the bounded continuous `g` gives `E[W f(W)] = (μ/s) E[g(Xˢ) - g(X)]`, and Taylor's
formula on the Stein class expands `g(Xˢ) - g(X)` as `s⁻¹ (Xˢ - X) f′(W)` plus a remainder of
size at most `s⁻² (Xˢ - X)²`. Conditioning the main term on `X` gives

  `E f′(W) - E[W f(W)] = E[f′(W) (1 - μ s⁻² E[Xˢ - X | X])] - (μ/s) E[R]`.

The factor `μ s⁻² E[Xˢ - X | X]` has mean `1`: the size-bias identity extends from bounded
continuous functions to the identity, by dominated convergence along clamps, and gives
`E X² = μ E Xˢ`, so that `μ E[Xˢ - X] = E X² - μ² = s²`. Its mean absolute deviation is at most
its standard deviation, and `|f′| ≤ √(2/π)` bounds the first term.

No sign condition on `X` is assumed; the bound carries `|μ|`.

## Main results

* `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`: the normal approximation in `W₁`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Definition 3.7 and Theorem 3.13, pp. 23–24.
* L. Goldstein and Y. Rinott, *Multivariate normal approximations by Stein's method and size
  bias couplings*, Journal of Applied Probability 33 (1996), 1–17.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The clamp `x ↦ max (-n) (min x n)` of `ℝ` to `[-n, n]`, as a bounded continuous function. -/
private noncomputable def clamp (n : ℕ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x => max (-n) (min x n)) (by fun_prop) n fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [n.cast_nonneg (α := ℝ)]) (min_le_right _ _)⟩

/-- Clamping does not increase the absolute value. -/
private theorem abs_clamp_le (n : ℕ) (x : ℝ) : |clamp n x| ≤ |x| := by
  simp only [clamp, BoundedContinuousFunction.coe_ofNormedAddCommGroup, abs_le]
  have h := n.cast_nonneg (α := ℝ)
  exact ⟨le_max_of_le_right (le_min (neg_abs_le x) ((neg_nonpos.2 (abs_nonneg x)).trans h)),
    max_le ((neg_nonpos.2 h).trans (abs_nonneg x)) ((min_le_left _ _).trans (le_abs_self x))⟩

/-- The clamps converge pointwise to the identity: `clamp n x = x` once `n ≥ |x|`. -/
private theorem tendsto_clamp (x : ℝ) : Tendsto (fun n => clamp n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  have hx : |x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  simp only [clamp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [min_eq_left ((le_abs_self x).trans hx), max_eq_right (by linarith [neg_abs_le x])]

/-- **The size-bias identity for the identity function.** If `E[X f(X)] = μ E[f(Xˢ)]` for every
bounded continuous `f`, with `X` square-integrable and `Xˢ` integrable, then
`E X² = μ E Xˢ`: apply the identity to the clamps of the identity to `[-n, n]` and pass to the
limit by dominated convergence. -/
private theorem integral_sq_eq_integral_mul_integral_of_sizeBias {X Xs : Ω → ℝ}
    (hX : MemLp X 2 P) (hXs : Integrable Xs P)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P) :
    ∫ ω, X ω ^ 2 ∂P = P[X] * ∫ ω, Xs ω ∂P := by
  have hl : Tendsto (fun n : ℕ => ∫ ω, X ω * clamp n (X ω) ∂P) atTop
      (𝓝 (∫ ω, X ω ^ 2 ∂P)) := by
    simp_rw [sq]
    refine tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
      (fun n => hX.aestronglyMeasurable.mul
        ((clamp n).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable))
      hX.integrable_sq (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω => (tendsto_clamp (X ω)).const_mul (X ω))
    rw [Real.norm_eq_abs, abs_mul, sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left (abs_clamp_le n _) (abs_nonneg _)
  have hr : Tendsto (fun n : ℕ => ∫ ω, clamp n (Xs ω) ∂P) atTop (𝓝 (∫ ω, Xs ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |Xs ω|)
      (fun n => (clamp n).continuous.comp_aestronglyMeasurable hXs.aestronglyMeasurable) hXs.abs
      (fun n => .of_forall fun ω => abs_clamp_le n _) (.of_forall fun ω => tendsto_clamp _)
  exact tendsto_nhds_unique hl ((hr.const_mul P[X]).congr fun n => (hsb (clamp n)).symm)

/-- **The size-bias identity for the Stein operator.** For `f` in the Stein class and
`W = (X - μ)/s`, `W' = (Xˢ - μ)/s`, the size-bias identity applied to the bounded continuous
`x ↦ f((x - μ)/s)` gives `E[W f(W)] = (μ/s) (E f(W') - E f(W))`. -/
private theorem integral_mul_comp_eq_of_sizeBias [IsFiniteMeasure P] {X Xs : Ω → ℝ}
    (hX : Integrable X P)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P) (s : ℝ)
    {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (X ω - P[X]) / s * f ((X ω - P[X]) / s) ∂P =
      P[X] / s * (∫ ω, f ((Xs ω - P[X]) / s) ∂P - ∫ ω, f ((X ω - P[X]) / s) ∂P) := by
  obtain ⟨hfd, hf1, -, -⟩ := mem_steinClass.1 hf
  set m := P[X]
  have hg := hsb (.ofNormedAddCommGroup (fun x => f ((x - m) / s))
    (hfd.continuous.comp (by fun_prop)) 1 fun x => (Real.norm_eq_abs _).trans_le (hf1 _))
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hg
  have hW : AEMeasurable (fun ω => (X ω - m) / s) P := by
    have := hX.aestronglyMeasurable.aemeasurable
    fun_prop
  have hfW : Integrable (fun ω => f ((X ω - m) / s)) P :=
    .of_bound (hfd.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable) 1
      (.of_forall fun ω => hf1 _)
  calc ∫ ω, (X ω - m) / s * f ((X ω - m) / s) ∂P
      = ∫ ω, (s⁻¹ * (X ω * f ((X ω - m) / s)) - s⁻¹ * m * f ((X ω - m) / s)) ∂P := by
        congr 1 with ω
        ring
    _ = _ := by
        rw [integral_sub ((integrable_mul_comp_of_mem_steinClass hf hX hW).const_mul _)
          (hfW.const_mul _), integral_const_mul, integral_const_mul, hg]
        ring

/-- **Conditioning on `X`.** For `f` in the Stein class, `f′((X - μ)/s)` is measurable for the
σ-algebra of `X`, so it does not distinguish the increment `D = Xˢ - X` from its conditional
expectation `E[D | X]`. -/
private theorem integral_mul_deriv_comp_eq_condExp {X Xs : Ω → ℝ} (hX : Measurable X)
    [SigmaFinite (P.trim hX.comap_le)] (hD : Integrable (fun ω => Xs ω - X ω) P) (m s : ℝ)
    {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (Xs ω - X ω) * deriv f ((X ω - m) / s) ∂P =
      ∫ ω, deriv f ((X ω - m) / s) *
        P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance] ω ∂P := by
  obtain ⟨-, -, hd, hL⟩ := mem_steinClass.1 hf
  have hWm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      fun ω => deriv f ((X ω - m) / s) :=
    (hL.continuous.measurable.comp
      (((comap_measurable X).sub_const m).div_const s)).stronglyMeasurable
  have hb : ∀ᵐ ω ∂P, ‖deriv f ((X ω - m) / s)‖ ≤ √(2 / π) := .of_forall fun ω => hd _
  have h0 := TauCeti.MeasureTheory.integral_mul_sub_condExp hX.comap_le
    hWm.aestronglyMeasurable hD
  rw [← sub_eq_zero, ← integral_sub (hD.mul_bdd (hWm.mono hX.comap_le).aestronglyMeasurable hb)
    (integrable_condExp.bdd_mul (hWm.mono hX.comap_le).aestronglyMeasurable hb), ← h0]
  congr 1 with ω
  ring

/-- **The Stein operator under a size-bias coupling.** For `f` in the Stein class,
`W = (X - μ)/s`, `D = Xˢ - X`, `Y = E[D | X]` and the Taylor remainder
`R = f((Xˢ - μ)/s) - f(W) - (D/s) f′(W)`, the size-bias identity gives
`E[f′(W) - W f(W)] = E[f′(W) (1 - μ s⁻² Y)] - (μ/s) E[R]`. -/
private theorem integral_stein_eq_of_sizeBias [IsProbabilityMeasure P] {X Xs : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 P) (hD : MemLp (fun ω => Xs ω - X ω) 2 P) {s : ℝ}
    (hs : 0 < s) (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P)
    {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (deriv f ((X ω - P[X]) / s) - (X ω - P[X]) / s * f ((X ω - P[X]) / s)) ∂P =
      ∫ ω, deriv f ((X ω - P[X]) / s) *
          (1 - P[X] / s ^ 2 * P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance] ω)
          ∂P -
        P[X] / s * ∫ ω, (f ((Xs ω - P[X]) / s) - f ((X ω - P[X]) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - P[X]) / s)) ∂P := by
  obtain ⟨hfd, hf1, hd, hL⟩ := mem_steinClass.1 hf
  have hXi : Integrable X P := hX2.integrable one_le_two
  have hDi : Integrable (fun ω => Xs ω - X ω) P := hD.integrable one_le_two
  have h1 := integral_mul_comp_eq_of_sizeBias hXi hsb s hf
  have h3 := integral_mul_deriv_comp_eq_condExp hX hDi P[X] s hf
  set m := P[X]
  set Y := P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance]
  have hXs : AEStronglyMeasurable Xs P :=
    (hD.aestronglyMeasurable.add hX2.aestronglyMeasurable).congr (ae_of_all _ fun ω => by simp)
  -- the bounded factors `f(W)`, `f(W')` and `f′(W)`
  have hW : AEStronglyMeasurable (fun ω => (X ω - m) / s) P := by fun_prop
  have hb : ∀ᵐ ω ∂P, ‖deriv f ((X ω - m) / s)‖ ≤ √(2 / π) := .of_forall fun ω => hd _
  have hfW : Integrable (fun ω => f ((X ω - m) / s)) P :=
    .of_bound (hfd.continuous.comp_aestronglyMeasurable hW) 1 (.of_forall fun ω => hf1 _)
  have hfW' : Integrable (fun ω => f ((Xs ω - m) / s)) P :=
    .of_bound (hfd.continuous.comp_aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun ω => hf1 _)
  have hdW : Integrable (fun ω => deriv f ((X ω - m) / s)) P :=
    integrable_deriv_comp_of_mem_steinClass hf hW.aemeasurable
  have hYd : Integrable (fun ω => deriv f ((X ω - m) / s) * Y ω) P :=
    integrable_condExp.bdd_mul (hL.continuous.comp_aestronglyMeasurable hW) hb
  -- the expansion `f(W') - f(W) = (D/s) f′(W) + R`
  have h2 : ∫ ω, f ((Xs ω - m) / s) ∂P - ∫ ω, f ((X ω - m) / s) ∂P =
      s⁻¹ * ∫ ω, (Xs ω - X ω) * deriv f ((X ω - m) / s) ∂P +
        ∫ ω, (f ((Xs ω - m) / s) - f ((X ω - m) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - m) / s)) ∂P := by
    have hDd := hDi.mul_bdd (hL.continuous.comp_aestronglyMeasurable hW) hb
    have hR : Integrable (fun ω => f ((Xs ω - m) / s) - f ((X ω - m) / s) -
        (Xs ω - X ω) / s * deriv f ((X ω - m) / s)) P :=
      (hfW'.sub hfW).sub ((hDi.div_const s).mul_bdd
        (hL.continuous.comp_aestronglyMeasurable hW) hb)
    rw [← integral_sub hfW' hfW, ← integral_const_mul, ← integral_add (hDd.const_mul _) hR]
    congr 1 with ω
    ring
  have h4 : ∫ ω, deriv f ((X ω - m) / s) * (1 - m / s ^ 2 * Y ω) ∂P =
      ∫ ω, deriv f ((X ω - m) / s) ∂P - m / s ^ 2 * ∫ ω, deriv f ((X ω - m) / s) * Y ω ∂P := by
    rw [← integral_const_mul, ← integral_sub hdW (hYd.const_mul _)]
    congr 1 with ω
    ring
  have hWf : Integrable (fun ω => (X ω - m) / s * f ((X ω - m) / s)) P :=
    integrable_mul_comp_of_mem_steinClass hf ((hXi.sub (integrable_const m)).div_const s)
      hW.aemeasurable
  rw [integral_sub hdW hWf, h1, h2, h3, h4]
  field_simp
  ring

/-- **The Stein operator bound under a size-bias coupling.** For `f` in the Stein class and
`W = (X - μ)/s`, if `μ s⁻² E[Xˢ - X] = 1`, then
`|E[f′(W) - W f(W)]| ≤ |μ| s⁻² √(2/π) √(Var E[Xˢ - X | X]) + |μ| s⁻³ E(Xˢ - X)²`. -/
private theorem abs_integral_stein_le_of_sizeBias [IsProbabilityMeasure P] {X Xs : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 P) (hD : MemLp (fun ω => Xs ω - X ω) 2 P) {s : ℝ}
    (hs : 0 < s) (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P)
    (hmean : P[X] / s ^ 2 * ∫ ω, (Xs ω - X ω) ∂P = 1) {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    |∫ ω, (deriv f ((X ω - P[X]) / s) - (X ω - P[X]) / s * f ((X ω - P[X]) / s)) ∂P| ≤
      |P[X]| / s ^ 2 * √(2 / π) *
          √(variance (P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance]) P) +
        |P[X]| / s ^ 3 * ∫ ω, (Xs ω - X ω) ^ 2 ∂P := by
  set m := P[X]
  set Y := P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance]
  rw [integral_stein_eq_of_sizeBias hX hX2 hD hs hsb hf]
  -- the main term: `μ s⁻² Y` has mean `1`
  have hZ : MemLp (fun ω => m / s ^ 2 * Y ω) 2 P := (hD.condExp one_le_two).const_mul _
  have hZmean : P[fun ω => m / s ^ 2 * Y ω] = 1 := by
    rw [integral_const_mul, integral_condExp hX.comap_le, hmean]
  have hmain := abs_integral_deriv_mul_sub_le hf (fun ω => (X ω - m) / s) hZ
  rw [hZmean, variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < s ^ 2)] at hmain
  -- the remainder: `|R| ≤ (D/s)²`
  have hR : ∀ ω, |f ((Xs ω - m) / s) - f ((X ω - m) / s) -
      (Xs ω - X ω) / s * deriv f ((X ω - m) / s)| ≤ (Xs ω - X ω) ^ 2 / s ^ 2 := fun ω => by
    have h := abs_sub_sub_mul_deriv_le_of_mem_steinClass hf ((X ω - m) / s) ((Xs ω - m) / s)
    have he : (Xs ω - m) / s - (X ω - m) / s = (Xs ω - X ω) / s := by ring
    rwa [he, div_pow] at h
  have hrem : |∫ ω, (f ((Xs ω - m) / s) - f ((X ω - m) / s) -
      (Xs ω - X ω) / s * deriv f ((X ω - m) / s)) ∂P| ≤
      (∫ ω, (Xs ω - X ω) ^ 2 ∂P) / s ^ 2 := by
    rw [← integral_div]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun ω => abs_nonneg _) (hD.integrable_sq.div_const _) (.of_forall hR))
  calc _ ≤ |∫ ω, deriv f ((X ω - m) / s) * (1 - m / s ^ 2 * Y ω) ∂P| +
        |m / s * ∫ ω, (f ((Xs ω - m) / s) - f ((X ω - m) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - m) / s)) ∂P| := abs_sub _ _
    _ ≤ |m| / s ^ 2 * √(2 / π) * √(variance Y P) +
        |m| / s * ((∫ ω, (Xs ω - X ω) ^ 2 ∂P) / s ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hs]
      gcongr
      linarith
    _ = _ := by
      field_simp

/-- **Normal approximation by a size-bias coupling.** Let `X` be a real random variable with
mean `μ` and variance `s² > 0`, and let `Xˢ` satisfy the size-bias identity
`E[X f(X)] = μ E[f(Xˢ)]` for every bounded continuous `f`, with `E(Xˢ - X)² < ∞`. Then the law of
`(X - μ)/s` is within `|μ| s⁻² √(2/π) √(Var E[Xˢ - X | X]) + |μ| s⁻³ E(Xˢ - X)²` of the standard
normal law in the `1`-Wasserstein distance. For `X ≥ 0` almost surely, where `|μ| = μ`, this is
Ross, Theorem 3.13. -/
theorem wassersteinEDist_le_of_sizeBias [IsProbabilityMeasure P] {X Xs : Ω → ℝ}
    (hX : Measurable X) (hD : MemLp (fun ω => Xs ω - X ω) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : variance X P = s ^ 2)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P) :
    wassersteinEDist 1 (P.map fun ω => (X ω - P[X]) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (|P[X]| / s ^ 2 * √(2 / π) *
          √(variance (P[fun ω => Xs ω - X ω | MeasurableSpace.comap X inferInstance]) P) +
        |P[X]| / s ^ 3 * ∫ ω, (Xs ω - X ω) ^ 2 ∂P) := by
  have hX2 : MemLp X 2 P :=
    memLp_two_of_variance_ne_zero hX.aestronglyMeasurable (by rw [hvar]; positivity)
  have hXs2 : MemLp Xs 2 P := (hD.add hX2).ae_eq (ae_of_all _ fun ω => by simp)
  -- `E X² = μ E Xˢ` and `Var X = E X² - μ²` give `μ s⁻² E[Xˢ - X] = 1`
  have hsq := integral_sq_eq_integral_mul_integral_of_sizeBias hX2
    (hXs2.integrable one_le_two) hsb
  have hv := variance_eq_sub hX2
  simp only [Pi.pow_apply] at hv
  have hmean : P[X] / s ^ 2 * ∫ ω, (Xs ω - X ω) ∂P = 1 := by
    rw [integral_sub (hXs2.integrable one_le_two) (hX2.integrable one_le_two)]
    field_simp
    linarith
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf => ?_)
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  have hcont : Continuous fun x => deriv f x - x * f x :=
    hL.continuous.sub (continuous_id.mul hfd.continuous)
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_integral_stein_le_of_sizeBias hX hX2 hD hs hsb hmean hf)

end TauCeti.Probability
