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
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.CondExp
import TauCeti.Topology.Algebra.Order.Group

/-!
# Normal approximation by size-bias couplings

Let `X` be a real random variable with mean `μ` and variance `s² > 0`, and let `Xˢ` satisfy the
*size-bias identity* `E[X f(X)] = μ E[f(Xˢ)]` for every bounded continuous `f`. For `X ≥ 0` with
`μ > 0` this says that `Xˢ` has the size-biased law of `X`, the law with density `x / μ` with
respect to the law of `X`. If `E(Xˢ - X)² < ∞` and `m` is a sub-σ-algebra for which `X` is
measurable, then the law of `W = (X - μ)/s` is within

  `|μ| s⁻² √(2/π) √(Var E[Xˢ - X | m]) + |μ| s⁻³ E(Xˢ - X)²`

of the standard normal law in the `1`-Wasserstein distance. For `m` the σ-algebra of `X` and
`X ≥ 0` the factor `|μ|` is `μ`, and this is the bound of Goldstein and Rinott in the form of
Ross, Theorem 3.13. The bound is
small when the coupling moves `X` little and the conditional mean of the increment is nearly
constant.

The proof is Stein's method. For `f` in the Stein class and `g(x) = f((x - μ)/s)`, the size-bias
identity for the bounded continuous `g` gives `E[W f(W)] = (μ/s) E[g(Xˢ) - g(X)]`, and Taylor's
formula on the Stein class expands `g(Xˢ) - g(X)` as `s⁻¹ (Xˢ - X) f′(W)` plus a remainder of
size at most `s⁻² (Xˢ - X)²`. Since `f′(W)` is `m`-measurable, conditioning the main term on
`m` gives

  `E f′(W) - E[W f(W)] = E[f′(W) (1 - μ s⁻² E[Xˢ - X | m])] - (μ/s) E[R]`.

The factor `μ s⁻² E[Xˢ - X | m]` has mean `1`: the size-bias identity extends from bounded
continuous functions to the identity, by dominated convergence along clamps, and gives
`E X² = μ E Xˢ`, so that `μ E[Xˢ - X] = E X² - μ² = s²`. Its mean absolute deviation is at most
its standard deviation, and `|f′| ≤ √(2/π)` bounds the first term.

No sign condition on `X` is assumed; the bound carries `|μ|`.

Often the coupling is a mixture: `Xˢ` is one of finitely many variables `Xsᵢ`, chosen by an
independent random index with weights proportional to `aᵢ ≥ 0`. The identity is then
`E[X f(X)] = ∑ᵢ aᵢ E[f(Xsᵢ)]`, with `μ = ∑ᵢ aᵢ`. Conditioning on everything but the index gives
the bound

  `√(2/π) s⁻² √(Var ∑ᵢ aᵢ (Xsᵢ - X)) + s⁻³ ∑ᵢ aᵢ E(Xsᵢ - X)²`,

in which neither the index nor a conditional expectation appears.

## Main results

* `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`: the normal approximation in `W₁`.
* `TauCeti.Probability.wassersteinEDist_le_of_sum_sizeBias`: the bound for a mixture of finitely
  many couplings.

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

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The size-bias identity for the identity function.** If `E[X f(X)] = μ E[f(Xˢ)]` for every
bounded continuous `f`, with `X` square-integrable and `Xˢ` integrable, then
`E X² = μ E Xˢ`: apply the identity to the clamps `x ↦ max (-n) (min n x)` of the identity to
`[-n, n]` and pass to the limit by dominated convergence. -/
private theorem integral_sq_eq_integral_mul_integral_of_sizeBias {X Xs : Ω → ℝ}
    (hX : MemLp X 2 P) (hXs : Integrable Xs P)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P) :
    ∫ ω, X ω ^ 2 ∂P = P[X] * ∫ ω, Xs ω ∂P := by
  have hc (n : ℕ) : Continuous fun x : ℝ => max (-(n : ℝ)) (min (n : ℝ) x) := by fun_prop
  have ht (x : ℝ) : Tendsto (fun n : ℕ => max (-(n : ℝ)) (min (n : ℝ) x)) atTop (𝓝 x) :=
    (tendsto_max_neg_min_atTop x).comp tendsto_natCast_atTop_atTop
  have hsbn (n : ℕ) : ∫ ω, X ω * max (-(n : ℝ)) (min (n : ℝ) (X ω)) ∂P =
      P[X] * ∫ ω, max (-(n : ℝ)) (min (n : ℝ) (Xs ω)) ∂P :=
    hsb (.ofNormedAddCommGroup _ (hc n) n fun x =>
      (Real.norm_eq_abs _).trans_le ((abs_max_min_le _ _).trans_eq (Nat.abs_cast n)))
  have hl : Tendsto (fun n : ℕ => ∫ ω, X ω * max (-(n : ℝ)) (min (n : ℝ) (X ω)) ∂P) atTop
      (𝓝 (∫ ω, X ω ^ 2 ∂P)) := by
    simp_rw [sq]
    refine tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
      (fun n => hX.aestronglyMeasurable.mul
        ((hc n).comp_aestronglyMeasurable hX.aestronglyMeasurable))
      hX.integrable_sq (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω => (ht (X ω)).const_mul (X ω))
    rw [Real.norm_eq_abs, abs_mul, sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left (abs_max_min_le_abs n.cast_nonneg _) (abs_nonneg _)
  have hr : Tendsto (fun n : ℕ => ∫ ω, max (-(n : ℝ)) (min (n : ℝ) (Xs ω)) ∂P) atTop
      (𝓝 (∫ ω, Xs ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |Xs ω|)
      (fun n => (hc n).comp_aestronglyMeasurable hXs.aestronglyMeasurable) hXs.abs
      (fun n => .of_forall fun ω => abs_max_min_le_abs n.cast_nonneg _)
      (.of_forall fun ω => ht _)
  exact tendsto_nhds_unique hl ((hr.const_mul P[X]).congr fun n => (hsbn n).symm)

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

/-- **Conditioning.** For `f` in the Stein class and a sub-σ-algebra `m` for which `X` is
measurable, `f′((X - a)/s)` is `m`-measurable, so it does not distinguish the increment
`D = Xˢ - X` from its conditional expectation `E[D | m]`. -/
private theorem integral_mul_deriv_comp_eq_condExp (hm : m ≤ mΩ)
    [SigmaFinite (P.trim hm)] {X Xs : Ω → ℝ} (hX : Measurable[m] X)
    (hD : Integrable (fun ω => Xs ω - X ω) P) (a s : ℝ) {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (Xs ω - X ω) * deriv f ((X ω - a) / s) ∂P =
      ∫ ω, deriv f ((X ω - a) / s) * P[fun ω => Xs ω - X ω | m] ω ∂P := by
  obtain ⟨-, -, hd, hL⟩ := mem_steinClass.1 hf
  have hWm : StronglyMeasurable[m] fun ω => deriv f ((X ω - a) / s) :=
    (hL.continuous.measurable.comp ((hX.sub_const a).div_const s)).stronglyMeasurable
  have hb : ∀ᵐ ω ∂P, ‖deriv f ((X ω - a) / s)‖ ≤ √(2 / π) := .of_forall fun ω => hd _
  have he := TauCeti.MeasureTheory.integral_condExp_smul hm hD hWm.aestronglyMeasurable
    (hD.mul_bdd (hWm.mono hm).aestronglyMeasurable hb)
  simp only [smul_eq_mul] at he
  simp_rw [mul_comm (deriv f _)]
  exact he.symm

/-- **The Stein operator under a size-bias coupling.** For `f` in the Stein class,
`W = (X - μ)/s`, `D = Xˢ - X`, `Y = E[D | m]` for a sub-σ-algebra `m` for which `X` is
measurable, and the Taylor remainder
`R = f((Xˢ - μ)/s) - f(W) - (D/s) f′(W)`, the size-bias identity gives
`E[f′(W) - W f(W)] = E[f′(W) (1 - μ s⁻² Y)] - (μ/s) E[R]`. -/
private theorem integral_stein_eq_of_sizeBias [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X Xs : Ω → ℝ} (hX : Measurable[m] X) (hXi : Integrable X P)
    (hDi : Integrable (fun ω => Xs ω - X ω) P) {s : ℝ} (hs : s ≠ 0)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P)
    {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (deriv f ((X ω - P[X]) / s) - (X ω - P[X]) / s * f ((X ω - P[X]) / s)) ∂P =
      ∫ ω, deriv f ((X ω - P[X]) / s) *
          (1 - P[X] / s ^ 2 * P[fun ω => Xs ω - X ω | m] ω) ∂P -
        P[X] / s * ∫ ω, (f ((Xs ω - P[X]) / s) - f ((X ω - P[X]) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - P[X]) / s)) ∂P := by
  obtain ⟨hfd, hf1, hd, hL⟩ := mem_steinClass.1 hf
  have h1 := integral_mul_comp_eq_of_sizeBias hXi hsb s hf
  have h3 := integral_mul_deriv_comp_eq_condExp hm hX hDi P[X] s hf
  set μ := P[X]
  set Y := P[fun ω => Xs ω - X ω | m]
  have hXm : AEStronglyMeasurable X P := hXi.aestronglyMeasurable
  have hXs : AEStronglyMeasurable Xs P :=
    (hDi.aestronglyMeasurable.add hXm).congr (ae_of_all _ fun ω => by simp)
  -- the bounded factors `f(W)`, `f(W')` and `f′(W)`
  have hW : AEStronglyMeasurable (fun ω => (X ω - μ) / s) P := by fun_prop
  have hb : ∀ᵐ ω ∂P, ‖deriv f ((X ω - μ) / s)‖ ≤ √(2 / π) := .of_forall fun ω => hd _
  have hfW : Integrable (fun ω => f ((X ω - μ) / s)) P :=
    .of_bound (hfd.continuous.comp_aestronglyMeasurable hW) 1 (.of_forall fun ω => hf1 _)
  have hfW' : Integrable (fun ω => f ((Xs ω - μ) / s)) P :=
    .of_bound (hfd.continuous.comp_aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun ω => hf1 _)
  have hdW : Integrable (fun ω => deriv f ((X ω - μ) / s)) P :=
    integrable_deriv_comp_of_mem_steinClass hf hW.aemeasurable
  have hYd : Integrable (fun ω => deriv f ((X ω - μ) / s) * Y ω) P :=
    integrable_condExp.bdd_mul (hL.continuous.comp_aestronglyMeasurable hW) hb
  -- the expansion `f(W') - f(W) = (D/s) f′(W) + R`
  have h2 : ∫ ω, f ((Xs ω - μ) / s) ∂P - ∫ ω, f ((X ω - μ) / s) ∂P =
      s⁻¹ * ∫ ω, (Xs ω - X ω) * deriv f ((X ω - μ) / s) ∂P +
        ∫ ω, (f ((Xs ω - μ) / s) - f ((X ω - μ) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - μ) / s)) ∂P := by
    have hDd := hDi.mul_bdd (hL.continuous.comp_aestronglyMeasurable hW) hb
    have hR : Integrable (fun ω => f ((Xs ω - μ) / s) - f ((X ω - μ) / s) -
        (Xs ω - X ω) / s * deriv f ((X ω - μ) / s)) P :=
      (hfW'.sub hfW).sub ((hDi.div_const s).mul_bdd
        (hL.continuous.comp_aestronglyMeasurable hW) hb)
    rw [← integral_sub hfW' hfW, ← integral_const_mul, ← integral_add (hDd.const_mul _) hR]
    congr 1 with ω
    ring
  have h4 : ∫ ω, deriv f ((X ω - μ) / s) * (1 - μ / s ^ 2 * Y ω) ∂P =
      ∫ ω, deriv f ((X ω - μ) / s) ∂P - μ / s ^ 2 * ∫ ω, deriv f ((X ω - μ) / s) * Y ω ∂P := by
    rw [← integral_const_mul, ← integral_sub hdW (hYd.const_mul _)]
    congr 1 with ω
    ring
  have hWf : Integrable (fun ω => (X ω - μ) / s * f ((X ω - μ) / s)) P :=
    integrable_mul_comp_of_mem_steinClass hf ((hXi.sub (integrable_const μ)).div_const s)
      hW.aemeasurable
  rw [integral_sub hdW hWf, h1, h2, h3, h4]
  field_simp
  ring

/-- **The Stein operator bound under a size-bias coupling.** For `f` in the Stein class and
`W = (X - μ)/s`, if `μ s⁻² E[Xˢ - X] = 1`, then
`|E[f′(W) - W f(W)]| ≤ |μ| s⁻² √(2/π) √(Var E[Xˢ - X | m]) + |μ| s⁻³ E(Xˢ - X)²` for every
sub-σ-algebra `m` for which `X` is measurable. -/
private theorem abs_integral_stein_le_of_sizeBias [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X Xs : Ω → ℝ} (hX : Measurable[m] X) (hXi : Integrable X P)
    (hD : MemLp (fun ω => Xs ω - X ω) 2 P) {s : ℝ} (hs : 0 < s)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P)
    (hmean : P[X] / s ^ 2 * ∫ ω, (Xs ω - X ω) ∂P = 1) {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    |∫ ω, (deriv f ((X ω - P[X]) / s) - (X ω - P[X]) / s * f ((X ω - P[X]) / s)) ∂P| ≤
      |P[X]| / s ^ 2 * √(2 / π) * √(variance (P[fun ω => Xs ω - X ω | m]) P) +
        |P[X]| / s ^ 3 * ∫ ω, (Xs ω - X ω) ^ 2 ∂P := by
  set μ := P[X]
  set Y := P[fun ω => Xs ω - X ω | m]
  rw [integral_stein_eq_of_sizeBias hm hX hXi (hD.integrable one_le_two) hs.ne' hsb hf]
  -- the main term: `μ s⁻² Y` has mean `1`
  have hZ : MemLp (fun ω => μ / s ^ 2 * Y ω) 2 P := (hD.condExp one_le_two).const_mul _
  have hZmean : P[fun ω => μ / s ^ 2 * Y ω] = 1 := by
    rw [integral_const_mul, integral_condExp hm, hmean]
  have hmain := abs_integral_deriv_mul_sub_le_of_mem_steinClass hf (fun ω => (X ω - μ) / s) hZ
  rw [hZmean, variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < s ^ 2)] at hmain
  -- the remainder: `|R| ≤ (D/s)²`
  have hR : ∀ ω, |f ((Xs ω - μ) / s) - f ((X ω - μ) / s) -
      (Xs ω - X ω) / s * deriv f ((X ω - μ) / s)| ≤ (Xs ω - X ω) ^ 2 / s ^ 2 := fun ω => by
    have h := abs_sub_sub_mul_deriv_le_of_mem_steinClass hf ((X ω - μ) / s) ((Xs ω - μ) / s)
    have he : (Xs ω - μ) / s - (X ω - μ) / s = (Xs ω - X ω) / s := by ring
    rwa [he, div_pow] at h
  have hrem : |∫ ω, (f ((Xs ω - μ) / s) - f ((X ω - μ) / s) -
      (Xs ω - X ω) / s * deriv f ((X ω - μ) / s)) ∂P| ≤
      (∫ ω, (Xs ω - X ω) ^ 2 ∂P) / s ^ 2 := by
    rw [← integral_div]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun ω => abs_nonneg _) (hD.integrable_sq.div_const _) (.of_forall hR))
  calc _ ≤ |∫ ω, deriv f ((X ω - μ) / s) * (1 - μ / s ^ 2 * Y ω) ∂P| +
        |μ / s * ∫ ω, (f ((Xs ω - μ) / s) - f ((X ω - μ) / s) -
          (Xs ω - X ω) / s * deriv f ((X ω - μ) / s)) ∂P| := abs_sub _ _
    _ ≤ |μ| / s ^ 2 * √(2 / π) * √(variance Y P) +
        |μ| / s * ((∫ ω, (Xs ω - X ω) ^ 2 ∂P) / s ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos hs]
      gcongr
      linarith
    _ = _ := by
      field_simp

/-- **Normal approximation by a size-bias coupling.** Let `X` be a real random variable with
mean `μ` and variance `s² > 0`, and let `Xˢ` satisfy the size-bias identity
`E[X f(X)] = μ E[f(Xˢ)]` for every bounded continuous `f`, with `E(Xˢ - X)² < ∞`. Then, for every
sub-σ-algebra `m` for which `X` is measurable, the law of `(X - μ)/s` is within
`|μ| s⁻² √(2/π) √(Var E[Xˢ - X | m]) + |μ| s⁻³ E(Xˢ - X)²` of the standard normal law in the
`1`-Wasserstein distance. For `m` the σ-algebra `MeasurableSpace.comap X inferInstance` of `X`
(with `hm = hX.comap_le` and `hX = comap_measurable X` for a measurable `X`) and `X ≥ 0` almost
surely, where `|μ| = μ`, this is Ross, Theorem 3.13; a finer `m` can make `E[Xˢ - X | m]`
easier to compute. -/
theorem wassersteinEDist_le_of_sizeBias [IsProbabilityMeasure P] (hm : m ≤ mΩ) {X Xs : Ω → ℝ}
    (hX : Measurable[m] X) (hD : MemLp (fun ω => Xs ω - X ω) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : variance X P = s ^ 2)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = P[X] * ∫ ω, f (Xs ω) ∂P) :
    wassersteinEDist 1 (P.map fun ω => (X ω - P[X]) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (|P[X]| / s ^ 2 * √(2 / π) * √(variance (P[fun ω => Xs ω - X ω | m]) P) +
        |P[X]| / s ^ 3 * ∫ ω, (Xs ω - X ω) ^ 2 ∂P) := by
  have hX2 : MemLp X 2 P := memLp_two_of_variance_ne_zero
    (hX.mono hm le_rfl).aestronglyMeasurable (by rw [hvar]; positivity)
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
  have hW : AEMeasurable (fun ω => (X ω - P[X]) / s) P := by
    have := (hX.mono hm le_rfl).aemeasurable (μ := P)
    fun_prop
  exact wassersteinEDist_map_le_of_abs_integral_stein_le hW fun f hf =>
    abs_integral_stein_le_of_sizeBias hm hX (hX2.integrable one_le_two) hD hs hsb hmean hf

section Mixture

variable {ι : Type*} [Fintype ι] {X : Ω → ℝ} {Xs : ι → Ω → ℝ} {a : ι → ℝ}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The mean of a function on `Ω × ι` under the product of `P` and the law on `ι` with weights
`aᵢ / ∑ⱼ aⱼ`, the law of the index of the variable `Xsᵢ` that is used as the size-biased partner
of `X`. -/
private theorem integral_prod_finiteBoltzmannMeasure_univ [IsProbabilityMeasure P]
    (ha : ∀ i, 0 ≤ a i) {g : Ω × ι → ℝ}
    (hg : Integrable g (P.prod (finiteBoltzmannMeasure Set.finite_univ a))) :
    ∫ z, g z ∂P.prod (finiteBoltzmannMeasure Set.finite_univ a) =
      (∑ i, a i * ∫ ω, g (ω, i) ∂P) / ∑ i, a i := by
  rw [integral_prod_symm _ hg, integral_finiteBoltzmannMeasure _ fun i _ => ha i]
  simp [Finset.sum_div, div_mul_eq_mul_div]

/-- Given the first coordinate, the conditional mean of the increment `Xsᵢ ω - X ω` over the
product of `P` and the law on `ι` with weights `aᵢ / ∑ⱼ aⱼ` is its mean over the index `i`. -/
private theorem condExp_prod_finiteBoltzmannMeasure_univ_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure (finiteBoltzmannMeasure Set.finite_univ a)] (hX : Measurable X)
    (hXs : ∀ i, Measurable (Xs i)) (ha : ∀ i, 0 ≤ a i)
    (hD : ∀ i, Integrable (fun ω => Xs i ω - X ω) P) :
    (P.prod (finiteBoltzmannMeasure Set.finite_univ a))[fun z => Xs z.2 z.1 - X z.1 |
        MeasurableSpace.comap (Prod.fst : Ω × ι → Ω) inferInstance]
      =ᵐ[P.prod (finiteBoltzmannMeasure Set.finite_univ a)]
      fun z => (∑ i, a i)⁻¹ * ∑ i, a i * (Xs i z.1 - X z.1) := by
  have hind : Indep (MeasurableSpace.comap (Prod.snd : Ω × ι → ι) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω × ι → Ω) inferInstance)
      (P.prod (finiteBoltzmannMeasure Set.finite_univ a)) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod measurable_id measurable_id).symm
  refine (condExp_eval_ae_eq_sum_of_indep measurable_fst.comap_le measurable_snd hind
    (h := fun i z => Xs i z.1 - X z.1)
    (fun i => (((hXs i).sub hX).comp (comap_measurable Prod.fst)).stronglyMeasurable)
    fun i => (hD i).comp_fst _).trans (.of_forall fun z => ?_)
  have hw (i : ι) : (P.prod (finiteBoltzmannMeasure Set.finite_univ a)).real
      (Prod.snd ⁻¹' {i}) = a i / ∑ j, a j := by
    rw [measurePreserving_snd.measureReal_preimage (measurableSet_singleton i).nullMeasurableSet,
      measureReal_def, finiteBoltzmannMeasure_singleton _ _ (Set.mem_univ i),
      Set.Finite.toFinset_univ,
      ENNReal.toReal_ofReal (div_nonneg (ha i) (Finset.sum_nonneg fun j _ => ha j))]
  simp only [hw, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The mixture bound for measurable variables: apply `wassersteinEDist_le_of_sizeBias` on
`Ω × ι` to `X` and `(ω, i) ↦ Xsᵢ ω`, conditioning on the first coordinate. -/
private theorem wassersteinEDist_le_of_sum_sizeBias_of_measurable [IsProbabilityMeasure P]
    (hX : Measurable X) (hXs : ∀ i, Measurable (Xs i))
    (ha : ∀ i, 0 ≤ a i) (hpos : 0 < ∑ i, a i) (hmean : P[X] = ∑ i, a i)
    (hD : ∀ i, MemLp (fun ω => Xs i ω - X ω) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : variance X P = s ^ 2)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = ∑ i, a i * ∫ ω, f (Xs i ω) ∂P) :
    wassersteinEDist 1 (P.map fun ω => (X ω - P[X]) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * √(variance (fun ω => ∑ i, a i * (Xs i ω - X ω)) P) / s ^ 2 +
        (∑ i, a i * ∫ ω, (Xs i ω - X ω) ^ 2 ∂P) / s ^ 3) := by
  have hν := isProbabilityMeasure_finiteBoltzmannMeasure Set.finite_univ (fun i _ => ha i)
    (by simpa using hpos)
  set Q := P.prod (finiteBoltzmannMeasure Set.finite_univ a) with hQ
  have hfst : MeasurePreserving (Prod.fst : Ω × ι → Ω) Q P := measurePreserving_fst
  have hD2 : MemLp (fun z : Ω × ι => Xs z.2 z.1 - X z.1) 2 Q :=
    memLp_eval_of_finite (h := fun i z => Xs i z.1 - X z.1) measurable_snd.aemeasurable
      fun i => (hD i).comp_fst _
  have hQ1 (g : Ω → ℝ) : ∫ z, g z.1 ∂Q = ∫ ω, g ω ∂P := by simp [hQ, integral_fun_fst]
  have hcond := condExp_prod_finiteBoltzmannMeasure_univ_sub hX hXs ha
    fun i => (hD i).integrable one_le_two
  have key := wassersteinEDist_le_of_sizeBias (P := Q) measurable_fst.comap_le
    (X := fun z => X z.1) (Xs := fun z => Xs z.2 z.1) (hX.comp (comap_measurable Prod.fst))
    hD2 hs ((hfst.variance_fun_comp hX.aemeasurable).trans hvar) fun f => by
      rw [hQ1 fun ω => X ω * f (X ω), hsb, hQ1 X, hmean,
        integral_prod_finiteBoltzmannMeasure_univ ha (g := fun z => f (Xs z.2 z.1))
          (.of_bound (f.continuous.measurable.comp
            (measurable_from_prod_countable_left hXs)).aestronglyMeasurable ‖f‖
            (.of_forall fun z => f.norm_coe_le_norm _)), mul_div_cancel₀ _ hpos.ne']
  have hlaw : Q.map (fun z => (X z.1 - P[X]) / s) = P.map fun ω => (X ω - P[X]) / s := by
    rw [← hfst.map_eq, Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hV : variance (fun z : Ω × ι => (∑ i, a i)⁻¹ * ∑ i, a i * (Xs i z.1 - X z.1)) Q =
      (∑ i, a i)⁻¹ ^ 2 * variance (fun ω => ∑ i, a i * (Xs i ω - X ω)) P := by
    rw [variance_const_mul, ← hfst.variance_fun_comp (by fun_prop)]
  rw [hQ1 X, hlaw, variance_congr hcond, hV,
    integral_prod_finiteBoltzmannMeasure_univ ha hD2.integrable_sq, hmean, abs_of_pos hpos,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hpos.le)] at key
  rw [hmean]
  refine key.trans_eq (congrArg ENNReal.ofReal ?_)
  field_simp

end Mixture

/-- **Normal approximation by a mixture of size-bias couplings.** Let `X` have variance `s² > 0`,
and let the finitely many variables `Xsᵢ` and weights `aᵢ ≥ 0` satisfy
`E[X f(X)] = ∑ᵢ aᵢ E[f(Xsᵢ)]` for every bounded continuous `f`, with `E(Xsᵢ - X)² < ∞`. Then the
law of `(X - E X)/s` is within
`√(2/π) s⁻² √(Var ∑ᵢ aᵢ (Xsᵢ - X)) + s⁻³ ∑ᵢ aᵢ E(Xsᵢ - X)²` of the standard normal law in the
`1`-Wasserstein distance.

The identity for `f = 1` says that `E X = ∑ᵢ aᵢ`, so `Xsᵢ` for a random index `i` chosen with
probability `aᵢ / E X`, independently of the rest, is a size-bias coupling of `X`; the index does
not appear in the statement. For a sum `X = ∑ᵢ Yᵢ` of nonnegative variables one takes `aᵢ = E Yᵢ`
and for `Xsᵢ` a variable with the law that `X` has under `P` weighted by `Yᵢ`. -/
theorem wassersteinEDist_le_of_sum_sizeBias [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {X : Ω → ℝ} {Xs : ι → Ω → ℝ} {a : ι → ℝ} (hX : AEMeasurable X P) (ha : ∀ i, 0 ≤ a i)
    (hD : ∀ i, MemLp (fun ω => Xs i ω - X ω) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : variance X P = s ^ 2)
    (hsb : ∀ f : ℝ →ᵇ ℝ, ∫ ω, X ω * f (X ω) ∂P = ∑ i, a i * ∫ ω, f (Xs i ω) ∂P) :
    wassersteinEDist 1 (P.map fun ω => (X ω - P[X]) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * √(variance (fun ω => ∑ i, a i * (Xs i ω - X ω)) P) / s ^ 2 +
        (∑ i, a i * ∫ ω, (Xs i ω - X ω) ^ 2 ∂P) / s ^ 3) := by
  let _ : MeasurableSpace ι := ⊤
  have hmean : P[X] = ∑ i, a i := by simpa using hsb (.const ℝ 1)
  have hX2 : MemLp X 2 P := memLp_two_of_variance_ne_zero hX.aestronglyMeasurable
    (by rw [hvar]; positivity)
  -- if all the weights vanish, then `E X² = 0`, which contradicts the positive variance
  have hpos : 0 < ∑ i, a i := by
    refine (Finset.sum_nonneg fun i _ => ha i).lt_of_ne' fun h0 => ?_
    have ha0 (i : ι) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h0 i (Finset.mem_univ i)
    have hsq := integral_sq_eq_integral_mul_integral_of_sizeBias hX2 (hX2.integrable one_le_two)
      fun f => by rw [hsb, hmean, h0]; simp [ha0]
    have hv := variance_eq_sub hX2
    simp only [Pi.pow_apply, hsq, hmean, h0, hvar] at hv
    nlinarith
  -- pass to measurable versions
  have hXs (i : ι) : AEMeasurable (Xs i) P :=
    ((hD i).aestronglyMeasurable.aemeasurable.add hX).congr (ae_of_all _ fun ω => by simp)
  have hXe := hX.ae_eq_mk
  have hXse (i : ι) := (hXs i).ae_eq_mk
  have hDe (i : ι) : (fun ω => Xs i ω - X ω) =ᵐ[P] fun ω => (hXs i).mk _ ω - hX.mk X ω :=
    (hXse i).sub hXe
  have hall : ∀ᵐ ω ∂P, ∀ i, Xs i ω = (hXs i).mk _ ω := ae_all_iff.2 hXse
  have key := wassersteinEDist_le_of_sum_sizeBias_of_measurable (P := P) hX.measurable_mk
    (fun i => (hXs i).measurable_mk) ha hpos ((integral_congr_ae hXe).symm.trans hmean)
    (fun i => (hD i).ae_eq (hDe i)) hs ((variance_congr hXe).symm.trans hvar) fun f => by
      rw [integral_congr_ae (g := fun ω => X ω * f (X ω)) (hXe.symm.mono fun ω h => by simp [h]),
        hsb]
      exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·)
        (integral_congr_ae ((hXse i).mono fun ω h => congrArg f h))
  convert key using 2
  · refine Measure.map_congr (hXe.mono fun ω h => ?_)
    simp only [h, integral_congr_ae hXe]
  · congr 2
    · congr 2
      exact variance_congr (hXe.mp (hall.mono fun ω h h' => by simp [h, h']))
    · exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·)
        (integral_congr_ae ((hDe i).mono fun ω h => congrArg (· ^ 2) h))

end TauCeti.Probability
