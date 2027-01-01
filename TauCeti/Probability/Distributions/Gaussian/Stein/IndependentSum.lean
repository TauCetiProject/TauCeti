/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Stein.LocalDependence
import TauCeti.Probability.Independence.DependencyGraph
import TauCeti.Probability.Moments.AbsThird
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# Normal approximation of sums of independent variables in `W₁`

Let `X₁, …, Xₙ` be independent real random variables with `E Xᵢ = 0`, `E|Xᵢ|³ < ∞` and
`∑ E Xᵢ² = 1`, and let `W = ∑ Xᵢ`. Stein's method bounds the `1`-Wasserstein distance from the
law of `W` to the standard normal law `γ`:

    W₁(law of W, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³ ≤ 3 ∑ E|Xᵢ|³.

This is a quantitative central limit theorem: for `Xᵢ = ξᵢ / √n` with `ξᵢ` i.i.d., centred, of
variance `1` and finite third moment, the right side is `3 E|ξ₁|³ / √n`.

The bound of `W₁(μ, γ)` through the Stein class reduces it to a bound on the Stein operator
`|E f′(W) - E[W f(W)]|`, uniformly over the Stein class: the `f` with `|f| ≤ 1`, `|f′| ≤ √(2/π)`
and `f′` `2`-Lipschitz.

## Main results

* `TauCeti.Probability.abs_integral_deriv_sub_mul_le_of_iIndepFun`: for `f` in the Stein class,
  `|E f′(W) - E[W f(W)]| ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³`.
* `TauCeti.Probability.wassersteinEDist_map_sum_le`:
  `W₁(law of W, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³`.
* `TauCeti.Probability.wassersteinEDist_map_sum_le_three_mul`:
  `W₁(law of W, γ) ≤ 3 ∑ E|Xᵢ|³`.
* `TauCeti.Probability.wassersteinEDist_map_sum_div_le_of_iIndepFun`: for summands with finite
  fourth moments and `Var(∑ Xᵢ) = s²`,
  `W₁(law of W / s, γ) ≤ s⁻³ ∑ E|Xᵢ|³ + √(2/π) s⁻² √(∑ E Xᵢ⁴)`.

## Implementation notes

The Stein operator is expanded by leaving one summand out. With `Wᵢ = W - Xᵢ`, which is
independent of `Xᵢ`, the centring of `Xᵢ` and the first-order Taylor bound
`|f(Wᵢ + Xᵢ) - f(Wᵢ) - Xᵢ f′(Wᵢ)| ≤ Xᵢ²` (`TauCeti.Probability.abs_sub_sub_mul_deriv_le_sq`, from
the quadratic mean value inequality `Convex.norm_image_sub_sub_le_of_lipschitzOnWith`) give

    E[Xᵢ f(W)] = E Xᵢ² · E f′(Wᵢ) + E[Xᵢ Rᵢ],   |Rᵢ| ≤ Xᵢ²,

and with `∑ E Xᵢ² = 1`,

    E f′(W) - E[W f(W)] = ∑ E Xᵢ² · E[f′(W) - f′(Wᵢ)] - ∑ E[Xᵢ Rᵢ],

where `|f′(W) - f′(Wᵢ)| ≤ 2|Xᵢ|` and `|Xᵢ Rᵢ| ≤ |Xᵢ|³`.

Ross proves the fourth-moment bound `n^(-3/2) ∑ E|Xᵢ|³ + √(2/π) n⁻¹ √(∑ E Xᵢ⁴)` for
`n^(-1/2) ∑ Xᵢ`. Here it is the case `N i = {i}` of the bound with dependency neighbourhoods,
`TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods`. Ross also remarks
that a small modification needs only third moments; the expansion above, around `Wᵢ` rather than
around `W`, is that modification. The third-moment hypothesis cannot be dropped: the integral of a
non-integrable `|Xᵢ|³` is `0` in Lean.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 3.2 and Lemma 3.4.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The first-order Taylor remainder of a function in the Stein class, multiplied by the increment,
is at most the cube of the increment: `|h (f (x + h) - f x - h f′(x))| ≤ |h|³`. -/
private theorem norm_mul_sub_sub_mul_deriv_le {f : ℝ → ℝ} (hf : f ∈ steinClass) (x h : ℝ) :
    ‖h * (f (x + h) - f x - h * deriv f x)‖ ≤ ‖h‖ ^ 3 := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, pow_succ', sq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sub_sub_mul_deriv_le_sq hf x h) (abs_nonneg h)

/-- **The leave-one-out expansion.** Let `X` and `V` be independent, with `X` centred and with a
finite third moment, and let `f` be in the Stein class. Then
`E[X f(V + X)] = E X² · E f′(V) + E[X R]`, where `R = f(V + X) - f(V) - X f′(V)` is the
first-order Taylor remainder of `f` around `V`. -/
private theorem integral_mul_comp_add_eq {f : ℝ → ℝ} (hf : f ∈ steinClass) {X V : Ω → ℝ}
    (hXV : IndepFun X V P) (hX : MemLp X 3 P) (hV : AEMeasurable V P) (hX0 : ∫ ω, X ω ∂P = 0) :
    ∫ ω, X ω * f (V ω + X ω) ∂P = (∫ ω, X ω ^ 2 ∂P) * (∫ ω, deriv f (V ω) ∂P) +
      ∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * deriv f (V ω)) ∂P := by
  obtain ⟨hfd, -, hf2, hf3⟩ := mem_steinClass.1 hf
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hX1 : Integrable X P := hX.integrable (by norm_num)
  have hfV : AEStronglyMeasurable (fun ω => f (V ω)) P :=
    hfd.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hDV : AEStronglyMeasurable (fun ω => deriv f (V ω)) P :=
    hf3.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hI1 : Integrable (fun ω => X ω * f (V ω)) P :=
    integrable_mul_comp_of_mem_steinClass hf hX1 hV
  have hI2 : Integrable (fun ω => X ω ^ 2 * deriv f (V ω)) P :=
    (hX.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq.mul_bdd hDV
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hf2 _))
  have hI3 : Integrable
      (fun ω => X ω * (f (V ω + X ω) - f (V ω) - X ω * deriv f (V ω))) P := by
    refine (hX.integrable_norm_pow' (p := 3)).mono' (hX1.aestronglyMeasurable.mul ?_)
      (.of_forall fun ω => norm_mul_sub_sub_mul_deriv_le hf (V ω) (X ω))
    exact ((hfd.continuous.comp_aestronglyMeasurable (hV.add hXm).aestronglyMeasurable).sub
      hfV).sub (hX1.aestronglyMeasurable.mul hDV)
  -- `E[X f(V)] = E X · E f(V) = 0` and `E[X² f′(V)] = E X² · E f′(V)`, by independence
  have hind1 : ∫ ω, X ω * f (V ω) ∂P = 0 := by
    have := (hXV.comp measurable_id hfd.continuous.measurable).integral_fun_mul_eq_mul_integral
      hXm.aestronglyMeasurable hfV
    simpa [Function.comp_def, hX0] using this
  have hind2 : ∫ ω, X ω ^ 2 * deriv f (V ω) ∂P =
      (∫ ω, X ω ^ 2 ∂P) * ∫ ω, deriv f (V ω) ∂P := by
    have := (hXV.comp (measurable_id.pow_const 2)
      hf3.continuous.measurable).integral_fun_mul_eq_mul_integral
      (hXm.pow_const 2).aestronglyMeasurable hDV
    simpa [Function.comp_def] using this
  have hpt (ω : Ω) : X ω * f (V ω + X ω) = (X ω * f (V ω) + X ω ^ 2 * deriv f (V ω)) +
      X ω * (f (V ω + X ω) - f (V ω) - X ω * deriv f (V ω)) := by
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun ω => X ω * f (V ω) + X ω ^ 2 * deriv f (V ω)) (hI1.add hI2) hI3,
    integral_add hI1 hI2, hind1, hind2, zero_add]

/-- **The leave-one-out estimate.** Let `X` and `V` be independent, with `X` centred and with a
finite third moment, and let `f` be in the Stein class. Then `E X² · E f′(V + X)` differs from
`E[X f(V + X)]` by at most `2 E X² · E|X| + E|X|³`. -/
private theorem abs_integral_sq_mul_integral_deriv_sub_integral_mul_le {f : ℝ → ℝ}
    (hf : f ∈ steinClass) {X V : Ω → ℝ} (hXV : IndepFun X V P) (hX : MemLp X 3 P)
    (hV : AEMeasurable V P) (hX0 : ∫ ω, X ω ∂P = 0) :
    |(∫ ω, X ω ^ 2 ∂P) * (∫ ω, deriv f (V ω + X ω) ∂P) - ∫ ω, X ω * f (V ω + X ω) ∂P| ≤
      2 * ((∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P) + ∫ ω, |X ω| ^ 3 ∂P := by
  obtain ⟨-, -, -, hf3⟩ := mem_steinClass.1 hf
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  -- `|E f′(V + X) - E f′(V)| ≤ 2 E|X|`, since `f′` is `2`-Lipschitz
  have hD : |∫ ω, deriv f (V ω + X ω) ∂P - ∫ ω, deriv f (V ω) ∂P| ≤ 2 * ∫ ω, |X ω| ∂P := by
    have hDW : Integrable (fun ω => deriv f (V ω + X ω)) P :=
      integrable_deriv_comp_of_mem_steinClass hf (hV.add hXm)
    rw [← integral_sub hDW (integrable_deriv_comp_of_mem_steinClass hf hV), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hX.integrable (by norm_num)).abs.const_mul 2)
      (.of_forall fun ω => ?_)
    simpa [Real.dist_eq] using hf3.dist_le_mul (V ω + X ω) (V ω)
  -- `|E[X R]| ≤ E|X|³` for the Taylor remainder `R`
  have hJ : |∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * deriv f (V ω)) ∂P| ≤
      ∫ ω, |X ω| ^ 3 ∂P := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
      (hX.integrable_norm_pow' (p := 3))
      (.of_forall fun ω => norm_mul_sub_sub_mul_deriv_le hf (V ω) (X ω))
  have hA : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  rw [integral_mul_comp_add_eq hf hXV hX hV hX0]
  calc _ = |(∫ ω, X ω ^ 2 ∂P) * (∫ ω, deriv f (V ω + X ω) ∂P - ∫ ω, deriv f (V ω) ∂P) +
        -∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * deriv f (V ω)) ∂P| := by
          congr 1
          ring
    _ ≤ (∫ ω, X ω ^ 2 ∂P) * (2 * ∫ ω, |X ω| ∂P) + ∫ ω, |X ω| ^ 3 ∂P := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hA, abs_neg]
      gcongr
    _ = _ := by ring

variable [Fintype ι]

/-- **The Stein operator at a sum of independent variables.** Let `X₁, …, Xₙ` be independent,
centred, with finite third moments and `∑ E Xᵢ² = 1`, and let `W = ∑ Xᵢ`. For every `f` in the
Stein class, `|E f′(W) - E[W f(W)]| ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³`. -/
theorem abs_integral_deriv_sub_mul_le_of_iIndepFun {f : ℝ → ℝ} (hf : f ∈ steinClass)
    {X : ι → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, MemLp (X i) 3 P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) :
    |∫ ω, (deriv f (∑ i, X i ω) - (∑ i, X i ω) * f (∑ i, X i ω)) ∂P| ≤
      2 * ∑ i, (∫ ω, X i ω ^ 2 ∂P) * (∫ ω, |X i ω| ∂P) + ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  classical
  have hXm (i : ι) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  have hW : AEMeasurable (fun ω => ∑ i, X i ω) P := Finset.aemeasurable_fun_sum _ fun i _ => hXm i
  have hD : Integrable (fun ω => deriv f (∑ i, X i ω)) P :=
    integrable_deriv_comp_of_mem_steinClass hf hW
  have hXf (i : ι) : Integrable (fun ω => X i ω * f (∑ j, X j ω)) P :=
    integrable_mul_comp_of_mem_steinClass hf ((hX i).integrable (by norm_num)) hW
  -- `E f′(W) - E[W f(W)] = ∑ᵢ (E Xᵢ² · E f′(W) - E[Xᵢ f(W)])`, using `∑ E Xᵢ² = 1`
  have hsum : ∫ ω, (deriv f (∑ i, X i ω) - (∑ i, X i ω) * f (∑ i, X i ω)) ∂P =
      ∑ i, ((∫ ω, X i ω ^ 2 ∂P) * (∫ ω, deriv f (∑ j, X j ω) ∂P) -
        ∫ ω, X i ω * f (∑ j, X j ω) ∂P) := by
    simp only [Finset.sum_mul]
    rw [integral_sub hD (integrable_finsetSum _ fun i _ => hXf i),
      integral_finsetSum _ fun i _ => hXf i, Finset.sum_sub_distrib, ← Finset.sum_mul, hvar,
      one_mul]
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  -- leave `Xᵢ` out: `W = Vᵢ + Xᵢ` with `Vᵢ = ∑_{j ≠ i} Xⱼ` independent of `Xᵢ`
  have hWV (ω : Ω) : ∑ j, X j ω = (∑ j ∈ univ.erase i, X j) ω + X i ω := by
    rw [Finset.sum_apply, Finset.sum_erase_add _ _ (mem_univ i)]
  simp only [hWV]
  exact abs_integral_sq_mul_integral_deriv_sub_integral_mul_le hf
    (hindep.indepFun_finsetSum_of_notMem₀ hXm (notMem_erase i univ)).symm (hX i)
    (Finset.aemeasurable_sum _ fun j _ => hXm j) (hX0 i)

/-- **Normal approximation of a sum of independent variables in `W₁`.** Let `X₁, …, Xₙ` be
independent real random variables with `E Xᵢ = 0`, `E|Xᵢ|³ < ∞` and `∑ E Xᵢ² = 1`. Then the
`1`-Wasserstein distance from the law of `∑ Xᵢ` to the standard normal law is at most
`2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³`. The third-moment form of Ross, Theorem 3.2. -/
theorem wassersteinEDist_map_sum_le {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 3 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, X i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * ∑ i, (∫ ω, X i ω ^ 2 ∂P) * (∫ ω, |X i ω| ∂P) +
        ∑ i, ∫ ω, |X i ω| ^ 3 ∂P) := by
  have hW : AEMeasurable (fun ω => ∑ i, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hX i).aestronglyMeasurable.aemeasurable
  exact wassersteinEDist_map_le_of_abs_integral_stein_le hW fun f hf =>
    abs_integral_deriv_sub_mul_le_of_iIndepFun hf hindep hX hX0 hvar

/-- **Normal approximation of a sum of independent variables in `W₁`, third-moment form.** Let
`X₁, …, Xₙ` be independent real random variables with `E Xᵢ = 0`, `E|Xᵢ|³ < ∞` and
`∑ E Xᵢ² = 1`. Then the `1`-Wasserstein distance from the law of `∑ Xᵢ` to the standard normal
law is at most `3 ∑ E|Xᵢ|³`. -/
theorem wassersteinEDist_map_sum_le_three_mul {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 3 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, X i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P) := by
  refine (wassersteinEDist_map_sum_le hindep hX hX0 hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    (hX i).integral_sq_mul_integral_abs_le_integral_abs_pow_three
  linarith

omit [IsProbabilityMeasure P] in
/-- **Normal approximation of a sum of independent variables in `W₁`, fourth-moment form.** Let
`X₁, …, Xₙ` be independent centred random variables with finite fourth moments and
`Var(∑ Xᵢ) = s²`, `s > 0`. Then the law of `s⁻¹ ∑ Xᵢ` is within
`s⁻³ ∑ E|Xᵢ|³ + √(2/π) s⁻² √(∑ E Xᵢ⁴)` of the standard normal law in the `1`-Wasserstein distance.
Ross, Theorem 3.2, where `s = √n`. -/
theorem wassersteinEDist_map_sum_div_le_of_iIndepFun {X : ι → Ω → ℝ} {s : ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, MemLp (X i) 4 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hs : 0 < s) (hvar : Var[fun ω => ∑ i, X i ω; P] = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, X i ω) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / s ^ 3 +
        √(2 / π) * √(∑ i, ∫ ω, X i ω ^ 4 ∂P) / s ^ 2) := by
  have := hind.isProbabilityMeasure
  have hXm (i : ι) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  refine (wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods (N := fun i => {i}) hX hX0
    (hind.isDependencyGraph_singleton hXm).indepFun_compl hs hvar).trans
      (ENNReal.ofReal_le_ofReal ?_)
  -- with `N i = {i}`, `T = ∑ Xᵢ²` and `Var T = ∑ Var(Xᵢ²) ≤ ∑ E Xᵢ⁴`
  have hT : Var[fun ω => ∑ i, X i ω ^ 2; P] ≤ ∑ i, ∫ ω, X i ω ^ 4 ∂P := by
    rw [variance_sum_sq_of_pairwise_indepFun (fun i _ => hX i) fun _ _ _ _ hij =>
      hind.indepFun hij]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (variance_le_expectation_sq ((hXm i).pow_const 2).aestronglyMeasurable).trans_eq ?_
    exact integral_congr_ae (.of_forall fun ω => (pow_mul (X i ω) 2 2).symm)
  have h3 (x : ℝ) : |x| * x ^ 2 = |x| ^ 3 := by
    rw [← sq_abs]
    ring
  simp only [Finset.sum_singleton, ← sq, h3]
  gcongr

end TauCeti.Probability
