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
import TauCeti.Data.ENNReal.Holder

/-!
# Normal approximation of sums with dependency neighbourhoods

Let `X : ι → Ω → ℝ` be a finite family of centred random variables with finite fourth moments,
and let `N : ι → Finset ι` assign to each index `i` a *dependency neighbourhood* `N i`: the
variable `X i` is independent of the family `(X j)_{j ∉ N i}`. With `σ² = Var(∑ᵢ Xᵢ) > 0` and
`T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`, the law of `σ⁻¹ ∑ᵢ Xᵢ` is within

  `σ⁻³ ∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] + √(2/π) σ⁻² √(Var T)`

of the standard normal law `γ = gaussianReal 0 1` in the `1`-Wasserstein distance. Neither term
needs the neighbourhoods to be symmetric, and `i ∈ N i` is not assumed: when `i ∉ N i` the
variable `X i` is independent of itself, hence almost surely `0`.

The proof is Stein's method. By
`TauCeti.Probability.wassersteinEDist_le_iSup_steinClass` it suffices to bound
`|E[f′(W) - W f(W)]|` for `W = σ⁻¹ ∑ᵢ Xᵢ` and every `f` in the Stein class. Since `X i` is
centred and independent of `Wᵢ = σ⁻¹ ∑_{j ∉ N i} Xⱼ`, the term `E[Xᵢ f(Wᵢ)]` vanishes, and
Taylor's formula around `W` gives `E[W f(W)] = σ⁻² E[T f′(W)] + σ⁻¹ ∑ᵢ E[Rᵢ]` with
`|Rᵢ| ≤ σ⁻² |Xᵢ| (∑_{j ∈ N i} Xⱼ)²`. The same independence gives `E[T] = σ²`, so
`E[f′(W) - W f(W)] = σ⁻² E[f′(W) (E T - T)] - σ⁻¹ ∑ᵢ E[Rᵢ]`, and `|f′| ≤ √(2/π)` with
`E|T - E T| ≤ √(Var T)` bounds the first term.

## Main results

* `TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods`: the bound above.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, the proof of
  Theorem 3.5, the bounds (3.11) and (3.12).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {N : ι → Finset ι}

/-- A sum over `ι` splits into the sums over `s` and over the subtype of its complement, which
indexes the family that each `X i` is independent of. -/
private theorem sum_eq_sum_add_sum_subtype [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) :
    ∑ j, x j = ∑ j ∈ s, x j + ∑ j : {j // j ∉ s}, x j := by
  rw [Finset.sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  exact (Fintype.sum_subtype_add_sum_subtype (· ∈ s) x).symm

/-- If each `X i` is centred, square integrable and independent of the family `(X j)_{j ∉ N i}`,
then `E[∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ] = Var(∑ᵢ Xᵢ)`: the covariances `E[Xᵢ Xⱼ]` with `j ∉ N i` vanish. -/
private theorem integral_sum_mul_sum_eq_variance [IsProbabilityMeasure P]
    (hX : ∀ i, MemLp (X i) 2 P) (hc : ∀ i, P[X i] = 0)
    (hind : ∀ i, IndepFun (X i) (fun ω (j : {j // j ∉ N i}) => X j ω) P) :
    ∫ ω, ∑ i, X i ω * ∑ j ∈ N i, X j ω ∂P = variance (fun ω => ∑ i, X i ω) P := by
  classical
  have hm (i : ι) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  have hS : MemLp (fun ω => ∑ i, X i ω) 2 P := memLp_finsetSum _ fun i _ => hX i
  rw [variance_of_integral_eq_zero hS.aestronglyMeasurable.aemeasurable
    (by rw [integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]; simp [hc])]
  have hint (i : ι) (s : Finset ι) : Integrable (fun ω => X i ω * ∑ j ∈ s, X j ω) P :=
    (hX i).integrable_mul (memLp_finsetSum _ fun j _ => hX j)
  have hint' (i : ι) : Integrable (fun ω => X i ω * ∑ j : {j // j ∉ N i}, X j ω) P :=
    (hX i).integrable_mul (memLp_finsetSum _ fun j _ => hX j)
  have hsq (ω : Ω) : (∑ i, X i ω) ^ 2 =
      ∑ i, (X i ω * ∑ j ∈ N i, X j ω + X i ω * ∑ j : {j // j ∉ N i}, X j ω) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← sum_eq_sum_add_sum_subtype]
  simp_rw [hsq]
  rw [integral_finsetSum _ (f := fun i ω => X i ω * ∑ j ∈ N i, X j ω +
      X i ω * ∑ j : {j // j ∉ N i}, X j ω) fun i _ => (hint i _).add (hint' i),
    integral_finsetSum _ fun i _ => hint i _]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- independence and centring make `E[X i ∑_{j ∉ N i} X j]` vanish
  have h0 := (hind i).integral_fun_comp_mul_comp (f := id) (g := fun u => ∑ j, u j) (hm i)
    (AEMeasurable.of_eval fun j => hm j) aestronglyMeasurable_id (by fun_prop)
  simp only [id, hc i, zero_mul] at h0
  rw [integral_add (hint i _) (hint' i), h0, add_zero]

/-- For `f` in the Stein class, `|E[f′(W) (E Y - Y)]| ≤ √(2/π) √(Var Y)`. -/
private theorem abs_integral_deriv_mul_sub_le [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (hf : f ∈ steinClass) (W : Ω → ℝ) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    |∫ ω, deriv f (W ω) * (P[Y] - Y ω) ∂P| ≤ √(2 / π) * √(variance Y P) := by
  obtain ⟨-, -, hd, -⟩ := mem_steinClass.1 hf
  have hZ : MemLp (fun ω => P[Y] - Y ω) 2 P := (memLp_const _).sub hY
  have hA : Integrable (fun ω => |P[Y] - Y ω|) P := (hZ.integrable one_le_two).abs
  -- `(E |Y - E Y|)² ≤ E (Y - E Y)² = Var Y`, since the variance of `|Y - E Y|` is nonnegative
  have hsq : (∫ ω, |P[Y] - Y ω| ∂P) ^ 2 ≤ variance Y P := by
    have hZa : MemLp (fun ω => |P[Y] - Y ω|) 2 P := hZ.abs
    have h := variance_nonneg (fun ω => |P[Y] - Y ω|) P
    rw [variance_eq_sub hZa] at h
    rw [variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
    simp only [Pi.pow_apply, sq_abs] at h
    simp only [sub_sq_comm (Y _)]
    linarith
  calc |∫ ω, deriv f (W ω) * (P[Y] - Y ω) ∂P|
      ≤ ∫ ω, |deriv f (W ω) * (P[Y] - Y ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, √(2 / π) * |P[Y] - Y ω| ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (hA.const_mul _)
        (.of_forall fun ω => ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)
    _ = √(2 / π) * ∫ ω, |P[Y] - Y ω| ∂P := integral_const_mul _ _
    _ ≤ √(2 / π) * √(variance Y P) := by
      gcongr
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- The Taylor remainder `x (f(s/σ) - f(u/σ) - (d/σ) f′(s/σ))` of a function `f` of the Stein
class, for `s = d + u`, is integrable, and its integral is at most `E[|x| d²] / σ²` in absolute
value. -/
private theorem abs_integral_mul_sub_sub_div_mul_deriv_le {f : ℝ → ℝ}
    (hf : f ∈ steinClass) (σ : ℝ) {x d s u : Ω → ℝ} (hx : MemLp x 2 P) (hd : MemLp d 4 P)
    (hs : AEStronglyMeasurable s P) (hu : AEStronglyMeasurable u P)
    (hsdu : ∀ ω, s ω = d ω + u ω) :
    Integrable (fun ω => x ω * (f (s ω / σ) - f (u ω / σ) - d ω / σ * deriv f (s ω / σ))) P ∧
      |∫ ω, x ω * (f (s ω / σ) - f (u ω / σ) - d ω / σ * deriv f (s ω / σ)) ∂P| ≤
        (∫ ω, |x ω| * d ω ^ 2 ∂P) / σ ^ 2 := by
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  have hfc : Continuous f := hfd.continuous
  have hf'c : Continuous (deriv f) := hL.continuous
  have hB : Integrable (fun ω => |x ω| * d ω ^ 2 / σ ^ 2) P := by
    have h := hx.abs.integrable_mul (hd.mul hd (r := 2))
    simp only [sq]
    exact h.div_const _
  -- Taylor's formula on the Stein class, between `s / σ` and `u / σ = s / σ - d / σ`
  have hpt (ω : Ω) : ‖x ω * (f (s ω / σ) - f (u ω / σ) - d ω / σ * deriv f (s ω / σ))‖ ≤
      |x ω| * d ω ^ 2 / σ ^ 2 := by
    have h := abs_sub_sub_mul_deriv_le_of_mem_steinClass hf (s ω / σ) (u ω / σ)
    rw [hsdu ω, show u ω / σ - (d ω + u ω) / σ = -(d ω / σ) by ring, neg_sq, div_pow] at h
    rw [Real.norm_eq_abs, abs_mul, mul_div_assoc, hsdu ω, ← abs_neg (_ - _)]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h) (abs_nonneg _)
    ring_nf
  have hI : Integrable
      (fun ω => x ω * (f (s ω / σ) - f (u ω / σ) - d ω / σ * deriv f (s ω / σ))) P :=
    hB.mono' (by have := hx.aestronglyMeasurable; have := hd.aestronglyMeasurable; fun_prop)
      (.of_forall hpt)
  refine ⟨hI, ?_⟩
  rw [← integral_div, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hB (.of_forall hpt)

/-- The pointwise identity behind the Stein operator at `w = σ⁻¹ ∑ᵢ xᵢ`: with `t = ∑ᵢ xᵢ dᵢ`,
`dᵢ = ∑_{j ∈ N i} xⱼ` and `wᵢ = σ⁻¹ ∑_{j ∉ N i} xⱼ`, the Stein operator `f′(w) - w f(w)` equals
`σ⁻² f′(w) (σ² - t) - σ⁻¹ ∑ᵢ xᵢ (f(w) - f(wᵢ) - σ⁻¹ dᵢ f′(w)) - σ⁻¹ ∑ᵢ xᵢ f(wᵢ)`. -/
private theorem stein_sum_eq_sub_sub [DecidableEq ι] (f : ℝ → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (N : ι → Finset ι) (x : ι → ℝ) :
    deriv f ((∑ i, x i) / σ) - (∑ i, x i) / σ * f ((∑ i, x i) / σ) =
      deriv f ((∑ i, x i) / σ) * (σ ^ 2 - ∑ i, x i * ∑ j ∈ N i, x j) / σ ^ 2 -
        (∑ i, x i * (f ((∑ j, x j) / σ) - f ((∑ j : {j // j ∉ N i}, x j) / σ) -
          (∑ j ∈ N i, x j) / σ * deriv f ((∑ j, x j) / σ))) / σ -
        (∑ i, x i * f ((∑ j : {j // j ∉ N i}, x j) / σ)) / σ := by
  set s := (∑ j, x j) / σ with hs
  have hsum : ∑ i, x i * (f s - f ((∑ j : {j // j ∉ N i}, x j) / σ) -
        (∑ j ∈ N i, x j) / σ * deriv f s) + ∑ i, x i * f ((∑ j : {j // j ∉ N i}, x j) / σ) =
      (∑ i, x i) * f s - (∑ i, x i * ∑ j ∈ N i, x j) / σ * deriv f s := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sub_sub, ← add_div, hsum, hs]
  field_simp
  ring

/-- Independence and Taylor's formula split the Stein operator at `W = σ⁻¹ ∑ᵢ Xᵢ` into a
derivative term and the Taylor remainders:
`E[f′(W) - W f(W)] = σ⁻² E[f′(W) (σ² - T)] - σ⁻¹ ∑ᵢ E[Xᵢ (f(W) - f(Wᵢ) - (W - Wᵢ) f′(W))]`, with
`Wᵢ = σ⁻¹ ∑_{j ∉ N i} Xⱼ` and `T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`. -/
private theorem integral_stein_sum_eq [DecidableEq ι] [IsProbabilityMeasure P]
    (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0)
    (hind : ∀ i, IndepFun (X i) (fun ω (j : {j // j ∉ N i}) => X j ω) P)
    {σ : ℝ} (hσ : σ ≠ 0) {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    ∫ ω, (deriv f ((∑ i, X i ω) / σ) - (∑ i, X i ω) / σ * f ((∑ i, X i ω) / σ)) ∂P =
      (∫ ω, deriv f ((∑ i, X i ω) / σ) * (σ ^ 2 - ∑ i, X i ω * ∑ j ∈ N i, X j ω) ∂P) / σ ^ 2 -
        (∑ i, ∫ ω, X i ω * (f ((∑ j, X j ω) / σ) - f ((∑ j : {j // j ∉ N i}, X j ω) / σ) -
          (∑ j ∈ N i, X j ω) / σ * deriv f ((∑ j, X j ω) / σ)) ∂P) / σ := by
  obtain ⟨hfd, hf1, hf'1, hL⟩ := mem_steinClass.1 hf
  have hfc : Continuous f := hfd.continuous
  have hf'c : Continuous (deriv f) := hL.continuous
  have hX2 (i : ι) : MemLp (X i) 2 P := (hX i).mono_exponent (by norm_num)
  have hXm (i : ι) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  have hD4 (i : ι) : MemLp (fun ω => ∑ j ∈ N i, X j ω) 4 P := memLp_finsetSum _ fun j _ => hX j
  have hT : MemLp (fun ω => ∑ i, X i ω * ∑ j ∈ N i, X j ω) 2 P :=
    memLp_finsetSum _ fun i _ => (hX i).mul (hD4 i) (r := 2)
  have hIa (i : ι) := (abs_integral_mul_sub_sub_div_mul_deriv_le hf σ (hX2 i) (hD4 i)
    (s := fun ω => ∑ j, X j ω) (u := fun ω => ∑ j : {j // j ∉ N i}, X j ω) (by fun_prop)
    (by fun_prop) fun ω => sum_eq_sum_add_sum_subtype _ _).1
  have hIb (i : ι) : Integrable (fun ω => X i ω * f ((∑ j : {j // j ∉ N i}, X j ω) / σ)) P :=
    ((hX2 i).integrable one_le_two).mul_bdd (by fun_prop) (.of_forall fun ω => hf1 _)
  have hId : Integrable (fun ω => deriv f ((∑ i, X i ω) / σ) *
      (σ ^ 2 - ∑ i, X i ω * ∑ j ∈ N i, X j ω)) P :=
    ((integrable_const _).sub (hT.integrable one_le_two)).bdd_mul (by fun_prop)
      (.of_forall fun ω => hf'1 _)
  -- independence and centring make the terms `E[X i f(σ⁻¹ ∑_{j ∉ N i} X j)]` vanish
  have hb0 (i : ι) : ∫ ω, X i ω * f ((∑ j : {j // j ∉ N i}, X j ω) / σ) ∂P = 0 := by
    have h := (hind i).integral_fun_comp_mul_comp (f := id) (g := fun u => f ((∑ j, u j) / σ))
      (hXm i) (AEMeasurable.of_eval fun j => hXm j) aestronglyMeasurable_id (by fun_prop)
    simpa [hc i] using h
  set A : Ω → ℝ := fun ω => deriv f ((∑ i, X i ω) / σ) *
    (σ ^ 2 - ∑ i, X i ω * ∑ j ∈ N i, X j ω) / σ ^ 2
  set B : Ω → ℝ := fun ω => (∑ i, X i ω * (f ((∑ j, X j ω) / σ) -
    f ((∑ j : {j // j ∉ N i}, X j ω) / σ) - (∑ j ∈ N i, X j ω) / σ *
      deriv f ((∑ j, X j ω) / σ))) / σ
  set C : Ω → ℝ := fun ω => (∑ i, X i ω * f ((∑ j : {j // j ∉ N i}, X j ω) / σ)) / σ
  have hA : Integrable A P := hId.div_const _
  have hB : Integrable B P := (integrable_finsetSum _ fun i _ => hIa i).div_const _
  have hC : Integrable C P := (integrable_finsetSum _ fun i _ => hIb i).div_const _
  have hAB : Integrable (fun ω => A ω - B ω) P := hA.sub hB
  rw [integral_congr_ae (.of_forall fun ω => stein_sum_eq_sub_sub f hσ N fun i => X i ω),
    integral_sub hAB hC, integral_sub hA hB]
  simp only [A, B, C, integral_div, integral_finsetSum _ fun i _ => hIa i,
    integral_finsetSum _ fun i _ => hIb i]
  simp [hb0]

/-- For `f` in the Stein class and `W = σ⁻¹ ∑ᵢ Xᵢ`, the Stein operator `E[f′(W) - W f(W)]` is
bounded by the two terms of the dependency-neighbourhood bound. -/
private theorem abs_integral_stein_sum_le [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 4 P)
    (hc : ∀ i, P[X i] = 0) (hind : ∀ i, IndepFun (X i) (fun ω (j : {j // j ∉ N i}) => X j ω) P)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance (fun ω => ∑ i, X i ω) P = σ ^ 2)
    {f : ℝ → ℝ} (hf : f ∈ steinClass) :
    |∫ ω, (deriv f ((∑ i, X i ω) / σ) - (∑ i, X i ω) / σ * f ((∑ i, X i ω) / σ)) ∂P| ≤
      (∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P) / σ ^ 3 +
        √(2 / π) * √(variance (fun ω => ∑ i, X i ω * ∑ j ∈ N i, X j ω) P) / σ ^ 2 := by
  classical
  have hX2 (i : ι) : MemLp (X i) 2 P := (hX i).mono_exponent (by norm_num)
  have hD4 (i : ι) : MemLp (fun ω => ∑ j ∈ N i, X j ω) 4 P := memLp_finsetSum _ fun j _ => hX j
  have hT : MemLp (fun ω => ∑ i, X i ω * ∑ j ∈ N i, X j ω) 2 P :=
    memLp_finsetSum _ fun i _ => (hX i).mul (hD4 i) (r := 2)
  have hR (i : ι) := (abs_integral_mul_sub_sub_div_mul_deriv_le hf σ (hX2 i) (hD4 i)
    (s := fun ω => ∑ j, X j ω) (u := fun ω => ∑ j : {j // j ∉ N i}, X j ω)
    (memLp_finsetSum _ fun j _ => hX j).aestronglyMeasurable
    (memLp_finsetSum _ fun (j : {j // j ∉ N i}) _ => hX j).aestronglyMeasurable
    fun ω => sum_eq_sum_add_sum_subtype _ _).2
  have hderiv := abs_integral_deriv_mul_sub_le hf (fun ω => (∑ i, X i ω) / σ) hT
  rw [integral_sum_mul_sum_eq_variance hX2 hc hind, hvar] at hderiv
  rw [integral_stein_sum_eq hX hc hind hσ.ne' hf]
  calc _ ≤ |(∫ ω, deriv f ((∑ i, X i ω) / σ) * (σ ^ 2 - ∑ i, X i ω * ∑ j ∈ N i, X j ω) ∂P) /
          σ ^ 2| + |(∑ i, ∫ ω, X i ω * (f ((∑ j, X j ω) / σ) -
            f ((∑ j : {j // j ∉ N i}, X j ω) / σ) -
              (∑ j ∈ N i, X j ω) / σ * deriv f ((∑ j, X j ω) / σ)) ∂P) / σ| := abs_sub _ _
    _ ≤ √(2 / π) * √(variance (fun ω => ∑ i, X i ω * ∑ j ∈ N i, X j ω) P) / σ ^ 2 +
          (∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P) / σ ^ 2 / σ := by
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2), abs_of_pos hσ,
        Finset.sum_div]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hR i)
    _ = _ := by ring

/-- **Normal approximation with dependency neighbourhoods.** Let `X : ι → Ω → ℝ` be a finite
family of centred random variables with finite fourth moments, and let each `X i` be independent
of the family `(X j)_{j ∉ N i}`. If `Var(∑ᵢ Xᵢ) = σ²` with `σ > 0`, then, with
`T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`, the law of `σ⁻¹ ∑ᵢ Xᵢ` is within
`σ⁻³ ∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] + √(2/π) σ⁻² √(Var T)` of the standard normal law in the
`1`-Wasserstein distance. These are the bounds (3.11) and (3.12) in Ross's proof of his
Theorem 3.5. -/
theorem wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods [IsProbabilityMeasure P]
    (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0)
    (hind : ∀ i, IndepFun (X i) (fun ω (j : {j // j ∉ N i}) => X j ω) P)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance (fun ω => ∑ i, X i ω) P = σ ^ 2) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, X i ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P) / σ ^ 3 +
        √(2 / π) * √(variance (fun ω => ∑ i, X i ω * ∑ j ∈ N i, X j ω) P) / σ ^ 2) := by
  have hXm (i : ι) : AEMeasurable (X i) P := (hX i).aestronglyMeasurable.aemeasurable
  have hW : AEMeasurable (fun ω => (∑ i, X i ω) / σ) P := by fun_prop
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf => ?_)
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  have hcont : Continuous fun x => deriv f x - x * f x :=
    hL.continuous.sub (continuous_id.mul hfd.continuous)
  rw [integral_map hW hcont.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_integral_stein_sum_le hX hc hind hσ hvar hf)

end TauCeti.Probability
