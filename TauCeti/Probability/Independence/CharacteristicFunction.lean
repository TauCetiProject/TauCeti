/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.IdentDistrib
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.AEStronglyMeasurable
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Esseen
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Independence.Basic

/-!
# Characteristic functions and small balls of sums of independent random variables

For independent identically distributed summands, the characteristic function of the normalized sum
`(X 0 + ⋯ + X (n - 1) - b) / a` is `exp (-i (b / a) t) φ(t / a) ^ n`, where `φ` is that of `X 0`
(`ProbabilityTheory.iIndepFun.charFun_map_sum_range_sub_div`). For any independent summands, the
characteristic function of `∑ i ∈ s, c i • X i` is the product of those of the `X i` at `c i • t`
(`ProbabilityTheory.iIndepFun.charFun_map_fun_finsetSum_smul_eq_prod`).

For two independent real random variables `X` and `Y`, the characteristic function of `X * Y` at `t`
is the mean of that of `Y` at `t * X`
(`ProbabilityTheory.IndepFun.charFun_map_fun_mul_eq_integral`).

Conversely, a random vector whose characteristic function over every event of a σ-algebra is a fixed
one multiplied by the probability of the event is independent of the σ-algebra
(`ProbabilityTheory.hasLaw_and_indep_of_setIntegral_cexp_inner_eq`).

## Small balls

The characteristic function of a sum of independent real random variables is the product of
the characteristic functions of the summands. Combined with Esseen's concentration inequality
`MeasureTheory.measureReal_closedBall_le_integral_norm_charFun`, this bounds the probability that
the sum lies within `ε` of any point by `(24 / 23) ^ 2 * ε` times the integral over
`[-ε⁻¹, ε⁻¹]` of the product of the moduli of those characteristic functions. The bound is
stated for a finite set of indices `s`
(`ProbabilityTheory.iIndepFun.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun`)
and for a finite index type
(`ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_le_le_integral_prod_norm_charFun`).

For a weighted sum `∑ i ∈ s, a i * ξ i`, the factors are the characteristic functions of the
`ξ i` evaluated at `a i * t`
(`ProbabilityTheory.iIndepFun.measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun`,
and `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_sub_le_le_integral_prod_norm_charFun`
over a finite index type). The bound is small when the product
`∏ i ∈ s, ‖charFun (P.map (ξ i)) (a i * t)‖` is small for most `t` in `[-ε⁻¹, ε⁻¹]`; for general
summand laws nothing more is claimed. For symmetric signs `ξ i`, each factor is
`|cos (a i * t)|`, which is close to one only when `a i * t` is close to a multiple of `π`, so the
product is small at every `t` for which `t • a` is far from the lattice of multiples of `π` in
Euclidean distance. This is how Rudelson and Vershynin bound small-ball probabilities through the
arithmetic structure of `a`.

## References

* C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966), 210–216.
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), §4.
-/

public section

open MeasureTheory Metric

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The characteristic function at `t` of the product `X * Y` of two independent real random
variables is the mean of the characteristic function of `Y` at `t * X`. -/
theorem IndepFun.charFun_map_fun_mul_eq_integral {X Y : Ω → ℝ} (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (t : ℝ) :
    charFun (P.map fun ω ↦ X ω * Y ω) t = ∫ ω, charFun (P.map Y) (t * X ω) ∂P := by
  by_cases hP : IsFiniteMeasure P
  · have hpair := (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 h
    have hint : Integrable (fun z : ℝ × ℝ ↦ Complex.exp (t * (z.1 * z.2 : ℝ) * Complex.I))
        ((P.map X).prod (P.map Y)) :=
      .of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    calc charFun (P.map fun ω ↦ X ω * Y ω) t
        = ∫ ω, Complex.exp (t * (X ω * Y ω : ℝ) * Complex.I) ∂P := by
          rw [charFun_apply_real, integral_map (hX.fun_mul hY) (by fun_prop)]
      _ = ∫ z, Complex.exp (t * (z.1 * z.2 : ℝ) * Complex.I) ∂(P.map X).prod (P.map Y) := by
          rw [← hpair, integral_map (hX.prodMk hY) (by fun_prop)]
      _ = ∫ x, charFun (P.map Y) (t * x) ∂P.map X := by
          rw [integral_prod _ hint]
          simp only [charFun_apply_real, Complex.ofReal_mul, mul_assoc]
      _ = ∫ ω, charFun (P.map Y) (t * X ω) ∂P :=
          integral_map hX (measurable_charFun.comp (measurable_const_mul t)).aestronglyMeasurable
  · have hmap {Z : Ω → ℝ} (hZ : AEMeasurable Z P) : charFun (P.map Z) = 0 :=
      TauCeti.charFun_of_not_isFiniteMeasure fun _ ↦ hP (Measure.isFiniteMeasure_of_map hZ)
    simp [hmap hY, hmap (hX.fun_mul hY)]

/-- Let `ν` be a measure on a separable real inner product space. A random vector `Y` whose
characteristic function over every event `A` of a σ-algebra `m` is that of `ν` multiplied by the
probability of `A` has law `ν` and is independent of `m`. Here `m` need not consist of measurable
sets, and `Y` is not assumed to be measurable: that it is almost everywhere measurable follows. -/
theorem hasLaw_and_indep_of_setIntegral_cexp_inner_eq {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → E} {ν : Measure E}
    (h : ∀ A, MeasurableSet[m] A → ∀ u : E,
      ∫ ω in A, Complex.exp (inner ℝ (Y ω) u * Complex.I) ∂P = P.real A * charFun ν u) :
    HasLaw Y ν P ∧ Indep (.comap Y inferInstance) m P := by
  have h0 : charFun ν 0 = 1 := by simpa using (h Set.univ .univ 0).symm
  have hν : IsProbabilityMeasure ν := ν.norm_charFun_zero_eq_one_iff.1 (by rw [h0, norm_one])
  -- the characteristic function of `ν` does not vanish near zero, where it has the value one
  have hY : AEMeasurable Y P := by
    refine (aestronglyMeasurable_of_frequently_integral_cexp_inner_ne_zero fun v ↦ ?_).aemeasurable
    have h1 : charFun ν ((0 : ℝ) • v) = 1 := by rw [zero_smul, h0]
    have hc : Continuous fun r : ℝ ↦ charFun ν (r • v) := by fun_prop
    refine ((hc.continuousAt.eventually_ne (h1.trans_ne one_ne_zero)).filter_mono
      nhdsWithin_le_nhds).frequently.mono fun r hr ↦ ?_
    rw [← setIntegral_univ, h _ .univ]
    simpa using hr
  have key (A : Set Ω) (hA : MeasurableSet[m] A) : HasLaw Y (P A • ν) (P.restrict A) := by
    have : IsFiniteMeasure (P A • ν) := ν.smul_finite (measure_ne_top P A)
    refine ⟨hY.restrict, Measure.ext_of_map_inner fun u ↦
      Measure.ext_of_charFun (funext fun r ↦ ?_)⟩
    rw [charFun_map_inner, charFun_map_inner, charFun_apply, integral_map hY.restrict (by fun_prop),
      h A hA, TauCeti.charFun_smul_measure, measureReal_def]
  exact ⟨by simpa using key .univ .univ, indep_comap_of_forall_hasLaw_restrict key⟩

/-- The characteristic function of a linear combination `∑ i ∈ s, c i • X i` of independent random
vectors is the product of the characteristic functions of the `X i`, evaluated at `c i • t`. -/
theorem iIndepFun.charFun_map_fun_finsetSum_smul_eq_prod {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} {s : Finset ι} (hX : iIndepFun (s.restrict X) P)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) P) (c : ι → ℝ) (t : E) :
    charFun (P.map fun ω ↦ ∑ i ∈ s, c i • X i ω) t =
      ∏ i ∈ s, charFun (P.map (X i)) (c i • t) := by
  have hcX : iIndepFun (s.restrict fun i ω ↦ c i • X i ω) P :=
    hX.comp (fun i x ↦ c i • x) fun i ↦ measurable_const_smul (c i)
  rw [hcX.charFun_map_fun_finsetSum_eq_prod fun i hi ↦ (hmeas i hi).fun_const_smul (c i),
    Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi ↦ charFun_map_smul_comp (hmeas i hi) (c i) t

/-- The characteristic function of `(X 0 + ⋯ + X (n - 1) - b) / a`, for independent identically
distributed `X i`, is `exp (-i (b / a) t) φ(t / a) ^ n`, where `φ` is the characteristic function of
`X 0`. For the coordinates of a finite product measure this is
`TauCeti.charFun_map_pi_sum_sub_div`. -/
theorem iIndepFun.charFun_map_sum_range_sub_div {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (a b t : ℝ) :
    charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b) / a) t =
      Complex.exp (-(b / a * t) * Complex.I) * charFun (P.map (X 0)) (t / a) ^ n := by
  have hX (i : ℕ) := (hident i).aemeasurable_fst
  have hS : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P := by fun_prop
  have hmap : P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b) / a) =
      (P.map fun ω ↦ ∑ i ∈ Finset.range n, X i ω).map fun x ↦ (x - b) / a := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS, Function.comp_def]
  rw [hmap, Measure.charFun_map_sub_div, iIndepFun.charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ hX i) (hindep.restrict _)]
  simp [(hident _).map_eq]

/-- The modulus of the characteristic function of `(X 0 + ⋯ + X (n - 1) - b) / a`, for independent
identically distributed `X i`, is `‖φ(t / a)‖ ^ n`, where `φ` is the characteristic function of
`X 0`. -/
theorem iIndepFun.norm_charFun_map_sum_range_sub_div {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (a b t : ℝ) :
    ‖charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b) / a) t‖ =
      ‖charFun (P.map (X 0)) (t / a)‖ ^ n := by
  rw [hindep.charFun_map_sum_range_sub_div hident, norm_mul, norm_pow]
  simp [Complex.norm_exp]

/-- **Esseen's inequality for independent sums.** For a finite set `s` of indices and independent
real random variables `X i`, `i ∈ s`, the probability that `∑ i ∈ s, X i` lies within `ε > 0` of
`v` is at most `(24 / 23) ^ 2 * ε` times the integral over `[-ε⁻¹, ε⁻¹]` of the product of the
moduli of the characteristic functions of the `X i`. -/
theorem iIndepFun.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    {X : ι → Ω → ℝ} {s : Finset ι} (hX : iIndepFun (s.restrict X) P)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) P) (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i ∈ s, X i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i ∈ s, ‖charFun (P.map (X i)) t‖ := by
  have := hX.isProbabilityMeasure
  have hS : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := Finset.aemeasurable_fun_sum _ hmeas
  have hset : {ω | |∑ i ∈ s, X i ω - v| ≤ ε} = (fun ω ↦ ∑ i ∈ s, X i ω) ⁻¹' closedBall v ε := by
    ext ω
    simp [Real.dist_eq]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hS measurableSet_closedBall]
  refine (measureReal_closedBall_le_integral_norm_charFun v hε).trans_eq ?_
  simp [hX.charFun_map_fun_finsetSum_eq_prod hmeas, Finset.prod_apply, norm_prod]

/-- **Esseen's inequality for independent sums** over a finite index type: the probability that
`∑ i, X i` lies within `ε > 0` of `v` is at most `(24 / 23) ^ 2 * ε` times the integral over
`[-ε⁻¹, ε⁻¹]` of the product of the moduli of the characteristic functions of the `X i`. -/
theorem iIndepFun.measureReal_abs_sum_sub_le_le_integral_prod_norm_charFun [Fintype ι]
    {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P) (v : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    P.real {ω | |∑ i, X i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i, ‖charFun (P.map (X i)) t‖ :=
  (hX.restrict _).measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    (fun i _ ↦ hmeas i) v hε

/-- **Esseen's inequality for independent weighted sums.** For a finite set `s` of indices,
independent real random variables `ξ i`, `i ∈ s`, and real weights `a i`, the probability that
`∑ i ∈ s, a i * ξ i` lies within `ε > 0` of `v` is at most `(24 / 23) ^ 2 * ε` times the
integral over `[-ε⁻¹, ε⁻¹]` of `∏ i ∈ s, ‖φ i (a i * t)‖`, where `φ i` is the characteristic
function of `ξ i`. -/
theorem iIndepFun.measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun
    {ξ : ι → Ω → ℝ} {s : Finset ι} (hξ : iIndepFun (s.restrict ξ) P)
    (hmeas : ∀ i ∈ s, AEMeasurable (ξ i) P) (a : ι → ℝ) (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i ∈ s, a i * ξ i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i ∈ s, ‖charFun (P.map (ξ i)) (a i * t)‖ := by
  have hX : iIndepFun (s.restrict fun i ω ↦ a i * ξ i ω) P := by
    simpa [Finset.restrict_def, Function.comp_def] using
      hξ.comp (fun i x ↦ a i * x) fun i ↦ measurable_const_mul (a i)
  refine (hX.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
    (fun i hi ↦ (hmeas i hi).const_mul (a i)) v hε).trans_eq ?_
  refine congrArg ((24 / 23) ^ 2 * ε * ·) (intervalIntegral.integral_congr fun t _ ↦
    Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [charFun_map_mul_comp (hmeas i hi)]

/-- **Esseen's inequality for independent weighted sums** over a finite index type: the
probability that `∑ i, a i * ξ i` lies within `ε > 0` of `v` is at most `(24 / 23) ^ 2 * ε`
times the integral over `[-ε⁻¹, ε⁻¹]` of `∏ i, ‖φ i (a i * t)‖`, where `φ i` is the characteristic
function of `ξ i`. -/
theorem iIndepFun.measureReal_abs_sum_mul_sub_le_le_integral_prod_norm_charFun [Fintype ι]
    {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ P) (hmeas : ∀ i, AEMeasurable (ξ i) P) (a : ι → ℝ)
    (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | |∑ i, a i * ξ i ω - v| ≤ ε} ≤
      (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ∏ i, ‖charFun (P.map (ξ i)) (a i * t)‖ :=
  (hξ.restrict _).measureReal_abs_finsetSum_mul_sub_le_le_integral_prod_norm_charFun
    (fun i _ ↦ hmeas i) a v hε

end ProbabilityTheory
