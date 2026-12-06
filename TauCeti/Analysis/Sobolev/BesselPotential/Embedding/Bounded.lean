/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# The embedding of `H^{s,p}` into `L^∞` for `s p > n`

Let `E` be a real inner product space of finite dimension `n`, and let `1 < p < ∞` and `s` with
`s p > n`. Then every element `u` of the Bessel-potential space `H^{s,p}(E, F)` is a bounded
function, with

`‖u‖_∞ ≤ C ‖u‖_{H^{s,p}}`:

`u = J^{-s} (J^s u)` with `‖J^s u‖_p = ‖u‖_{H^{s,p}}`, and `J^{-s}` maps `Lᵖ` boundedly into `L^∞`
(`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_of_finrank_lt_mul`).

This is the endpoint of the Sobolev embedding `H^{s,p} ⊆ H^{s - n (1/p - 1/q), q}`
(`TemperedDistribution.MemSobolev.of_add_of_inv_eq`) as `q → ∞`, which the Hardy–Littlewood–Sobolev
inequality behind that embedding does not reach. It is what makes `H^{s,p}` an algebra for
`s p > n`: together with the fractional Leibniz rule
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`) it bounds products.

## Main declarations

* `TauCeti.memLp_besselKernel`: the Bessel kernel `G_δ` of order `0 < δ < n` lies in `L^q` for
  `1 ≤ q < ∞` with `(n - δ) q < n`.
* `TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_of_finrank_lt_mul`: for `δ p > n`
  the Bessel potential `J^{-δ}` maps `Lᵖ` boundedly into `L^∞`.
* `TemperedDistribution.MemSobolev.of_add_of_finrank_lt_mul`: `H^{s + δ, p} ⊆ H^{s, ∞}` for
  `δ p > n`; for `s = 0` the elements of `H^{δ,p}` are `L^∞` functions.
* `SchwartzMap.exists_eLpNorm_top_le`: the quantitative form `‖u‖_∞ ≤ C ‖J^s u‖_p` on Schwartz
  functions.

## The argument

For `0 < δ < n` the kernel is dominated by the Riesz kernel, `G_δ(x) ≤ c ‖x‖ ^ (δ - n)`
(`TauCeti.besselKernel_le_mul_norm_rpow`). Near the origin this power lies in `L^q` exactly when
`(n - δ) q < n`, and away from the origin `G_δ` is bounded, so `G_δ ^ q ≤ c ^ (q - 1) G_δ` is
integrable. With `q` the exponent conjugate to `p`, the condition `(n - δ) q < n` is `δ p > n`, and
Hölder's inequality bounds the convolution `G_δ ⋆ f` everywhere by `‖G_δ‖_q ‖f‖_p`
(`MeasureTheory.eNorm_convolution_le`). An order `δ ≥ n` is first lowered to some `δ'` with
`n / p < δ' < n`, the remaining `J^{-(δ - δ')}` being a contraction of `Lᵖ`
(`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`). In dimension zero every
Bessel potential is the identity and every function is constant.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §3.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., §1.3 (the Sobolev embedding theorem).
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal SchwartzMap Convolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

open Real

/-- **The Bessel kernel lies in `L^q`** for `0 < δ < n`, `1 ≤ q < ∞` and `(n - δ) q < n`, where `n`
is the dimension of `E`: near the origin it is dominated by the Riesz kernel `‖x‖ ^ (δ - n)`,
and away from it it is bounded and integrable. -/
theorem memLp_besselKernel {δ : ℝ} (hδ : 0 < δ) (hδn : δ < finrank ℝ E) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq_top : q ≠ ∞) (hδq : (finrank ℝ E - δ) * q.toReal < finrank ℝ E) :
    MemLp (besselKernel δ : E → ℝ) q volume := by
  have hd : 1 ≤ finrank ℝ E := Nat.cast_pos.1 (hδ.trans hδn)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  set c : ℝ := Gamma ((finrank ℝ E - δ) / 2) / Gamma (δ / 2) * π ^ (δ - finrank ℝ E / 2)
  have hc : 0 ≤ c := by
    have := Gamma_pos_of_pos (by linarith : 0 < (finrank ℝ E - δ) / 2)
    have := Gamma_pos_of_pos (half_pos hδ)
    positivity
  set r := q.toReal
  have hr : 1 ≤ r := by
    simpa using ENNReal.toReal_mono hq_top hq
  have hG := integrable_besselKernel (E := E) hδ
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖besselKernel δ x‖ ^ r) volume :=
    (hG.aestronglyMeasurable.aemeasurable.norm.pow_const r).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hG.aestronglyMeasurable (zero_lt_one.trans_le hq).ne' hq_top,
    ← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E) 1)]
  refine IntegrableOn.union ?_ ?_
  · -- Near the origin, `G_δ ^ r ≤ c ^ r ‖x‖ ^ (-(n - δ) r)`, integrable since `(n - δ) r < n`.
    refine integrableOn_ball_of_norm_le_rpow (C := c ^ r) hd hδq ?_ hmeas
    have hne : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [ae_restrict_of_ae hne] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖besselKernel δ x‖ ^ r ≤ (c * ‖x‖ ^ (δ - finrank ℝ E)) ^ r := by
          refine rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
          rw [Real.norm_of_nonneg (besselKernel_nonneg hδ x)]
          exact besselKernel_le_mul_norm_rpow hδ hδn hx
      _ = c ^ r * ‖x‖ ^ (-((finrank ℝ E - δ) * r)) := by
          rw [mul_rpow hc (by positivity), ← rpow_mul (norm_nonneg _)]
          ring_nf
  · -- Away from the origin `G_δ ≤ c`, so `G_δ ^ r ≤ c ^ (r - 1) G_δ`.
    refine Integrable.mono' (hG.const_mul (c ^ (r - 1))).integrableOn hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have h1 : 1 ≤ ‖x‖ := by simpa using hx
    have hG0 := besselKernel_nonneg hδ x
    have hGc : besselKernel δ x ≤ c :=
      (besselKernel_le_mul_norm_rpow hδ hδn (norm_pos_iff.1 (zero_lt_one.trans_le h1))).trans
        (mul_le_of_le_one_right hc (rpow_le_one_of_one_le_of_nonpos h1 (by linarith)))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hG0]
    calc besselKernel δ x ^ r = besselKernel δ x ^ (r - 1) * besselKernel δ x := by
          rw [← rpow_add_one' hG0 (by linarith), sub_add_cancel]
      _ ≤ c ^ (r - 1) * besselKernel δ x :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hG0 hGc (by linarith)) hG0

end TauCeti

namespace TemperedDistribution

open TauCeti

/-- In dimension zero an `Lᵖ` function is the constant `L^∞` function `u ≡ u 0`, with
`‖u‖_∞ = C ‖u‖_p` for the constant `C = μ(E) ^ (-1 / p)`. -/
private theorem exists_toTemperedDistribution_eq_and_norm_le_of_subsingleton [Subsingleton E]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] :
    ∃ C : ℝ, ∀ f : Lp F p (volume : Measure E), ∃ g : Lp F ∞ (volume : Measure E),
      (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have : CompactSpace E := Finite.compactSpace
  have : IsFiniteMeasure (volume : Measure E) := CompactSpace.isFiniteMeasure
  have hm : 0 < ((volume : Measure E) univ ^ (1 / (p : ℝ≥0∞).toReal)).toReal := ENNReal.toReal_pos
    (ENNReal.rpow_pos (Measure.measure_univ_pos.2 (NeZero.ne volume)) (measure_ne_top _ _)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  refine ⟨((volume : Measure E) univ ^ (1 / (p : ℝ≥0∞).toReal)).toReal⁻¹, fun f ↦ ?_⟩
  have hf : (f : E → F) = fun _ ↦ f 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  have hmem : MemLp (f : E → F) ∞ volume :=
    memLp_top_of_bound (Lp.aestronglyMeasurable f) ‖(f : E → F) 0‖
      (ae_of_all _ fun x ↦ by rw [Subsingleton.elim x 0])
  refine ⟨hmem.toLp _, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2
    hmem.coeFn_toLp.symm, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def, hf, eLpNorm_exponent_top aestronglyMeasurable_const,
    eLpNormEssSup_const _ (NeZero.ne _), eLpNorm_const _ hp0 (NeZero.ne _), ENNReal.toReal_mul,
    toReal_eNorm, mul_comm ‖_‖,
    inv_mul_cancel_left₀ hm.ne']

/-- For `0 < δ < n` and `δ p > n`, the Bessel potential `J^{-δ} f = G_δ ⋆ f` of `f ∈ Lᵖ` is bounded
by `‖G_δ‖_q ‖f‖_p`, with `q = p / (p - 1)` the conjugate exponent, by Hölder's inequality. -/
private theorem exists_besselPotential_neg_eq_and_norm_le_of_lt_finrank {δ : ℝ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) (hδ : 0 < δ) (hδn : δ < finrank ℝ E)
    (hδp : (finrank ℝ E : ℝ) < δ * p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp F p (volume : Measure E), ∃ g : Lp F ∞ (volume : Measure E),
      besselPotential E F (-δ) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  -- The kernel `G_δ` lies in the exponent `q = p / (p - 1)` conjugate to `p`.
  set q : ℝ≥0 := NNReal.conjExponent p
  have hqp : (q : ℝ≥0∞).HolderConjugate p :=
    (NNReal.HolderConjugate.conjExponent hp).coe_ennreal.symm
  have hqr : (q : ℝ≥0∞).toReal = p / (p - 1) := by
    have hq : q = p / (p - 1) := (NNReal.HolderConjugate.conjExponent hp).conjugate_eq
    rw [ENNReal.coe_toReal, hq, NNReal.coe_div, NNReal.coe_sub hp.le, NNReal.coe_one]
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp
  have hK : MemLp (fun y : E ↦ (besselKernel δ y : ℂ)) q volume := by
    refine (memLp_besselKernel hδ hδn hqp.one_le ENNReal.coe_ne_top ?_).ofReal
    rw [hqr, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  set M : ℝ≥0∞ := ‖ContinuousLinearMap.lsmul ℂ ℂ (E := F)‖ₑ * eLpNorm
    (fun y : E ↦ (besselKernel δ y : ℂ)) q volume
  have hM : M ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top hK.eLpNorm_ne_top
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun f ↦ ?_⟩
  have hbound : eLpNorm ((fun y ↦ (besselKernel δ y : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
      (f : E → F)) ∞ volume ≤ M * eLpNorm f p volume := by
    rw [eLpNorm_exponent_top ((integrable_besselKernel hδ).ofReal.aestronglyMeasurable.convolution
      _ (Lp.aestronglyMeasurable f))]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦
      eNorm_convolution_le _ hK.aestronglyMeasurable (Lp.aestronglyMeasurable f) x)
  obtain ⟨g, hg, -, hgn⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    (integrable_besselKernel hδ).ofReal (by fun_prop) (funext (fourier_besselKernel hδ)) f
    (ENNReal.mul_ne_top hM (Lp.eLpNorm_lt_top f).ne) hbound
  refine ⟨g, by rw [besselPotential]; exact hg, ?_⟩
  rwa [ENNReal.toReal_mul, ← Lp.norm_def] at hgn

/-- **The Bessel potential `J^{-δ}` maps `Lᵖ` into `L^∞` for `δ p > n`.** For `1 < p < ∞` and
`δ p > n`, where `n` is the dimension of `E`, there is `C` such that for every `f ∈ Lᵖ` the
tempered distribution `J^{-δ} f` is an `L^∞` function `g` with `‖g‖_∞ ≤ C ‖f‖_p`. -/
theorem exists_besselPotential_neg_eq_and_norm_le_of_finrank_lt_mul {δ : ℝ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) (hδp : (finrank ℝ E : ℝ) < δ * p) :
    ∃ C : ℝ, ∀ f : Lp F p (volume : Measure E), ∃ g : Lp F ∞ (volume : Measure E),
      besselPotential E F (-δ) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero `J^{-δ}` is the identity.
    simpa only [besselPotential_eq_id_of_subsingleton, ContinuousLinearMap.id_apply] using
      exists_toTemperedDistribution_eq_and_norm_le_of_subsingleton (F := F) (p := p)
  -- Lower `δ` to some `δ'` with `n / p < δ' < min δ n`.
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hnp : (finrank ℝ E : ℝ) / p < finrank ℝ E := div_lt_self hn hp₁
  have hnδ : (finrank ℝ E : ℝ) / p < δ := (div_lt_iff₀ (by linarith)).2 hδp
  set δ' := ((finrank ℝ E : ℝ) / p + min δ (finrank ℝ E)) / 2
  have h₁ : (finrank ℝ E : ℝ) / p < δ' := by
    simp only [δ']
    linarith [lt_min hnδ hnp]
  have h₂ : δ' < δ := by
    simp only [δ']
    linarith [min_le_left δ (finrank ℝ E), lt_min hnδ hnp]
  have h₃ : δ' < finrank ℝ E := by
    simp only [δ']
    linarith [min_le_right δ (finrank ℝ E), lt_min hnδ hnp]
  obtain ⟨C, hC0, hC⟩ := exists_besselPotential_neg_eq_and_norm_le_of_lt_finrank (F := F) hp
    ((div_pos hn (by linarith)).trans h₁) h₃ ((div_lt_iff₀ (by linarith)).1 h₁)
  refine ⟨C, fun f ↦ ?_⟩
  -- First apply the contraction `J^{-(δ - δ')}` of `Lᵖ`, then `J^{-δ'}`.
  obtain ⟨h, hh, -, hhf⟩ := exists_besselPotential_neg_eq_and_norm_le_norm (sub_pos.2 h₂) f
  obtain ⟨g, hg, hgh⟩ := hC h
  refine ⟨g, ?_, hgh.trans (mul_le_mul_of_nonneg_left hhf hC0)⟩
  rw [show -δ = -(δ - δ') + -δ' by ring, ← besselPotential_besselPotential_apply, hh, hg]

/-- **The embedding `H^{s + δ, p} ⊆ H^{s, ∞}` for `δ p > n`.** For `1 < p < ∞` and `δ p > n`, where
`n` is the dimension of `E`, every tempered distribution in `H^{s + δ, p}` lies in `H^{s, ∞}`. For
`s = 0` this says that the elements of `H^{δ,p}` are `L^∞` functions. -/
theorem MemSobolev.of_add_of_finrank_lt_mul {δ s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) (hδp : (finrank ℝ E : ℝ) < δ * p) {u : 𝓢'(E, F)}
    (hu : u.MemSobolev (s + δ) p) : u.MemSobolev s ∞ := by
  obtain ⟨f, hf⟩ := hu
  obtain ⟨C, hC⟩ := exists_besselPotential_neg_eq_and_norm_le_of_finrank_lt_mul (F := F) hp hδp
  obtain ⟨g, hg, -⟩ := hC f
  refine ⟨g, ?_⟩
  rw [← hg, ← hf, besselPotential_besselPotential_apply, add_neg_cancel_right]

end TemperedDistribution

namespace SchwartzMap

open TemperedDistribution

/-- **The sup bound `‖u‖_∞ ≤ C ‖J^s u‖_p` on Schwartz functions.** For `1 < p < ∞` and `s p > n`,
where `n` is the dimension of `E`, there is a constant `C` such that every Schwartz function `u`
satisfies `‖u‖_∞ ≤ C ‖J^s u‖_p`, with `J^s` the Fourier multiplier with symbol
`(1 + ‖ξ‖ ^ 2) ^ (s / 2)`. -/
theorem exists_eLpNorm_top_le {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(E, F), eLpNorm u ∞ volume ≤
      C * eLpNorm (fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u) p
        volume := by
  obtain ⟨C, hC⟩ := exists_besselPotential_neg_eq_and_norm_le_of_finrank_lt_mul (F := F) hp hsp
  refine ⟨C.toNNReal, fun u ↦ ?_⟩
  -- `J^{-s}` sends the `Lᵖ` function `J^s u` back to `u`, so `u` is the `L^∞` function `g`.
  obtain ⟨g, hg, hgn⟩ := hC (toBesselPotentialSpaceCLM s p u).toLp
  rw [BesselPotentialSpace.besselPotential_neg_toLp_eq, toDistr_toBesselPotentialSpaceCLM,
    ← Lp.toTemperedDistribution_toLp_eq (p := ∞),
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff] at hg
  rw [← eLpNorm_congr_ae (u.coeFn_toLp ∞ volume), eLpNorm_congr_ae hg]
  calc eLpNorm g ∞ volume = ENNReal.ofReal ‖g‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
    _ ≤ ENNReal.ofReal (C * ‖(toBesselPotentialSpaceCLM s p u).toLp‖) :=
        ENNReal.ofReal_le_ofReal hgn
    _ = _ := by
        rw [ENNReal.ofReal_mul' (norm_nonneg _), BesselPotentialSpace.norm_toLp_eq,
          norm_toBesselPotentialSpaceCLM_eq_eLpNorm, ENNReal.ofReal_toReal
            (((fourierMultiplierCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))) u).memLp
              p volume).eLpNorm_ne_top]
        rfl

end SchwartzMap
