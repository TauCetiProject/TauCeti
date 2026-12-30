/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Norm.Double
public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.RandomSums.Realization

/-!
# Moment comparison for random sums in Bochner spaces

A comparison of the `q`-moment with the `p`-moment of every finite coefficient sum in `E`
holds with the same constant in `Lˢ(μ; E)` whenever `p ≤ s ≤ q` and `1 ≤ s < ∞`.
Conversely, if scalar `Lˢ(μ)` is nonzero, testing elementary tensors recovers the comparison
in `E`. Thus passage to a Bochner space preserves every admissible multiplier in this range.

At the diagonal exponent `p = s = q` the two mixed norms agree: by Fubini's theorem the
random `Lˢ` norm of a finite sum in `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the pointwise random
`Lˢ` norms (`TauCeti.eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm`). For independent coefficients of
a common law this reads `lawNorm ν s f = ‖t ↦ lawNorm ν s (fun i ↦ f i t)‖_{Lˢ(μ)}`
(`MeasureTheory.Measure.lawNorm_Lp_eq_eLpNorm_lawNorm`), and for arrays with products of row and
column coefficients `doubleNorm ν s f = ‖t ↦ doubleNorm ν s (fun ij ↦ f ij t)‖_{Lˢ(μ)}`
(`MeasureTheory.Measure.doubleNorm_Lp_eq_eLpNorm_doubleNorm`). Since the pointwise random norms of
strongly measurable functions depend measurably on the point, an estimate for the random norms
of the values at almost every point integrates to an estimate in `Lˢ(μ; E)`.
For a random sum of strongly measurable functions, viewed as one function on the product of the
spatial space and the coefficient space, the `Lᵖ` norm is the spatial `Lᵖ` norm of the pointwise
random norms for every exponent `p`
(`MeasureTheory.eLpNorm_sum_smul_prod_eq_eLpNorm_lawNorm`). Conversely, the `Lˢ` norm of a finite
random sum in `Lˢ(μ; E)`, `1 ≤ s < ∞`, is the joint `Lˢ` norm of the sum of any representatives on
that product space (`TauCeti.eLpNorm_sum_smul_Lp_eq_eLpNorm_prod`). For independent coefficients of
a common law `ν` on any probability space, this computes `lawNorm ν s` in `Lˢ(μ; E)`
(`ProbabilityTheory.iIndepFun.lawNorm_Lp_eq_eLpNorm_prod`).

These statements rest on the two halves of mixed-norm Minkowski for one finite sum in
`TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum`. For `p ≤ s`
the `Lˢ(μ)` norm of the pointwise `p`-moments is at most the `p`-moment in `Lˢ(μ; E)`
(`TauCeti.eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp`), and for `s ≤ p` the reverse inequality
holds (`TauCeti.eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm`).

On a probability space, for all `p` and `1 ≤ s < ∞`, the `p`-moment of a finite sum in
`Lˢ(μ; E)` lies between the `Lˢ(μ)` norms of the pointwise moments at the exponents `min p s` and
`max p s` (`TauCeti.eLpNorm_finsetSum_smul_Lp_mem_Icc`), with no comparison of moments assumed.

Moments of random sums in `Lˢ(μ; E)` are lower semicontinuous for almost everywhere convergence in
the spatial variable, for every `1 ≤ s ≤ ∞` and every moment, by Fatou's lemma in the spatial and
then in the coefficient variable (`TauCeti.eLpNorm_sum_smul_Lp_le_liminf_of_ae_tendsto`).

The coefficients may have any joint law. The spatial measure is arbitrary, and the fibre
need not be complete. Localizing the finitely many Bochner functions to their common
σ-finite support permits both applications of mixed-norm Minkowski.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

section NormedRing

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {a : ι → Ω → 𝕜} {p s q C : ℝ≥0∞} [Fact (1 ≤ s)]

variable [Fintype ι] [SFinite P]

/-- **Fubini's theorem for random sums in a Bochner space.** At a common finite exponent `s`,
the `Lˢ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the pointwise
`Lˢ(P)` norms of the coefficient sums of the representatives. The coefficients need not be
independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • f i) s P =
      eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) s P) s μ :=
  (eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm Finset.univ (fun i _ ↦ ha i) le_rfl hs f).antisymm
    (eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp Finset.univ (fun i _ ↦ ha i) le_rfl hs f)

/-- At a common finite exponent `s`, the `Lˢ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is
the joint `Lˢ` norm, in the spatial and the coefficient variables, of the coefficient sum of any
representatives. The coefficients need not be independent, and the spatial measure need not be
σ-finite. -/
theorem eLpNorm_sum_smul_Lp_eq_eLpNorm_prod (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hs : s ≠ ∞) {F : ι → Lp E s μ} {f : ι → T → E} (h : ∀ i, F i =ᵐ[μ] f i) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • F i) s P =
      eLpNorm (fun z : T × Ω ↦ ∑ i, a i z.2 • f i z.1) s (μ.prod P) := by
  rw [eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm ha hs, eLpNorm_prod_eq_eLpNorm_eLpNorm
    (aestronglyMeasurable_finsetSum_snd_smul_fst Finset.univ (fun i _ ↦ ha i) fun i _ ↦
      (Lp.aestronglyMeasurable (F i)).congr (h i))]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with t ht
  simp only [ht]

/-- A moment comparison for finite sums in a normed space passes to its Bochner `Lˢ` space
with the same constant when `p ≤ s ≤ q` and `s < ∞`. The coefficients need not be independent,
and the spatial measure need not be σ-finite. -/
theorem eLpNorm_sum_smul_Lp_le_of_forall (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hps : p ≤ s) (hsq : s ≤ q) (hs : s ≠ ∞)
    (h : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, a i ω • x i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • f i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • f i) p P :=
  calc
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) q P) s μ :=
      eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm Finset.univ (fun i _ ↦ ha i) hsq hs f
    _ ≤ C * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) p P) s μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s
        (aestronglyMeasurable_finsetSum_snd_smul_fst Finset.univ (fun i _ ↦ ha i)
          fun i _ ↦ Lp.aestronglyMeasurable (f i)).eLpNorm_prod_right
        (.of_forall fun t ↦ by simpa only [eNorm_eq_self] using h (fun i ↦ f i t))
    _ ≤ _ := mul_le_mul_right (eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp
      Finset.univ (fun i _ ↦ ha i) hps hs f) C

omit [SFinite P] in
/-- **Fatou's lemma for random sums in a Bochner space.** If finitely many sequences in
`Lˢ(μ; E)`, `1 ≤ s ≤ ∞`, converge almost everywhere on the spatial space, then every moment `p` of
the coefficient sum of the limits is at most the lower limit of the moments along the sequence. The
exponents `p` and `s` are unrelated, the coefficients need not be independent, and no convergence in
norm is assumed. -/
theorem eLpNorm_sum_smul_Lp_le_liminf_of_ae_tendsto (ha : ∀ i, AEStronglyMeasurable (a i) P)
    {f : ℕ → ι → Lp E s μ} {g : ι → Lp E s μ}
    (h : ∀ i, ∀ᵐ t ∂μ, Tendsto (fun n ↦ f n i t) atTop (𝓝 (g i t))) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • g i) p P ≤
      liminf (fun n ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f n i) p P) atTop := by
  have hm (F : ι → Lp E s μ) : AEStronglyMeasurable (fun ω ↦ ∑ i, a i ω • F i) P := by fun_prop
  -- Fatou's lemma in the spatial variable, for fixed coefficients.
  have hle (ω : Ω) : ‖∑ i, a i ω • g i‖ₑ ≤ liminf (fun n ↦ ‖∑ i, a i ω • f n i‖ₑ) atTop := by
    have hs (F : ι → Lp E s μ) : AEStronglyMeasurable (fun t ↦ ∑ i, a i ω • F i t) μ := by fun_prop
    simp only [Lp.eNorm_sum_smul_eq_eLpNorm]
    refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hs (f n)) _ (hs g) ?_
    filter_upwards [ae_all_iff.2 h] with t ht
    exact tendsto_finsetSum _ fun i _ ↦ (ht i).const_smul (a i ω)
  -- Fatou's lemma in the coefficient variable.
  simp_rw [← eLpNorm_eNorm _ (hm _)]
  exact eLpNorm_le_liminf_of_ae_le_liminf (fun n ↦ (hm (f n)).eNorm) (hm g).eNorm (.of_forall hle)

end NormedRing

section NontriviallyNormedField

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} [SFinite P] {μ : Measure T} {a : ι → Ω → 𝕜}
  {p s q C : ℝ≥0∞} [Fact (1 ≤ s)]

/-- If scalar `Lˢ(μ)` is nonzero, passage from a normed space to `Lˢ(μ; E)` preserves
exactly the admissible moment comparison constants for every finite coefficient family,
provided `p ≤ s ≤ q` and `s < ∞`. -/
theorem eLpNorm_sum_smul_Lp_le_iff [Nontrivial (Lp 𝕜 s μ)]
    (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hps : p ≤ s) (hsq : s ≤ q) (hs : s ≠ ∞) :
    (∀ f : ι → Lp E s μ, eLpNorm (fun ω ↦ ∑ i, a i ω • f i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • f i) p P) ↔
    (∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, a i ω • x i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P) := by
  classical
  refine ⟨?_, fun h f ↦ eLpNorm_sum_smul_Lp_le_of_forall ha hps hsq hs h f⟩
  intro h x
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Lp 𝕜 s μ)
  let f : ι → Lp E s μ := fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp φ
  have hnorm (ω : Ω) : ‖∑ i, a i ω • f i‖ₑ = ‖φ‖ₑ * ‖∑ i, a i ω • x i‖ₑ := by
    rw [Lp.eNorm_sum_smul_eq_eLpNorm]
    have heq : (fun t ↦ ∑ i, a i ω • f i t) =ᵐ[μ]
        fun t ↦ φ t • ∑ i, a i ω • x i := by
      filter_upwards [Filter.eventually_all.mpr fun i ↦
        (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).coeFn_compLp φ] with t ht
      simp only [f, ht, ContinuousLinearMap.toSpanSingleton_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [eLpNorm_congr_ae heq, (Lp.aestronglyMeasurable φ).eLpNorm_smul_const,
      ← Lp.eNorm_def]
  have hn (r : ℝ≥0∞) :
      eLpNorm (fun ω ↦ ∑ i, a i ω • f i) r P =
        ‖φ‖ₑ * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r P := by
    rw [← eLpNorm_eNorm _ (by fun_prop)]
    simp_rw [hnorm]
    rw [eLpNorm_const_mul_ennreal (by fun_prop), eLpNorm_eNorm _ (by fun_prop)]
  have hh := h f
  rw [hn p, hn q, mul_left_comm C] at hh
  exact (ENNReal.mul_le_mul_iff_right (eNorm_ne_zero.mpr hφ) eNorm_ne_top).mp hh

end NontriviallyNormedField

end TauCeti

/-- **Random sums of functions on the product space.** The `Lᵖ` norm of `(t, z) ↦ ∑ i, z i • f i t`
over the product of the spatial and the coefficient space is the spatial `Lᵖ` norm of the random
norm of the tuple of values. The exponent and spatial measure are arbitrary. The coefficient law
may be any σ-finite measure for which the identity map is almost everywhere strongly measurable. -/
theorem MeasureTheory.eLpNorm_sum_smul_prod_eq_eLpNorm_lawNorm {𝕜 E T ι : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace T]
    [Fintype ι] {μ : Measure T} {ν : Measure 𝕜} [SigmaFinite ν] {p : ℝ≥0∞}
    (hν : AEStronglyMeasurable id ν) {f : ι → T → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun z : T × (ι → 𝕜) ↦ ∑ i, z.2 i • f i z.1) p
        (μ.prod (Measure.pi fun _ : ι ↦ ν)) =
      eLpNorm (fun t ↦ ν.lawNorm p (fun i ↦ f i t)) p μ := by
  have hz (i : ι) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ ν) i)
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (TauCeti.aestronglyMeasurable_finsetSum_snd_smul_fst _ (fun i _ ↦ hz i) fun i _ ↦ hf i)]
  simp only [Measure.lawNorm_def]

namespace MeasureTheory.Measure

variable {T ι 𝕜 E : Type*} [MeasurableSpace T] [Fintype ι]
  [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} {μ : Measure T} {s : ℝ≥0∞}

/-- **Fubini's theorem for random norms in a Bochner space.** At a common finite exponent `s`,
the random norm of finitely many elements of `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the random norms
of their values. The spatial measure need not be σ-finite. -/
theorem lawNorm_Lp_eq_eLpNorm_lawNorm [SigmaFinite ν] [Fact (1 ≤ s)] (hs : s ≠ ∞)
    (f : ι → Lp E s μ) :
    lawNorm ν s f = eLpNorm (fun t ↦ lawNorm ν s fun i ↦ f i t) s μ := by
  simp only [lawNorm_def]
  exact TauCeti.eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hs f

/-- For independent coefficients `aᵢ` of common law `ν` on a probability space `(Ω, P)` and
`1 ≤ s < ∞`, the random norm of order `s` of finitely many elements of `Lˢ(μ; E)` is the joint `Lˢ`
norm of `(t, ω) ↦ ∑ i, aᵢ(ω) • fᵢ(t)`, for any representatives `fᵢ`. The spatial measure need not be
σ-finite. -/
theorem _root_.ProbabilityTheory.iIndepFun.lawNorm_Lp_eq_eLpNorm_prod {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {a : ι → Ω → 𝕜} (hi : ProbabilityTheory.iIndepFun a P)
    (ha : ∀ i, ProbabilityTheory.HasLaw (a i) ν P) [Fact (1 ≤ s)] (hs : s ≠ ∞)
    {F : ι → Lp E s μ} {f : ι → T → E} (h : ∀ i, F i =ᵐ[μ] f i) :
    lawNorm ν s F = eLpNorm (fun z : T × Ω ↦ ∑ i, a i z.2 • f i z.1) s (μ.prod P) := by
  have := hi.isProbabilityMeasure
  rw [← hi.eLpNorm_sum_smul_eq_lawNorm ha, TauCeti.eLpNorm_sum_smul_Lp_eq_eLpNorm_prod
    (fun i ↦ (ha i).aemeasurable.aestronglyMeasurable) hs h]

/-- **Fubini's theorem for double random norms in a Bochner space.** At a common finite exponent
`s`, the double random norm of an array of elements of `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the
double random norms of their values. The spatial measure need not be σ-finite. -/
theorem doubleNorm_Lp_eq_eLpNorm_doubleNorm [SigmaFinite ν] [Fact (1 ≤ s)] (hs : s ≠ ∞)
    {κ : Type*} [Fintype κ] (f : ι × κ → Lp E s μ) :
    doubleNorm ν s f = eLpNorm (fun t ↦ doubleNorm ν s fun ij ↦ f ij t) s μ := by
  simp only [doubleNorm_def, ← Fintype.sum_prod_type', Prod.mk.eta]
  exact TauCeti.eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm (fun ij ↦
    (((measurable_pi_apply ij.1).comp measurable_fst).stronglyMeasurable.mul
      ((measurable_pi_apply ij.2).comp measurable_snd).stronglyMeasurable).aestronglyMeasurable)
    hs f

end MeasureTheory.Measure
