/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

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

These statements rest on the two halves of mixed-norm Minkowski for one finite sum. For `p ≤ s`
the `Lˢ(μ)` norm of the pointwise `p`-moments is at most the `p`-moment in `Lˢ(μ; E)`
(`TauCeti.eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp`), and for `s ≤ p` the reverse inequality
holds (`TauCeti.eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm`).

On a probability space, for all `p` and `1 ≤ s < ∞`, the `p`-moment of a finite sum in
`Lˢ(μ; E)` lies between the `Lˢ(μ)` norms of the pointwise moments at the exponents `min p s` and
`max p s` (`TauCeti.eLpNorm_finsetSum_smul_Lp_mem_Icc`), with no comparison of moments assumed.

The coefficients may have any joint law. The spatial measure is arbitrary, and the fibre
need not be complete. Localizing the finitely many Bochner functions to their common
σ-finite support permits both applications of mixed-norm Minkowski.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section NormedRing

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {a : ι → Ω → 𝕜} {p s q C : ℝ≥0∞} [Fact (1 ≤ s)]

/-- Finitely many functions in `Lˢ(μ; E)` with `s < ∞` have a common carrier on which `μ` is
σ-finite, and restricting `μ` to it changes neither of the two mixed norms of their random sum. -/
private theorem exists_sigmaFinite_restrict_mixedNorms_eq
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (hs : s ≠ ∞) (t : Finset ι) (f : ι → Lp E s μ) :
    ∃ B, SigmaFinite (μ.restrict B) ∧
      (∀ r, eLpNorm (fun ω ↦ eLpNorm (fun x ↦ ∑ i ∈ t, a i ω • f i x) s (μ.restrict B)) r P =
        eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) r P) ∧
      ∀ r, eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) r P) s (μ.restrict B) =
        eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) r P) s μ := by
  obtain ⟨B, -, hσ, hzero, hsum⟩ :=
    Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) (fun i : t ↦ f i) hs
  refine ⟨B, hσ, fun r ↦ ?_, fun r ↦ eLpNorm_restrict_eq_of_ae_compl_eq_zero ?_⟩
  · rw [← eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).smul_const (f i))]
    refine congrArg (eLpNorm · r P) (funext fun ω ↦ ?_)
    simpa only [Finset.sum_coe_sort t fun i ↦ a i ω • f i,
      fun x ↦ Finset.sum_coe_sort t fun i ↦ a i ω • f i x] using hsum fun i ↦ a i ω
  · filter_upwards [hzero] with x hx hxB
    have h0 (ω : Ω) : ∑ i ∈ t, a i ω • f i x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx hxB ⟨i, hi⟩, smul_zero]
    simp only [h0, eLpNorm_fun_zero]

omit [Fact (1 ≤ s)] in
private theorem aestronglyMeasurable_finsetSum_smul_Lp {ν : Measure T}
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (t : Finset ι) (f : ι → Lp E s μ) :
    AEStronglyMeasurable (fun z : T × Ω ↦ ∑ i ∈ t, a i z.2 • f i z.1) (ν.prod P) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ha i).comp_snd.smul (Lp.stronglyMeasurable (f i)).aestronglyMeasurable.comp_fst

/-- **Minkowski's inequality for random sums in a Bochner space**, for `p ≤ s < ∞`: the `Lˢ(μ)`
norm of the pointwise `Lᵖ(P)` norms of a finite coefficient sum is at most its `Lᵖ(P)` norm in
`Lˢ(μ; E)`. The coefficients need not be independent, and the spatial measure need not be
σ-finite. -/
theorem eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp [SFinite P]
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (hps : p ≤ s) (hs : s ≠ ∞)
    (t : Finset ι) (f : ι → Lp E s μ) :
    eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P := by
  obtain ⟨B, _, hrandom, hspatial⟩ := exists_sigmaFinite_restrict_mixedNorms_eq ha hs t f
  rw [← hrandom, ← hspatial]
  exact eLpNorm_eLpNorm_swap_le (aestronglyMeasurable_finsetSum_smul_Lp ha t f).prod_swap hps

/-- **Minkowski's inequality for random sums in a Bochner space**, for `s ≤ p` and `s < ∞`: the
`Lᵖ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is at most the `Lˢ(μ)` norm of its
pointwise `Lᵖ(P)` norms. The coefficients need not be independent, the spatial measure need not
be σ-finite, and `p` may be infinite. -/
theorem eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm [SFinite P]
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (hsp : s ≤ p) (hs : s ≠ ∞)
    (t : Finset ι) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P ≤
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) p P) s μ := by
  obtain ⟨B, _, hrandom, hspatial⟩ := exists_sigmaFinite_restrict_mixedNorms_eq ha hs t f
  rw [← hrandom, ← hspatial]
  exact eLpNorm_eLpNorm_swap_le (aestronglyMeasurable_finsetSum_smul_Lp ha t f) hsp

/-- **Mixed-norm bounds for random sums in a Bochner space.** Over a probability space and for
`1 ≤ s < ∞`, the `Lᵖ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` lies between the `Lˢ(μ)`
norms of its pointwise random norms at the exponents `min p s` and `max p s`. The coefficients
need not be independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_finsetSum_smul_Lp_mem_Icc [IsProbabilityMeasure P]
    (ha : ∀ i, AEStronglyMeasurable (a i) P) (hs : s ≠ ∞) (t : Finset ι) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P ∈ Set.Icc
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (min p s) P) s μ)
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (max p s) P) s μ) :=
  ⟨(eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp ha (min_le_right p s) hs t f).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (min_le_left _ _)),
    (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left p s)).trans
      (eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm ha (le_max_right _ _) hs t f)⟩

variable [Fintype ι] [SFinite P]

/-- **Fubini's theorem for random sums in a Bochner space.** At a common finite exponent `s`,
the `Lˢ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the pointwise
`Lˢ(P)` norms of the coefficient sums of the representatives. The coefficients need not be
independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • f i) s P =
      eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) s P) s μ :=
  (eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm ha le_rfl hs _ f).antisymm
    (eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp ha le_rfl hs _ f)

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
      eLpNorm_finsetSum_smul_Lp_le_eLpNorm_eLpNorm ha hsq hs _ f
    _ ≤ C * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) p P) s μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s
        (aestronglyMeasurable_finsetSum_smul_Lp ha _ f).eLpNorm_prod_right
        (.of_forall fun t ↦ by simpa only [eNorm_eq_self] using h (fun i ↦ f i t))
    _ ≤ _ := mul_le_mul_right (eLpNorm_eLpNorm_finsetSum_smul_le_eLpNorm_Lp ha hps hs _ f) C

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
