/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Norm.Double
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Moment comparison for random sums in Bochner spaces

A comparison of the `q`-moment with the `p`-moment of every finite coefficient sum in `E`
holds with the same constant in `Lˢ(μ; E)` whenever `p ≤ s ≤ q < ∞` and `1 ≤ s`.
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

On a probability space, for all `p` and `1 ≤ s < ∞`, the `p`-moment of a finite sum in
`Lˢ(μ; E)` lies between the `Lˢ(μ)` norms of the pointwise moments at the exponents `min p s` and
`max p s` (`TauCeti.eLpNorm_finsetSum_smul_Lp_mem_Icc`), with no comparison of moments assumed.

The coefficients may have any joint law. The spatial measure is arbitrary, and the fibre
need not be complete. Localizing the finitely many Bochner functions to their common
σ-finite support permits both applications of mixed-norm Minkowski, and of Fubini's theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} [SFinite P] {μ : Measure T} {a : ι → Ω → 𝕜}
  {p s q C : ℝ≥0∞} [Fact (1 ≤ s)]

/-- A moment comparison for finite sums in a normed space passes to its Bochner `Lˢ` space
with the same constant when `p ≤ s ≤ q < ∞`. The coefficients need not be independent,
and the spatial measure need not be σ-finite. -/
theorem eLpNorm_sum_smul_Lp_le_of_forall (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hps : p ≤ s) (hsq : s ≤ q) (hq : q ≠ ∞)
    (h : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, a i ω • x i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • f i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • f i) p P := by
  classical
  -- Replace each coefficient by a strongly measurable version; no `eLpNorm` changes.
  obtain ⟨b, hb, hab⟩ : ∃ b : ι → Ω → 𝕜, (∀ i, StronglyMeasurable (b i)) ∧
      ∀ᵐ ω ∂P, ∀ i, a i ω = b i ω :=
    ⟨fun i ↦ (ha i).mk _, fun i ↦ (ha i).stronglyMeasurable_mk,
      ae_all_iff.mpr fun i ↦ (ha i).ae_eq_mk⟩
  have hf (r : ℝ≥0∞) : eLpNorm (fun ω ↦ ∑ i, a i ω • f i) r P =
      eLpNorm (fun ω ↦ ∑ i, b i ω • f i) r P :=
    eLpNorm_congr_ae (by filter_upwards [hab] with ω hω; simp only [hω])
  have hx (x : ι → E) (r : ℝ≥0∞) : eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r P =
      eLpNorm (fun ω ↦ ∑ i, b i ω • x i) r P :=
    eLpNorm_congr_ae (by filter_upwards [hab] with ω hω; simp only [hω])
  rw [hf, hf]
  have hs : s ≠ ∞ := ne_top_of_le_ne_top hq hsq
  choose A _ hzero hσ using fun i ↦ (Lp.finStronglyMeasurable (f i) hs).exists_set_sigmaFinite
  let B := ⋃ i, A i
  have : SigmaFinite (μ.restrict B) := Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite
  let F : T × Ω → E := fun z ↦ ∑ i, b i z.2 • f i z.1
  have hF : StronglyMeasurable F :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      ((hb i).comp_measurable measurable_snd).smul
        ((Lp.stronglyMeasurable (f i)).comp_measurable measurable_fst)
  have hsupp : Function.support F ⊆ B ×ˢ Set.univ := by
    intro z hz
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hB
    have hi : ∀ i, z.1 ∉ A i := fun i hi ↦ hB (Set.mem_iUnion.mpr ⟨i, hi⟩)
    exact hz (Finset.sum_eq_zero fun i _ ↦ by rw [hzero i _ (hi i), smul_zero])
  have hnorm (ω : Ω) : ‖∑ i, b i ω • f i‖ₑ = eLpNorm (fun t ↦ F (t, ω)) s μ :=
    Lp.eNorm_sum_smul_eq_eLpNorm f Finset.univ (fun i ↦ b i ω)
  have hswap₁ := eLpNorm_eLpNorm_swap_le_of_support_subset (μ := μ) (ν := P) hF hsupp hsq hq
  have hswap₂ := eLpNorm_eLpNorm_swap_le_of_support_subset (μ := P) (ν := μ)
    (hF.comp_measurable measurable_swap)
    (A := Set.univ) (B := B) (fun z hz ↦ ⟨Set.mem_univ _, (hsupp hz).1⟩) hps hs
  have hm := hF.aestronglyMeasurable.eLpNorm_prod_right (μ := μ) (ν := P) (p := p)
  have hn (r : ℝ≥0∞) : eLpNorm (fun ω ↦ ∑ i, b i ω • f i) r P =
      eLpNorm (fun ω ↦ eLpNorm (fun t ↦ F (t, ω)) s μ) r P := by
    rw [← eLpNorm_eNorm _ (by fun_prop)]
    exact eLpNorm_congr_ae (.of_forall hnorm)
  rw [hn q, hn p]
  calc
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ω ↦ F (t, ω)) q P) s μ := hswap₁
    _ ≤ eLpNorm (fun t ↦ C * eLpNorm (fun ω ↦ F (t, ω)) p P) s μ := by
      exact eLpNorm_mono_eNorm
        (hF.aestronglyMeasurable.eLpNorm_prod_right (μ := μ) (ν := P))
        fun t ↦ by simpa only [eNorm_eq_self, hx] using h (fun i ↦ f i t)
    _ = C * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ F (t, ω)) p P) s μ :=
      eLpNorm_const_mul_ennreal hm
    _ ≤ _ := mul_le_mul' le_rfl hswap₂

/-- If scalar `Lˢ(μ)` is nonzero, passage from a normed space to `Lˢ(μ; E)` preserves
exactly the admissible moment comparison constants for every finite coefficient family,
provided `p ≤ s ≤ q < ∞`. -/
theorem eLpNorm_sum_smul_Lp_le_iff [Nontrivial (Lp 𝕜 s μ)]
    (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hps : p ≤ s) (hsq : s ≤ q) (hq : q ≠ ∞) :
    (∀ f : ι → Lp E s μ, eLpNorm (fun ω ↦ ∑ i, a i ω • f i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • f i) p P) ↔
    (∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i, a i ω • x i) q P ≤
      C * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p P) := by
  classical
  refine ⟨?_, fun h f ↦ eLpNorm_sum_smul_Lp_le_of_forall ha hps hsq hq h f⟩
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

end TauCeti

namespace TauCeti

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [Fintype ι]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {P : Measure Ω} [SFinite P] {μ : Measure T} {a : ι → Ω → 𝕜} {s : ℝ≥0∞} [Fact (1 ≤ s)]

/-- **Fubini's theorem for random sums in a Bochner space.** At a common finite exponent `s`,
the `Lˢ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` is the `Lˢ(μ)` norm of the pointwise
`Lˢ(P)` norms of the coefficient sums of the representatives. The coefficients need not be
independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hs : s ≠ ∞) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • f i) s P =
      eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, a i ω • f i t) s P) s μ := by
  -- Localize the representatives to a carrier `B` on which `μ` is σ-finite.
  choose A _ hzero _ using fun i ↦ (Lp.finStronglyMeasurable (f i) hs).exists_set_sigmaFinite
  let B := ⋃ i, A i
  have : SigmaFinite (μ.restrict B) := Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite
  have hB (t : T) (ht : t ∉ B) (i : ι) : f i t = 0 :=
    hzero i t fun hi ↦ ht (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let F : T × Ω → E := fun z ↦ ∑ i, a i z.2 • f i z.1
  have hF : AEStronglyMeasurable F ((μ.restrict B).prod P) :=
    (aestronglyMeasurable_sum_smul_prod a (fun i t ↦ f i t) ha
      (fun i ↦ (Lp.stronglyMeasurable (f i)).aestronglyMeasurable) (ν := μ.restrict B)).prod_swap
  calc eLpNorm (fun ω ↦ ∑ i, a i ω • f i) s P
      = eLpNorm (fun ω ↦ eLpNorm (fun t ↦ F (t, ω)) s (μ.restrict B)) s P := by
        rw [← eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (ha i).smul_const (f i))]
        refine congrArg (eLpNorm · s P) (funext fun ω ↦ ?_)
        rw [Lp.eNorm_sum_smul_eq_eLpNorm]
        exact (eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall fun t ht ↦
          Finset.sum_eq_zero fun i _ ↦ by rw [hB t ht i, smul_zero])).symm
    _ = eLpNorm F s ((μ.restrict B).prod P) := (eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF).symm
    _ = eLpNorm (fun t ↦ eLpNorm (fun ω ↦ F (t, ω)) s P) s (μ.restrict B) :=
        eLpNorm_prod_eq_eLpNorm_eLpNorm hF
    _ = _ := eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall fun t ht ↦ by
        simp only [F, hB t ht, smul_zero, Finset.sum_const_zero, eLpNorm_fun_zero])

end TauCeti

namespace TauCeti

variable {Ω T ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {P : Measure Ω} {μ : Measure T} {p s : ℝ≥0∞}

/-- **Mixed-norm bounds for random sums in a Bochner space.** Over a probability space and for
`1 ≤ s < ∞`, the `Lᵖ(P)` norm of a finite coefficient sum in `Lˢ(μ; E)` lies between the `Lˢ(μ)`
norms of its pointwise random norms at the exponents `min p s` and `max p s`. The coefficients
need not be independent, and the spatial measure need not be σ-finite. -/
theorem eLpNorm_finsetSum_smul_Lp_mem_Icc [IsProbabilityMeasure P] [Fact (1 ≤ s)]
    {a : ι → Ω → 𝕜} (ha : ∀ i, AEStronglyMeasurable (a i) P)
    (hs : s ≠ ∞) (t : Finset ι) (f : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P ∈ Set.Icc
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (min p s) P) s μ)
      (eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) (max p s) P) s μ) := by
  obtain ⟨B, -, hσ, hzero, hsum⟩ :=
    Lp.exists_sigmaFinite_restrict_sum_smul_eq (𝕜 := 𝕜) (fun i : t ↦ f i) hs
  let F : Ω × T → E := fun z ↦ ∑ i ∈ t, a i z.1 • f i z.2
  have hF : AEStronglyMeasurable F (P.prod (μ.restrict B)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).comp_fst.smul (Lp.aestronglyMeasurable (f i)).restrict.comp_snd
  have hspatial (r : ℝ≥0∞) :
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ F (ω, x)) r P) s (μ.restrict B) =
      eLpNorm (fun x ↦ eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i x) r P) s μ := by
    refine eLpNorm_restrict_eq_of_ae_compl_eq_zero ?_
    filter_upwards [hzero] with x hx hxB
    have hF0 (ω : Ω) : F (ω, x) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx hxB ⟨i, hi⟩, smul_zero]
    simp only [hF0, eLpNorm_fun_zero]
  have hrandom : eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • f i) p P =
      eLpNorm (fun ω ↦ eLpNorm (fun x ↦ F (ω, x)) s (μ.restrict B)) p P := by
    rw [← eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (ha i).smul_const (f i))]
    refine congrArg (eLpNorm · p P) (funext fun ω ↦ ?_)
    simpa only [F, Finset.sum_coe_sort t fun i ↦ a i ω • f i,
      fun x ↦ Finset.sum_coe_sort t fun i ↦ a i ω • f i x] using (hsum fun i ↦ a i ω).symm
  rw [hrandom, ← hspatial, ← hspatial]
  exact ⟨(eLpNorm_eLpNorm_swap_le hF (min_le_right p s)).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (min_le_left _ _)),
    (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left p s)).trans
      (eLpNorm_eLpNorm_swap_le hF.prod_swap (le_max_right _ _))⟩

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
