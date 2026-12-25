/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Convex.Minimax
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Strassen's dilation theorem

A Markov kernel `D : Kernel E E` on a real Banach space `E` is a *dilation* of a measure `σ` if
its laws `D s` have barycentre `s` for `σ`-almost every `s`, that is, `∫ y, y ∂D s = s`. By
Jensen's inequality (`TauCeti.integral_le_integral_comp_of_integral_id_eq`), pushing `σ` forward
along a dilation increases the expectation of every continuous convex function `ψ`, giving
`∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂(D ∘ₘ σ)`.

Strassen's dilation theorem (`TauCeti.exists_dilation_of_convexOrder`) is the converse for Borel
probability measures `σ` and `τ` carried by a compact set `K ⊆ E`: if
`∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` for every continuous convex `ψ : E → ℝ`, then there exists a Markov
kernel `D : Kernel E E` with `τ = D ∘ₘ σ`, every law `D s` carried by `K`, and
`∫ y, y ∂D s = s` for `σ`-almost every `s`. Together the two directions give the equivalence
`TauCeti.forall_integral_le_iff_exists_dilation`.

The proof reduces to a coupling `π` on the compact metrizable product `K × K` whose marginals are
the restrictions of `σ` and `τ` to `K` and which satisfies
`∫ (x, y), φ x + ψ y + h x (y - x) ∂π = ∫ φ ∂σ + ∫ ψ ∂τ` for all bounded continuous
`v = (φ, ψ, h) : K →ᵇ ℝ × ℝ × StrongDual ℝ E`. Identifying probability measures on `K × K` with
their continuous affine image in `(K × K →ᵇ ℝ) → ℝ` equipped with the product topology (pointwise
convergence on bounded continuous functions), Kneser's minimax theorem
(`TauCeti.Kneser.exists_iSup₂_eq_iSup₂_iInf₂`) reduces the existence of `π` to showing that for
each test triple `v = (φ, ψ, h)` with minimum `c` on `K × K`, `c ≤ ∫ φ ∂σ + ∫ ψ ∂τ`. The convex
envelope `z ↦ ⨆ x : K, (c - φ x - h x (z - x))` is globally convex and Lipschitz continuous on
`E`, lies above `c - φ` on `K` and below `ψ` on `K`, so the convex-order hypothesis yields the
inequality directly. Disintegrating `π` on the standard Borel space `K × K` produces a Markov
kernel `D_K : Kernel K K` whose barycentre identity follows from
`MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero` and Hahn–Banach, and
extending `D_K` to `E` gives `D`.

## Main results

* `TauCeti.integral_le_integral_comp_of_integral_id_eq`: Jensen's inequality for a dilation
  kernel.
* `TauCeti.exists_dilation_of_convexOrder`: Strassen's dilation theorem for probability measures
  carried by a compact subset of a real Banach space.
* `TauCeti.forall_integral_le_iff_exists_dilation`: the equivalence between the convex order and
  existence of a dilation on a compact set.

## References

* V. Strassen, "The existence of probability measures with given marginals", *Annals of
  Mathematical Statistics* 36 (1965), 423–439, Theorem 8.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 7.A.1, p. 324.
* H. Strasser, *Mathematical Theory of Statistics*, de Gruyter, 1985, Theorem 25.4, pp. 110–111.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

section Jensen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Jensen's inequality for a dilation.** Let `D : Kernel E E` be a Markov kernel such that
`id` is `D x`-integrable with barycentre `∫ y, y ∂D x = x` for `σ`-almost every `x`. If
`ψ : E → ℝ` is convex and continuous on a closed set `s` carrying `D ∘ₘ σ`, and `ψ` is integrable
under both `σ` and `D ∘ₘ σ`, then `∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂(D ∘ₘ σ)`. -/
theorem integral_le_integral_comp_of_integral_id_eq {σ : Measure E}
    {D : Kernel E E} [IsMarkovKernel D] {s : Set E} (hsc : IsClosed s)
    (hDs : ∀ᵐ y ∂(D ∘ₘ σ), y ∈ s) (hid : ∀ᵐ x ∂σ, Integrable id (D x))
    (hbary : ∀ᵐ x ∂σ, ∫ y, y ∂D x = x) {ψ : E → ℝ} (hψ : ConvexOn ℝ s ψ)
    (hψc : ContinuousOn ψ s) (hψσ : Integrable ψ σ) (hψτ : Integrable ψ (D ∘ₘ σ)) :
    ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂(D ∘ₘ σ) := by
  have hae_s : ∀ᵐ x ∂σ, ∀ᵐ y ∂D x, y ∈ s := by
    have hzero : ∫⁻ x, D x sᶜ ∂σ = 0 := by
      rw [← Measure.bind_apply hsc.measurableSet.compl D.aemeasurable]
      exact ae_iff.1 hDs
    filter_upwards [(lintegral_eq_zero_iff (D.measurable_coe hsc.measurableSet.compl)).1 hzero]
      with x hx
    exact ae_iff.2 hx
  have hae_int : ∀ᵐ x ∂σ, Integrable ψ (D x) := Measure.ae_integrable_of_integrable_comp hψτ
  have hcomp_eq : ∫ y, ψ y ∂(D ∘ₘ σ) = ∫ x, ∫ y, ψ y ∂D x ∂σ := by
    rw [Measure.comp_eq_comp_const_apply] at hψτ ⊢
    simpa only [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hψτ
  have hint_outer : Integrable (fun x ↦ ∫ y, ψ y ∂D x) σ := by
    rw [Measure.comp_eq_comp_const_apply] at hψτ
    simpa only [Kernel.const_apply] using hψτ.integral_comp
  rw [hcomp_eq]
  refine integral_mono_ae hψσ hint_outer ?_
  filter_upwards [hae_s, hid, hbary, hae_int] with x hxs hidx hbx hψx
  simpa only [hbx, Function.comp_id] using hψ.map_integral_le hψc hsc hxs hidx hψx

end Jensen

section Strassen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- The map sending a probability measure on `X` to its integration functional `(X →ᵇ ℝ) → ℝ`,
equipped with the product topology of pointwise convergence. -/
private def probToIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (π : ProbabilityMeasure X) (f : X →ᵇ ℝ) : ℝ :=
  ∫ x, f x ∂(π : Measure X)

private lemma convex_range_probToIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    Convex ℝ (range (probToIntegral (X := X))) := by
  rintro _ ⟨π₁, rfl⟩ _ ⟨π₂, rfl⟩ a b ha hb hab
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨ProbabilityMeasure.convexComb hab' π₁ π₂, funext fun f ↦ ?_⟩
  simp only [probToIntegral, ProbabilityMeasure.toMeasure_convexComb, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- The map assembling a bounded continuous test triple `v : K →ᵇ ℝ × ℝ × StrongDual ℝ E` on
compact `K` into the bounded continuous function `(x, y) ↦ (v x).1 + (v y).2.1 + (v x).2.2 (y - x)`
on `K × K`. -/
private def dilationTest {K : Set E} [CompactSpace K]
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) : K × K →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ (v p.1).1 + (v p.2).2.1 + (v p.1).2.2 ((p.2 : E) - (p.1 : E)),
      (((continuous_fst.comp v.continuous).comp continuous_fst).add
        (((continuous_fst.comp continuous_snd).comp v.continuous).comp continuous_snd)).add
        ((((continuous_snd.comp continuous_snd).comp v.continuous).comp continuous_fst).clm_apply
          ((continuous_subtypeVal.comp continuous_snd).sub
            (continuous_subtypeVal.comp continuous_fst)))⟩

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilationTest_apply {K : Set E} [CompactSpace K]
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (p : K × K) :
    dilationTest v p = (v p.1).1 + (v p.2).2.1 + (v p.1).2.2 ((p.2 : E) - (p.1 : E)) := rfl

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilationTest_add {K : Set E} [CompactSpace K]
    (u v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) :
    dilationTest (u + v) = dilationTest u + dilationTest v := by
  ext p
  simp only [dilationTest_apply, add_apply, Prod.fst_add, Prod.snd_add]
  ring

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilationTest_smul {K : Set E} [CompactSpace K] (c : ℝ)
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) :
    dilationTest (c • v) = c • dilationTest v := by
  ext p
  simp only [dilationTest_apply, smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilationTest_neg {K : Set E} [CompactSpace K]
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) :
    dilationTest (-v) = -dilationTest v := by
  ext p
  simp only [dilationTest_apply, neg_apply, Prod.fst_neg, Prod.snd_neg]
  ring

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The family `x ↦ c - (v x).1 - (v x).2.2 (z - x)` over compact `K` is bounded above at every
`z : E`. -/
private lemma bddAbove_dilationEnvelope {K : Set E} [CompactSpace K]
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (c : ℝ) (z : E) :
    BddAbove (range fun x : K ↦ c - (v x).1 - (v x).2.2 (z - (x : E))) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨|c| + ‖v‖ + ‖v‖ * (‖z‖ + max R 0), forall_mem_range.2 fun x ↦ ?_⟩
  have hnorm : ‖(x : E)‖ ≤ max R 0 :=
    (by simpa using hR x.property : ‖(x : E)‖ ≤ R).trans (le_max_left R 0)
  have h1 : -(v x).1 ≤ ‖v‖ :=
    (neg_le_abs _).trans ((norm_fst_le (v x)).trans (v.norm_coe_le_norm x))
  have hv2 : ‖(v x).2.2‖ ≤ ‖v‖ :=
    ((norm_snd_le (v x).2).trans (norm_snd_le (v x))).trans (v.norm_coe_le_norm x)
  have h2 : -(v x).2.2 (z - (x : E)) ≤ ‖v‖ * (‖z‖ + max R 0) :=
    calc -(v x).2.2 (z - (x : E)) ≤ ‖(v x).2.2 (z - (x : E))‖ := neg_le_abs _
      _ ≤ ‖(v x).2.2‖ * ‖z - (x : E)‖ := (v x).2.2.le_opNorm _
      _ ≤ ‖v‖ * (‖z‖ + max R 0) :=
          mul_le_mul hv2 ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (norm_nonneg v)
  linarith [le_abs_self c]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The convex Lipschitz envelope `z ↦ ⨆ x : K, (c - (v x).1 - (v x).2.2 (z - x))` associated to
a test triple `v` and constant `c`. -/
private lemma exists_convex_continuous_envelope {K : Set E} [CompactSpace K] [Nonempty K]
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (c : ℝ)
    (hc : ∀ x y : K, c ≤ (v x).1 + (v y).2.1 + (v x).2.2 ((y : E) - (x : E))) :
    ∃ env : E → ℝ, ConvexOn ℝ Set.univ env ∧ Continuous env ∧
      (∀ x : K, c - (v x).1 ≤ env x) ∧ (∀ y : K, env y ≤ (v y).2.1) := by
  have hbdd := bddAbove_dilationEnvelope v c
  refine ⟨fun z ↦ ⨆ x : K, (c - (v x).1 - (v x).2.2 (z - (x : E))), ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ciSup_le fun x ↦ ?_⟩
    have hsub : (a • z₁ + b • z₂) - (x : E) = a • (z₁ - (x : E)) + b • (z₂ - (x : E)) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have hlin : c - (v x).1 - (v x).2.2 ((a • z₁ + b • z₂) - (x : E)) =
        a * (c - (v x).1 - (v x).2.2 (z₁ - (x : E))) +
          b * (c - (v x).1 - (v x).2.2 (z₂ - (x : E))) := by
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc c - (v x).1 - (a * (v x).2.2 (z₁ - x) + b * (v x).2.2 (z₂ - x))
          = (a + b) * (c - (v x).1) - (a * (v x).2.2 (z₁ - x) + b * (v x).2.2 (z₂ - x)) := by
            rw [hab, one_mul]
        _ = _ := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₁) x) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₂) x) hb)
  · refine (LipschitzWith.of_le_add_mul ‖v‖₊ fun z₁ z₂ ↦ ciSup_le fun x ↦ ?_).continuous
    have hsub : (v x).2.2 (z₂ - (x : E)) - (v x).2.2 (z₁ - (x : E)) = (v x).2.2 (z₂ - z₁) := by
      rw [← map_sub]; congr 1; abel
    have hv2 : ‖(v x).2.2‖ ≤ ‖v‖ :=
      ((norm_snd_le (v x).2).trans (norm_snd_le (v x))).trans (v.norm_coe_le_norm x)
    have hstep : (c - (v x).1 - (v x).2.2 (z₁ - (x : E))) -
        (c - (v x).1 - (v x).2.2 (z₂ - (x : E))) ≤ ‖v‖ * dist z₁ z₂ :=
      calc _ = (v x).2.2 (z₂ - z₁) := by linarith
        _ ≤ ‖(v x).2.2 (z₂ - z₁)‖ := le_abs_self _
        _ ≤ ‖(v x).2.2‖ * ‖z₂ - z₁‖ := (v x).2.2.le_opNorm _
        _ ≤ ‖v‖ * dist z₁ z₂ := by
            rw [dist_eq_norm, norm_sub_rev]
            exact mul_le_mul_of_nonneg_right hv2 (norm_nonneg _)
    have hle := le_ciSup (hbdd z₂) x
    rw [coe_nnNorm]
    linarith
  · intro x
    have hx := le_ciSup (hbdd (x : E)) x
    rw [sub_self, map_zero, sub_zero] at hx
    exact hx
  · intro y
    exact ciSup_le fun x ↦ by linarith [hc x y]

omit [CompleteSpace E] in
/-- The convex envelope bound: if `σ` and `τ` are probability measures carried by compact `K` and
ordered in the convex order, then the minimum of `dilationTest v` on `K × K` is at most
`∫ x, (v x).1 ∂σ_K + ∫ y, (v y).2.1 ∂τ_K`. -/
private lemma min_dilationTest_le_integral_add {K : Set E} [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ Set.univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ)
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) :
    ∃ p : K × K, dilationTest v p ≤
      ∫ x, (v x).1 ∂(σ.comap ((↑) : K → E)) + ∫ y, (v y).2.1 ∂(τ.comap ((↑) : K → E)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have hemb : MeasurableEmbedding ((↑) : K → E) :=
    MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
  set σK : Measure K := σ.comap ((↑) : K → E)
  set τK : Measure K := τ.comap ((↑) : K → E)
  have hσ_map : σK.map ((↑) : K → E) = σ := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)]
  have hτ_map : τK.map ((↑) : K → E) = τ := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ)]
  have : IsProbabilityMeasure σK :=
    hemb.isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure τK :=
    hemb.isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (dilationTest v).continuous.continuousOn
  set c : ℝ := dilationTest v p₀
  obtain ⟨env, hconv, hcont, hlower, hupper⟩ :=
    exists_convex_continuous_envelope v c fun x y ↦ hp₀ (mem_univ (x, y))
  have hv1 : Integrable (fun x : K ↦ (v x).1) σK :=
    (continuous_fst.comp v.continuous).integrable_of_compactSpace
  have hv2 : Integrable (fun y : K ↦ (v y).2.1) τK :=
    ((continuous_fst.comp continuous_snd).comp v.continuous).integrable_of_compactSpace
  have hle_σ : c - ∫ x, (v x).1 ∂σK ≤ ∫ x, env x ∂σ := by
    rw [← hσ_map, integral_map hemb.measurable.aemeasurable hcont.measurable.aestronglyMeasurable]
    calc c - ∫ x, (v x).1 ∂σK
        = ∫ x, (c - (v x).1) ∂σK := by
            rw [integral_sub (integrable_const c) hv1, integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, env x ∂σK := integral_mono ((integrable_const c).sub hv1)
            (hcont.comp continuous_subtypeVal).integrable_of_compactSpace hlower
  have hle_τ : ∫ y, env y ∂τ ≤ ∫ y, (v y).2.1 ∂τK := by
    rw [← hτ_map, integral_map hemb.measurable.aemeasurable hcont.measurable.aestronglyMeasurable]
    exact integral_mono (hcont.comp continuous_subtypeVal).integrable_of_compactSpace hv2 hupper
  exact ⟨p₀, by linarith [horder env hconv hcont]⟩

/-- The real-valued minimax pairing between test triples `v : K →ᵇ ℝ × ℝ × StrongDual ℝ E` and
functionals `Λ : (K × K →ᵇ ℝ) → ℝ`. -/
private def dilationPairingReal {K : Set E} [CompactSpace K] (σK τK : Measure K)
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (Λ : (K × K →ᵇ ℝ) → ℝ) : ℝ :=
  Λ (dilationTest v) - ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK

omit [CompleteSpace E] [BorelSpace E] in
private lemma dilationPairingReal_convex_ineq {K : Set E} [CompactSpace K] (σK τK : Measure K)
    (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (Λ₁ Λ₂ : (K × K →ᵇ ℝ) → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (dilationPairingReal σK τK v (a • Λ₁ + b • Λ₂) : EReal) ≤
      (a : EReal) * dilationPairingReal σK τK v Λ₁ +
        (b : EReal) * dilationPairingReal σK τK v Λ₂ := by
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [dilationPairingReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : a * Λ₁ (dilationTest v) + b * Λ₂ (dilationTest v) -
      ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK =
      a * (Λ₁ (dilationTest v) - ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK) +
        b * (Λ₂ (dilationTest v) - ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK) := by
    calc a * Λ₁ (dilationTest v) + b * Λ₂ (dilationTest v) -
            ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK
        = a * Λ₁ (dilationTest v) + b * Λ₂ (dilationTest v) -
            (a + b) * (∫ x, (v x).1 ∂σK + ∫ y, (v y).2.1 ∂τK) := by rw [hab, one_mul]; ring
      _ = _ := by ring
  exact h.le

omit [CompleteSpace E] in
private lemma dilationPairingReal_concave_ineq {K : Set E} [CompactSpace K] (σK τK : Measure K)
    [IsFiniteMeasure σK] [IsFiniteMeasure τK] (π : ProbabilityMeasure (K × K))
    (v₁ v₂ : K →ᵇ ℝ × ℝ × StrongDual ℝ E) (a b : ℝ) :
    (a : EReal) * dilationPairingReal σK τK v₁ (probToIntegral π) +
        (b : EReal) * dilationPairingReal σK τK v₂ (probToIntegral π) ≤
      dilationPairingReal σK τK (a • v₁ + b • v₂) (probToIntegral π) := by
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h0 : probToIntegral π (dilationTest (a • v₁ + b • v₂)) =
      a * probToIntegral π (dilationTest v₁) + b * probToIntegral π (dilationTest v₂) := by
    simp only [probToIntegral, dilationTest_add, dilationTest_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [integral_add (((dilationTest v₁).integrable _).const_mul a)
        (((dilationTest v₂).integrable _).const_mul b),
      integral_const_mul, integral_const_mul]
  have hv1 (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) : Integrable (fun x : K ↦ (v x).1) σK :=
    (continuous_fst.comp v.continuous).integrable_of_compactSpace
  have hv2 (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) : Integrable (fun y : K ↦ (v y).2.1) τK :=
    ((continuous_fst.comp continuous_snd).comp v.continuous).integrable_of_compactSpace
  have h1 : ∫ x, ((a • v₁ + b • v₂) x).1 ∂σK =
      a * ∫ x, (v₁ x).1 ∂σK + b * ∫ x, (v₂ x).1 ∂σK := by
    simp only [add_apply, smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [integral_add ((hv1 v₁).const_mul a) ((hv1 v₂).const_mul b),
      integral_const_mul, integral_const_mul]
  have h2 : ∫ y, ((a • v₁ + b • v₂) y).2.1 ∂τK =
      a * ∫ y, (v₁ y).2.1 ∂τK + b * ∫ y, (v₂ y).2.1 ∂τK := by
    simp only [add_apply, smul_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul]
    rw [integral_add ((hv2 v₁).const_mul a) ((hv2 v₂).const_mul b),
      integral_const_mul, integral_const_mul]
  simp only [dilationPairingReal, h0, h1, h2]
  linarith

omit [CompleteSpace E] in
/-- Existence of a coupling on `K × K` matching the marginals and all continuous linear
martingale test equations, proved via Kneser's minimax theorem. -/
private lemma exists_coupling_on_compact {K : Set E} [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ Set.univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ π : ProbabilityMeasure (K × K),
      ∀ v : K →ᵇ ℝ × ℝ × StrongDual ℝ E,
        ∫ p, dilationTest v p ∂(π : Measure (K × K)) =
          ∫ x, (v x).1 ∂(σ.comap ((↑) : K → E)) + ∫ y, (v y).2.1 ∂(τ.comap ((↑) : K → E)) := by
  set σK : Measure K := σ.comap ((↑) : K → E)
  set τK : Measure K := τ.comap ((↑) : K → E)
  let X : Set ((K × K →ᵇ ℝ) → ℝ) := range (probToIntegral (X := K × K))
  have hXne : X.Nonempty := ⟨probToIntegral ⟨Measure.dirac (Classical.arbitrary (K × K)),
    inferInstance⟩, mem_range_self _⟩
  have hXcomp : IsCompact X :=
    isCompact_range (continuous_pi fun f ↦ ProbabilityMeasure.continuous_integral f)
  obtain ⟨_, ⟨π, rfl⟩, hmin⟩ := Kneser.exists_iSup₂_eq_iSup₂_iInf₂
    (D := (univ : Set (K →ᵇ ℝ × ℝ × StrongDual ℝ E))) (K := X)
    (f := fun v Λ ↦ (dilationPairingReal σK τK v Λ : EReal))
    hXne convex_univ convex_range_probToIntegral hXcomp
    (fun _ _ _ _ ↦ EReal.coe_ne_bot _)
    (fun v _ ↦ (continuous_coe_real_ereal.comp
      (((continuous_apply (dilationTest v)).sub continuous_const).sub
        continuous_const)).lowerSemicontinuous.lowerSemicontinuousOn X)
    (by
      rintro v₁ _ v₂ _ _ ⟨π, rfl⟩ a b _ _ _
      exact dilationPairingReal_concave_ineq σK τK π v₁ v₂ a b)
    (fun v _ Λ₁ _ Λ₂ _ a b _ _ hab ↦ dilationPairingReal_convex_ineq σK τK v Λ₁ Λ₂ hab)
  have hsup_le : (⨆ v ∈ (univ : Set (K →ᵇ ℝ × ℝ × StrongDual ℝ E)),
      (dilationPairingReal σK τK v (probToIntegral π) : EReal)) ≤ 0 := by
    rw [hmin]
    refine iSup₂_le fun v _ ↦ ?_
    obtain ⟨p, hp⟩ := min_dilationTest_le_integral_add hσ hτ horder v
    refine iInf₂_le_of_le (probToIntegral ⟨Measure.dirac p, inferInstance⟩) (mem_range_self _) ?_
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    simp only [dilationPairingReal, probToIntegral, ProbabilityMeasure.coe_mk, integral_dirac]
    linarith
  have hle_zero (v : K →ᵇ ℝ × ℝ × StrongDual ℝ E) :
      ∫ p, dilationTest v p ∂(π : Measure (K × K)) - ∫ x, (v x).1 ∂σK - ∫ y, (v y).2.1 ∂τK ≤ 0 := by
    have h := (le_iSup₂_of_le v (mem_univ v) le_rfl).trans hsup_le
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    exact h
  refine ⟨π, fun v ↦ le_antisymm (by linarith [hle_zero v]) ?_⟩
  have hneg := hle_zero (-v)
  simp only [dilationTest_neg, neg_apply, Prod.fst_neg, Prod.snd_neg, integral_neg] at hneg
  linarith

omit [CompleteSpace E] in
/-- A coupling satisfying the test equations has marginals `σK` and `τK`. -/
private lemma fst_and_snd_eq_of_coupling {K : Set E} [CompactSpace K]
    {σK τK : Measure K} [IsFiniteMeasure σK] [IsFiniteMeasure τK]
    (π : ProbabilityMeasure (K × K))
    (hπ : ∀ v : K →ᵇ ℝ × ℝ × StrongDual ℝ E,
      ∫ p, dilationTest v p ∂(π : Measure (K × K)) = ∫ x, (v x).1 ∂σK + ∫ y, (v y).2.1 ∂τK) :
    (π : Measure (K × K)).fst = σK ∧ (π : Measure (K × K)).snd = τK := by
  refine ⟨ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_,
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_⟩
  · have hg := hπ (BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ (g x, 0, 0), g.continuous.prodMk continuous_const⟩)
    simp only [dilationTest_apply, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, zero_apply, add_zero, integral_zero] at hg
    simpa [Measure.fst, integral_map measurable_fst.aemeasurable
      g.continuous.measurable.aestronglyMeasurable] using hg
  · have hg := hπ (BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ (0, g x, 0), continuous_const.prodMk (g.continuous.prodMk continuous_const)⟩)
    simp only [dilationTest_apply, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, zero_apply, zero_add, add_zero, integral_zero] at hg
    simpa [Measure.snd, integral_map measurable_snd.aemeasurable
      g.continuous.measurable.aestronglyMeasurable] using hg

/-- For a coupling `π` on `K × K` with first marginal `σK` satisfying the martingale test
equations, the barycentre discrepancy `x ↦ (∫ y, (y : E) ∂D x) - x` has vanishing integral against
every bounded continuous weight `φ : K →ᵇ ℝ`. -/
private lemma integral_smul_barycentre_sub_eq_zero {K : Set E} [CompactSpace K] [Nonempty K]
    {σK τK : Measure K} [IsProbabilityMeasure σK]
    (π : ProbabilityMeasure (K × K)) (hfst : (π : Measure (K × K)).fst = σK)
    (hπ : ∀ v : K →ᵇ ℝ × ℝ × StrongDual ℝ E,
      ∫ p, dilationTest v p ∂(π : Measure (K × K)) = ∫ x, (v x).1 ∂σK + ∫ y, (v y).2.1 ∂τK)
    (hf_int : Integrable (fun x : K ↦ (∫ y : K, (y : E) ∂((π : Measure (K × K)).condKernel x)) -
      (x : E)) σK) (φ : K →ᵇ ℝ) :
    ∫ x, φ x • ((∫ y : K, (y : E) ∂((π : Measure (K × K)).condKernel x)) - (x : E)) ∂σK = 0 := by
  let D : Kernel K K := (π : Measure (K × K)).condKernel
  let f : K → E := fun x ↦ (∫ y : K, (y : E) ∂D x) - (x : E)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (∫ x, φ x • f x ∂σK)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ
  rw [← norm_eq_zero, ← hℓ]
  have hφf : Integrable (fun x ↦ φ x • f x) σK :=
    hf_int.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
  rw [← ℓ.integral_comp_comm hφf]
  have hinner (x : K) : ℓ (φ x • f x) = ∫ y : K, φ x * ℓ ((y : E) - (x : E)) ∂D x := by
    rw [map_smul, smul_eq_mul, integral_const_mul]
    congr 1
    calc ℓ (f x) = (∫ y : K, ℓ y ∂D x) - ∫ _ : K, ℓ (x : E) ∂D x := by
          simp only [f, map_sub, ← ℓ.integral_comp_comm
            continuous_subtypeVal.integrable_of_compactSpace, integral_const, probReal_univ,
            one_smul]
      _ = ∫ y : K, (ℓ y - ℓ (x : E)) ∂D x :=
          (integral_sub ((ℓ.continuous.comp continuous_subtypeVal).integrable_of_compactSpace)
            (integrable_const (ℓ (x : E)))).symm
      _ = ∫ y : K, ℓ ((y : E) - (x : E)) ∂D x :=
          integral_congr_ae (ae_of_all _ fun y ↦ (map_sub ℓ (y : E) (x : E)).symm)
  simp_rw [hinner]
  have hdis : σK ⊗ₘ D = (π : Measure (K × K)) := by rw [← hfst, Measure.disintegrate]
  have hcont_prod : Continuous fun p : K × K ↦ φ p.1 * ℓ ((p.2 : E) - (p.1 : E)) :=
    (φ.continuous.comp continuous_fst).mul
      (ℓ.continuous.comp ((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_subtypeVal.comp continuous_fst)))
  have hint_prod : Integrable (fun p : K × K ↦ φ p.1 * ℓ ((p.2 : E) - (p.1 : E))) (σK ⊗ₘ D) :=
    hdis.symm ▸ hcont_prod.integrable_of_compactSpace
  rw [← Measure.integral_compProd hint_prod, hdis]
  have hv := hπ (BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ (0, 0, φ x • ℓ), continuous_const.prodMk
      (continuous_const.prodMk (φ.continuous.smul continuous_const))⟩)
  simp only [dilationTest_apply, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk, smul_apply, smul_eq_mul, zero_add, integral_zero, add_zero] at hv
  exact hv

/-- The conditional kernel of a coupling satisfying the martingale test equations has barycentre
`x` for `σK`-almost every `x : K`. -/
private lemma ae_integral_condKernel_eq_of_coupling {K : Set E} [CompactSpace K] [Nonempty K]
    {σK τK : Measure K} [IsProbabilityMeasure σK]
    (π : ProbabilityMeasure (K × K)) (hfst : (π : Measure (K × K)).fst = σK)
    (hπ : ∀ v : K →ᵇ ℝ × ℝ × StrongDual ℝ E,
      ∫ p, dilationTest v p ∂(π : Measure (K × K)) = ∫ x, (v x).1 ∂σK + ∫ y, (v y).2.1 ∂τK) :
    ∀ᵐ x ∂σK, ∫ y : K, (y : E) ∂((π : Measure (K × K)).condKernel x) = (x : E) := by
  let D : Kernel K K := (π : Measure (K × K)).condKernel
  have hK : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hnorm (x : K) : ‖(x : E)‖ ≤ max R 0 :=
    (by simpa using hR x.property : ‖(x : E)‖ ≤ R).trans (le_max_left R 0)
  have hf_int : Integrable (fun x : K ↦ (∫ y : K, (y : E) ∂D x) - (x : E)) σK :=
    (Integrable.of_bound
      continuous_subtypeVal.stronglyMeasurable.integral_kernel.aestronglyMeasurable (max R 0)
      (ae_of_all _ fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := D x) (ae_of_all _ hnorm))).sub
      continuous_subtypeVal.integrable_of_compactSpace
  have hf_zero := hf_int.ae_eq_zero_of_forall_integral_smul_eq_zero
    (integral_smul_barycentre_sub_eq_zero π hfst hπ hf_int)
  exact hf_zero.mono fun _ hx ↦ sub_eq_zero.1 hx

omit [CompleteSpace E] in
/-- Transporting the almost-everywhere barycentre identity from a compact subset `K ⊆ E` to `E`
along a retraction `r : E → K` fixing `K`. -/
private lemma ae_integral_extend_kernel_eq {K : Set E} (hK : IsCompact K)
    {σ : Measure E} (hσ : σ Kᶜ = 0) (DK : Kernel K K)
    (r : E → K) (hr : Measurable r) (hrK : ∀ x : K, r (x : E) = x)
    (hbaryK : ∀ᵐ x ∂σ.comap ((↑) : K → E), ∫ y : K, (y : E) ∂DK x = (x : E)) :
    ∀ᵐ s ∂σ, ∫ x, x ∂((DK.map ((↑) : K → E)).comap r hr s) = s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : MeasurableEmbedding ((↑) : K → E) :=
    MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
  have hσ_map : (σ.comap ((↑) : K → E)).map ((↑) : K → E) = σ := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)]
  let G : Set K := {x : K | ∫ y : K, (y : E) ∂DK x = (x : E)}
  have hG_meas : MeasurableSet G := by
    have hdiff : StronglyMeasurable fun x : K ↦ (∫ y : K, (y : E) ∂DK x) - (x : E) :=
      continuous_subtypeVal.stronglyMeasurable.integral_kernel.sub
        continuous_subtypeVal.stronglyMeasurable
    have hG_eq : G = (fun x : K ↦ ‖(∫ y : K, (y : E) ∂DK x) - (x : E)‖) ⁻¹' {0} := by
      ext x; simp [G, sub_eq_zero]
    rw [hG_eq]
    exact hdiff.norm.measurable (measurableSet_singleton 0)
  have hae_img : ∀ᵐ s ∂σ, s ∈ ((↑) : K → E) '' G := by
    rw [← hσ_map]
    exact (ae_map_iff hemb.measurable.aemeasurable (hemb.measurableSet_image.2 hG_meas)).2
      (hbaryK.mono fun x hx ↦ ⟨x, hx, rfl⟩)
  refine hae_img.mono ?_
  rintro s ⟨x, hx, rfl⟩
  rw [Kernel.comap_apply, Kernel.map_apply _ hemb.measurable, hrK x]
  have hnull : ((DK x).map ((↑) : K → E)) Kᶜ = 0 := by
    rw [Measure.map_apply hemb.measurable hK.isClosed.measurableSet.compl]
    have hemp : ((↑) : K → E) ⁻¹' Kᶜ = ∅ := by ext y; simp
    rw [hemp, measure_empty]
  have haesm : AEStronglyMeasurable (id : E → E) ((DK x).map ((↑) : K → E)) :=
    aestronglyMeasurable_iff_aemeasurable_separable.2
      ⟨measurable_id.aemeasurable, K, hK.isSeparable, mem_ae_iff.2 hnull⟩
  simpa only [id_eq] using (integral_map hemb.measurable.aemeasurable haesm).trans hx

omit [CompleteSpace E] in
/-- Extending a Markov kernel on a nonempty compact set `K ⊆ E` with barycentre `x` to a Markov
kernel on `E` carried by `K`. -/
private lemma exists_dilation_of_kernel_on_compact {K : Set E} (hK : IsCompact K) [Nonempty K]
    {σ τ : Measure E} (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (DK : Kernel K K) [IsMarkovKernel DK]
    (hτK : τ.comap ((↑) : K → E) = DK ∘ₘ σ.comap ((↑) : K → E))
    (hbaryK : ∀ᵐ x ∂σ.comap ((↑) : K → E), ∫ y : K, (y : E) ∂DK x = (x : E)) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ (∀ s, D s Kᶜ = 0) ∧
      ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hemb : MeasurableEmbedding ((↑) : K → E) := MeasurableEmbedding.subtypeVal hKm
  have hσ_map : (σ.comap ((↑) : K → E)).map ((↑) : K → E) = σ := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)]
  have hτ_map : (τ.comap ((↑) : K → E)).map ((↑) : K → E) = τ := by
    rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ)]
  obtain ⟨x₀⟩ := ‹Nonempty K›
  let r : E → K := fun s ↦ if hs : s ∈ K then ⟨s, hs⟩ else x₀
  have hr_val : Measurable fun s : E ↦ (r s : E) := by
    have hfun : (fun s : E ↦ (r s : E)) = fun s ↦ if s ∈ K then s else (x₀ : E) := by
      ext s; dsimp only [r]; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite hKm measurable_id measurable_const
  have hr : Measurable r := hr_val.subtype_mk
  let D : Kernel E E := (DK.map ((↑) : K → E)).comap r hr
  have : IsMarkovKernel (DK.map ((↑) : K → E)) := Kernel.IsMarkovKernel.map DK hemb.measurable
  have hD_K (s : E) : D s Kᶜ = 0 := by
    rw [Kernel.comap_apply, Kernel.map_apply _ hemb.measurable,
      Measure.map_apply hemb.measurable hKm.compl]
    have hemp : ((↑) : K → E) ⁻¹' Kᶜ = ∅ := by ext x; simp
    rw [hemp, measure_empty]
  have hD_comp : τ = D ∘ₘ σ := by
    rw [← hτ_map, hτK, Measure.map_comp _ _ hemb.measurable]
    nth_rw 2 [← hσ_map]
    rw [← Measure.deterministic_comp_eq_map hemb.measurable, Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap]
    congr 1
    ext x s _
    simp only [D, Kernel.comap_apply, Kernel.map_apply _ hemb.measurable, r, x.property,
      ↓reduceDIte]
  exact ⟨D, Kernel.IsMarkovKernel.comap (DK.map ((↑) : K → E)) hr, hD_comp, hD_K,
    ae_integral_extend_kernel_eq hK hσ DK r hr (fun x ↦ by simp [r]) hbaryK⟩

/-- **Strassen's dilation theorem.** Let `σ` and `τ` be Borel probability measures carried by a
compact subset `K` of a real Banach space `E`. If `∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` for every
continuous convex function `ψ : E → ℝ`, then there exists a Markov kernel `D : Kernel E E` such
that `τ = D ∘ₘ σ`, every law `D s` is carried by `K`, and `D s` has barycentre `s` for
`σ`-almost every `s`. -/
theorem exists_dilation_of_convexOrder {K : Set E} (hK : IsCompact K) {σ τ : Measure E}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ Set.univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ (∀ s, D s Kᶜ = 0) ∧
      ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hσ
  have : Nonempty K := hKne.to_subtype
  have hemb : MeasurableEmbedding ((↑) : K → E) :=
    MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
  have : IsProbabilityMeasure (σ.comap ((↑) : K → E)) :=
    hemb.isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure (τ.comap ((↑) : K → E)) :=
    hemb.isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  obtain ⟨π, hπ⟩ := exists_coupling_on_compact hσ hτ horder
  obtain ⟨hfst, hsnd⟩ := fst_and_snd_eq_of_coupling π hπ
  have hτK : τ.comap ((↑) : K → E) =
      (π : Measure (K × K)).condKernel ∘ₘ σ.comap ((↑) : K → E) := by
    rw [← hfst, ← Measure.snd_compProd, Measure.disintegrate, hsnd]
  exact exists_dilation_of_kernel_on_compact hK hσ hτ (π : Measure (K × K)).condKernel hτK
    (ae_integral_condKernel_eq_of_coupling π hfst hπ)

/-- **Strassen's characterization of the convex order on a compact set.** For Borel probability
measures `σ` and `τ` carried by a compact subset `K` of a real Banach space `E`,
`∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` holds for every continuous convex function `ψ : E → ℝ` if and only if
there exists a Markov kernel `D : Kernel E E` with `τ = D ∘ₘ σ` and `∫ x, x ∂D s = s` for
`σ`-almost every `s`. -/
theorem forall_integral_le_iff_exists_dilation {K : Set E} (hK : IsCompact K) {σ τ : Measure E}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0) :
    (∀ ψ : E → ℝ, ConvexOn ℝ Set.univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) ↔
      ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine ⟨fun horder ↦ ?_, fun ⟨D, _, hτeq, hbary⟩ ψ hψ hψc ↦ ?_⟩
  · obtain ⟨D, hD, hτeq, -, hbary⟩ := exists_dilation_of_convexOrder hK hσ hτ horder
    exact ⟨D, hD, hτeq, hbary⟩
  · have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hae_K : ∀ᵐ s ∂σ, D s Kᶜ = 0 := by
      have hzero : ∫⁻ s, D s Kᶜ ∂σ = 0 := by
        rw [← Measure.bind_apply hKm.compl D.aemeasurable]
        exact hτeq ▸ hτ
      exact (lintegral_eq_zero_iff (D.measurable_coe hKm.compl)).1 hzero
    have hid : ∀ᵐ s ∂σ, Integrable (id : E → E) (D s) :=
      hae_K.mono fun s hs ↦
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hs) ▸
          continuousOn_id.integrableOn_compact hK
    have hψσ : Integrable ψ σ :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ) ▸
        hψc.continuousOn.integrableOn_compact hK
    have hψτ : Integrable ψ τ :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ) ▸
        hψc.continuousOn.integrableOn_compact hK
    rw [hτeq]
    exact integral_le_integral_comp_of_integral_id_eq isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hid hbary hψ hψc.continuousOn hψσ (hτeq ▸ hψτ)

end Strassen

end TauCeti
