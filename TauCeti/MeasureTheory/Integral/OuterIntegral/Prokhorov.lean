/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Tight

/-!
# Prohorov's theorem for arbitrary maps

A sequence `X n : Ω n → E` of not necessarily measurable maps into a metric space that is
asymptotically tight (`TauCeti.IsAsymptoticallyTight`) and asymptotically measurable — meaning
that `outerIntegral (μ n) (f ∘ X n) - innerIntegral (μ n) (f ∘ X n) → 0` for every bounded
continuous `f : E →ᵇ ℝ` — has a subsequence converging weakly in the sense of
Hoffmann-Jørgensen (`TauCeti.TendstoInOuterDistribution`) to a tight Borel probability measure
on `E`.

The proof extracts a diagonal subsequence along a countable family of Tietze extensions of
countable dense subsets of `C(K_m, ℝ)` on compact sets `K_m` witnessing asymptotic tightness,
extends convergence to all of `E →ᵇ ℝ` by uniform approximation on `K_m`, uses asymptotic
measurability to show the limit functional is linear, and applies the tight Riesz–Markov–Kakutani
theorem (`LinearMap.exists_isTightMeasureSet_integral_eq`).

## Main results

* `TauCeti.exists_strictMono_tendstoInOuterDistribution`: Prohorov's theorem for arbitrary
  (possibly non-measurable) maps into a metric space.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.3, Theorem 1.3.9(ii), p. 20.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Theorem 18.12, p. 260.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

section Helpers

variable {E : Type*} [MetricSpace E]

/-- Given a sequence of compact sets `K m ⊆ E`, there exists a countable family `ℱ ⊆ E →ᵇ ℝ`
whose restrictions are dense in `C(K m, ℝ)` for every `m` and whose elements satisfy the norm
bound `‖g‖ ≤ ‖f‖ + ε` when approximating `f` within `ε` on `K m`. -/
private theorem exists_countable_dense_extensions (K : ℕ → Set E) (hK : ∀ m, IsCompact (K m)) :
    ∃ ℱ : Set (E →ᵇ ℝ), ℱ.Countable ∧
      ∀ (m : ℕ) (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ ℱ, (∀ x ∈ K m, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
  have hex (m : ℕ) : ∃ D : Set (E →ᵇ ℝ), D.Countable ∧
      ∀ (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
        ∃ g ∈ D, (∀ x ∈ K m, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε := by
    have : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK m)
    obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense C(K m, ℝ)
    choose ext h_norm h_res using fun h : C(K m, ℝ) ↦
      (BoundedContinuousFunction.mkOfCompact h).exists_norm_eq_domRestrict_eq_of_closed
        (hK m).isClosed
    refine ⟨ext '' S, hS_count.image ext, fun f ε hε ↦ ?_⟩
    let fK : C(K m, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
    obtain ⟨h, hhS, hdist⟩ := Metric.mem_closure_iff.1 (hS_dense fK) ε hε
    refine ⟨ext h, mem_image_of_mem ext hhS, fun x hx ↦ ?_, ?_⟩
    · have hgx : ext h x = h ⟨x, hx⟩ :=
        congrArg (fun u : K m →ᵇ ℝ ↦ u ⟨x, hx⟩) (h_res h)
      rw [hgx, ← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt hdist
    · have hfK_le : ‖fK‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le fK (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm x.val
      have hh_le : ‖h‖ ≤ ‖fK‖ + ε := by
        have := norm_sub_norm_le h fK
        rw [← dist_eq_norm, dist_comm] at this
        linarith
      rw [h_norm h, BoundedContinuousFunction.norm_mkOfCompact]
      linarith
  choose D hD_count hD_approx using hex
  exact ⟨⋃ m, D m, Set.countable_iUnion hD_count, fun m f ε hε ↦
    let ⟨g, hgD, hfg, hgn⟩ := hD_approx m f hε
    ⟨g, mem_iUnion.2 ⟨m, hgD⟩, hfg, hgn⟩⟩

/-- Diagonal subsequence extraction: for a countable family `ℱ ⊆ E →ᵇ ℝ` and a sequence of
functionals bounded by `‖f‖` on `ℱ`, there is a strictly increasing subsequence converging on
every `f ∈ ℱ`. -/
private theorem exists_strictMono_tendsto_on_countable {ℱ : Set (E →ᵇ ℝ)} (hℱ : ℱ.Countable)
    (a : ℕ → (E →ᵇ ℝ) → ℝ) (ha : ∀ f ∈ ℱ, ∀ n, |a n f| ≤ ‖f‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f ∈ ℱ, ∃ c : ℝ, Tendsto (fun j ↦ a (φ j) f) atTop (𝓝 c) := by
  have : Countable ℱ := hℱ.to_subtype
  let S : Set (ℱ → ℝ) := Set.univ.pi fun f ↦ Set.Icc (-‖f.val‖) ‖f.val‖
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx : ∀ n : ℕ, (fun f : ℱ ↦ a n f.val) ∈ S := fun n f _ ↦ abs_le.1 (ha f.val f.property n)
  obtain ⟨l, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hx
  exact ⟨φ, hφ, fun f hf ↦
    ⟨l ⟨f, hf⟩, by simpa only [Function.comp_def] using
      (continuous_apply ⟨f, hf⟩).continuousAt.tendsto.comp hlim⟩⟩

/-- Approximating the outer integral of `f ∘ Y` by that of `g ∘ Y` when `|f - g| < η` on a
nonempty compact set `K`. -/
private theorem exists_pos_abs_outerIntegral_sub_le_of_isCompact {K : Set E} (hK : IsCompact K)
    (hKne : K.Nonempty) (f g : E →ᵇ ℝ) {η : ℝ} (hη : 0 < η) (hfg : ∀ x ∈ K, |f x - g x| < η) :
    ∃ δ > 0, ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
      (Y : Ω₀ → E), |outerIntegral ν (fun ω ↦ f (Y ω)) - outerIntegral ν (fun ω ↦ g (Y ω))| ≤
        η + ‖f - g‖ * ν.real {ω | δ ≤ Metric.infDist (Y ω) K} := by
  have hU_open : IsOpen {x : E | |f x - g x| < η} :=
    isOpen_lt (f.continuous.sub g.continuous).abs continuous_const
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU_open hfg
  refine ⟨δ, hδ, fun {Ω₀} _ ν _ Y ↦ ?_⟩
  refine (abs_outerIntegral_sub_le (f.exists_comp_le ν Y) (f.exists_le_comp ν Y)
    (g.exists_comp_le ν Y) (g.exists_le_comp ν Y)).trans ?_
  have hbound := outerIntegral_le_of_le_add_sum_indicator (μ := ν)
    (f := fun ω ↦ |f (Y ω) - g (Y ω)|)
    ⟨0, integrable_zero _ _ _, ae_of_all _ fun _ ↦ abs_nonneg _⟩ η {()}
    (a := fun _ ↦ ‖f - g‖) (fun _ _ ↦ norm_nonneg _)
    (fun _ ↦ {ω | δ ≤ Metric.infDist (Y ω) K}) fun ω ↦ ?_
  · simpa using hbound
  simp only [Finset.sum_singleton]
  by_cases hω : δ ≤ Metric.infDist (Y ω) K
  · rw [indicator_of_mem hω, Pi.one_apply, mul_one]
    have hle : |f (Y ω) - g (Y ω)| ≤ ‖f - g‖ := (f - g).norm_coe_le_norm (Y ω)
    linarith
  · rw [indicator_of_notMem hω, mul_zero, add_zero]
    have hmem : Y ω ∈ Metric.thickening δ K :=
      (Metric.mem_thickening_iff_infDist_lt hKne).2 (not_le.1 hω)
    exact (hthick hmem).le

/-- Extending convergence of outer integrals along a subsequence `φ` from a dense family `ℱ` on
compact sets witnessing asymptotic tightness to every `f : E →ᵇ ℝ`. -/
private theorem exists_tendsto_outerIntegral_of_dense {Ωn : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ωn n → E} {K : ℕ → Set E} (hK_comp : ∀ m, IsCompact (K m))
    (hK_ne : ∀ m, (K m).Nonempty)
    (hK_tail : ∀ m, ∀ δ > 0, ∀ᶠ n in atTop,
      (μ n).real {ω | δ ≤ Metric.infDist (X n ω) (K m)} ≤ 1 / (m + 1 : ℝ))
    {ℱ : Set (E →ᵇ ℝ)}
    (hℱ_approx : ∀ (m : ℕ) (f : E →ᵇ ℝ) {ε : ℝ}, 0 < ε →
      ∃ g ∈ ℱ, (∀ x ∈ K m, |f x - g x| < ε) ∧ ‖g‖ ≤ ‖f‖ + ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hφ_lim : ∀ g ∈ ℱ, ∃ c : ℝ,
      Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω))) atTop (𝓝 c))
    (f : E →ᵇ ℝ) :
    ∃ c : ℝ, Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω))) atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (6 * (2 * ‖f‖ + 1)) by positivity)
  obtain ⟨g, hgℱ, hfgK, hgn⟩ :=
    hℱ_approx m f (ε := min 1 (ε / 6)) (lt_min zero_lt_one (by positivity))
  obtain ⟨δ, hδ, hdiff⟩ := exists_pos_abs_outerIntegral_sub_le_of_isCompact (hK_comp m) (hK_ne m)
    f g (by positivity : 0 < ε / 6) fun x hx ↦ (hfgK x hx).trans_le (min_le_right _ _)
  have hfg_norm : ‖f - g‖ ≤ 2 * ‖f‖ + 1 :=
    (norm_sub_le f g).trans (by linarith [min_le_left (1 : ℝ) (ε / 6)])
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually (hK_tail m δ hδ))
  obtain ⟨cg, hcg⟩ := hφ_lim g hgℱ
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hcg.cauchySeq (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun i hi j hj ↦ ?_⟩
  have h1 := (hdiff (μ (φ i)) (X (φ i))).trans <| add_le_add_right
    (mul_le_mul hfg_norm (hN₁ i ((le_max_left _ _).trans hi)) measureReal_nonneg (by positivity)) _
  have h2 := (hdiff (μ (φ j)) (X (φ j))).trans <| add_le_add_right
    (mul_le_mul hfg_norm (hN₁ j ((le_max_left _ _).trans hj)) measureReal_nonneg (by positivity)) _
  have h3 : |outerIntegral (μ (φ i)) (fun ω ↦ g (X (φ i) ω)) -
      outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω))| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  have hm_bound : (2 * ‖f‖ + 1) * (1 / (m + 1 : ℝ)) < ε / 6 := by
    have hpos : 0 < 2 * ‖f‖ + 1 := by positivity
    have := mul_lt_mul_of_pos_left hm hpos
    have hsimp : (2 * ‖f‖ + 1) * (ε / (6 * (2 * ‖f‖ + 1))) = ε / 6 := by field_simp
    linarith
  rw [Real.dist_eq]
  have htri := abs_sub_le (outerIntegral (μ (φ i)) (fun ω ↦ f (X (φ i) ω)))
    (outerIntegral (μ (φ i)) (fun ω ↦ g (X (φ i) ω)))
    (outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
  have htri2 := abs_sub_le (outerIntegral (μ (φ i)) (fun ω ↦ g (X (φ i) ω)))
    (outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω)))
    (outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
  rw [abs_sub_comm (outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω)))] at htri2
  linarith

/-- Under asymptotic measurability, the pointwise limit of outer integrals is linear on
`E →ᵇ ℝ`. -/
private noncomputable def limitLinearMap {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ωn n → E}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hmeas : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)) -
      innerIntegral (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 0))
    (l : (E →ᵇ ℝ) → ℝ)
    (hl : ∀ f : E →ᵇ ℝ, Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
      atTop (𝓝 (l f))) : (E →ᵇ ℝ) →ₗ[ℝ] ℝ := by
  have hl_neg (f : E →ᵇ ℝ) : l (-f) = -l f := by
    have hinner : Tendsto (fun j ↦ innerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
        atTop (𝓝 (l f)) := by
      simpa using (hl f).sub ((hmeas f).comp hφ.tendsto_atTop)
    have hneg : Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ (-f) (X (φ j) ω)))
        atTop (𝓝 (-l f)) := by
      simpa [innerIntegral_def, Pi.neg_def] using hinner.neg
    exact tendsto_nhds_unique (hl (-f)) hneg
  have hl_add_le (f g : E →ᵇ ℝ) : l (f + g) ≤ l f + l g :=
    le_of_tendsto_of_tendsto (hl (f + g)) ((hl f).add (hl g)) <| .of_forall fun j ↦
      outerIntegral_add_le (f.exists_comp_le (μ (φ j)) (X (φ j)))
        (g.exists_comp_le (μ (φ j)) (X (φ j)))
        ⟨_, integrable_const _, ae_of_all _ fun ω ↦ f.neg_norm_le_apply (X (φ j) ω)⟩
        ⟨_, integrable_const _, ae_of_all _ fun ω ↦ g.neg_norm_le_apply (X (φ j) ω)⟩
  have hl_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : E →ᵇ ℝ) : l (c • f) = c * l f := by
    have h := (hl f).const_mul c
    have h' : (fun j ↦ c * outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω))) =
        (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ (c • f) (X (φ j) ω))) := by
      ext j; exact (outerIntegral_const_mul (μ (φ j)) hc _).symm
    rw [h'] at h
    exact tendsto_nhds_unique (hl (c • f)) h
  exact
    { toFun := l
      map_add' f g := le_antisymm (hl_add_le f g) <| by
        have := hl_add_le (-f) (-g)
        rw [← neg_add, hl_neg, hl_neg, hl_neg] at this
        linarith
      map_smul' c f := by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · exact hl_smul_nonneg hc f
        · have heq : c • f = (-c) • (-f) := by ext x; simp
          rw [heq, hl_smul_nonneg (neg_nonneg.2 hc), hl_neg]
          ring }

/-- Extracting a subsequence along which `outerIntegral (μ (φ j)) (f ∘ X (φ j))` converges for
every `f : E →ᵇ ℝ` to a tight positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ` with `L 1 = 1`. -/
private theorem exists_linearMap_tendsto_outerIntegral {Ωn : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ωn n → E) (htight : IsAsymptoticallyTight X atTop μ)
    (hmeas : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)) -
      innerIntegral (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (∀ f : E →ᵇ ℝ, Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
        atTop (𝓝 (L f))) ∧
      (∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) ∧ L 1 = 1 ∧
      (∀ ε > 0, ∃ K : Set E, IsCompact K ∧
        ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) := by
  choose K hK_comp hK_ne hK_tail using fun m : ℕ ↦
    isAsymptoticallyTight_iff.1 htight (1 / (m + 1 : ℝ)) (by positivity)
  obtain ⟨ℱ, hℱ_count, hℱ_approx⟩ := exists_countable_dense_extensions K hK_comp
  have habs_le (f : E →ᵇ ℝ) (n : ℕ) : |outerIntegral (μ n) (fun ω ↦ f (X n ω))| ≤ ‖f‖ := by
    refine (abs_outerIntegral_le_outerIntegral_abs (f.exists_le_comp (μ n) (X n))).trans ?_
    have hle := outerIntegral_le_integral (μ := μ n) (f := fun ω ↦ |f (X n ω)|) (g := fun _ ↦ ‖f‖)
      measurable_const (integrable_const _) (fun ω ↦ f.norm_coe_le_norm (X n ω))
      ⟨0, integrable_zero _ _ _, ae_of_all _ fun _ ↦ abs_nonneg _⟩
    simpa using hle
  obtain ⟨φ, hφ, hφ_lim⟩ := exists_strictMono_tendsto_on_countable hℱ_count
    (fun n f ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω))) fun f _ n ↦ habs_le f n
  choose l hl using fun f : E →ᵇ ℝ ↦
    exists_tendsto_outerIntegral_of_dense hK_comp hK_ne hK_tail hℱ_approx hφ hφ_lim f
  let L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ := limitLinearMap hφ hmeas l hl
  refine ⟨φ, hφ, L, hl, fun f hf ↦ ge_of_tendsto' (hl f) fun j ↦
      outerIntegral_nonneg (ae_of_all _ fun ω ↦ hf (X (φ j) ω)), ?_, fun ε hε ↦ ?_⟩
  · have h1 : Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ (1 : E →ᵇ ℝ) (X (φ j) ω)))
        atTop (𝓝 1) := by simp
    exact tendsto_nhds_unique (hl 1) h1
  · obtain ⟨Kε, hKε_comp, hKε_ne, hKε_tail⟩ := isAsymptoticallyTight_iff.1 htight ε hε
    refine ⟨Kε, hKε_comp, fun f hf hf1 hfK ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, hdiff⟩ := exists_pos_abs_outerIntegral_sub_le_of_isCompact hKε_comp hKε_ne
      f 0 hη fun x hx ↦ by simpa [hfK x hx] using hη
    have hfn : ‖f‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x; rw [Real.norm_eq_abs, abs_of_nonneg (by simpa using hf x)]; exact hf1 x
    have hev : ∀ᶠ j in atTop, outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)) ≤ ε + η := by
      filter_upwards [hφ.tendsto_atTop.eventually (hKε_tail δ hδ)] with j hj
      have hd := (le_abs_self _).trans (hdiff (μ (φ j)) (X (φ j)))
      simp only [FunLike.coe_zero, Pi.zero_apply, outerIntegral_zero, sub_zero] at hd
      have hmul : ‖f‖ * (μ (φ j)).real {ω | δ ≤ Metric.infDist (X (φ j) ω) Kε} ≤ ε :=
        (mul_le_mul hfn hj measureReal_nonneg zero_le_one).trans (by simp)
      linarith
    exact le_of_tendsto (hl f) hev

end Helpers

/-- **Prohorov's theorem for arbitrary maps** (van der Vaart–Wellner, Theorem 1.3.9(ii);
van der Vaart, Theorem 18.12): an asymptotically tight and asymptotically measurable sequence of
(possibly non-measurable) maps `X n : Ω n → E` into a metric space has a subsequence converging
weakly in the sense of Hoffmann-Jørgensen to a tight Borel probability measure on `E`. -/
theorem exists_strictMono_tendstoInOuterDistribution {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)] (X : ∀ n, Ωn n → E)
    (htight : IsAsymptoticallyTight X atTop μ)
    (hmeas : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)) -
      innerIntegral (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Measure E, IsProbabilityMeasure L ∧ IsTightMeasureSet {L} ∧
      TendstoInOuterDistribution (fun j ↦ X (φ j)) atTop L (fun j ↦ μ (φ j)) := by
  obtain ⟨φ, hφ, Λ, hΛ_lim, hΛ_pos, hΛ_one, hΛ_tight⟩ :=
    exists_linearMap_tendsto_outerIntegral X htight hmeas
  obtain ⟨L, _, _, hL_tight, hL_int⟩ :=
    LinearMap.exists_isTightMeasureSet_integral_eq Λ hΛ_pos hΛ_tight
  have hL_prob : IsProbabilityMeasure L := by
    have h1 : L.real univ = 1 := by simpa [hΛ_one] using hL_int 1
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩
  refine ⟨φ, hφ, L, hL_prob, hL_tight, tendstoInOuterDistribution_iff.2 fun f ↦ ?_⟩
  rw [hL_int f]
  exact hΛ_lim f

end TauCeti
