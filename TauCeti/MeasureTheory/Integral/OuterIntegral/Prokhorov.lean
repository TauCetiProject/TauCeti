/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Tight
import TauCeti.Topology.ContinuousMap.Bounded.CompactApprox
import TauCeti.Topology.Sequences.Basic

/-!
# Prohorov's theorem for arbitrary maps

A sequence `X n : Ω n → E` of not necessarily measurable maps into a metric space that is
asymptotically tight (`TauCeti.IsAsymptoticallyTight`) and asymptotically measurable — meaning
that `outerIntegral (μ n) (f ∘ X n) - innerIntegral (μ n) (f ∘ X n) → 0` for every bounded
continuous `f : E →ᵇ ℝ` — has a subsequence converging weakly in the sense of
Hoffmann-Jørgensen (`TauCeti.TendstoInOuterDistribution`) to a tight Borel probability measure
on `E`.

The proof extracts a diagonal subsequence along a countable family in `E →ᵇ ℝ` approximating
every bounded continuous function uniformly on compact sets `K_m` witnessing asymptotic tightness
(`BoundedContinuousFunction.exists_countable_approx_on_compacts`), extends convergence to all of
`E →ᵇ ℝ` via `IsCompact.exists_pos_abs_outerIntegral_sub_le`, uses asymptotic measurability to
show the limit functional is linear, and applies the tight Riesz–Markov–Kakutani theorem
(`LinearMap.exists_isTightMeasureSet_integral_eq`).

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
  obtain ⟨δ, hδ, hdiff⟩ := (hK_comp m).exists_pos_abs_outerIntegral_sub_le (hK_ne m)
    f g fun x hx ↦ (hfgK x hx).trans_le (min_le_right _ _)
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
  simp only [probReal_univ, mul_one] at h1 h2
  have h3 : |outerIntegral (μ (φ i)) (fun ω ↦ g (X (φ i) ω)) -
      outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω))| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  have hm_bound : (2 * ‖f‖ + 1) * (1 / (m + 1 : ℝ)) < ε / 6 := by
    have hpos : 0 < 2 * ‖f‖ + 1 := by positivity
    have := mul_lt_mul_of_pos_left hm hpos
    have hsimp : (2 * ‖f‖ + 1) * (ε / (6 * (2 * ‖f‖ + 1))) = ε / 6 := by field_simp
    linarith
  have htri := dist_triangle4_right
    (outerIntegral (μ (φ i)) (fun ω ↦ f (X (φ i) ω)))
    (outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
    (outerIntegral (μ (φ i)) (fun ω ↦ g (X (φ i) ω)))
    (outerIntegral (μ (φ j)) (fun ω ↦ g (X (φ j) ω)))
  simp only [Real.dist_eq] at htri ⊢
  linarith

/-- Under asymptotic measurability, a pointwise limit of outer integrals is realized by a linear
functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ`. -/
private theorem exists_linearMap_of_tendsto_outerIntegral {Ωn : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ωn n → E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hmeas : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)) -
      innerIntegral (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 0))
    (l : (E →ᵇ ℝ) → ℝ)
    (hl : ∀ f : E →ᵇ ℝ, Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
      atTop (𝓝 (l f))) :
    ∃ L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ, ∀ f : E →ᵇ ℝ,
      Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω))) atTop (𝓝 (L f)) := by
  have hl_neg (f : E →ᵇ ℝ) : l (-f) = -l f := by
    have hinner : Tendsto (fun j ↦ innerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
        atTop (𝓝 (l f)) := by
      simpa using (hl f).sub ((hmeas f).comp hφ.tendsto_atTop)
    have hneg : Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ (-f) (X (φ j) ω)))
        atTop (𝓝 (-l f)) := by
      simpa [innerIntegral_def, Pi.neg_def] using hinner.neg
    exact tendsto_nhds_unique (hl (-f)) hneg
  have hl_add_le (f g : E →ᵇ ℝ) : l (f + g) ≤ l f + l g :=
    le_of_tendsto_of_tendsto (hl (f + g)) ((hl f).add (hl g)) <| .of_forall fun j ↦ by
      simpa only [FunLike.coe_add, Pi.add_apply, Pi.add_def] using
        outerIntegral_add_le (f.exists_comp_le (μ (φ j)) (X (φ j)))
          (g.exists_comp_le (μ (φ j)) (X (φ j)))
          ⟨_, integrable_const _, ae_of_all _ fun ω ↦ f.neg_norm_le_apply (X (φ j) ω)⟩
          ⟨_, integrable_const _, ae_of_all _ fun ω ↦ g.neg_norm_le_apply (X (φ j) ω)⟩
  have hl_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : E →ᵇ ℝ) : l (c • f) = c * l f := by
    have h := (hl f).const_mul c
    have h' : (fun j ↦ c * outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω))) =
        (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ (c • f) (X (φ j) ω))) := by
      ext j
      rw [← outerIntegral_const_mul (μ (φ j)) hc]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [h'] at h
    exact tendsto_nhds_unique (hl (c • f)) h
  refine ⟨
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
          ring },
    fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk] using hl f⟩

/-- Extracting a subsequence along which `outerIntegral (μ (φ j)) (f ∘ X (φ j))` converges for
every `f : E →ᵇ ℝ` to a tight positive linear functional `L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ`. -/
private theorem exists_linearMap_tendsto_outerIntegral {Ωn : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωn n)] {μ : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ωn n → E) (htight : IsAsymptoticallyTight X atTop μ)
    (hmeas : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)) -
      innerIntegral (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ L : (E →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (∀ f : E →ᵇ ℝ, Tendsto (fun j ↦ outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)))
        atTop (𝓝 (L f))) ∧
      (∀ f : E →ᵇ ℝ, 0 ≤ f → 0 ≤ L f) ∧
      (∀ ε > 0, ∃ K : Set E, IsCompact K ∧
        ∀ f : E →ᵇ ℝ, 0 ≤ f → (∀ x, f x ≤ 1) → (∀ x ∈ K, f x = 0) → L f ≤ ε) := by
  choose K hK_comp hK_ne hK_tail using fun m : ℕ ↦
    isAsymptoticallyTight_iff.1 htight (1 / (m + 1 : ℝ)) (by positivity)
  obtain ⟨ℱ, hℱ_count, hℱ_approx⟩ := BoundedContinuousFunction.exists_countable_approx_on_compacts
    K hK_comp fun m ↦ (hK_comp m).isSeparable.secondCountableTopology
  obtain ⟨φ, hφ, hφ_lim⟩ := hℱ_count.exists_strictMono_forall_tendsto
    (K := fun f ↦ Set.Icc (-‖f‖) ‖f‖) (fun _ _ ↦ isCompact_Icc)
    (g := fun n f ↦ outerIntegral (μ n) (fun ω ↦ f (X n ω)))
    fun n f _ ↦ abs_le.1 (f.abs_outerIntegral_comp_le_norm (X n))
  choose l hl using fun f : E →ᵇ ℝ ↦
    exists_tendsto_outerIntegral_of_dense hK_comp hK_ne hK_tail hℱ_approx hφ
      (fun g hg ↦ let ⟨c, _, hc⟩ := hφ_lim g hg; ⟨c, hc⟩) f
  obtain ⟨L, hL⟩ := exists_linearMap_of_tendsto_outerIntegral hφ hmeas l hl
  refine ⟨φ, hφ, L, hL, fun f hf ↦ ge_of_tendsto' (hL f) fun j ↦
      outerIntegral_nonneg (ae_of_all _ fun ω ↦ hf (X (φ j) ω)), fun ε hε ↦ ?_⟩
  obtain ⟨Kε, hKε_comp, hKε_ne, hKε_tail⟩ := isAsymptoticallyTight_iff.1 htight ε hε
  refine ⟨Kε, hKε_comp, fun f hf hf1 hfK ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hdiff⟩ := hKε_comp.exists_pos_abs_outerIntegral_sub_le hKε_ne
    f 0 fun x hx ↦ by simpa [hfK x hx] using hη
  have hfn : ‖f‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x; rw [Real.norm_eq_abs, abs_of_nonneg (by simpa using hf x)]; exact hf1 x
  have hev : ∀ᶠ j in atTop, outerIntegral (μ (φ j)) (fun ω ↦ f (X (φ j) ω)) ≤ ε + η := by
    filter_upwards [hφ.tendsto_atTop.eventually (hKε_tail δ hδ)] with j hj
    have hd := (le_abs_self _).trans (hdiff (μ (φ j)) (X (φ j)))
    simp only [FunLike.coe_zero, Pi.zero_apply, outerIntegral_zero, sub_zero,
      probReal_univ, mul_one] at hd
    have hmul : ‖f‖ * (μ (φ j)).real {ω | δ ≤ Metric.infDist (X (φ j) ω) Kε} ≤ ε :=
      (mul_le_mul hfn hj measureReal_nonneg zero_le_one).trans (by simp)
    linarith
  exact le_of_tendsto (hL f) hev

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
  obtain ⟨φ, hφ, Λ, hΛ_lim, hΛ_pos, hΛ_tight⟩ :=
    exists_linearMap_tendsto_outerIntegral X htight hmeas
  obtain ⟨L, _, _, hL_tight, hL_int⟩ :=
    LinearMap.exists_isTightMeasureSet_integral_eq Λ hΛ_pos hΛ_tight
  have hconv : TendstoInOuterDistribution (fun j ↦ X (φ j)) atTop L (fun j ↦ μ (φ j)) :=
    tendstoInOuterDistribution_iff.2 fun f ↦ by rw [hL_int f]; exact hΛ_lim f
  exact ⟨φ, hφ, L, hconv.isProbabilityMeasure, hL_tight, hconv⟩

end TauCeti
