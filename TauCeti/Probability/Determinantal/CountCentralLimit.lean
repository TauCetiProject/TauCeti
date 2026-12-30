/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.Determinantal.Spectral.Form
import TauCeti.Probability.Determinantal.Spectral.Count
import TauCeti.Probability.Distributions.PoissonBinomial.InfiniteCentralLimit
import TauCeti.Probability.GeneratingFunction.Complex

/-!
# The central limit theorem for counts of determinantal point processes

Let `N` be a determinantal point process with kernel `K`, and let `Wₙ` be bounded measurable windows
on each of which `K` has a spectral form (`TauCeti.SpectralForm`). If `Var N(Wₙ) → ∞`, then

`(N(Wₙ) − 𝔼 N(Wₙ)) / √Var N(Wₙ) → N(0, 1)` in distribution.

Nothing else is assumed: neither a relation between the windows, nor a bound on the mean, nor
σ-finiteness of the reference measure.

By `TauCeti.IsDeterminantal.integral_pow_count_eq_tprod` the count `N(W)` has the generating
function `∏ₖ (1 − (1 − z) λₖ)` of a sum of independent Bernoulli variables with means `λₖ`, the
eigenvalues of the spectral form, countably many in general. The theorem is therefore the case of
such sums in the central limit theorem
`ProbabilityTheory.HasLaw.tendstoInDistribution_of_charFun_eq_tprod`.

## Main results

* `TauCeti.IsDeterminantal.tendstoInDistribution_count`: the central limit theorem for counts.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Theorem 4.6.1 (p. 72).
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 4.2.25.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### The count of a window with a spectral form -/

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → ℂ} {μ : Measure S} {W : Set S}

namespace IsDeterminantal

/-- A bounded window with a spectral form has a part on which `μ` is σ-finite, which has a spectral
form and almost surely contains all points of the process in the window. -/
private theorem exists_subset_sigmaFinite (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    ∃ W' ⊆ W, MeasurableSet W' ∧ SigmaFinite (μ.restrict W') ∧ Nonempty (SpectralForm K μ W') ∧
      ∀ᵐ ω ∂P, (N ω).count W' = (N ω).count W := by
  -- the diagonal is integrable over `W`, so it vanishes outside a σ-finite part
  obtain ⟨T, hT, hT0, hσ⟩ :=
    (F.integrable_re_apply_self hW).aefinStronglyMeasurable.exists_set_sigmaFinite
  rw [Filter.EventuallyEq, Measure.restrict_restrict hT.compl, ae_restrict_iff' (hT.compl.inter hW)]
    at hT0
  have h0 : ∀ᵐ x ∂μ, x ∈ W \ T → RCLike.re (K x x) = 0 :=
    hT0.mono fun x hx hxW ↦ hx ⟨hxW.2, hxW.1⟩
  rw [Measure.restrict_restrict hT, inter_comm] at hσ
  obtain ⟨F', -⟩ := F.exists_eigenvalue_eq_of_subset (inter_subset_left (t := T))
    (by simpa using h0)
  refine ⟨W ∩ T, inter_subset_left, hW.inter hT, hσ, ⟨F'⟩, ?_⟩
  filter_upwards [h.ae_count_eq_zero_of_ae_re_apply_self_eq_zero (hW.diff hT)
    (hWc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) h0] with ω hω
  rw [← inter_union_sdiff W T, (N ω).count_union disjoint_sdiff_inter.symm (hW.diff hT), hω,
    add_zero, inter_union_sdiff]

/-- The count `N(W)` of a bounded window with a spectral form has the mean, the variance and the
characteristic function of a sum of independent Bernoulli variables. -/
private theorem exists_charFun_count_eq_tprod (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (F : SpectralForm K μ W) :
    ∃ p : ℕ → unitInterval, Summable (fun k ↦ (p k : ℝ)) ∧
      ∫ ω, (((N ω).count W).toNat : ℝ) ∂P = ∑' k, (p k : ℝ) ∧
      variance (fun ω ↦ (((N ω).count W).toNat : ℝ)) P = ∑' k, (p k : ℝ) * (1 - p k) ∧
      ∀ t, charFun (P.map fun ω ↦ (((N ω).count W).toNat : ℝ)) t =
        ∏' k, (1 - (p k : ℂ) + p k * cexp (I * t)) := by
  obtain ⟨W', hW'W, hW', hσ, ⟨F'⟩, hcount⟩ := h.exists_subset_sigmaFinite hW hWc F
  have hWc' : IsCompact (closure W') :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono hW'W)
  replace hcount : (fun ω ↦ (((N ω).count W).toNat : ℝ)) =ᵐ[P]
      fun ω ↦ (((N ω).count W').toNat : ℝ) := hcount.mono fun ω hω ↦ by simp only [hω]
  rw [integral_congr_ae hcount, variance_congr hcount, Measure.map_congr hcount]
  have hm : Measurable fun ω ↦ ((N ω).count W').toNat :=
    (PointMeasure.measurable_comp_toNat_count hW' id).comp h.measurable
  refine ⟨fun k ↦ ⟨F'.eigenvalue k, F'.eigenvalue_nonneg k, h.eigenvalue_le_one hW' hWc' F' k⟩,
    F'.summable_eigenvalue, ?_, h.variance_count_eq_tsum hW' hWc' F', fun t ↦ ?_⟩
  · have hmean := (h.restrict hW').integral_count hW' hWc'
    simp only [PointMeasure.count_restrict_self, Measure.restrict_restrict_of_subset subset_rfl]
      at hmean
    rw [hmean, F'.setIntegral_re_apply_self hW']
  · have hmap : (P.map fun ω ↦ ((N ω).count W').toNat).map (Nat.cast : ℕ → ℝ) =
        P.map fun ω ↦ (((N ω).count W').toNat : ℝ) := Measure.map_map measurable_from_nat hm
    rw [← hmap, Measure.charFun_map_natCast, integral_map hm.aemeasurable (by fun_prop),
      h.integral_pow_count_eq_tprod hW' hWc' F']
    refine tprod_congr fun k ↦ ?_
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [mul_comm (t : ℂ)]
    ring

/-! ### The central limit theorem for counts -/

/-- **The central limit theorem for counts of a determinantal point process**: along bounded
windows `Wₙ` on each of which the kernel has a spectral form and for which `Var N(Wₙ) → ∞`, the
normalized count `(N(Wₙ) − 𝔼 N(Wₙ)) / √Var N(Wₙ)` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_count [IsProbabilityMeasure P] {W : ℕ → Set S}
    (h : IsDeterminantal P N K μ) (hW : ∀ n, MeasurableSet (W n))
    (hWc : ∀ n, IsCompact (closure (W n))) (hF : ∀ n, Nonempty (SpectralForm K μ (W n)))
    (hvar : Tendsto (fun n ↦ variance (fun ω ↦ (((N ω).count (W n)).toNat : ℝ)) P) atTop atTop) :
    TendstoInDistribution
      (fun n ω ↦ ((((N ω).count (W n)).toNat : ℝ) - ∫ ω', (((N ω').count (W n)).toNat : ℝ) ∂P) /
        √(variance (fun ω' ↦ (((N ω').count (W n)).toNat : ℝ)) P))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  choose p hs hmean hvareq hchar using fun n ↦
    h.exists_charFun_count_eq_tprod (hW n) (hWc n) (hF n).some
  simp only [hmean, hvareq] at hvar ⊢
  exact HasLaw.id.tendstoInDistribution_of_charFun_eq_tprod (fun n ↦ hasLaw_map
    ((PointMeasure.measurable_comp_toNat_count (hW n) (Nat.cast : ℕ → ℝ)).comp
      h.measurable).aemeasurable) hs hchar hvar

end IsDeterminantal

end TauCeti
