/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.JointCountLaw
public import TauCeti.Probability.RandomMeasure.CountLaw
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Uniqueness of the law of a determinantal point process

A determinantal point process with an almost everywhere positive semidefinite kernel `K` has a
law determined by `K` and the reference measure `μ`: two such processes, possibly on different
probability spaces, have the same law on point measures. More precisely, two determinantal point
processes with respect to `μ` have the same law exactly when their kernels have the same
determinants `det [K (xᵢ, xⱼ)]` at almost every tuple, provided one of the kernels is almost
everywhere positive semidefinite. With `N = id` this says that a law on
point measures is determined by its kernel. No integrability of the diagonal of `K` is assumed.

The joint law of the counts on pairwise disjoint bounded windows on which the diagonal of `K` has
finite integral is a joint count law of `K` (`TauCeti.IsDeterminantal.isJointCountLaw_map`). Its
generating function at `z` in the closed unit polydisc is the Fredholm determinant
`det(I + K M_g)` on the union of the windows, where `M_g` is multiplication by
`g = ∑ⱼ (z j - 1) 1_{B j}`; the exponential moments of the counts, which come from Hadamard's
inequality, make this expansion converge. A law on `ℕᵐ` is determined by its generating function
(`TauCeti.IsJointCountLaw.unique`), so the joint count laws of the two processes agree. The counts
of windows with compact closure are finite, so this is also the equality of the joint laws of the
counts in `ℕ∞`. On a σ-compact R₁ space whose open sets are measurable, the sets
`closure (compactCovering S n) ∩ spanningSets ν n`, where `ν` is `μ` with density the positive part
of the real part of the diagonal of `K`, form an increasing measurable exhaustion by windows with
compact closure on which the diagonal of `K` has finite integral. Joint count laws on windows
inside a member of such an exhaustion determine the law of a point process
(`TauCeti.PointMeasure.map_eq_of_forall_map_count_eq_of_exhaustion`).

## Main results

* `TauCeti.IsDeterminantal.map_eq_map`: two determinantal point processes with the same almost
  everywhere positive semidefinite kernel have the same law.
* `TauCeti.IsDeterminantal.map_eq_map_iff_ae_det_eq`: two determinantal point processes have the
  same law if and only if their kernel determinants agree almost everywhere.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, Lemma 4.2.6,
  pp. 52–53, and Remark 1.2.4, p. 9.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Corollary 5.1.14, p. 233.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), Theorem 2.
-/

public section

open MeasureTheory

namespace TauCeti.IsDeterminantal

variable {Ω Ω' S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [TopologicalSpace S] [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'}
  {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- On a σ-compact R₁ space whose open sets are measurable, with a σ-finite reference measure `μ`,
there is an increasing sequence of measurable windows with compact closure, covering the space, on
which the diagonal of the kernel `K` has finite integral. -/
private theorem exists_windows_lintegral_diag_ne_top [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] (K : S → S → 𝕜) (μ : Measure S) [SigmaFinite μ] :
    ∃ W : ℕ → Set S, (∀ n, MeasurableSet (W n)) ∧ (∀ n, IsCompact (closure (W n))) ∧
      (∀ n, ∫⁻ x in W n, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ⊤) ∧ Monotone W ∧
        ⋃ n, W n = Set.univ := by
  -- Cut the closures of a compact covering with the spanning sets of the measure `ν` that has the
  -- positive part of the real part of the diagonal of `K` as density.
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (RCLike.re (K x x))
  have hmono : Monotone fun n ↦ closure (compactCovering S n) :=
    (monotone_closure S).comp (compactCovering_subset S)
  have hm (n : ℕ) : MeasurableSet (closure (compactCovering S n) ∩ spanningSets ν n) :=
    isClosed_closure.measurableSet.inter (measurableSet_spanningSets ν n)
  refine ⟨fun n ↦ closure (compactCovering S n) ∩ spanningSets ν n, hm,
    fun n ↦ (isCompact_compactCovering S n).closure.closure_of_subset Set.inter_subset_left,
    fun n ↦ ?_, hmono.inter (monotone_spanningSets ν), ?_⟩
  · rw [← withDensity_apply _ (hm n)]
    exact ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne
  · rw [Set.iUnion_inter_of_monotone hmono (monotone_spanningSets ν),
      iUnion_closure_compactCovering, iUnion_spanningSets, Set.inter_univ]

/-- **Uniqueness of the law of a determinantal point process** (HKPV Lemma 4.2.6; BBK
Corollary 5.1.14). On a σ-compact R₁ space whose open sets are measurable, with a σ-finite
reference measure `μ`, two determinantal point processes `N` and `N'`, on possibly different
probability spaces, with the same almost everywhere positive semidefinite kernel `K` have the same
law. -/
theorem map_eq_map [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S] [SigmaFinite μ]
    (h : IsDeterminantal P N K μ) (h' : IsDeterminantal P' N' K μ) (hK : IsAEPSDKernel K μ) :
    P.map N = P'.map N' := by
  -- The laws are determinantal as identity processes on point measures, so it suffices to show
  -- that two such laws `L` and `L'` agree.
  have hL := h.map
  have hL' := h'.map
  generalize P.map N = L at hL ⊢
  generalize P'.map N' = L' at hL' ⊢
  have := hL.isProbabilityMeasure
  rw [← Measure.map_id (μ := L), ← Measure.map_id (μ := L')]
  -- Test windows inside an exhaustion by relatively compact sets on which the diagonal of `K` has
  -- finite integral.
  obtain ⟨W, hWm, hWc, hWfin, hWmono, hWU⟩ := exists_windows_lintegral_diag_ne_top K μ
  refine PointMeasure.map_eq_of_forall_map_count_eq_of_exhaustion hWm hWmono hWU
    measurable_id.aemeasurable measurable_id.aemeasurable fun m B hBm ⟨n, hsub⟩ hd ↦ ?_
  have hBc (j : Fin m) : IsCompact (closure (B j)) :=
    (hWc n).closure_of_subset ((hsub j).trans subset_closure)
  have hfin (j : Fin m) : ∫⁻ x in B j, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ⊤ :=
    ((lintegral_mono_set (hsub j)).trans_lt (hWfin n).lt_top).ne
  -- The counts of the windows are finite, so they are the casts of their natural-number values,
  -- whose joint law is a joint count law of `K` on the windows.
  have hcast (L₀ : Measure (PointMeasure S)) :
      L₀.map (fun ξ j ↦ ξ.count (B j)) =
        (L₀.map fun ξ j ↦ (ξ.count (B j)).toNat).map fun a j ↦ (a j : ℕ∞) := by
    have hX : Measurable fun (ξ : PointMeasure S) j ↦ (ξ.count (B j)).toNat :=
      Measurable.of_eval fun j ↦ PointMeasure.measurable_comp_toNat_count (hBm j) id
    rw [Measure.map_map (measurable_of_countable _) hX]
    congr 1
    funext ξ j
    exact (ENat.natCast_toNat (ξ.count_lt_top (hBc j)).ne).symm
  exact (hcast L).trans <| ((hL.isJointCountLaw_map hK hBm hBc hd hfin).unique
    (hL'.isJointCountLaw_map hK hBm hBc hd hfin) ▸ hcast L').symm

/-- **Equality of the laws of determinantal point processes.** On a σ-compact R₁ space whose open
sets are measurable, with a σ-finite reference measure `μ`, two determinantal point processes with
kernels `K` and `K'`, the first almost everywhere positive semidefinite, have the same law if and
only if `det [K (xᵢ, xⱼ)] = det [K' (xᵢ, xⱼ)]` at `μⁿ`-almost every `n`-tuple, for every `n`. -/
theorem map_eq_map_iff_ae_det_eq [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [SigmaFinite μ] {K' : S → S → 𝕜} (h : IsDeterminantal P N K μ)
    (h' : IsDeterminantal P' N' K' μ) (hK : IsAEPSDKernel K μ) :
    P.map N = P'.map N' ↔ ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ((Matrix.of K).submatrix x x).det = ((Matrix.of K').submatrix x x).det := by
  refine ⟨fun hlaw n ↦ ?_, fun hdet ↦ h.map_eq_map
    (h'.of_ae_det_eq h.measurable_kernel hdet) hK⟩
  -- The measures with the two kernel determinants as densities agree on the boxes with pairwise
  -- disjoint bounded sides, on which they are the factorial count moments of the common law.
  have hρ {K : S → S → 𝕜} (hKm : Measurable (Function.uncurry K)) : Measurable fun x : Fin n → S ↦
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) :=
    (RCLike.continuous_re.measurable.comp (measurable_det_submatrix hKm)).ennreal_ofReal
  obtain ⟨W, hWm, hWc, hWfin, hWmono, hWU⟩ := exists_windows_lintegral_diag_ne_top K μ
  have heq : (Measure.pi fun _ : Fin n ↦ μ).withDensity
        (fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)) =
      (Measure.pi fun _ : Fin n ↦ μ).withDensity
        fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K').submatrix x x).det) := by
    refine Measure.ext_of_pairwise_disjoint_boxes hWm hWmono hWU (fun k ↦ ?_)
      fun k m B c hB hsub hd ↦ ?_
    · rw [withDensity_apply _ (.univ_pi fun _ ↦ hWm k)]
      exact ((hK.setLIntegral_ofReal_re_det_le_prod h.measurable_kernel _).trans_lt
        (ENNReal.prod_lt_top fun _ _ ↦ (hWfin k).lt_top)).ne
    · have hBc (j : Fin m) : IsCompact (closure (B j)) :=
        (hWc k).closure_of_subset ((hsub j).trans subset_closure)
      rw [withDensity_apply _ (.univ_pi fun i ↦ hB (c i)),
        withDensity_apply _ (.univ_pi fun i ↦ hB (c i)),
        ← h.map.lintegral_factorialCountMoment B c hB hBc hd,
        ← h'.map.lintegral_factorialCountMoment B c hB hBc hd, hlaw]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (hρ h.measurable_kernel).aemeasurable
    (hρ h'.measurable_kernel).aemeasurable).1 heq, h.ae_det_nonneg n, h'.ae_det_nonneg n]
    with x hx h0 h0'
  rw [RCLike.nonneg_iff] at h0 h0'
  exact RCLike.ext ((ENNReal.ofReal_eq_ofReal_iff h0.1 h0'.1).1 hx) (h0.2.trans h0'.2.symm)

end TauCeti.IsDeterminantal
