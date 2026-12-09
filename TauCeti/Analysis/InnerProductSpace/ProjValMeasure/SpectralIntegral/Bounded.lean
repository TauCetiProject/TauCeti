/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.ClosedGraph
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Bounds on the original spectral-integral domain

An everywhere-defined spectral integral has a nonnegative uniform action bound.
Null norm superlevels characterize when the maximal spectral integral can be
replaced by an everywhere-defined bounded operator.
Uniform original-domain bounds are equivalent to null norm superlevels.
Under either condition, the original partial operator equals its bounded truncation;
its maximal domain is entire. All real thresholds and the zero Hilbert space are included.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS GSM 99, 2009, §3.1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265,
  2012, Chapter 4.
* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

open Filter MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An everywhere-defined spectral integral admits a nonnegative uniform bound
on its original domain, including the zero Hilbert space. -/
theorem exists_norm_spectralIntegral_le_of_domain_eq_top (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (hfull : (P.spectralIntegral f hf).domain = ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖ := by
  obtain ⟨C, hC⟩ := LinearPMap.exists_continuousLinearMap_eq_toPMap_of_domain_eq_top
    (P.isClosed_spectralIntegral hf) hfull
  refine ⟨‖C‖, norm_nonneg C, fun x => ?_⟩
  have hCx : P.spectralIntegral f hf x = C (x : H) := by
    exact (LinearPMap.congr_fun hC x.property Submodule.mem_top).trans
      (LinearMap.toPMap_apply (C : H →ₗ[ℂ] H) ⊤ ⟨(x : H), Submodule.mem_top⟩)
  rw [hCx]
  exact C.le_opNorm (x : H)

private theorem ae_eq_truncate_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0) :
    f =ᶠ[P.ae] BoundedBorelFunction.truncate f hf M := by
  have hconull : ∀ᶠ t in P.ae, t ∉ {u | M < ‖f u‖} :=
    (P.proj_eq_zero_iff_compl_mem_ae _ _).1 hnull
  have hae : ∀ᶠ t in P.ae, ‖f t‖ ≤ M := hconull.mono fun t ht => by
    simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] using ht
  filter_upwards [hae] with t ht
  have ht' : t ∈ {y | ‖f y‖ ≤ M} := ht
  rw [BoundedBorelFunction.truncate_apply, Set.indicator_of_mem ht']

private theorem proj_eq_zero_of_all_eq_zero (P : ProjValMeasure X H)
    (hz : ∀ x : H, x = 0) (B : Set X) (hB : MeasurableSet B) : P.proj B hB = 0 := by
  ext x
  simpa only [zero_apply] using hz (P.proj B hB x)

private theorem all_eq_zero_of_proj_univ_eq_zero (P : ProjValMeasure X H)
    (hzero : P.proj Set.univ MeasurableSet.univ = 0) : ∀ x : H, x = 0 := by
  have hid : (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) = 0 := by
    simpa only [P.proj_univ] using hzero
  intro x
  simpa using congrArg (fun C : H →L[ℂ] H => C x) hid

/-- A null norm superlevel identifies the original partial operator with its bounded truncation.
The real threshold may be negative. -/
theorem spectralIntegral_eq_integral_truncate_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0) :
    P.spectralIntegral f hf =
      (P.integral (BoundedBorelFunction.truncate f hf M)).toPMap ⊤ := by
  have heq := P.ae_eq_truncate_of_proj_norm_gt_eq_zero hf M hnull
  exact (P.spectralIntegral_congr_ae hf
    (BoundedBorelFunction.truncate f hf M).measurable heq).trans
      (P.spectralIntegral_coe_boundedBorelFunction _)

/-- A null norm superlevel makes the original maximal domain entire. -/
theorem spectralIntegral_domain_eq_top_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0) :
    (P.spectralIntegral f hf).domain = ⊤ := by
  rw [P.spectralIntegral_eq_integral_truncate_of_proj_norm_gt_eq_zero hf M hnull,
    LinearMap.toPMap_domain]

/-- A null norm superlevel gives the uniform action bound on the original domain,
including a negative threshold and the zero Hilbert space. -/
theorem norm_spectralIntegral_le_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0)
    (x : (P.spectralIntegral f hf).domain) :
    ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖ := by
  by_cases hM : 0 ≤ M
  · let g := BoundedBorelFunction.truncate f hf M
    have heq := P.ae_eq_truncate_of_proj_norm_gt_eq_zero hf M hnull
    have haction : P.spectralIntegral f hf x = P.integral g (x : H) :=
      P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction hf (P.ae_diag_of_ae (x : H) heq)
    rw [haction]
    exact (P.integral g).le_opNorm (x : H) |>.trans
      (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le P.integral g).trans
          (BoundedBorelFunction.norm_truncate_le hf hM)) (norm_nonneg _))
  · have hneg : M < 0 := lt_of_not_ge hM
    have hset : {t | M < ‖f t‖} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hneg.trans_le (norm_nonneg _)
    have hz := P.all_eq_zero_of_proj_univ_eq_zero (by simpa only [hset] using hnull)
    simp only [hz (P.spectralIntegral f hf x), hz (x : H), norm_zero, mul_zero, le_refl]

private theorem all_eq_zero_of_negative_uniform_bound
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) {M : ℝ} (hM : M < 0)
    (hbound : ∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖) : ∀ x : H, x = 0 := by
  have hD (x : (P.spectralIntegral f hf).domain) : (x : H) = 0 := by
    apply norm_eq_zero.mp
    by_contra hne
    have hpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hneg := mul_neg_of_neg_of_pos hM hpos
    have h := hbound x
    have hnonneg := norm_nonneg (P.spectralIntegral f hf x)
    linarith
  have hsub : ((P.spectralIntegral f hf).domain : Set H) ⊆ ({0} : Set H) := by
    intro x hx
    exact Set.mem_singleton_iff.mpr (hD ⟨x, hx⟩)
  intro x
  have hx := closure_mono hsub (P.dense_spectralIntegral_domain hf x)
  simpa only [isClosed_singleton.closure_eq, Set.mem_singleton_iff] using hx

private theorem proj_norm_window_eq_zero_of_uniform_bound
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) {M a b : ℝ}
    (ha : M < a)
    (hbound : ∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖) :
    P.proj {t | a ≤ ‖f t‖ ∧ ‖f t‖ ≤ b}
      ((measurableSet_le measurable_const hf.norm).inter
        (measurableSet_le hf.norm measurable_const)) = 0 := by
  by_cases hM : 0 ≤ M
  · let B := {t | a ≤ ‖f t‖ ∧ ‖f t‖ ≤ b}
    have hB : MeasurableSet B := (measurableSet_le measurable_const hf.norm).inter
      (measurableSet_le hf.norm measurable_const)
    ext x
    let y := P.proj B hB x
    have hy : y ∈ (P.spectralIntegral f hf).domain :=
      P.proj_mem_spectralIntegral_domain_of_bound hf hB
        (Filter.Eventually.of_forall fun t ht => ht.2)
    have hint : MeasureTheory.Integrable (fun t => ‖f t‖ ^ 2) (P.diag y) :=
      (P.mem_spectralIntegral_domain_iff_integrable_norm_sq hf y).1 hy
    have hae : ∀ᵐ t ∂P.diag y, a ^ 2 ≤ ‖f t‖ ^ 2 := by
      have hdiag : P.diag y = (P.diag x).restrict B := P.diag_proj B hB x
      rw [hdiag]
      filter_upwards [MeasureTheory.ae_restrict_mem hB] with t ht
      exact pow_le_pow_left₀ (hM.trans ha.le) ht.1 2
    have hlower : a ^ 2 * ‖y‖ ^ 2 ≤ ‖P.spectralIntegral f hf ⟨y, hy⟩‖ ^ 2 := by
      rw [P.norm_sq_spectralIntegral_apply hf]
      calc
        a ^ 2 * ‖y‖ ^ 2 = ∫ _, a ^ 2 ∂P.diag y := by
          simp only [MeasureTheory.integral_const, smul_eq_mul, P.diag_real_univ]
          ring
        _ ≤ ∫ t, ‖f t‖ ^ 2 ∂P.diag y :=
          MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _) hint hae
    have hupper : ‖P.spectralIntegral f hf ⟨y, hy⟩‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hbound ⟨y, hy⟩) 2
    have hz : y = 0 := by
      by_contra hne
      have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hsquare : a ^ 2 ≤ M ^ 2 := by
        by_contra hnot
        have hdiff : 0 < a ^ 2 - M ^ 2 := sub_pos.mpr (lt_of_not_ge hnot)
        have hprod := mul_pos hdiff hpos
        nlinarith [hlower.trans hupper]
      nlinarith
    exact hz
  · have hz := P.all_eq_zero_of_negative_uniform_bound hf (lt_of_not_ge hM) hbound
    exact P.proj_eq_zero_of_all_eq_zero hz _ _

/-- A uniform action bound on the original maximal domain is equivalent to nullity
of the norm superlevel, for every real threshold. -/
theorem norm_spectralIntegral_le_iff_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ) :
    (∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖) ↔
      P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0 := by
  constructor
  · intro hbound
    by_cases hM : 0 ≤ M
    · let B (i : ℕ × ℕ) :=
        {t | M + 1 / ((i.1 : ℝ) + 1) ≤ ‖f t‖ ∧ ‖f t‖ ≤ (i.2 : ℝ)}
      have hB (i : ℕ × ℕ) : MeasurableSet (B i) :=
        (measurableSet_le measurable_const hf.norm).inter
          (measurableSet_le hf.norm measurable_const)
      have hnull (i : ℕ × ℕ) : P.proj (B i) (hB i) = 0 := by
        apply P.proj_norm_window_eq_zero_of_uniform_bound hf _ hbound
        have hpos : 0 < 1 / ((i.1 : ℝ) + 1) := by positivity
        linarith
      have hunion : (⋃ i : ℕ × ℕ, B i) = {t | M < ‖f t‖} := by
        ext t
        simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨k, n⟩, ht⟩
          have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith [ht.1]
        · intro ht
          have hd : 0 < ‖f t‖ - M := sub_pos.mpr ht
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (‖f t‖ - M))
          obtain ⟨n, hn⟩ := exists_nat_ge ‖f t‖
          have hk' : 1 < (k : ℝ) * (‖f t‖ - M) := (div_lt_iff₀ hd).mp hk
          have hden : 0 < (k : ℝ) + 1 := by positivity
          have hrec : 1 / ((k : ℝ) + 1) ≤ ‖f t‖ - M :=
            (div_le_iff₀ hden).mpr (by nlinarith)
          refine ⟨(k, n), ?_⟩
          exact ⟨by linarith, hn⟩
      simpa only [hunion] using P.proj_iUnion_eq_zero B hB hnull
    · have hz := P.all_eq_zero_of_negative_uniform_bound hf (lt_of_not_ge hM) hbound
      exact P.proj_eq_zero_of_all_eq_zero hz _ _
  · intro hnull x
    exact P.norm_spectralIntegral_le_of_proj_norm_gt_eq_zero hf M hnull x

/-- The original maximal domain is entire exactly when the symbol has a
nonnegative PVM-essential bound. -/
theorem spectralIntegral_domain_eq_top_iff_exists_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f hf).domain = ⊤ ↔
      ∃ M : ℝ, 0 ≤ M ∧
        P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0 := by
  constructor
  · intro hfull
    obtain ⟨M, hM, hbound⟩ := P.exists_norm_spectralIntegral_le_of_domain_eq_top hf hfull
    exact ⟨M, hM, (P.norm_spectralIntegral_le_iff_proj_norm_gt_eq_zero hf M).mp hbound⟩
  · rintro ⟨M, _, hnull⟩
    exact P.spectralIntegral_domain_eq_top_of_proj_norm_gt_eq_zero hf M hnull

end TauCeti.ProjValMeasure
