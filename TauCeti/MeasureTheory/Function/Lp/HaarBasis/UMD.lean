/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Probability.Martingale.Burkholder.Simple
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# UMD bounds for Banach-valued Haar sums

A UMD cube bound controls phase changes of the individual cancellative Haar components
on the unit interval with the same constant. The phases may differ between intervals
in the same generation. The estimates apply to arbitrary finite vector coefficients,
and therefore to the Haar coefficients of Bochner functions.

The constant component is omitted. This is the form needed for cancellative Haar
expansions and shifts, and isolates the mean-zero part of the Haar decomposition.
The paths reveal one dyadic split at a time. Their estimates use the finite-tree
Burkholder envelope `TauCeti.UMD.burkholderEnvelope` and conditional Jensen in
`TauCeti.ZigzagConcave.eLpNorm_simple_martingale_transform_restrict_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} {C : ℝ≥0}

private def haarTerm (N k : ℕ) (hk : k < N) (z : E) :
    @SimpleFunc I (dyadicFiltration N) E := by
  letI : MeasurableSpace I := dyadicFiltration N
  exact if k = 0 then SimpleFunc.const I z else
    SimpleFunc.piecewise (dyadicCell (2 * k))
      (measurableSet_dyadicFiltration_dyadicCell (by omega)) (SimpleFunc.const I z) 0 -
    SimpleFunc.piecewise (dyadicCell (2 * k + 1))
      (measurableSet_dyadicFiltration_dyadicCell (by omega)) (SimpleFunc.const I z) 0

private theorem haarTerm_apply (N k : ℕ) (hk : k < N) (z : E) (x : I) :
    haarTerm N k hk z x = haarFun k x • z := by
  by_cases hk0 : k = 0
  · simp [haarTerm, hk0]
  · simp only [haarTerm, hk0, ↓reduceIte, FunLike.coe_sub,
      SimpleFunc.coe_piecewise, SimpleFunc.coe_const, FunLike.coe_zero,
      Pi.sub_apply, haarFun_of_ne_zero hk0]
    simp [Set.piecewise, Set.indicator, sub_smul]

private def haarPath (v : ℕ → E) (N : ℕ) :
    @SimpleFunc I (dyadicFiltration (N + 1)) E :=
  ∑ k : Fin N, haarTerm (N + 1) (k + 1) (by omega) (v (k + 1))

private theorem coe_haarPath (v : ℕ → E) (N : ℕ) :
    ⇑(haarPath v N) = fun x ↦
      ∑ k ∈ Finset.range N, haarFun (k + 1) x • v (k + 1) := by
  ext x
  calc
    _ = ∑ k : Fin N, haarFun (k + 1) x • v (k + 1) := by
      simp [haarPath, haarTerm_apply]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ haarFun (k + 1) x • v (k + 1)) N

private theorem haarPath_succ (v : ℕ → E) (N : ℕ) (x : I) :
    haarPath v (N + 1) x = haarPath v N x + haarFun (N + 1) x • v (N + 1) := by
  simp [coe_haarPath, Finset.sum_range_succ]

variable [CompleteSpace E]

private theorem integral_haarPath_succ_sub (v : ℕ → E) (N : ℕ) (A : Set I)
    (hA : MeasurableSet[dyadicFiltration (N + 1)] A) :
    ∫ x in A, (haarPath v (N + 1) x - haarPath v N x) = 0 := by
  simp only [haarPath_succ, add_sub_cancel_left, integral_smul_const]
  have h := setIntegral_condExp (dyadicFiltration.le (N + 1))
    ((memLp_haarFun 1 (N + 1)).integrable le_rfl) hA
  rw [setIntegral_congr_ae (dyadicFiltration.le _ A hA)
    ((condExp_haarFun (Nat.succ_pos N)).mono fun x hx _ ↦ hx)] at h
  simp only [Pi.zero_apply, integral_zero] at h
  rw [← h, zero_smul]

private theorem eLpNorm_sum_range_haarFun_phase_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (v : ℕ → E) (N : ℕ) (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ Finset.range N,
      haarFun (k + 1) x • c (k + 1) • v (k + 1)) p volume ≤
      C * eLpNorm (fun x : I ↦ ∑ k ∈ Finset.range N,
        haarFun (k + 1) x • v (k + 1)) p volume := by
  have hpos := ENNReal.toReal_pos hp0 hp
  have hC' : UMD.CubeBound 𝕜 E (.ofReal p.toReal) C := by
    rwa [ENNReal.ofReal_toReal hp]
  let F : Filtration ℕ (inferInstance : MeasurableSpace I) :=
    ⟨fun n ↦ dyadicFiltration (n + 1),
      fun _ _ h ↦ dyadicFiltration.mono (Nat.add_le_add_right h 1),
      fun n ↦ dyadicFiltration.le (n + 1)⟩
  have hU := hC'.zigzagConcave_burkholderEnvelope hpos
  have h := hU.eLpNorm_simple_martingale_transform_restrict_le (μ := (volume : Measure I))
      (F := F)
      (f := haarPath v) (g := haarPath (fun k ↦ c k • v k))
      (c := fun n ↦ @SimpleFunc.const I 𝕜 (dyadicFiltration (n + 1)) (c (n + 1))) hp C
      (hC'.le_burkholderEnvelope hpos) (a := 0) (b := N) (Nat.zero_le _)
      (fun n _ _ A hA _ ↦ integral_haarPath_succ_sub v n A hA)
      (s := Set.univ) MeasurableSet.univ (measure_lt_top _ _)
      (fun n _ _ ↦ .of_forall fun _ ↦ hc (n + 1))
      (fun n _ _ ↦ .of_forall fun x ↦ by
        simp only [haarPath_succ, add_sub_cancel_left, SimpleFunc.const_apply]
        rw [smul_comm])
      (by simp [coe_haarPath, hC'.burkholderEnvelope_zero hpos])
  simpa only [Measure.restrict_univ, coe_haarPath] using h

omit [CompleteSpace E] in
private theorem sum_range_haarFun_indicator (s : Finset ℕ) (hs : 0 ∉ s)
    (v : ℕ → E) (x : I) :
    (∑ k ∈ Finset.range (s.sup id),
      if k + 1 ∈ s then haarFun (k + 1) x • v (k + 1) else 0) =
      ∑ k ∈ s, haarFun k x • v k := by
  classical
  have hsub : s ⊆ Finset.Ico 1 (s.sup id + 1) := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨by have := ne_of_mem_of_not_mem hk hs; omega,
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have h := Finset.sum_subset hsub (f := fun k ↦
    if k ∈ s then haarFun k x • v k else 0) (by intro k _ hk; simp [hk])
  calc
    _ = ∑ k ∈ Finset.Ico 1 (s.sup id + 1),
        if k ∈ s then haarFun k x • v k else 0 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    _ = ∑ k ∈ s, if k ∈ s then haarFun k x • v k else 0 := h.symm
    _ = _ := Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk

/-- A UMD cube bound controls all finite cancellative Haar multipliers with coefficients
in the scalar unit disk, with no change in constant. In particular arbitrary components
may be suppressed, and different intervals in one generation may have different phases. -/
theorem _root_.TauCeti.UMD.CubeBound.eLpNorm_sum_haarFun_smul_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (s : Finset ℕ) (hs : 0 ∉ s) (v : ℕ → E) (a : ℕ → 𝕜)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • v k) p volume ≤
      C * eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • v k) p volume := by
  classical
  have hm (k : ℕ) : MemLp (fun x : I ↦ haarFun k x • v k) p volume := by
    exact (memLp_haarFun ∞ k).smul (memLp_const (p := p) (v k))
  have heq (b : ℕ → 𝕜) :
      (∑ k ∈ s, b k • (fun x : I ↦ haarFun k x • v k)) =
        fun x ↦ ∑ k ∈ s, haarFun k x • b k • v k := by
    ext x
    simp [smul_comm (b _) (_ : ℝ)]
  have hphase (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) :
      eLpNorm (∑ k ∈ s, c k • (fun x : I ↦ haarFun k x • v k)) p volume ≤
        C * eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • v k) p volume := by
    have h := eLpNorm_sum_range_haarFun_phase_le hC (zero_lt_one.trans_le hp1).ne' hp
      (fun k ↦ if k ∈ s then v k else 0) (s.sup id) c hc
    simp_rw [smul_ite, smul_zero] at h
    simp_rw [sum_range_haarFun_indicator s hs (fun k ↦ c k • v k),
      sum_range_haarFun_indicator s hs v] at h
    simpa only [heq] using h
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp1
    (s := s) (fun k _ ↦ hm k) hphase (t := 1) ha
  simpa only [ENNReal.coe_one, one_mul, heq] using h

/-- Finite contractive multipliers of the Haar coefficients of a mean-zero Bochner
function have norm at most its UMD cube bound times the input norm. No common
phase or common cutoff is required within a generation. -/
theorem _root_.TauCeti.UMD.CubeBound.eLpNorm_sum_haarCoeff_le
    (hC : UMD.CubeBound 𝕜 E p C) (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : I → E} (hf : MemLp f p) (hmean : ∫ x, f x = 0)
    (s : Finset ℕ) (hs : 0 ∉ s) (a : ℕ → 𝕜) (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) :
    eLpNorm (fun x : I ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k) p volume ≤
      C * eLpNorm f p volume := by
  classical
  let t := Finset.Ico 1 (s.sup id + 1)
  have hsub : s ⊆ t := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨by have := ne_of_mem_of_not_mem hk hs; omega,
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have h := hC.eLpNorm_sum_haarFun_smul_le hp1 hp t (by simp [t])
    (haarCoeff f) (fun k ↦ if k ∈ s then a k else 0)
    (by intro k _; split_ifs with hk <;> simp [ha, hk])
  have hsum : (fun x : I ↦ ∑ k ∈ t,
      haarFun k x • (if k ∈ s then a k else 0) • haarCoeff f k) =
        fun x ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k := by
    ext x
    have heq := Finset.sum_subset hsub
      (f := fun k ↦ haarFun k x • (if k ∈ s then a k else 0) • haarCoeff f k)
      (by intro k _ hk; simp [hk])
    exact heq.symm.trans (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
  have hfull : (fun x : I ↦ ∑ k ∈ t, haarFun k x • haarCoeff f k) =
      fun x ↦ ∑ k ∈ Finset.range (s.sup id + 1), haarFun k x • haarCoeff f k := by
    ext x
    have heq := Finset.sum_range_add_sum_Ico
      (fun k ↦ haarFun k x • haarCoeff f k) (Nat.le_add_left 1 (s.sup id))
    simpa [t, hmean] using heq
  rw [hsum, hfull] at h
  apply h.trans
  gcongr
  exact eLpNorm_sum_range_haarFun_smul_haarCoeff_le hp1 hf _

end TauCeti.unitInterval
