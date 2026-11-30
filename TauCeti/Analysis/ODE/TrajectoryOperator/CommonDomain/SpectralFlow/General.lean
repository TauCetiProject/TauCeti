/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Neg
public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.SpectralFlow.ShiftPath
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Homotopy
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Bounds
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Perturbation
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.InvertiblePath
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.LocallyConstant.Preconnected
import TauCeti.Topology.Order.ProjIcc

/-!
# The general Robbin–Salamon index theorem over a compactly embedded domain

Let `ι : D →L[ℝ] H` be a compact operator from a Banach space into a real Hilbert space, and let
`A : ℝ → D →L[ℝ] H` be a continuous path of `ι`-symmetric operators
(`⟪A s x, ι y⟫ = ⟪ι x, A s y⟫`), converging to invertible operators `Bbot` and `Btop` at `-∞` and
`∞`, and differing from `Btop` on every bounded interval by operators bounded through `ι`. Then the
trajectory operator `D_A u = (ι ∘ u)' + A u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`) is Fredholm
(`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`).

This file proves the general **Robbin–Salamon spectral flow index theorem**:

* On a finite interval `[a, b]`, if `A` is continuous on `[a, b]`, symmetric through `ι`,
  invertible at the endpoints, and differs from `A a` on `[a, b]` by operators bounded through `ι`,
  then the index of `TauCeti.smoothSegmentPathLp (A a) (A b)` equals `SF(A; a, b)`
  (`index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_domainSpectralFlow` in
  `TauCeti.WeakDerivStep`).
* `ind(∂ₛ + A) = SF(A; a, b)` for every interval `[a, b]` outside which `A` is invertible
  (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`), and hence
  for all `a` far enough to the left and all `b` far enough to the right
  (`TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`).
* In the convention `∂ₛ - A` with coefficient `-A`, `ind(∂ₛ - A) = -SF(A; a, b)`
  (`index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg` and
  `eventually_index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg` in
  `TauCeti.WeakDerivStep`).
* When every crossing `t` (where `ker A t ≠ ⊥`) is regular, the index equals the sum of the
  crossing-form signatures
  (`index_familyDomainTrajectoryOperator_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm` in
  `TauCeti.WeakDerivStep`).

**Proof (staircase homotopy).** By localization
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_ae_eq_IccExtend`) and limit
invariance (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), the index of `D_A`
equals `modelIndex ι (A a) (A b)`, the index along the smooth segment `TauCeti.smoothSegmentPath`
from `A a` to `A b`. For any `t ∈ [a, b]` and any admissible shift `c` with `(A t - c • ι)`
invertible, consider the staircase defect

`Ψ t c = modelIndex ι (A a) (A t - c • ι) - SF(A; a, t) - SF(σ ↦ A t - (σ * c) • ι; 0, 1)`.

1. Along a fixed time `t`, `Ψ t c₁ = Ψ t c₂` for any two admissible shifts `c₁, c₂`: catenation of
   `modelIndex` isolates `modelIndex ι (A t - c₁ • ι) (A t - c₂ • ι)`, which equals
   `SF(σ ↦ A t - ((1 - σ) * c₁ + σ * c₂) • ι; 0, 1)` by the shift-path index formula
   (`eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow` in
   `TauCeti.WeakDerivStep`), and homotopy invariance around `[0, 1] × [0, 1]` relates the three
   shift segments.
2. Along a short subinterval `[u, v]` carrying a single admissible shift `c` for `A t - c • ι`,
   `Ψ u c = Ψ v c`: the segment `A u - c • ι ⇝ A v - c • ι` has index zero by
   `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_path`, while homotopy
   invariance on `[0, 1] × [u, v]` for `G σ t = A t - (σ * c) • ι` matches the jump in `SF(A; u, v)`
   to the difference of the vertical shift-segment spectral flows.

Choosing an admissible shift at each `t ∈ [a, b]` makes `t ↦ Ψ t (c t)` locally constant on `[a, b]`
by a Lebesgue-number radius (`TauCeti.apply_eq_of_forall_sub_lt`). Evaluating at `t = a, b` with
`c = 0` yields `modelIndex ι (A a) (A b) = SF(A; a, b)`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §4.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

section Helpers

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : D →L[ℝ] H}

/-! ### Model indices -/

variable [CompleteSpace D] [CompleteSpace H]

/-- The index of the trajectory operator along `TauCeti.smoothSegmentPath B₀ B`. -/
private def modelIndex (ι B₀ B : D →L[ℝ] H) : ℤ :=
  (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₀ B)).index

omit [CompleteSpace D] in
private theorem modelIndex_eq_add_sub_smul (hι : IsCompactOperator ι) {A : ℝ → D →L[ℝ] H}
    {a b : ℝ} (hab : a ≤ b) (hSymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (hbdd : ∀ t ∈ Icc a b, ∃ c, ∀ x, ‖(A t - A a) x‖ ≤ c * ‖ι x‖) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) {c₁ c₂ : ℝ} (ha : (A a).IsInvertible)
    (h₁ : (A t₁ - c₁ • ι).IsInvertible) (h₂ : (A t₂ - c₂ • ι).IsInvertible) :
    modelIndex ι (A a) (A t₂ - c₂ • ι) =
      modelIndex ι (A a) (A t₁ - c₁ • ι) + modelIndex ι (A t₁ - c₁ • ι) (A t₂ - c₂ • ι) :=
  index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add hι
    (B₁ := A a) (B₂ := A t₁ - c₁ • ι) (B₃ := A t₂ - c₂ • ι)
    (hSymm a (left_mem_Icc.2 hab)) ha
    (fun x y ↦ (A t₁).inner_sub_ofReal_smul_apply_eq_inner_sub_ofReal_smul_apply
      (hSymm t₁ ht₁ x y) c₁) h₁
    (fun x y ↦ (A t₂).inner_sub_ofReal_smul_apply_eq_inner_sub_ofReal_smul_apply
      (hSymm t₂ ht₂ x y) c₂) h₂
    (by simpa only [zero_smul, sub_zero] using
          TauCeti.exists_norm_sub_smul_sub_sub_smul_apply_le (hbdd t₁ ht₁)
            (hbdd a (left_mem_Icc.2 hab)) c₁ 0)
    (TauCeti.exists_norm_sub_smul_sub_sub_smul_apply_le (hbdd t₂ ht₂) (hbdd t₁ ht₁) c₂ c₁)

/-! ### Staircase homotopy -/

private def staircaseDefect (ι : D →L[ℝ] H) (A : ℝ → D →L[ℝ] H) (a t c : ℝ) : ℤ :=
  modelIndex ι (A a) (A t - c • ι) - domainSpectralFlow ι A a t -
    domainSpectralFlow ι (fun σ ↦ A t - (σ * c) • ι) 0 1

private theorem staircaseDefect_zero (hι : IsCompactOperator ι) {A : ℝ → D →L[ℝ] H} {a t : ℝ}
    (hSymmt : ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀t : ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible) :
    staircaseDefect ι A a t 0 = modelIndex ι (A a) (A t) - domainSpectralFlow ι A a t := by
  have hsf0 : domainSpectralFlow ι (fun σ ↦ A t - (σ * 0) • ι) 0 1 = 0 :=
    domainSpectralFlow_eq_zero_of_forall_eq hι zero_le_one
      (fun _ _ ↦ by simp only [mul_zero, zero_smul, sub_zero, hSymmt])
      (by simpa only [mul_zero, zero_smul, sub_zero] using h₀t)
      fun _ _ ↦ by simp only [mul_zero]
  rw [staircaseDefect, hsf0]
  simp only [zero_smul, sub_zero]

omit [CompleteSpace D] in
private theorem staircaseDefect_eq_of_isInvertible (hι : IsCompactOperator ι)
    {A : ℝ → D →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hSymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (hbdd : ∀ t ∈ Icc a b, ∃ c, ∀ x, ‖(A t - A a) x‖ ≤ c * ‖ι x‖) {t c₁ c₂ : ℝ}
    (ht : t ∈ Icc a b) (ha : (A a).IsInvertible) (hc₁ : (A t - c₁ • ι).IsInvertible)
    (hc₂ : (A t - c₂ • ι).IsInvertible) :
    staircaseDefect ι A a t c₁ = staircaseDefect ι A a t c₂ := by
  have hm := modelIndex_eq_add_sub_smul hι hab hSymm hbdd ht ht ha hc₁ hc₂
  have hseg :=
    index_familyDomainTrajectoryOperator_smoothSegmentPathLp_sub_smul_eq_domainSpectralFlow
      hι (hSymm t ht) hc₁ hc₂
  have htri := domainSpectralFlow_sub_smul_add_domainSpectralFlow_sub_smul_eq hι (hSymm t ht)
    (c₂ := c₂) hc₁
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htri
  simp only [staircaseDefect, modelIndex] at hm ⊢
  linarith

private theorem staircaseDefect_eq_of_forall_isInvertible (hι : IsCompactOperator ι)
    {A : ℝ → D →L[ℝ] H} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hSymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (hbdd : ∀ t ∈ Icc a b, ∃ c, ∀ x, ‖(A t - A a) x‖ ≤ c * ‖ι x‖)
    (h₀ : ∀ t ∈ Icc a b, ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible) {u v c : ℝ} (hau : a ≤ u)
    (huv : u ≤ v) (hvb : v ≤ b) (ha : (A a).IsInvertible)
    (hinv : ∀ t ∈ Icc u v, (A t - c • ι).IsInvertible) :
    staircaseDefect ι A a u c = staircaseDefect ι A a v c := by
  have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hsu : u ∈ Icc a b := ⟨hau, huv.trans hvb⟩
  have hsv : v ∈ Icc a b := ⟨hau.trans huv, hvb⟩
  have hm := modelIndex_eq_add_sub_smul hι hab hSymm hbdd hsu hsv ha
    (hinv u (left_mem_Icc.2 huv)) (hinv v (right_mem_Icc.2 huv))
  have hm0 :=
    index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_forall_isInvertible
      (A := fun t ↦ A t - c • ι) hι huv ((hA.mono huv_sub).sub continuousOn_const)
    (fun t ht x y ↦ (A t).inner_sub_ofReal_smul_apply_eq_inner_sub_ofReal_smul_apply
      (hSymm t (huv_sub ht) x y) c)
    hinv fun t ht ↦ by
      simpa only [sub_sub_sub_cancel_right] using
        TauCeti.exists_norm_sub_apply_le_of_exists_norm_sub_apply_le
          (hbdd t (huv_sub ht)) (hbdd u hsu)
  have hadd := domainSpectralFlow_add_adjacent_intervals hι hau huv
    (hA.mono (Icc_subset_Icc le_rfl hvb)) (fun t ht ↦ hSymm t ⟨ht.1, ht.2.trans hvb⟩)
    fun t ht ↦ h₀ t ⟨ht.1, ht.2.trans hvb⟩
  have hsq := domainSpectralFlow_add_domainSpectralFlow_sub_smul_eq hι huv (hA.mono huv_sub)
    (fun t ht ↦ hSymm t (huv_sub ht)) hinv
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  simp only [staircaseDefect, modelIndex] at hm hm0 ⊢
  linarith

omit [CompleteSpace D] in
private theorem exists_isInvertible_smul_sub (hι : IsCompactOperator ι) {A : ℝ → D →L[ℝ] H}
    {Btop : D →L[ℝ] H} (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (hBtop : Btop.IsInvertible)
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - Btop) x‖ ≤ c * ‖ι x‖) (t : ℝ) :
    ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    hBtop.exists_isInvertible_ofReal_smul_sub_of_norm_sub_apply_le hι (hSymm t)
      (TauCeti.exists_norm_sub_apply_le hb t)

omit [CompleteSpace D] in
/-- **The smooth-segment index equals the spectral flow over `[a, b]`.** Let `ι : D →L[ℝ] H` be a
compact operator into a real Hilbert space, and let `A : ℝ → D →L[ℝ] H` be continuous on `[a, b]`,
symmetric through `ι` on `[a, b]`, invertible at `a` and `b`, and differing from `A a` on `[a, b]`
by operators bounded through `ι`. Then the Fredholm index of the trajectory operator along
`TauCeti.smoothSegmentPathLp (A a) (A b)` equals `TauCeti.domainSpectralFlow ι A a b`. -/
theorem index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_domainSpectralFlow
    (hι : IsCompactOperator ι) {A : ℝ → D →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b))
    (hSymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (ha : (A a).IsInvertible) (hb : (A b).IsInvertible)
    (hbdd : ∀ t ∈ Icc a b, ∃ c, ∀ x, ‖(A t - A a) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι
      (smoothSegmentPathLp (μ := μ₀) (A a) (A b))).index =
        domainSpectralFlow ι A a b := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible ha
  have h₀ (t : ℝ) (ht : t ∈ Icc a b) : ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      ha.exists_isInvertible_ofReal_smul_sub_of_norm_sub_apply_le hι (hSymm t ht) (hbdd t ht)
  have h₀' (t : ℝ) (ht : t ∈ Icc a b) : ∃ c : ℝ, (A t - c • ι).IsInvertible :=
    ⟨_, ContinuousLinearMap.isInvertible_sub_comm.1 (h₀ t ht).choose_spec⟩
  obtain ⟨δ, hδ, hloc⟩ := ι.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub hι
    isCompact_Icc hA h₀ zero_lt_one
  let ψ (t : ℝ) : ℤ :=
    if ht : t ∈ Icc a b then staircaseDefect ι A a t (h₀' t ht).choose else 0
  have hψ {t c : ℝ} (ht : t ∈ Icc a b) (hc : (A t - c • ι).IsInvertible) :
      ψ t = staircaseDefect ι A a t c := by
    simp only [ψ, ht, ↓reduceDIte]
    exact staircaseDefect_eq_of_isInvertible hι hab hSymm hbdd ht ha (h₀' t ht).choose_spec hc
  have hconst := apply_eq_of_forall_sub_lt (f := ψ) hab hδ fun p q hap hpq hqb hlt ↦ by
    have hp : p ∈ Icc a b := ⟨hap, hpq.trans hqb⟩
    have hq : q ∈ Icc a b := ⟨hap.trans hpq, hqb⟩
    obtain ⟨c, -, hinv⟩ := hloc p hp
    have hinv' (u : ℝ) (hu : u ∈ Icc p q) : (A u - c • ι).IsInvertible := by
      rw [ContinuousLinearMap.isInvertible_sub_comm]
      exact hinv u (Icc_subset_Icc hap hqb hu)
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith [hu.2])
    rw [hψ hp (hinv' p (left_mem_Icc.2 hpq)), hψ hq (hinv' q (right_mem_Icc.2 hpq)),
      staircaseDefect_eq_of_forall_isInvertible hι hab hA hSymm hbdd h₀ hap hpq hqb ha hinv']
  have hψa : ψ a = 0 := by
    have haIcc := left_mem_Icc.2 hab
    rw [hψ haIcc (c := 0) (by simpa only [zero_smul, sub_zero] using ha),
      staircaseDefect_zero hι (hSymm a haIcc) (h₀ a haIcc), modelIndex,
      domainSpectralFlow_self, sub_zero]
    simpa only [smoothSegmentPathLp_self, familyDomainTrajectoryOperator_toLp_const] using
      index_domainTrajectoryOperator (hSymm a haIcc) ha
  have hψb : ψ b = modelIndex ι (A a) (A b) - domainSpectralFlow ι A a b := by
    have hbIcc := right_mem_Icc.2 hab
    rw [hψ hbIcc (c := 0) (by simpa only [zero_smul, sub_zero] using hb),
      staircaseDefect_zero hι (hSymm b hbIcc) (h₀ b hbIcc)]
  change modelIndex ι (A a) (A b) = domainSpectralFlow ι A a b
  linarith [hconst, hψa, hψb]

end Helpers

/-! ### The index theorem -/

section Main

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : D →L[ℝ] H}
  {A : ℝ → D →L[ℝ] H} {Bbot Btop : D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀}

/-- Reduction from a localized path to the smooth segment model between `A a` and `A b`. -/
private theorem index_familyDomainTrajectoryOperator_eq_modelIndex (hι : IsCompactOperator ι)
    (hA : Continuous A) (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {a b : ℝ}
    (hab : a ≤ b) (hInv : ∀ s ∉ Ioo a b, (A s).IsInvertible) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      (familyDomainTrajectoryOperator (p := 2) ι
        (smoothSegmentPathLp (μ := μ₀) (A a) (A b))).index := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendsto hA hbot htop
  have hb := hA.exists_forall_mem_Icc_norm_sub_apply_le_of_ae hc
  have hm : MemLp (IccExtend hab ((Icc a b).domRestrict A)) ∞ μ₀ :=
    memLp_top_of_bound hA.continuousOn.domRestrict.Icc_extend'.aestronglyMeasurable C
      (.of_forall fun s ↦ by
        rw [IccExtend_apply, Set.domRestrict_apply, Subtype.coe_mk]
        exact hC (max a (min b s)))
  have hloc := index_familyDomainTrajectoryOperator_eq_of_ae_eq_IccExtend hι hA hSymm hab hInv
    hBbot hBtop hAL hbot htop hc hm.coeFn_toLp
  have hba : ∃ c, ∀ x, ‖(A b - A a) x‖ ≤ c * ‖ι x‖ :=
    TauCeti.exists_norm_sub_apply_le_of_exists_norm_sub_apply_le
      (TauCeti.exists_norm_sub_apply_le hb b) (TauCeti.exists_norm_sub_apply_le hb a)
  rw [hloc]
  exact
  index_familyDomainTrajectoryOperator_eq_index_familyDomainTrajectoryOperator_smoothSegmentPathLp
    hι (hSymm a) (hInv a left_notMem_Ioo) (hSymm b) (hInv b right_notMem_Ioo) hm.coeFn_toLp
    (TauCeti.tendsto_IccExtend_domRestrict_atBot hab A)
    (TauCeti.tendsto_IccExtend_domRestrict_atTop hab A)
    (fun T ↦ (TauCeti.exists_forall_mem_Icc_norm_IccExtend_sub_apply_le hb
      (TauCeti.exists_norm_sub_apply_le hb b) hab T).imp fun _ hc ↦
        ae_of_all _ fun s hs ↦ hc s (Ioo_subset_Icc_self hs)) hba

/-- **The Robbin–Salamon index formula over a compactly embedded domain.** Let `ι : D →L[ℝ] H` be a
compact operator from a Banach space into a real Hilbert space, and let `A : ℝ → D →L[ℝ] H` be a
continuous path of `ι`-symmetric operators converging to invertible operators `Bbot` and `Btop` at
`-∞` and `∞`, differing from `Btop` on every bounded interval by operators bounded through `ι`. If
`A s` is invertible for every `s` outside `(a, b)`, with `a ≤ b`, then the Fredholm index of
`u ↦ (ι ∘ u)' + A u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` equals the spectral flow
`TauCeti.domainSpectralFlow ι A a b`. -/
theorem index_familyDomainTrajectoryOperator_eq_domainSpectralFlow (hι : IsCompactOperator ι)
    (hA : Continuous A) (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {a b : ℝ}
    (hab : a ≤ b) (hInv : ∀ s ∉ Ioo a b, (A s).IsInvertible) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = domainSpectralFlow ι A a b := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  have hb := hA.exists_forall_mem_Icc_norm_sub_apply_le_of_ae hc
  have hpt := TauCeti.exists_norm_sub_apply_le hb
  rw [index_familyDomainTrajectoryOperator_eq_modelIndex hι hA hSymm hab hInv hBbot hBtop hAL hbot
      htop hc,
    index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_domainSpectralFlow hι hab
      hA.continuousOn (fun t _ ↦ hSymm t) (hInv a left_notMem_Ioo) (hInv b right_notMem_Ioo)
      fun t _ ↦ TauCeti.exists_norm_sub_apply_le_of_exists_norm_sub_apply_le (hpt t) (hpt a)]

/-- **The Robbin–Salamon index formula for large intervals.** Under the hypotheses of
`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`, for every `a`
far enough to the left and every `b` far enough to the right, the index of `u ↦ (ι ∘ u)' + A u` is
`TauCeti.domainSpectralFlow ι A a b`. -/
theorem eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) ι AL).index =
        domainSpectralFlow ι A ab.1 ab.2 := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  filter_upwards [hBbot.eventually_le_and_forall_notMem_Ioo_isInvertible hBtop hbot htop]
    with ⟨a, b⟩ ⟨hab, hinv⟩
  exact index_familyDomainTrajectoryOperator_eq_domainSpectralFlow hι hA hSymm hab hinv hBbot hBtop
    hAL hbot htop hc

/-- **The index of `∂ₛ - A` is minus the spectral flow of `A`.** Let `ι : D →L[ℝ] H` be compact,
and let `A` be a continuous path of `ι`-symmetric operators with invertible limits `Bbot` and `Btop`
at `±∞`, differing from `Btop` on bounded windows by operators bounded through `ι`, and invertible
outside `(a, b)` for `a ≤ b`. Then the index of `u ↦ (ι ∘ u)' - A u` from
`L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)`, whose coefficient is `-A`, is
`-TauCeti.domainSpectralFlow ι A a b`. -/
theorem index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {a b : ℝ} (hab : a ≤ b)
    (hInv : ∀ s ∉ Ioo a b, (A s).IsInvertible) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] fun s ↦ -A s)
    (hbot : Tendsto A atBot (𝓝 Bbot)) (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = -domainSpectralFlow ι A a b := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  have hb := hA.exists_forall_mem_Icc_norm_sub_apply_le_of_ae hc
  have hind := index_familyDomainTrajectoryOperator_eq_domainSpectralFlow (A := fun s ↦ -A s)
    hι hA.neg (fun s x y ↦ by simp [hSymm s x y]) hab
    (fun s hs ↦ ContinuousLinearMap.isInvertible_neg_iff.2 (hInv s hs))
    (ContinuousLinearMap.isInvertible_neg_iff.2 hBbot)
    (ContinuousLinearMap.isInvertible_neg_iff.2 hBtop) hAL hbot.neg htop.neg fun T ↦ by
      obtain ⟨c, hcT⟩ := hc T
      exact ⟨c, hcT.mono fun s hs hsT x ↦ by
        simpa only [sub_apply, neg_apply, neg_sub_neg, norm_sub_rev] using hs hsT x⟩
  rw [hind, domainSpectralFlow_neg_of_ker_eq_bot hι hab hA.continuousOn (fun t _ ↦ hSymm t)
    (fun t _ ↦ exists_isInvertible_smul_sub hι hSymm hBtop hb t)
    (LinearMap.ker_eq_bot.2 (hInv a left_notMem_Ioo).injective)
    (LinearMap.ker_eq_bot.2 (hInv b right_notMem_Ioo).injective)]

/-- **The index of `∂ₛ - A` is minus the spectral flow of `A`, for large intervals.** Under the
hypotheses of
`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg`,
without pre-specifying an interval containing the crossings, the index of `u ↦ (ι ∘ u)' - A u`
equals `-TauCeti.domainSpectralFlow ι A a b` for every `a` far enough to the left and every `b` far
enough to the right. -/
theorem eventually_index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] fun s ↦ -A s)
    (hbot : Tendsto A atBot (𝓝 Bbot)) (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) ι AL).index =
        -domainSpectralFlow ι A ab.1 ab.2 := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  filter_upwards [hBbot.eventually_le_and_forall_notMem_Ioo_isInvertible hBtop hbot htop]
    with ⟨a, b⟩ ⟨hab, hinv⟩
  exact index_familyDomainTrajectoryOperator_eq_neg_domainSpectralFlow_of_ae_eq_neg hι hA hSymm hab
    hinv hBbot hBtop hAL hbot htop hc

/-- **The regular-crossing index formula over a compactly embedded domain.** Under the hypotheses
of `TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`,
if at every crossing `t` (where `ker A t ≠ ⊥`) the path has a derivative `A' t` whose crossing form
`Γₜ : x ↦ ⟪A' t x, ι x⟫` on `ker A t` is nondegenerate, then the index of `u ↦ (ι ∘ u)' + A u` is
the sum over all crossings of the signatures `sigPos Γₜ - sigNeg Γₜ`. -/
theorem index_familyDomainTrajectoryOperator_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) (hBbot : Bbot.IsInvertible)
    (hBtop : Btop.IsInvertible) (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖)
    {A' : ℝ → D →L[ℝ] H} (hderiv : ∀ t, (A t).ker ≠ ⊥ → HasDerivAt A (A' t) t)
    (hreg : ∀ t, (A t).ker ≠ ⊥ → (ι.domainCrossingForm (A t) (A' t)).Nondegenerate) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      ∑ᶠ t, ((sigPos (ι.domainCrossingForm (A t) (A' t)) : ℤ) -
        sigNeg (ι.domainCrossingForm (A t) (A' t))) := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hBtop
  obtain ⟨⟨a, b⟩, hab, hinv⟩ :=
    (hBbot.eventually_le_and_forall_notMem_Ioo_isInvertible hBtop hbot htop).exists
  have hb := hA.exists_forall_mem_Icc_norm_sub_apply_le_of_ae hc
  have hker {s : ℝ} (hs : s ∉ Ioo a b) : (A s).ker = ⊥ :=
    LinearMap.ker_eq_bot.2 (hinv s hs).injective
  rw [index_familyDomainTrajectoryOperator_eq_domainSpectralFlow hι hA hSymm hab hinv hBbot hBtop
      hAL hbot htop hc,
    domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm hι hab hA.continuousOn
      (fun t _ ↦ hSymm t)
      (fun t _ ↦ exists_isInvertible_smul_sub hι hSymm hBtop hb t)
      (hker left_notMem_Ioo) (hker right_notMem_Ioo)
      (fun t _ hne ↦ hderiv t hne) (fun t _ hne ↦ hreg t hne)]
  refine (finsum_mem_inter_support_eq' _ (Ioo a b) univ fun t ht ↦
    iff_of_true ?_ (mem_univ t)).trans (finsum_mem_univ _)
  by_contra htab
  exact ht (ContinuousLinearMap.sigPos_sub_sigNeg_domainCrossingForm_eq_zero_of_ker_eq_bot
    (hker htab) _)

end Main

end TauCeti.WeakDerivStep
