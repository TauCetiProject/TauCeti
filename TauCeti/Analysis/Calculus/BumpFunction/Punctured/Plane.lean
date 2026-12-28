/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Cutoffs on the plane minus finitely many points

Let `c i` be finitely many distinct points of the plane `ℂ ≅ ℝ × ℝ`, and let `ρ` be a weight with
`ρ^{-1/2} ≤ 1 + |w|` everywhere and `ρ^{-1/2} ≤ |w - c i|` away from `c i`, such as a cylindrical
weight of the plane punctured at the centres. The height `|w| + ∑ i 2 / |w - c i|`
(`TauCeti.puncturedPlaneHeight`) is large exactly near the centres and near `∞`. This file
builds, for every large `n`, a smooth cutoff `χ_n` with compact support in the plane minus the
centres, equal to `1` at its points of height less than `n`, with `ρ^{-1/2} |dχ_n|` bounded
uniformly in `n` and supported where the height is at least `n`
(`TauCeti.exists_cutoff_puncturedPlaneHeight`).

The cutoff is `χ_n = θ_n - ∑ i β_n(· - c i)`, for a radial cutoff `θ_n` at scale `n` and a radial
cutoff `β_n` at scale `1 / n` (`TauCeti.exists_contDiff_cutoff_comp_continuousLinearMap`). The
derivative of `θ_n` has norm `O(1 / n)` where `|w| ≈ n`, so `ρ^{-1/2} ≤ 1 + |w|` keeps
`ρ^{-1/2} |dθ_n|` bounded; the derivative of `β_n(· - c i)` has norm `O(n)` where
`|w - c i| ≈ 1 / n`, so `ρ^{-1/2} ≤ |w - c i|` keeps `ρ^{-1/2} |dβ_n(· - c i)|` bounded. For `n`
large compared with the centres and their mutual distances, the small discs about the centres are
disjoint and lie inside the large disc, so `χ_n` vanishes near the centres and far out.

These are the cutoffs behind the finiteness of the cokernel of the linearized Floer operator on
the plane, on the sphere with moving input ends and on the capped surface.
-/

public section

open Set Function Filter
open scoped Topology ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] {ρ : ℝ × ℝ → ℝ}

/-- The height `|w| + ∑ i, 2 / |w - c i|` of a point of the plane, for finitely many centres
`c i`: it is large exactly near the centres and near `∞`. -/
noncomputable def puncturedPlaneHeight (c : ι → ℂ) (z : ℝ × ℝ) : ℝ :=
  ‖Complex.equivRealProdCLM.symm z‖ + ∑ i, 2 / ‖Complex.equivRealProdCLM.symm z - c i‖

theorem puncturedPlaneHeight_apply (c : ι → ℂ) (z : ℝ × ℝ) :
    puncturedPlaneHeight c z =
      ‖Complex.equivRealProdCLM.symm z‖ + ∑ i, 2 / ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  rfl

theorem measurable_puncturedPlaneHeight (c : ι → ℂ) : Measurable (puncturedPlaneHeight c) := by
  simp only [funext (puncturedPlaneHeight_apply c)]
  exact Complex.equivRealProdCLM.symm.continuous.norm.measurable.add
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.div
      (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).norm.measurable)

/-- The height `|w| + ∑ i, 2 / |w - c i|` is continuous on the plane minus the centres. -/
theorem continuousOn_puncturedPlaneHeight (c : ι → ℂ) :
    ContinuousOn (puncturedPlaneHeight c) {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  simp only [funext (puncturedPlaneHeight_apply c)]
  exact Complex.equivRealProdCLM.symm.continuous.norm.continuousOn.add
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.div
      (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).norm.continuousOn
      fun z hz ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hz i)))

/-- A point of the plane minus the centers of height less than `n` satisfies `|w| < n` and
`|w - c i| > 2 / n` for every `i`. -/
private theorem norm_lt_and_forall_lt_of_puncturedPlaneHeight_lt {c : ι → ℂ} {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) {n : ℝ} (hn : 0 < n)
    (hν : puncturedPlaneHeight c z < n) :
    ‖Complex.equivRealProdCLM.symm z‖ < n ∧
      ∀ i, 2 / n < ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  rw [puncturedPlaneHeight_apply] at hν
  have hs0 : 0 ≤ ∑ i, 2 / ‖Complex.equivRealProdCLM.symm z - c i‖ :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨by linarith, fun i ↦ ?_⟩
  have hpos : 0 < ‖Complex.equivRealProdCLM.symm z - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz i))
  have hle := Finset.single_le_sum (f := fun i ↦ 2 / ‖Complex.equivRealProdCLM.symm z - c i‖)
    (fun i _ ↦ by positivity) (Finset.mem_univ i)
  have hlt : 2 / ‖Complex.equivRealProdCLM.symm z - c i‖ < n := by
    linarith [norm_nonneg (Complex.equivRealProdCLM.symm z)]
  rw [div_lt_iff₀ hpos] at hlt
  rw [div_lt_iff₀ hn]
  linarith

/-- A cutoff `θ` that is locally constant where `|w| < n` and where `|w| > 2n`, with
`‖dθ‖ ≤ 2E / n` for some `n ≥ 1`, satisfies `ρ^{-1/2} ‖dθ‖ ≤ 6E` at a point `z` where
`ρ^{-1/2} ≤ 1 + |w|`. -/
private theorem inv_sqrt_mul_norm_fderiv_le_of_radial {θ : ℝ × ℝ → ℝ} {n E : ℝ} (hn : 1 ≤ n)
    (hE : 0 ≤ E) (hθd0 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < n → fderiv ℝ θ z = 0)
    (hθd2 : ∀ z, 2 * n < ‖Complex.equivRealProdCLM.symm z‖ → fderiv ℝ θ z = 0)
    (hθM : ∀ z, ‖fderiv ℝ θ z‖ ≤ 2 * E / n) {z : ℝ × ℝ}
    (hρ : (√(ρ z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖) :
    (√(ρ z))⁻¹ * ‖fderiv ℝ θ z‖ ≤ 6 * E := by
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ n with h | -
  · rw [hθd0 z h, norm_zero, mul_zero]
    positivity
  rcases lt_or_ge (2 * n) ‖Complex.equivRealProdCLM.symm z‖ with h' | h'
  · rw [hθd2 z h', norm_zero, mul_zero]
    positivity
  calc _ ≤ (1 + 2 * n) * (2 * E / n) :=
        mul_le_mul (hρ.trans (by linarith)) (hθM z) (norm_nonneg _) (by positivity)
    _ = 2 * E / n + 4 * E := by field_simp; ring
    _ ≤ 6 * E := by linarith [div_le_self (by positivity : 0 ≤ 2 * E) hn]

/-- A cutoff `β` that is locally constant where `|w| < δ` and where `|w| > 2δ`, with
`‖dβ‖ ≤ 2E / δ`, satisfies `ρ^{-1/2} ‖dβ(· - c)‖ ≤ 4E` at a point `z` where `ρ^{-1/2} ≤ |w - c|`:
the translate `β(· - c)` is a cutoff about `c`. -/
private theorem inv_sqrt_mul_norm_fderiv_sub_le {β : ℝ × ℝ → ℝ} {δ E : ℝ} (hδ : 0 < δ)
    (hE : 0 ≤ E) (hβd0 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < δ → fderiv ℝ β z = 0)
    (hβd2 : ∀ z, 2 * δ < ‖Complex.equivRealProdCLM.symm z‖ → fderiv ℝ β z = 0)
    (hβM : ∀ z, ‖fderiv ℝ β z‖ ≤ 2 * E / δ) {c : ℂ} {z : ℝ × ℝ}
    (hρ : (√(ρ z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c‖) :
    (√(ρ z))⁻¹ * ‖fderiv ℝ β (z - Complex.equivRealProdCLM c)‖ ≤ 4 * E := by
  have he := norm_equivRealProdCLM_symm_sub_equivRealProdCLM z c
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z - c‖ δ with h | -
  · rw [hβd0 _ (he.trans_lt h), norm_zero, mul_zero]
    positivity
  rcases lt_or_ge (2 * δ) ‖Complex.equivRealProdCLM.symm z - c‖ with h' | h'
  · rw [hβd2 _ (h'.trans_le he.ge), norm_zero, mul_zero]
    positivity
  calc _ ≤ (2 * δ) * (2 * E / δ) :=
        mul_le_mul (hρ.trans h') (hβM _) (norm_nonneg _) (by positivity)
    _ = 4 * E := by field_simp; ring

/-- Let the centres satisfy `‖c i - c j‖ ≥ r i > 0` for `i ≠ j`, and let `n ≥ 1` with
`‖c i‖ + 2 + 3 / r i ≤ n`. The cutoff `χ = θ - ∑ i β(· - c i)`, for a cutoff `θ` equal to `1`
where `|w| ≤ n` and to `0` where `|w| ≥ 2n` and a cutoff `β` equal to `1` where `|w| ≤ 1/n` and to
`0` where `|w| ≥ 2/n`, vanishes off the compact set `{|w| ≤ 2n, |w - c i| ≥ 1/n for all i}`. -/
private theorem sub_sum_comp_sub_eq_zero_of_notMem {c : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hsep : Pairwise fun i j ↦ r i ≤ ‖c i - c j‖) {θ β : ℝ × ℝ → ℝ} {n : ℝ} (hn : 1 ≤ n)
    (hci : ∀ i, ‖c i‖ + 2 + 3 / r i ≤ n)
    (hθ1 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ n → θ z = 1)
    (hθ0 : ∀ z, 2 * n ≤ ‖Complex.equivRealProdCLM.symm z‖ → θ z = 0)
    (hβ1 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ n⁻¹ → β z = 1)
    (hβ0 : ∀ z, 2 * n⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z‖ → β z = 0) {z : ℝ × ℝ}
    (hz : z ∉ {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * n} ∩
      ⋂ i, {z | n⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖}) :
    θ z - ∑ i, β (z - Complex.equivRealProdCLM (c i)) = 0 := by
  have hn0 : 0 < n := by linarith
  have hδ1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hr3 (i : ι) : 0 ≤ 3 / r i := (div_pos three_pos (hr i)).le
  have he (i : ι) := norm_equivRealProdCLM_symm_sub_equivRealProdCLM z (c i)
  have hβ0' (i : ι) (h : 2 / n ≤ ‖Complex.equivRealProdCLM.symm z - c i‖) :
      β (z - Complex.equivRealProdCLM (c i)) = 0 :=
    hβ0 _ (by rw [he, ← div_eq_mul_inv]; exact h)
  have h2n : 2 / n ≤ 2 := div_le_self (by norm_num) hn
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iInter, not_and_or, not_forall, not_le] at hz
  rcases hz with hz | ⟨i, hi⟩
  · -- Far out, `θ` and every `β(· - c j)` vanish.
    have hβz (j : ι) : β (z - Complex.equivRealProdCLM (c j)) = 0 := hβ0' j (by
      linarith [hci j, hr3 j, norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (c j)])
    simp only [hθ0 z hz.le, Finset.sum_eq_zero fun j _ ↦ hβz j, sub_zero]
  -- Near `c i`, `θ` and `β(· - c i)` are `1`, and the other translates vanish.
  have hθz : θ z = 1 := hθ1 z (by
    linarith [hci i, hr3 i, norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (c i)])
  have hβi : β (z - Complex.equivRealProdCLM (c i)) = 1 := hβ1 _ ((he i).le.trans hi.le)
  have h3 : 3 * n⁻¹ ≤ r i := by
    have h := (div_le_iff₀ (hr i)).1 (by linarith [hci i, norm_nonneg (c i)] : 3 / r i ≤ n)
    rw [← div_eq_mul_inv, div_le_iff₀ hn0]
    linarith
  have hβj (j : ι) (hji : j ≠ i) : β (z - Complex.equivRealProdCLM (c j)) = 0 := hβ0' j (by
    have htri := norm_sub_le_norm_sub_add_norm_sub (c i) (Complex.equivRealProdCLM.symm z) (c j)
    rw [norm_sub_rev (c i) (Complex.equivRealProdCLM.symm z)] at htri
    rw [div_eq_mul_inv]
    linarith [hsep hji.symm])
  simp only [hθz, Finset.sum_eq_single i (fun j _ hji ↦ hβj j hji)
    (fun h ↦ absurd (Finset.mem_univ i) h), hβi, sub_self]

/-- The cutoff `χ = θ - ∑ i β(· - c i)`, for `n ≥ 1`, a `C¹` cutoff `θ` locally constant where
`|w| < n` and where `|w| > 2n` with `‖dθ‖ ≤ 2E / n`, and a `C¹` cutoff `β` locally constant where
`|w| < 1/n` and where `|w| > 2/n` with `‖dβ‖ ≤ 2En`, satisfies
`ρ^{-1/2} ‖dχ‖ ≤ 6E + 4E #ι` at the points of the plane minus the centers of height at least `n`,
and `ρ^{-1/2} ‖dχ‖ = 0` at its other points, for a weight with `ρ^{-1/2} ≤ 1 + |w|` and
`ρ^{-1/2} ≤ |w - c i|`. -/
private theorem inv_sqrt_mul_norm_fderiv_sub_sum_comp_le {c : ι → ℂ}
    (hρ : ∀ z, (√(ρ z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖)
    (hρc : ∀ z i, Complex.equivRealProdCLM.symm z ≠ c i →
      (√(ρ z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖)
    {θ β : ℝ × ℝ → ℝ} {n E : ℝ} (hn : 1 ≤ n) (hE : 0 ≤ E) (hθs : ContDiff ℝ 1 θ)
    (hβs : ContDiff ℝ 1 β)
    (hθd0 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < n → fderiv ℝ θ z = 0)
    (hθd2 : ∀ z, 2 * n < ‖Complex.equivRealProdCLM.symm z‖ → fderiv ℝ θ z = 0)
    (hθM : ∀ z, ‖fderiv ℝ θ z‖ ≤ 2 * E / n)
    (hβd0 : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < n⁻¹ → fderiv ℝ β z = 0)
    (hβd2 : ∀ z, 2 * n⁻¹ < ‖Complex.equivRealProdCLM.symm z‖ → fderiv ℝ β z = 0)
    (hβM : ∀ z, ‖fderiv ℝ β z‖ ≤ 2 * E / n⁻¹) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) :
    (√(ρ z))⁻¹ *
        ‖fderiv ℝ (fun z ↦ θ z - ∑ i, β (z - Complex.equivRealProdCLM (c i))) z‖ ≤
      {z | n ≤ puncturedPlaneHeight c z}.indicator
        (fun _ ↦ 6 * E + Fintype.card ι * (4 * E)) z := by
  have hn0 : 0 < n := by linarith
  have hθd : HasFDerivAt θ (fderiv ℝ θ z) z := ((hθs.differentiable one_ne_zero) z).hasFDerivAt
  have hβd (i : ι) : HasFDerivAt (fun z ↦ β (z - Complex.equivRealProdCLM (c i)))
      (fderiv ℝ β (z - Complex.equivRealProdCLM (c i))) z := by
    simpa [Function.comp_def] using
      ((hβs.differentiable one_ne_zero) _).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)
  rw [(hθd.fun_sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hβd i)).fderiv]
  by_cases hν : n ≤ puncturedPlaneHeight c z
  · rw [indicator_of_mem (s := {z | n ≤ puncturedPlaneHeight c z}) hν]
    calc _ ≤ (√(ρ z))⁻¹ *
          (‖fderiv ℝ θ z‖ + ∑ i, ‖fderiv ℝ β (z - Complex.equivRealProdCLM (c i))‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add le_rfl (norm_sum_le _ _))) (by positivity)
      _ = (√(ρ z))⁻¹ * ‖fderiv ℝ θ z‖ +
          ∑ i, (√(ρ z))⁻¹ * ‖fderiv ℝ β (z - Complex.equivRealProdCLM (c i))‖ := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ 6 * E + ∑ _i : ι, 4 * E :=
          add_le_add (inv_sqrt_mul_norm_fderiv_le_of_radial hn hE hθd0 hθd2 hθM (hρ z))
            (Finset.sum_le_sum fun i _ ↦ inv_sqrt_mul_norm_fderiv_sub_le (inv_pos.2 hn0) hE hβd0
              hβd2 hβM (hρc z i (hz i)))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [indicator_of_notMem (s := {z | n ≤ puncturedPlaneHeight c z}) hν]
    obtain ⟨h1, h2⟩ := norm_lt_and_forall_lt_of_puncturedPlaneHeight_lt hz hn0 (not_le.1 hν)
    rw [hθd0 z h1, Finset.sum_eq_zero fun i _ ↦ hβd2 _ (((div_eq_mul_inv 2 n).symm.trans_lt
      (h2 i)).trans_le (norm_equivRealProdCLM_symm_sub_equivRealProdCLM z (c i)).ge), sub_zero,
      norm_zero, mul_zero]

/-- **Cutoffs on the plane minus finitely many points.** Let the centres `c i` be distinct,
and let the weight `ρ` satisfy `ρ^{-1/2} ≤ 1 + |w|` and
`ρ^{-1/2} ≤ |w - c i|` away from `c i`. There is `M` such that for every large `n` there is a
smooth function `χ` with compact support in the plane minus the centers, equal to `1` at its points
of height `|w| + ∑ i 2 / |w - c i|` (`TauCeti.puncturedPlaneHeight`) less than `n`, with
`ρ^{-1/2} |dχ| ≤ M` at its points of height at least `n` and `ρ^{-1/2} |dχ| = 0` at the
others. The cutoff is `χ = θ - ∑ i β(· - c i)`, for a radial cutoff `θ` at scale `n` and a radial
cutoff `β` at scale `1 / n`. -/
theorem exists_cutoff_puncturedPlaneHeight {c : ι → ℂ} (hc : Function.Injective c)
    (hρ : ∀ z, (√(ρ z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖)
    (hρc : ∀ z i, Complex.equivRealProdCLM.symm z ≠ c i →
      (√(ρ z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖) :
    ∃ M, ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ∧
      (∀ z ∈ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        puncturedPlaneHeight c z < n → χ z = 1) ∧
      ∀ z ∈ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤
          {z | (n : ℝ) ≤ puncturedPlaneHeight c z}.indicator (fun _ ↦ M) z := by
  set E := ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  refine ⟨6 * E + Fintype.card ι * (4 * E), ?_⟩
  -- The distinct centres are separated by some `δ > 0`.
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_pairwise_le_dist hc
  simp only [dist_eq_norm] at hsep
  set r : ι → ℝ := fun _ ↦ δ
  have hr (i : ι) : 0 < r i := hδ
  -- Take `n` large compared with the centres and their separations.
  have hpos (i : ι) : 0 ≤ ‖c i‖ + 2 + 3 / r i := by have := hr i; positivity
  filter_upwards [eventually_ge_atTop ⌈1 + ∑ i, (‖c i‖ + 2 + 3 / r i)⌉₊] with n hn
  have hnN : 1 + ∑ i, (‖c i‖ + 2 + 3 / r i) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hci (i : ι) : ‖c i‖ + 2 + 3 / r i ≤ n := by
    linarith [Finset.single_le_sum (f := fun i ↦ ‖c i‖ + 2 + 3 / r i) (fun i _ ↦ hpos i)
      (Finset.mem_univ i)]
  have hn1 : (1 : ℝ) ≤ n := by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hpos i]
  have hn0 : (0 : ℝ) < n := by linarith
  -- The cutoff `χ = θ - ∑ i β (· - c i)`, for radial cutoffs `θ` at scale `n`, `β` at scale `1/n`.
  obtain ⟨θ, hθs, -, hθ1, hθ0, hθd0, hθd2, hθM⟩ :=
    exists_contDiff_cutoff_comp_continuousLinearMap
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) hn0
  obtain ⟨β, hβs, -, hβ1, hβ0, hβd0, hβd2, hβM⟩ :=
    exists_contDiff_cutoff_comp_continuousLinearMap
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (inv_pos.2 hn0)
  simp only [ContinuousLinearEquiv.coe_coe] at hθ1 hθ0 hθd0 hθd2 hβ1 hβ0 hβd0 hβd2
  set χ : ℝ × ℝ → ℝ := fun z ↦ θ z - ∑ i, β (z - Complex.equivRealProdCLM (c i))
  -- `χ` vanishes off the compact set `K`, near the centers and where `|w| ≥ 2n`.
  set K : Set (ℝ × ℝ) := {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * n} ∩
    ⋂ i, {z | (n : ℝ)⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - c i‖}
  have hKc : IsClosed K := (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop))
  have hK : IsCompact K :=
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (2 * n)).of_isClosed_subset hKc
      fun z hz ↦ hz.1
  have hzero (z : ℝ × ℝ) (hz : z ∉ K) : χ z = 0 :=
    sub_sum_comp_sub_eq_zero_of_notMem hr hsep hn1 hci hθ1 hθ0 hβ1 hβ0 hz
  refine ⟨χ, hθs.sub (ContDiff.sum fun i _ ↦ hβs.comp (contDiff_id.sub contDiff_const)),
    HasCompactSupport.intro hK hzero, ?_, fun z hz hν ↦ ?_, fun z hz ↦
      inv_sqrt_mul_norm_fderiv_sub_sum_comp_le hρ hρc hn1 (norm_nonneg _) (hθs.of_le (by simp))
        (hβs.of_le (by simp)) hθd0 hθd2 hθM hβd0 hβd2 hβM hz⟩
  · refine (closure_minimal (fun z hz ↦ by_contra fun h ↦ (mem_support.1 hz) (hzero z h))
      hKc).trans fun z hz i h ↦ ?_
    have := (mem_iInter.1 hz.2) i
    simp only [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this
    linarith [inv_pos.2 hn0]
  · obtain ⟨h1, h2⟩ := norm_lt_and_forall_lt_of_puncturedPlaneHeight_lt hz hn0 hν
    simp only [χ, hθ1 z h1.le, Finset.sum_eq_zero fun i _ ↦ hβ0 _ (by
      rw [norm_equivRealProdCLM_symm_sub_equivRealProdCLM, ← div_eq_mul_inv]
      exact (h2 i).le), sub_zero]

end TauCeti
