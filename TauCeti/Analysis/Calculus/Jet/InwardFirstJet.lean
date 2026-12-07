/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Normed.Module.Convex

/-!
# First jets with a quadratic inward correction

For a normed-space family along a compact axis, a quadratic convex correction realizes
its localized transverse first jet while keeping nearby slices in the convex set.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine transverse jet, with a quadratic correction towards the given point `y`. -/
def inwardFirstJet (f : ℝ × ℝ → E) (C : ℝ) (y : E) (φ : ℝ → ℝ) (u t : ℝ) : E :=
  (1 - C * (u * φ t) ^ 2) •
      (f (0, t) + (u * φ t) • fderiv ℝ f (0, t) (1, 0)) +
    (C * (u * φ t) ^ 2) • y

/-- Evaluate the inward first jet as the affine jet and its quadratic convex correction. -/
theorem inwardFirstJet_def (f : ℝ × ℝ → E) (C : ℝ) (y : E) (φ : ℝ → ℝ) (u t : ℝ) :
    inwardFirstJet f C y φ u t =
      (1 - C * (u * φ t) ^ 2) • (f (0, t) + (u * φ t) • fderiv ℝ f (0, t) (1, 0)) +
        (C * (u * φ t) ^ 2) • y := by
  unfold inwardFirstJet
  rfl

/-- The correction preserves the entire central curve. -/
@[simp]
theorem inwardFirstJet_zero (f : ℝ × ℝ → E) (C : ℝ) (y : E) (φ : ℝ → ℝ) (t : ℝ) :
    inwardFirstJet f C y φ 0 t = f (0, t) := by
  simp [inwardFirstJet_def]

/-- A vanishing profile leaves that point of the central curve fixed. -/
theorem inwardFirstJet_eq_of_profile_eq_zero {f : ℝ × ℝ → E} {C : ℝ} {y : E}
    {φ : ℝ → ℝ} {u t : ℝ} (h : φ t = 0) : inwardFirstJet f C y φ u t = f (0, t) := by
  simp [inwardFirstJet_def, h]

/-- The correction has the localized original transverse derivative. -/
theorem hasDerivAt_inwardFirstJet (f : ℝ × ℝ → E) (C : ℝ) (y : E) (φ : ℝ → ℝ)
    (t : ℝ) :
    HasDerivAt (fun u ↦ inwardFirstJet f C y φ u t)
      (φ t • fderiv ℝ f (0, t) (1, 0)) 0 := by
  have hq : HasDerivAt (fun u : ℝ ↦ u * φ t) (φ t) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (φ t)
  have hweight : HasDerivAt (fun u : ℝ ↦ C * (u * φ t) ^ 2) 0 0 := by
    simpa using (hq.pow 2).const_mul C
  have hlin := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (f (0, t)))
    (hq.smul_const (fderiv ℝ f (0, t) (1, 0)))
  have hcomplement := HasDerivAt.sub (hasDerivAt_const (0 : ℝ) 1) hweight
  have h := HasDerivAt.add (HasDerivAt.smul hcomplement hlin) (hweight.smul_const y)
  convert h using 1
  · funext u
    exact inwardFirstJet_def f C y φ u t
  · simp [Pi.sub_apply]

/-- Smoothness of the axis germ gives smoothness of the corrected family at every point of
the corresponding vertical line, including when the original nearby slices are not smooth. -/
theorem contDiffAt_inwardFirstJet {f : ℝ × ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (0, t)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (C : ℝ) (y : E) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ inwardFirstJet f C y φ z.1 z.2) (u, t) := by
  have hc : ContDiffAt ℝ ∞ (fun t ↦ f (0, t)) t :=
    hf.comp t (contDiff_const.prodMk contDiff_id).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun t ↦ fderiv ℝ f (0, t) (1, 0)) t :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp t
      (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ z.1 * φ z.2) (u, t) :=
    contDiffAt_fst.mul (hφ.contDiffAt.comp (u, t) contDiffAt_snd)
  have hweight : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ C * (z.1 * φ z.2) ^ 2) (u, t) :=
    contDiffAt_const.mul (hq.pow 2)
  simp only [inwardFirstJet_def]
  exact ((contDiffAt_const.sub hweight).smul
    ((hc.comp (u, t) contDiffAt_snd).add (hq.smul (hv.comp (u, t) contDiffAt_snd)))).add
      (hweight.smul contDiffAt_const)

/-- A compact axis in a convex set admits one inward correction whose small-parameter
members stay in the set, uniformly over the compact axis. -/
theorem exists_inwardFirstJet_eventually_mem {S : Set E} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ × ℝ → E} (hf : ∀ t ∈ K, ContDiffAt ℝ 2 f (0, t))
    (hfS : ∀ u t, t ∈ K → f (u, t) ∈ S)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ K) :
    ∃ C > 0, ∃ y ∈ interior S,
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ K, inwardFirstJet f C y φ u t ∈ S := by
  have hK' : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  obtain ⟨δ, hδ, A, hrem⟩ :=
    hK'.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul (F := fun _ ↦ f) (x := id) (by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      obtain rfl : u = 0 := hu
      exact (hf t ht).comp (((0 : ℝ), t), ((0 : ℝ), t)) contDiffAt_snd) continuousOn_id
  let B : ℝ := max A 0 + 1
  have hAB : A ≤ B := (le_max_left A 0).trans (le_add_of_nonneg_right zero_le_one)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨y, hy⟩ := hSi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let C := (B + 1) / r
  have hC : 0 < C := div_pos (by linarith) hr
  have hBC : B < C * r := by
    dsimp only [C]
    rw [div_mul_cancel₀ _ hr.ne']
    linarith
  -- Choose the transverse parameter small enough uniformly on the compact slice.
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hφ
  let L : ℝ := |M| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hML : M ≤ L := (le_abs_self M).trans (by dsimp [L]; linarith)
  have hsmall : ∀ᶠ u : ℝ in 𝓝 0, |u| * L < δ ∧ C * (|u| * L) ^ 2 < 1 := by
    have h₁ : Tendsto (fun u : ℝ ↦ |u| * L) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.mul_const L).continuousAt.tendsto (x := (0 : ℝ))
    have hweight : Continuous (fun u : ℝ ↦ C * (|u| * L) ^ 2) :=
      continuous_const.mul ((continuous_abs.mul_const L).pow 2)
    have h₂ : Tendsto (fun u : ℝ ↦ C * (|u| * L) ^ 2) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        (hweight.continuousAt (x := (0 : ℝ))).tendsto
    exact (h₁.eventually (gt_mem_nhds hδ)).and
      (h₂.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨C, hC, y, hy, hsmall.mono fun u hu t ht ↦ ?_⟩
  set q := u * φ t with hq
  have hqL : |q| ≤ |u| * L := by
    rw [hq, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans hML) (abs_nonneg u)
  have hsq : q ^ 2 ≤ (|u| * L) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg q) (mul_nonneg (abs_nonneg u) hL.le)).2 hqL
  -- Apply the uniform remainder bound to the displacement along the transverse axis.
  have hqδ : ‖(q, (0 : ℝ))‖ < δ := by
    simpa [Prod.norm_mk, Real.norm_eq_abs, hδ] using hqL.trans_lt hu.1
  have hlin : fderiv ℝ f (0, t) (q, 0) = q • fderiv ℝ f (0, t) (1, 0) := by
    simpa using (fderiv ℝ f (0, t)).map_smul q (1, 0)
  have herror : ‖f (0, t) + q • fderiv ℝ f (0, t) (1, 0) - f (q, t)‖ ≤ B * q ^ 2 := by
    have heq : f (0, t) + q • fderiv ℝ f (0, t) (1, 0) - f (q, t) =
        -(f (q, t) - f (0, t) - q • fderiv ℝ f (0, t) (1, 0)) := by abel
    rw [heq, norm_neg]
    calc
      _ ≤ A * |q| * |q| := by
        simpa [hlin, Prod.norm_mk, Real.norm_eq_abs, abs_nonneg] using
          hrem (0, t) ⟨rfl, ht⟩ (q, 0) 0 hqδ.le (by simpa using hδ.le)
      _ ≤ B * |q| * |q| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (abs_nonneg q)) (abs_nonneg q)
      _ = B * q ^ 2 := by rw [mul_assoc, ← pow_two, sq_abs]
  by_cases hq0 : q = 0
  · simpa [inwardFirstJet_def, ← hq, hq0] using hfS 0 t ht
  have ha : 0 < C * q ^ 2 := mul_pos hC (sq_pos_of_ne_zero hq0)
  have ha₁ : C * q ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hsq hC.le).trans hu.2.le
  -- The affine jet's error fits inside the ball contributed by the inward correction.
  rw [inwardFirstJet_def, ← hq]
  apply hS.smul_add_smul_mem_of_norm_sub_lt (hfS q t ht) hball ha.le ha₁
  calc
    (1 - C * q ^ 2) * ‖f (0, t) + q • fderiv ℝ f (0, t) (1, 0) - f (q, t)‖
        ≤ ‖f (0, t) + q • fderiv ℝ f (0, t) (1, 0) - f (q, t)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.le)
    _ ≤ B * q ^ 2 := herror
    _ < C * q ^ 2 * r := by
      rw [mul_right_comm]
      exact mul_lt_mul_of_pos_right hBC (sq_pos_of_ne_zero hq0)

end TauCeti
