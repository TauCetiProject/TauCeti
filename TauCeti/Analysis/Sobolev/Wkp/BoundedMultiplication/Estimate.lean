/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Norm estimates for local Sobolev multiplication and division

A common bound on the derivatives of a scalar coefficient through order `k` controls
multiplication on `W^{k,p}`. If the coefficient is bounded away from zero, a bound on the
derivatives of its reciprocal controls division. The assumptions apply on the open domain,
including when it is unbounded.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem norm_iteratedGradient_le_of_forall_norm_lineDerivL_le
    {k : ℕ} (u : Wkp μ Ω p (k + 1)) {B : ℝ}
    (h : ∀ i, ‖lineDerivL (stdOrthonormalBasis ℝ E i) k u‖ ≤ B) :
    ‖iteratedGradient k u‖ ≤ (Module.finrank ℝ E : ℝ) ^ (k + 1) * B := by
  classical
  let b := stdOrthonormalBasis ℝ E
  refine (norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL k b u).trans ?_
  calc
    _ ≤ ∑ _ : Fin (k + 1) → Fin (Module.finrank ℝ E), B := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply]
      refine le_trans ?_ (h (r 0))
      cases k with
      | zero => simp [b]
      | succ k =>
        refine (norm_iteratedLineDerivZeroL_succ_apply_le k _ _).trans ?_
        simpa only [Function.comp_apply, Fin.tail_def, b.orthonormal.1, Finset.prod_const_one,
          one_mul] using norm_iteratedGradient_le k (lineDerivL (b (r 0)) (k + 1) u)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem value_lineDerivL_ae_eq_mul_add {k : ℕ} {ψ : E → ℝ} (hψ : ContDiffOn ℝ (k + 1) ψ Ω)
    {u w : Wkp μ Ω p (k + 1)} (hw : (value (k + 1) w : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x => ψ x * value (k + 1) u x) (v : E) :
    (value k (lineDerivL v k w) : E → ℝ) =ᵐ[μ.restrict Ω] fun x =>
      ψ x * value k (lineDerivL v k u) x + fderiv ℝ ψ x v * value k (lowerOrder k u) x := by
  have hd := (hasWeakLineDerivOn_lineDerivL v k u).contDiffOn_smul_of_ne_zero hψ (by simp)
  have hw' := (hasWeakLineDerivOn_lineDerivL v k w).congr_ae
    (by simpa only [smul_eq_mul] using hw)
  filter_upwards [hw'.ae_eq hd] with x hx
  simpa only [smul_eq_mul, value_succ] using hx

private theorem norm_lineDerivL_le_of_value_ae_eq_mul {k : ℕ} {M C : ℝ}
    (hM₀ : 0 ≤ M) (hC : 0 ≤ C)
    (ih : ∀ {ψ : E → ℝ}, ContDiffOn ℝ k ψ Ω →
      (∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
      ∀ u w : Wkp μ Ω p k, (value k w : E → ℝ) =ᵐ[μ.restrict Ω]
        (fun x => ψ x * value k u x) → ‖w‖ ≤ C * M * ‖u‖)
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ (k + 1) ψ Ω)
    (hM : ∀ j ≤ k + 1, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {u w : Wkp μ Ω p (k + 1)} (hw : (value (k + 1) w : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x => ψ x * value (k + 1) u x) {v : E} (hv : ‖v‖ = 1) :
    ‖lineDerivL v k w‖ ≤ 3 * (C * M * ‖u‖) := by
  have hψlow := hψ.of_le (show (k : WithTop ℕ∞) ≤ (k + 1 : ℕ) by exact_mod_cast k.le_succ)
  have hMlow : ∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M :=
    fun j hj x hx => hM j (hj.trans k.le_succ) x hx
  have hψv := hψ.fderiv_apply_of_isOpen Ω.isOpen (m := (k : WithTop ℕ∞)) le_rfl v
  have hMv : ∀ j ≤ k, ∀ x ∈ (Ω : Set E),
      ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ ψ y v) x‖ ≤ M := by
    intro j hj x hx
    exact (hψ.norm_iteratedFDeriv_fderiv_apply_le Ω.isOpen v hj hx).trans (by
      rw [hv, one_mul]
      exact hM (j + 1) (Nat.succ_le_succ hj) x hx)
  obtain ⟨w₁, hw₁⟩ := exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_iff.2 ⟨hψlow, M, hMlow⟩) (lineDerivL v k u)
  obtain ⟨w₂, hw₂⟩ := exists_value_ae_eq_mul_of_bddDerivOn
    (bddDerivOn_iff.2 ⟨hψv, M, hMv⟩) (lowerOrder k u)
  have heq : lineDerivL v k w = w₁ + w₂ := by
    apply ext k
    refine Lp.ext ?_
    filter_upwards [value_lineDerivL_ae_eq_mul_add hψ hw v, value_add_ae k w₁ w₂, hw₁, hw₂]
      with x hx hsum h₁ h₂
    rw [hx, hsum, Pi.add_apply, h₁, h₂]
  have hline : ‖lineDerivL v k u‖ ≤ 2 * ‖u‖ := by
    refine (norm_lineDerivL_apply_le v k u).trans ?_
    rw [hv, mul_one]
    exact mul_le_mul_of_nonneg_right (by norm_num : √(2 : ℝ) ≤ 2) (norm_nonneg u)
  have h₁ := (ih hψlow hMlow _ _ hw₁).trans
    (mul_le_mul_of_nonneg_left hline (mul_nonneg hC hM₀))
  have h₂ := (ih hψv hMv _ _ hw₂).trans
    (mul_le_mul_of_nonneg_left (norm_lowerOrder_le k u) (mul_nonneg hC hM₀))
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem exists_norm_le_of_value_ae_eq_mul_of_contDiffOn :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℝ}, 0 ≤ M → ∀ {ψ : E → ℝ}, ContDiffOn ℝ k ψ Ω →
        (∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
        ∀ u w : Wkp μ Ω p k, (value k w : E → ℝ) =ᵐ[μ.restrict Ω]
          (fun x => ψ x * value k u x) → ‖w‖ ≤ C * M * ‖u‖
  | 0 => by
    refine ⟨1, zero_le_one, ?_⟩
    intro M _ ψ _ hM u w hw
    rw [one_mul]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hw, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    change ‖w x‖ ≤ M * ‖u x‖
    simp only [value_zero] at hx
    rw [hx, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_iteratedFDeriv_zero] using hM 0 le_rfl x hxΩ
  | k + 1 => by
    obtain ⟨C, hC, ih⟩ := exists_norm_le_of_value_ae_eq_mul_of_contDiffOn k
    let d : ℝ := (Module.finrank ℝ E : ℝ) ^ (k + 1)
    refine ⟨(1 + 3 * d) * C, by dsimp [d]; positivity, ?_⟩
    intro M hM₀ ψ hψ hM u w hw
    have hlow := ih hM₀ (hψ.of_le (by exact_mod_cast k.le_succ))
      (fun j hj => hM j (hj.trans k.le_succ)) (lowerOrder k u) (lowerOrder k w)
      (by simpa only [← value_succ] using hw)
    have hlow' := hlow.trans
      (mul_le_mul_of_nonneg_left (norm_lowerOrder_le k u) (mul_nonneg hC hM₀))
    have htop := norm_iteratedGradient_le_of_forall_norm_lineDerivL_le w fun i => by
      refine norm_lineDerivL_le_of_value_ae_eq_mul hM₀ hC (fun h₁ h₂ => ih hM₀ h₁ h₂)
        hψ hM hw ?_
      exact (stdOrthonormalBasis ℝ E).orthonormal.1 i
    exact (norm_le_norm_lowerOrder_add_norm_iteratedGradient k w).trans
      ((add_le_add hlow' htop).trans_eq (by dsimp [d]; ring))

/-- Multiplication on `W^{k,p}(Ω)` by a scalar `Cᵏ` coefficient with derivatives bounded by `M`
has norm at most `C M`, where `C` depends only on the order and dimension. The estimate includes
`p = ∞` and applies on any open set, with all derivative bounds imposed only there. -/
theorem exists_value_ae_eq_mul_and_norm_le_of_contDiffOn (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℝ}, 0 ≤ M → ∀ {ψ : E → ℝ}, ContDiffOn ℝ k ψ Ω →
        (∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
        ∀ u : Wkp μ Ω p k, ∃ w : Wkp μ Ω p k,
          (value k w : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => ψ x * value k u x) ∧
          ‖w‖ ≤ C * M * ‖u‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_le_of_value_ae_eq_mul_of_contDiffOn (μ := μ) (p := p) (Ω := Ω) k
  refine ⟨C, hC, ?_⟩
  intro M hM₀ ψ hψ hM u
  obtain ⟨w, hw⟩ := exists_value_ae_eq_mul_of_bddDerivOn (bddDerivOn_iff.2 ⟨hψ, M, hM⟩) u
  exact ⟨w, hw, hest hM₀ hψ hM u w hw⟩

omit [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
private theorem exists_iteratedFDeriv_inv_bound (k : ℕ) (M : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {ρ : E → ℝ}, ContDiffOn ℝ k ρ Ω →
      (∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ρ x‖ ≤ M) →
      (∀ x ∈ (Ω : Set E), lam ≤ ρ x) →
      ∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j (fun y => (ρ y)⁻¹) x‖ ≤ Q := by
  obtain ⟨Q, hQ, hrecip⟩ := exists_norm_iteratedFDeriv_inv_le_div (E := E) (𝕜 := ℝ) k M hlam
  refine ⟨Q, hQ, ?_⟩
  intro ρ hρ hM hlamρ j hj x hx
  obtain ⟨g, hg, -, hgρ⟩ := hρ.exists_contDiff_eventuallyEq_of_finiteDimensional
    (Ω.isOpen.mem_nhds hx)
  have hgM (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i g x‖ ≤ M * 1 := by
    rw [(hgρ.iteratedFDeriv ℝ i).eq_of_nhds, mul_one]
    exact hM i hi x hx
  have hglam : lam * 1 ≤ ‖g x‖ := by
    rw [hgρ.eq_of_nhds, mul_one]
    exact (hlamρ x hx).trans (Real.le_norm_self _)
  have hinv : (fun y => (g y)⁻¹) =ᶠ[𝓝 x] fun y => (ρ y)⁻¹ :=
    hgρ.mono fun _ hy => congrArg Inv.inv hy
  rw [← (hinv.iteratedFDeriv ℝ j).eq_of_nhds]
  simpa only [div_one] using hrecip g 1 x one_pos hg hgM hglam j hj

/-- If a scalar `Cᵏ` coefficient is bounded below by `λ > 0` and its derivatives through order
`k` are bounded by `M` on `Ω`, its reciprocal acts boundedly on `W^{k,p}(Ω)`. In particular, if
`ρ v` is the value of `w ∈ W^{k,p}(Ω)`, the exact Sobolev witness for `v` has norm bounded by a
constant times `‖w‖`. The constant depends only on the order, dimension, `M`, and `λ`. -/
theorem exists_value_eq_and_norm_le_of_value_ae_eq_mul (k : ℕ) (M : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : E → ℝ}, ContDiffOn ℝ k ρ Ω →
      (∀ j ≤ k, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ j ρ x‖ ≤ M) →
      (∀ x ∈ (Ω : Set E), lam ≤ ρ x) →
      ∀ (v : Lp ℝ p (μ.restrict Ω)) (w : Wkp μ Ω p k),
        (value k w : E → ℝ) =ᵐ[μ.restrict Ω] (fun x => ρ x * v x) →
        ∃ V : Wkp μ Ω p k, value k V = v ∧ ‖V‖ ≤ C * ‖w‖ := by
  obtain ⟨Q, hQ, hbound⟩ := exists_iteratedFDeriv_inv_bound (Ω := Ω) k M hlam
  obtain ⟨C, hC, hmul⟩ :=
    exists_value_ae_eq_mul_and_norm_le_of_contDiffOn (μ := μ) (Ω := Ω) (p := p) k
  refine ⟨C * Q, mul_nonneg hC hQ, ?_⟩
  intro ρ hρ hM hlamρ v w hw
  have hne : ∀ x ∈ (Ω : Set E), ρ x ≠ 0 := fun x hx => (hlam.trans_le (hlamρ x hx)).ne'
  obtain ⟨V, hV, hnorm⟩ := hmul hQ (hρ.inv hne) (hbound hρ hM hlamρ) w
  refine ⟨V, Lp.ext ?_, hnorm⟩
  filter_upwards [hV, hw, ae_restrict_mem Ω.isOpen.measurableSet] with x hVx hwx hx
  rw [hVx, hwx]
  change (ρ x)⁻¹ * (ρ x * v x) = v x
  rw [← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]

end TauCeti.Wkp
