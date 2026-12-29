/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPullback
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cut-off forms on a cylinder and their fibre integrals

Let `V` be a real normed space, `θ` a form on `V` and `ρ` a smooth function on `ℝ`. This file
studies the form `ρ(s) pr₂^* θ` on the cylinder `ℝ × V` (`TauCeti.SmoothForm.cylinderCutoff`), for a
cutoff `ρ` which is `1` for small `s` and `0` for large `s`. If `θ` has degree `dim V`, then the
exterior derivative `ρ'(s) ds ∧ pr₂^* θ` is supported where `ρ` is not constant, and integrating
along the lines `ℝ × {v}` gives

`∫_{ℝ × V} d (ρ pr₂^* θ) = -∫_V θ`,

for the orientation of `ℝ × V` with the line first
(`TauCeti.SmoothForm.integral_mextDerivₗ_cylinderCutoff`).

## Main definitions

* `Module.Basis.cylinder`: the basis `(1, 0), (0, b 0), …` of `ℝ × V` for a basis `b` of `V`.
* `TauCeti.SmoothForm.cylinderCutoff`: the form `ρ(s) pr₂^* θ`.

## Main results

* `TauCeti.SmoothForm.mextDerivₗ_cylinderCutoff_apply_eq_zero`: the support of its derivative.
* `TauCeti.SmoothForm.mextDerivₗ_cylinderCutoff_apply_cylinder`: the value of its derivative on a
  cylinder basis.
* `TauCeti.SmoothForm.integral_mextDerivₗ_cylinderCutoff`: the integral of its derivative.
-/

public section

noncomputable section

open Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

section Basis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The basis of `ℝ × V` made of `(1, 0)` followed by the vectors of a basis of `V`. -/
def Module.Basis.cylinder (b : Basis (Fin k) ℝ V) : Basis (Fin (k + 1)) ℝ (ℝ × V) :=
  ((Basis.singleton (Fin 1) ℝ).prod b).reindex
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)))

/-- The cylinder basis is the product of the standard basis of `ℝ` and `b`, reindexed. -/
theorem Module.Basis.cylinder_def (b : Basis (Fin k) ℝ V) :
    b.cylinder = ((Basis.singleton (Fin 1) ℝ).prod b).reindex
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) :=
  (rfl)

/-- The first vector of the cylinder basis is `(1, 0)`. -/
@[simp]
theorem Module.Basis.cylinder_zero (b : Basis (Fin k) ℝ V) : b.cylinder 0 = (1, 0) := by
  have h : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))).symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]; ext; simp
  rw [Basis.cylinder, Basis.reindex_apply, h]
  simp

/-- The other vectors of the cylinder basis are those of `b`. -/
@[simp]
theorem Module.Basis.cylinder_succ (b : Basis (Fin k) ℝ V) (i : Fin k) :
    b.cylinder i.succ = (0, b i) := by
  have h : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))).symm i.succ = Sum.inr i := by
    rw [Equiv.symm_apply_eq]; ext; simp
  rw [Basis.cylinder, Basis.reindex_apply, h]
  simp

end Basis

namespace TauCeti.SmoothForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The form `ρ(s) pr₂^* θ` on the cylinder `ℝ × V`, for a smooth function `ρ` of `s : ℝ` and a form
`θ` on `V`. -/
def cylinderCutoff {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (θ : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    SmoothForm 𝓘(ℝ, ℝ × V) (ℝ × V) ℝ k :=
  localPullback ⟨fun w ↦ ρ w.1, (hρ.comp contDiff_fst).contMDiff⟩
    ⟨Prod.snd, contDiff_snd.contMDiff⟩ k θ

variable {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (θ : SmoothForm 𝓘(ℝ, V) V ℝ k)

/-- The value of `ρ(s) pr₂^* θ`. -/
theorem cylinderCutoff_apply (w : ℝ × V) :
    (cylinderCutoff hρ θ).val w = ρ w.1 • TauCeti.mpullback 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) Prod.snd θ.val w :=
  localPullback_apply _ _

variable {hρ θ}

/-- `ρ(s) pr₂^* θ` vanishes where `ρ` does. -/
theorem cylinderCutoff_apply_eq_zero_left {w : ℝ × V} (h : ρ w.1 = 0) :
    (cylinderCutoff hρ θ).val w = 0 := by
  rw [cylinderCutoff_apply, h]
  exact zero_smul ℝ _

/-- `ρ(s) pr₂^* θ` vanishes over the points where `θ` does. -/
theorem cylinderCutoff_apply_eq_zero_right {w : ℝ × V} (h : θ.val w.2 = 0) :
    (cylinderCutoff hρ θ).val w = 0 := by
  rw [cylinderCutoff_apply, mpullback_apply_eq_zero h]
  exact smul_zero _

/-- `ρ(s) pr₂^* θ` is the pullback of `θ` where `ρ = 1`. -/
theorem cylinderCutoff_apply_of_eq_one {w : ℝ × V} (h : ρ w.1 = 1) :
    (cylinderCutoff hρ θ).val w = TauCeti.mpullback 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) Prod.snd θ.val w := by
  rw [cylinderCutoff_apply, h]
  exact one_smul ℝ _

/-- **The support of the derivative of a cut-off top form.** Let `ρ` be `1` below `s₀ - ε` and `0`
above `s₀ + ε`, and let `θ` be a form of degree `dim V` vanishing off the ball of radius `ε`. Then
`d (ρ pr₂^* θ)` vanishes off the closed ball of radius `ε` around `(s₀, 0)`. -/
theorem mextDerivₗ_cylinderCutoff_apply_eq_zero [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = k) {s₀ ε : ℝ} (h₁ : ∀ s ≤ s₀ - ε, ρ s = 1) (h₂ : ∀ s, s₀ + ε ≤ s → ρ s = 0)
    (hθ : ∀ v, ε < ‖v‖ → θ.val v = 0) {w : ℝ × V} (hw : w ∉ Metric.closedBall (s₀, (0 : V)) ε) :
    (mextDerivₗ 𝓘(ℝ, ℝ × V) k (cylinderCutoff hρ θ)).val w = 0 := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or, not_le, not_le,
    dist_zero_right, Real.dist_eq, lt_abs] at hw
  rw [mextDerivₗ_apply]
  rcases hw with (hw | hw) | hw
  · refine (mextDeriv_congr_of_eventuallyEq (η := 0) ?_).trans (by simp)
    filter_upwards [(continuous_fst.tendsto w).eventually (lt_mem_nhds (b := w.1)
      (show s₀ + ε < w.1 by linarith))] with w' hw'
    exact cylinderCutoff_apply_eq_zero_left (h₂ _ (le_of_lt hw'))
  · refine (mextDeriv_congr_of_eventuallyEq
      (η := (mpullback _ contDiff_snd.contMDiff θ).val) ?_).trans ?_
    · filter_upwards [(continuous_fst.tendsto w).eventually (gt_mem_nhds
        (show w.1 < s₀ - ε by linarith))] with w' hw'
      rw [coe_mpullback]
      exact cylinderCutoff_apply_of_eq_one (h₁ _ (le_of_lt hw'))
    · rw [← mextDerivₗ_apply, mextDerivₗ_mpullback,
        eq_zero_of_finrank_lt (by omega) (mextDerivₗ 𝓘(ℝ, V) k θ), map_zero]
      rfl
  · refine (mextDeriv_congr_of_eventuallyEq (η := 0) ?_).trans (by simp)
    filter_upwards [(continuous_snd.norm.tendsto w).eventually (lt_mem_nhds hw)] with w' hw'
    exact cylinderCutoff_apply_eq_zero_right (hθ _ hw')

/-- **The derivative of a cut-off top form.** On the cylinder basis of a basis `b` of `V`, the value
of `d (ρ pr₂^* θ)` at `(s, v)` is `ρ'(s) θ_v(b)`: only the derivative along the line contributes. -/
theorem mextDerivₗ_cylinderCutoff_apply_cylinder (b : Basis (Fin k) ℝ V)
    (θ : SmoothForm 𝓘(ℝ, V) V ℝ k) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (w : ℝ × V) :
    (mextDerivₗ 𝓘(ℝ, ℝ × V) k (cylinderCutoff hρ θ)).val w b.cylinder =
      deriv ρ w.1 * θ.val w.2 b := by
  have hval (w : ℝ × V) (v : Fin k → ℝ × V) :
      (cylinderCutoff hρ θ).val w v = ρ w.1 * θ.val w.2 fun i ↦ (v i).2 := by
    rw [cylinderCutoff_apply, mpullback_eq_flat]
    refine congrArg (ρ w.1 * ·) ?_
    exact congrArg (θ.val w.2) (funext fun i ↦
      congrArg (fun L : ℝ × V →L[ℝ] V ↦ L (v i)) fderiv_snd)
  have hΩ : ContDiff ℝ (E := ℝ × V) (F := (ℝ × V) [⋀^Fin k]→L[ℝ] ℝ) ∞ (cylinderCutoff hρ θ).val :=
    isSmoothForm_modelSpace_iff.1 (cylinderCutoff hρ θ).isSmoothForm
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
  refine (extDeriv_apply (hΩ.differentiable (by simp) w) b.cylinder).trans ?_
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero]
  · have hF : DifferentiableAt ℝ (fun w ↦ (cylinderCutoff hρ θ).val w
        (Fin.removeNth 0 b.cylinder)) w :=
      (hΩ.differentiable (by simp) w).continuousAlternatingMap_apply_const _
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, w.2)) ((1 : ℝ), (0 : V)) w.1 :=
      HasDerivAt.prodMk (hasDerivAt_id w.1) (hasDerivAt_const w.1 w.2)
    have h := HasFDerivAt.comp_hasDerivAt (x := w.1) (f := fun s : ℝ ↦ (s, w.2))
      (l := fun w ↦ (cylinderCutoff hρ θ).val w (Fin.removeNth 0 b.cylinder))
      hF.hasFDerivAt hcurve
    have h' := (hρ.differentiable (by simp) w.1).hasDerivAt.mul_const (θ.val w.2 b)
    rw [Basis.cylinder_zero]
    simp only [Fin.val_zero, pow_zero, one_smul]
    refine h.unique (h'.congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
    refine (hval _ _).trans ?_
    refine congrArg (fun v ↦ ρ s * θ.val w.2 v) (funext fun i ↦ ?_)
    simp [Fin.removeNth, Basis.cylinder_succ]
  · -- the vector `(1, 0)` is an argument of the pullback of a form on `V`
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.succ_ne_zero i).symm
    have h0 : (fun w ↦ (cylinderCutoff hρ θ).val w
        (Fin.removeNth i.succ b.cylinder)) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by
      refine (hval _ _).trans ?_
      refine mul_eq_zero_of_right _ ((θ.val w.2).map_coord_zero j ?_)
      simp only [Fin.removeNth, hj, Basis.cylinder_zero]
      rfl
    refine smul_eq_zero_of_right _ ?_
    refine (congrArg (fun F : ℝ × V → ℝ ↦ fderiv ℝ F w (b.cylinder i.succ)) h0).trans ?_
    simp

/-- The integral of the derivative of a cutoff decreasing from `1` to `0`. -/
private theorem integral_deriv_eq_neg_one {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {s₁ s₂ : ℝ}
    (h₁ : ∀ s ≤ s₁, ρ s = 1) (h₂ : ∀ s, s₂ ≤ s → ρ s = 0) : ∫ s, deriv ρ s = -1 := by
  have hρ' : Integrable (deriv ρ) := by
    refine (hρ.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (.intro (isCompact_Icc (a := s₁) (b := s₂)) fun s hs ↦ ?_)
    rcases not_and_or.1 hs with hs | hs
    · have : ρ =ᶠ[𝓝 s] fun _ ↦ 1 :=
        (eventually_lt_nhds (not_le.1 hs)).mono fun t ht ↦ h₁ t (le_of_lt ht)
      rw [this.deriv_eq, deriv_const]
    · have : ρ =ᶠ[𝓝 s] fun _ ↦ 0 :=
        (eventually_gt_nhds (not_le.1 hs)).mono fun t ht ↦ h₂ t (le_of_lt ht)
      rw [this.deriv_eq, deriv_const]
  rw [integral_of_hasDerivAt_of_tendsto (m := 1) (n := 0)
    (fun s ↦ (hρ.differentiable (by simp) s).hasDerivAt) hρ'
    (tendsto_const_nhds.congr' ((eventually_le_atBot s₁).mono fun s hs ↦ (h₁ s hs).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop s₂).mono fun s hs ↦ (h₂ s hs).symm))]
  norm_num

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Fibre integration of the derivative of a cut-off form.** Let `ρ` be `1` on `(-∞, s₁]` and `0`
on `[s₂, ∞)`. The integral of `d (ρ pr₂^* θ)` over `ℝ × V`, oriented with the line first, is minus
the integral of `θ` over `V`. -/
theorem integral_mextDerivₗ_cylinderCutoff (b : Basis (Fin k) ℝ V)
    (θ : SmoothForm 𝓘(ℝ, V) V ℝ k) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {s₁ s₂ : ℝ}
    (h₁ : ∀ s ≤ s₁, ρ s = 1) (h₂ : ∀ s, s₂ ≤ s → ρ s = 0) :
    ∫ w, (mextDerivₗ 𝓘(ℝ, ℝ × V) k (cylinderCutoff hρ θ)).val w b.cylinder ∂b.cylinder.addHaar =
      -∫ v, θ.val v b ∂b.addHaar := by
  have hvol : (Basis.singleton (Fin 1) ℝ).addHaar = volume := by
    rw [← OrthonormalBasis.toBasis_singleton]
    exact OrthonormalBasis.addHaar_eq_volume _
  simp only [mextDerivₗ_cylinderCutoff_apply_cylinder]
  rw [Basis.cylinder, Basis.addHaar_reindex, Basis.prod_addHaar, hvol,
    integral_prod_mul (deriv ρ) fun v ↦ θ.val v b, integral_deriv_eq_neg_one hρ h₁ h₂, neg_one_mul]

end TauCeti.SmoothForm
