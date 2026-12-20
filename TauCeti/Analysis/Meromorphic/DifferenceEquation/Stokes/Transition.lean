/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Stokes transitions on overlaps of admissible domains

Given two pole-bounded gauges from a common model to the same system, for contracting `q` (‖q‖ < 1),
the transition `F⁻¹ * G` is holomorphic, block upper unitriangular and horizontal for the model.
On a triple overlap the transitions satisfy the cocycle identity. These statements
take the gauges as inputs and do not require a choice of summation procedure.

## References

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679, after Corollary 3.4.
  https://doi.org/10.5802/afst.1784
* J.-P. Ramis, J. Sauloy, C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §4.4.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℤ}
  {q c d e : ℂˣ} {F G H : ℂ → Matrix ι ι ℂ}

/-- The transition from one choice of gauge to another. -/
noncomputable def stokesTransition (F G : ℂ → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  (F z)⁻¹ * G z

/-- Evaluate the transition matrix at a point. -/
theorem stokesTransition_apply (F G : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    stokesTransition F G z = (F z)⁻¹ * G z := by
  unfold stokesTransition
  rfl

section Transition

variable {z : ℂ}

@[simp] theorem mul_stokesTransition (hF : (F z).det ≠ 0) (G : ℂ → Matrix ι ι ℂ) :
    F z * stokesTransition F G z = G z :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hF)

theorem stokesTransition_eq_iff (hF : (F z).det ≠ 0) {M : Matrix ι ι ℂ} :
    stokesTransition F G z = M ↔ F z * M = G z := by
  rw [stokesTransition_apply]
  let := Matrix.invertibleOfIsUnitDet (F z) (isUnit_iff_ne_zero.mpr hF)
  exact (Matrix.inv_mul_eq_iff_eq_mul_of_invertible (F z) (G z) M).trans eq_comm

@[simp] theorem stokesTransition_self (hF : (F z).det ≠ 0) :
    stokesTransition F F z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF)

@[simp] theorem stokesTransition_inv (hF : (F z).det ≠ 0) (G : ℂ → Matrix ι ι ℂ) :
    (stokesTransition F G z)⁻¹ = stokesTransition G F z := by
  rw [stokesTransition_apply, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),
    stokesTransition_apply]

@[simp] theorem stokesTransition_mul_stokesTransition (hG : (G z).det ≠ 0)
    (F H : ℂ → Matrix ι ι ℂ) :
    stokesTransition F G z * stokesTransition G H z = stokesTransition F H z := by
  rw [stokesTransition_apply, Matrix.mul_assoc, mul_stokesTransition hG, stokesTransition_apply]

@[simp] theorem stokesTransition_one_left (G : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    stokesTransition (fun _ ↦ 1) G z = G z := by simp [stokesTransition_apply]

@[simp] theorem stokesTransition_one_right (F : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    stokesTransition F (fun _ ↦ 1) z = (F z)⁻¹ := by simp [stokesTransition_apply]

/-- Changing the two local trivializations on the right acts by a coboundary. -/
theorem stokesTransition_mul_right (F G S T : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    stokesTransition (fun w ↦ F w * S w) (fun w ↦ G w * T w) z =
      (S z)⁻¹ * stokesTransition F G z * T z := by
  simp only [stokesTransition_apply, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- A common change of target trivialization leaves the transition unchanged. -/
theorem stokesTransition_mul_left {P : ℂ → Matrix ι ι ℂ} (hP : IsUnit (P z).det)
    (F G : ℂ → Matrix ι ι ℂ) :
    stokesTransition (fun w ↦ P w * F w) (fun w ↦ P w * G w) z = stokesTransition F G z := by
  simp only [stokesTransition_apply, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hP]

theorem blockUnitriangular_stokesTransition {α : Type*} [LinearOrder α] {ν : ι → α}
    (hF : (F z).BlockUnitriangular ν) (hG : (G z).BlockUnitriangular ν) :
    (stokesTransition F G z).BlockUnitriangular ν :=
  hF.inv.mul hG

theorem analyticOnNhd_stokesTransition {s : Set ℂ}
    (hF : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ F z a b) s)
    (hG : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ G z a b) s)
    (hdet : ∀ z ∈ s, (F z).det ≠ 0) (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦ stokesTransition F G z i j) s := by
  intro z hz
  exact AnalyticAt.matrix_mul_apply
    (AnalyticAt.matrix_inv_apply (fun a b ↦ hF a b z hz) (hdet z hz))
    (fun a b ↦ hG a b z hz) i j

theorem stokesTransition_mul_eq_mul_stokesTransition {q : ℂ} {A B C : Matrix ι ι ℂ}
    (hf : F (q * z) * B = A * F z) (hg : G (q * z) * C = A * G z)
    (hF : IsUnit (F z).det) (hF' : IsUnit (F (q * z)).det) :
    stokesTransition F G (q * z) * C = B * stokesTransition F G z :=
  Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul hf hg hF hF'

end Transition

namespace HasSlopePoleBound

/-- The transition between two pole-bounded gauges is block upper unitriangular on the overlap. -/
theorem blockUnitriangular_stokesTransition (hF : HasSlopePoleBound q μ c F)
    (hG : HasSlopePoleBound q μ d G) {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :
    (stokesTransition F G z).BlockUnitriangular μ :=
  TauCeti.blockUnitriangular_stokesTransition
    (hF.blockUnitriangular hz.1) (hG.blockUnitriangular hz.2)

/-- For contracting `q`, the transition is holomorphic on the overlap. -/
theorem analyticOnNhd_stokesTransition (hq : ‖(q : ℂ)‖ < 1)
    (hF : HasSlopePoleBound q μ c F) (hG : HasSlopePoleBound q μ d G) (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦ (stokesTransition F G z) i j)
      (admissibleDomain (q : ℂ) (c : ℂ) ∩ admissibleDomain (q : ℂ) (d : ℂ)) :=
  TauCeti.analyticOnNhd_stokesTransition
    (fun a b ↦ (hF.analyticOnNhd hq a b).mono Set.inter_subset_left)
    (fun a b ↦ (hG.analyticOnNhd hq a b).mono Set.inter_subset_right)
    (fun _ hz ↦ (hF.blockUnitriangular hz.1).isUnit_det.ne_zero) i j

/-- A pole-bounded gauge and a second intertwiner give a horizontal transition
on the admissible domain of the first gauge. -/
theorem stokesTransition_mul_eq_mul_stokesTransition (hF : HasSlopePoleBound q μ c F)
    {A B : ℂ → Matrix ι ι ℂ}
    {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hf : F ((q : ℂ) * z) * B z = A z * F z) (hg : G ((q : ℂ) * z) * B z = A z * G z) :
    stokesTransition F G ((q : ℂ) * z) * B z = B z * (stokesTransition F G z) := by
  have hqz := (mul_mem_admissibleDomain_iff (Units.ne_zero q) (Units.ne_zero c)).mpr hz
  exact TauCeti.stokesTransition_mul_eq_mul_stokesTransition hf hg
    (hF.blockUnitriangular hz).isUnit_det (hF.blockUnitriangular hqz).isUnit_det

end HasSlopePoleBound

variable {A B : ℂ → Matrix ι ι ℂ}

/-- A pole-bounded intertwiner from the model to the target on a direction open. -/
structure StokesGauge (q : ℂˣ) (μ : ι → ℤ) (A B : ℂ → Matrix ι ι ℂ) (c : ℂˣ) where
  /-- The gauge matrix. -/
  val : ℂ → Matrix ι ι ℂ
  /-- The gauge is normalized to the identity outside the admissible domain. -/
  outside : ∀ z ∉ admissibleDomain (q : ℂ) (c : ℂ), val z = 1
  /-- The gauge is block unitriangular on the admissible domain, with each above-diagonal
  block's pole order bounded by the slope gap. -/
  bound : HasSlopePoleBound q μ c val
  /-- The gauge intertwines the model and the target. -/
  intertwines : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), val ((q : ℂ) * z) * B z = A z * val z

attribute [simp] StokesGauge.outside

namespace StokesGauge

variable {c : ℂˣ} {F : ℂ → Matrix ι ι ℂ}
  (hF : HasSlopePoleBound q μ c F)
  (h : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), F ((q : ℂ) * z) * B z = A z * F z)

/-- Normalize a local intertwiner by extending it by the identity off its direction open. -/
noncomputable def ofLocal (hF : HasSlopePoleBound q μ c F)
    (h : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), F ((q : ℂ) * z) * B z = A z * F z) :
    StokesGauge q μ A B c where
  val := (admissibleDomain (q : ℂ) (c : ℂ)).mulIndicator F
  outside _ hz := Set.mulIndicator_of_notMem hz _
  bound := hF.congr fun _ hz ↦ (Set.mulIndicator_of_mem hz _).symm
  intertwines z hz := by
    rw [Set.mulIndicator_of_mem hz,
      Set.mulIndicator_of_mem ((mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr hz)]
    exact h z hz

@[simp] theorem val_ofLocal (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    (ofLocal hF h).val z = F z := Set.mulIndicator_of_mem hz _

end StokesGauge

@[ext] theorem StokesGauge.ext {c : ℂˣ} {S T : StokesGauge q μ A B c}
    (h : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), S.val z = T.val z) : S = T := by
  have he : S.val = T.val :=
    (Set.mulIndicator_eq_self.mpr (Function.mulSupport_subset_iff'.mpr S.outside)).symm.trans
      ((Set.mulIndicator_congr (fun z hz ↦ h z hz)).trans
        (Set.mulIndicator_eq_self.mpr (Function.mulSupport_subset_iff'.mpr T.outside)))
  cases S; cases T; congr

end TauCeti
