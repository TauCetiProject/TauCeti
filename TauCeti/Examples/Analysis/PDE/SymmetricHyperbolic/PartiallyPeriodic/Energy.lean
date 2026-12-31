/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.PartiallyPeriodic.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Multiplier.Matrix

/-!
# The energy identity in `L²_Λ`: damped transport and a system that is not symmetric

* Damped transport `∂ₜW + Σⱼ aⱼ ∂ⱼW + b W = 0` (`dampedTransport a b`) in any dimension: a solution
  in `C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` satisfies `‖W(t)‖ = e^{-b (t - s)} ‖W(s)‖`
  (`norm_eq_exp_mul_of_dampedTransport`). The norm is constant for `b = 0`, and decays for `b > 0`,
  which confirms the sign of `-(B + Bᵀ)` in the energy matrix.
* The system `∂ₜW₀ + ∂ₓW₁ = 0`, `∂ₜW₁ = 0` (`shearSystem`), with constant coefficients, is not
  symmetric. For `f ∈ H²_Λ` it has the solution `(-t ∂ₓf, f)` (`shearCurve f`), and the square of
  its `L²` norm is `t² ‖∂ₓf‖² + ‖f‖²` (`norm_sq_shearCurve`). The initial
  norm is `‖f‖`, and the norm grows at a rate given by a derivative of `f`.
-/

public section

open Matrix MeasureTheory Set
open TauCeti.PartiallyPeriodicSobolev
open scoped InnerProductSpace

namespace TauCeti.SymmetricHyperbolic.Examples

variable {n N : ℕ}

/-! ### Constant coefficients -/

/-- A linear system with constant coefficients has bounded periodic coefficients, for every group of
periods. -/
theorem hasBoundedPeriodicCoeffs_const (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (M : Fin n → Matrix (Fin N) (Fin N) ℝ) (M' : Matrix (Fin N) (Fin N) ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (t₁ t₂ : ℝ) :
    (⟨fun _ _ ↦ M₀, fun j _ _ ↦ M j, fun _ _ ↦ M'⟩ :
      LinearSystem n N).HasBoundedPeriodicCoeffs Λ t₁ t₂ where
  periodic_A0 _ _ _ _ _ := by rfl
  periodic_A _ _ _ _ _ _ := by rfl
  periodic_B _ _ _ _ _ := by rfl
  contDiffOn_A0 := contDiffOn_const
  continuousOn_A _ := continuousOn_const
  contDiff_A _ _ _ := contDiff_const
  continuousOn_B := continuousOn_const
  exists_bound_A0 := ⟨∑ a, ∑ b, |M₀ a b|, fun _ _ _ a b ↦
    (Finset.single_le_sum (f := fun b ↦ |M₀ a b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, |M₀ a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))⟩
  exists_bound_A j := ⟨∑ a, ∑ b, |M j a b|, fun _ _ _ a b ↦
    (Finset.single_le_sum (f := fun b ↦ |M j a b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, |M j a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))⟩
  exists_bound_B := ⟨∑ a, ∑ b, |M' a b|, fun _ _ _ a b ↦
    (Finset.single_le_sum (f := fun b ↦ |M' a b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, |M' a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))⟩
  exists_bound_matDt_A0 := ⟨0, by simp⟩
  exists_bound_matDx_A _ := ⟨0, by simp⟩

/-! ### Damped transport -/

/-- Transport of each component with the constant velocity `a` and damping `b`:
`∂ₜW + Σⱼ aⱼ ∂ⱼW + b W`. -/
@[expose] noncomputable def dampedTransport (a : Fin n → ℝ) (b : ℝ) : LinearSystem n N :=
  ⟨fun _ _ ↦ 1, fun j _ _ ↦ a j • 1, fun _ _ ↦ b • 1⟩

/-- The energy matrix of damped transport is `-2 b`. -/
theorem energyMatrix_dampedTransport (a : Fin n → ℝ) (b t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (dampedTransport a b : LinearSystem n N).energyMatrix t x = (-(2 * b)) • 1 := by
  simp only [LinearSystem.energyMatrix_def, dampedTransport, matDt_const, matDx_const,
    Finset.sum_const_zero, transpose_smul, transpose_one]
  module

variable {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ] {t₁ t₂ s t : ℝ}

/-- A continuous function on `[t₁, t₂]` with zero derivative on `(t₁, t₂)` is constant. -/
private theorem eq_of_hasDerivAt_eq_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₁ t₂))
    (hg' : ∀ r ∈ Ioo t₁ t₂, HasDerivAt g 0 r) (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) :
    g s = g t := by
  rw [← interior_Icc] at hg'
  have hdiff := fun r hr ↦ (hg' r hr).differentiableAt.differentiableWithinAt
    (s := interior (Icc t₁ t₂))
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hg hdiff fun r hr ↦ (hg' r hr).deriv.ge
  have hn := antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hg hdiff fun r hr ↦ (hg' r hr).deriv.le
  rcases le_total s t with hst | hst
  · exact le_antisymm (hm hs ht hst) (hn hs ht hst)
  · exact le_antisymm (hn ht hs hst) (hm ht hs hst)

/-- **A solution of damped transport** in `C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` has
`‖W(t)‖ = e^{-b (t - s)} ‖W(s)‖` for all `s, t ∈ [t₁, t₂]`. -/
theorem norm_eq_exp_mul_of_dampedTransport {a : Fin n → ℝ} {b : ℝ}
    {W : ℝ → sobolevSpaceVec Λ 1 N} (hW : IsSobolevCurve t₁ t₂ W)
    (h : ∀ t ∈ Ioo t₁ t₂, (dampedTransport a b).sobolevSource t₁ t₂ W t = 0)
    (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) :
    ‖inclusionVec N zero_le_one (W t)‖ =
      Real.exp (-b * (t - s)) * ‖inclusionVec N zero_le_one (W s)‖ := by
  have hS : (dampedTransport a b : LinearSystem n N).HasBoundedPeriodicCoeffs Λ t₁ t₂ :=
    hasBoundedPeriodicCoeffs_const _ _ _ Λ t₁ t₂
  have hE (r : ℝ) : (dampedTransport a b : LinearSystem n N).sobolevEnergy r
      (inclusionVec N zero_le_one (W r)) = ‖inclusionVec N zero_le_one (W r)‖ ^ 2 := by
    rw [LinearSystem.sobolevEnergy_def]
    simp only [dampedTransport, mulVecL_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  -- The function `e^{2br} E(r)` is constant.
  have hcont : ContinuousOn (fun r ↦ Real.exp (2 * b * r) *
      ‖inclusionVec N zero_le_one (W r)‖ ^ 2) (Icc t₁ t₂) :=
    (by fun_prop : Continuous fun r ↦ Real.exp (2 * b * r)).continuousOn.mul
      (hW.contDiffOn.continuousOn.norm.pow 2)
  have hderiv (r : ℝ) (hr : r ∈ Ioo t₁ t₂) : HasDerivAt (fun r ↦ Real.exp (2 * b * r) *
      ‖inclusionVec N zero_le_one (W r)‖ ^ 2) 0 r := by
    have h₁ := hS.hasDerivAt_sobolevEnergy hW hr (fun _ ↦ isSymm_one)
      fun j _ ↦ isSymm_one.smul (a j)
    simp only [hE, h r hr, inner_zero_right, mul_zero, add_zero,
      show (dampedTransport a b : LinearSystem n N).energyMatrix r = fun _ ↦ (-(2 * b)) • 1 from
        funext (energyMatrix_dampedTransport a b r), mulVecL_const_smul, mulVecL_one,
      _root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h₁
    refine ((((hasDerivAt_id r).const_mul (2 * b)).exp).mul h₁).congr_deriv ?_
    simp only [id, mul_one]
    ring
  have hconst : Real.exp (2 * b * t) * ‖inclusionVec N zero_le_one (W t)‖ ^ 2 =
      Real.exp (2 * b * s) * ‖inclusionVec N zero_le_one (W s)‖ ^ 2 :=
    eq_of_hasDerivAt_eq_zero hcont hderiv ht hs
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have he : Real.exp (2 * b * s) = Real.exp (2 * b * t) * Real.exp (-b * (t - s)) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  refine mul_left_cancel₀ (Real.exp_pos (2 * b * t)).ne' (hconst.trans ?_)
  rw [he, mul_pow, mul_assoc]

/-! ### A system that is not symmetric -/

/-- The system `∂ₜW₀ + ∂ₓW₁`, `∂ₜW₁` on the line; its spatial coefficient is not symmetric. -/
@[expose] noncomputable def shearSystem : LinearSystem 1 2 :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, 1; 0, 0], fun _ _ ↦ 0⟩

/-- The spatial coefficient of `shearSystem` is not symmetric, so `shearSystem` is not symmetric
hyperbolic. -/
theorem not_isSymmetricHyperbolic_shearSystem (lowerBound : ℝ) :
    ¬ shearSystem.IsSymmetricHyperbolic lowerBound := fun h ↦ by
  have h' := (((shearSystem.isSymmetricHyperbolic_iff lowerBound).1 h).2 0 0).2.1 0
  simpa [shearSystem] using h'.apply 0 1

variable {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 1))} [DiscreteTopology Γ]

/-- The curve `(-t ∂ₓf, f)`. -/
@[expose] noncomputable def shearCurve (f : sobolevSpace Γ 2) (t : ℝ) : sobolevSpaceVec Γ 1 2 :=
  WithLp.toLp 2 ![-(t • weakDeriv 0 f), inclusion one_le_two f]

private theorem inclusionVec_shearCurve (f : sobolevSpace Γ 2) (t : ℝ) :
    inclusionVec 2 zero_le_one (shearCurve f t) =
      WithLp.toLp 2 ![0, inclusion zero_le_two f] +
        t • WithLp.toLp 2 ![-inclusion zero_le_one (weakDeriv 0 f), 0] := by
  ext1 j
  fin_cases j <;> simp [shearCurve]

private theorem hasDerivAt_shearCurve (f : sobolevSpace Γ 2) (t : ℝ) :
    HasDerivAt (fun s ↦ inclusionVec 2 zero_le_one (shearCurve f s))
      (WithLp.toLp 2 ![-inclusion zero_le_one (weakDeriv 0 f), 0]) t := by
  simp only [inclusionVec_shearCurve]
  simpa using ((hasDerivAt_id t).smul_const
    (WithLp.toLp 2 ![-inclusion zero_le_one (weakDeriv 0 f), 0] :
      sobolevSpaceVec Γ 0 2)).const_add (WithLp.toLp 2 ![0, inclusion zero_le_two f])

/-- The curve `(-t ∂ₓf, f)` is in the class of the energy identity. -/
theorem isSobolevCurve_shearCurve (f : sobolevSpace Γ 2) (t₁ t₂ : ℝ) :
    IsSobolevCurve t₁ t₂ (shearCurve f) where
  continuousOn := by
    have h : shearCurve f = fun t ↦ WithLp.toLp 2 ![0, inclusion one_le_two f] +
        t • WithLp.toLp 2 ![-weakDeriv 0 f, 0] := by
      ext1 t
      ext1 j
      fin_cases j <;> simp [shearCurve]
    rw [h]
    fun_prop
  contDiffOn := by
    simp only [inclusionVec_shearCurve]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

/-- The curve `(-t ∂ₓf, f)` solves the shear system. -/
theorem sobolevSource_shearCurve (f : sobolevSpace Γ 2) (ht : t ∈ Ioo t₁ t₂) :
    shearSystem.sobolevSource t₁ t₂ (shearCurve f) t = 0 := by
  have hd : sobolevTimeDeriv t₁ t₂ (shearCurve f) t =
      WithLp.toLp 2 ![-inclusion zero_le_one (weakDeriv 0 f), 0] :=
    ((isSobolevCurve_shearCurve f t₁ t₂).hasDerivAt ht).unique (hasDerivAt_shearCurve f t)
  have h₁ : (mulL (fun _ ↦ (1 : ℝ)) : sobolevSpace Γ 0 →L[ℝ] sobolevSpace Γ 0) = .id ℝ _ := mulL_one
  have h₀ : (mulL (fun _ ↦ (0 : ℝ)) : sobolevSpace Γ 0 →L[ℝ] sobolevSpace Γ 0) = 0 :=
    ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.1
      ((norm_mulL_apply_le le_rfl (by simp) x).trans_eq (zero_mul _))
  rw [LinearSystem.sobolevSource_def, LinearSystem.sobolevApply_def, hd]
  ext1 j
  fin_cases j <;>
    simp [shearSystem, mulVecL_apply, shearCurve, h₀, h₁, inclusion_weakDeriv]

/-- **Growth without symmetry**: the solution `(-t ∂ₓf, f)` of the shear system has
`‖W(t)‖² = t² ‖∂ₓf‖² + ‖f‖²` in `L²`. -/
theorem norm_sq_shearCurve (f : sobolevSpace Γ 2) (t : ℝ) :
    ‖inclusionVec 2 zero_le_one (shearCurve f t)‖ ^ 2 =
      t ^ 2 * ‖inclusion zero_le_one (weakDeriv 0 f)‖ ^ 2 + ‖inclusion zero_le_two f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [shearCurve, norm_smul, mul_pow]

end TauCeti.SymmetricHyperbolic.Examples
