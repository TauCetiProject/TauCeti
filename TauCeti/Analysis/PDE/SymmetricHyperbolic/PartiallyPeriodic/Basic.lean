/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Multiplier.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Linear symmetric hyperbolic operators on curves in partially periodic Sobolev spaces

Let `Λ` be a discrete group of periods of `EuclideanSpace ℝ (Fin n)`, of any rank. A linear system
`L W = A⁰ ∂ₜW + Σⱼ Aʲ ∂ⱼW + B W` with bounded `Λ`-periodic coefficients acts on curves
`W ∈ C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` with values in `L²_Λ`: here `∂ₜW` is the derivative of
the curve in `L²_Λ`, and the `∂ⱼW` are weak derivatives. This differs from the pointwise expression
`LinearSystem.apply`, which reads a derivative that does not exist classically as zero. For a curve
whose values are jointly `C¹` the two agree.

## Main definitions

* `LinearSystem.HasBoundedPeriodicCoeffs S Λ t₁ t₂`: the periodicity, regularity and boundedness of
  the coefficients on the slab `[t₁, t₂] × ℝⁿ`.
* `IsSobolevCurve t₁ t₂ W`: the curve `W` belongs to `C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)`.
* `LinearSystem.sobolevApply S t w' w`: the element `A⁰ w' + Σⱼ Aʲ ∂ⱼw + B w` of `L²_Λ` at time `t`.
* `LinearSystem.sobolevSource S t₁ t₂ W`: the curve `L W` in `L²_Λ`.

## Main results

* `LinearSystem.hasBoundedPeriodicCoeffs_const`: constant coefficients satisfy these conditions.
* `LinearSystem.HasBoundedPeriodicCoeffs.toField_sobolevApply_ae_eq`: the values of `L W`.
* `LinearSystem.HasBoundedPeriodicCoeffs.toField_sobolevSource_ae_eq_apply`: `L W` is the pointwise
  expression `LinearSystem.apply` if the values of `W` are given by a `C¹` field.
* `isSobolevCurve_const`, `LinearSystem.sobolevSource_zero`: constant curves belong to the class,
  and `L 0 = 0`.
* `IsSobolevCurve.congr`, `sobolevTimeDeriv_congr`, `LinearSystem.sobolevSource_congr`: only the
  values of a curve on `[t₁, t₂]` matter.
* `LinearSystem.HasBoundedPeriodicCoeffs.continuousOn_sobolevSource`: `L W ∈ C([t₁, t₂]; L²_Λ)`.

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954), pp. 345–392.
-/

public section

open Filter Function Matrix MeasureTheory Set
open TauCeti.PartiallyPeriodicSobolev
open scoped Topology

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {S : LinearSystem n N}
  {t₁ t₂ t : ℝ}

/-- The coefficients of a linear system are `Λ`-periodic, regular and bounded on the slab
`[t₁, t₂] × ℝⁿ`: the time coefficient `A⁰` is `C¹` with bounded time derivative, the space
coefficients `Aʲ` are continuous, with a bounded derivative `∂ⱼAʲ` and `C¹` in space, and `B` is
continuous. All coefficients are bounded. Of the first derivatives only those in the energy matrix
`∂ₜA⁰ + Σⱼ ∂ⱼAʲ - B - Bᵀ` need a bound. Derivatives are taken at the interior times, so nothing is
asked about how the coefficients continue past `t₁` and `t₂`. -/
structure LinearSystem.HasBoundedPeriodicCoeffs (S : LinearSystem n N)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (t₁ t₂ : ℝ) : Prop where
  /-- The time coefficient is periodic. -/
  periodic_A0 : ∀ t ∈ Icc t₁ t₂, ∀ ℓ ∈ Λ, Periodic (S.A0 t) ℓ
  /-- The space coefficients are periodic. -/
  periodic_A : ∀ j, ∀ t ∈ Icc t₁ t₂, ∀ ℓ ∈ Λ, Periodic (S.A j t) ℓ
  /-- The zeroth-order coefficient is periodic. -/
  periodic_B : ∀ t ∈ Icc t₁ t₂, ∀ ℓ ∈ Λ, Periodic (S.B t) ℓ
  /-- The time coefficient is `C¹` on the closed slab. -/
  contDiffOn_A0 : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (Icc t₁ t₂ ×ˢ univ)
  /-- The space coefficients are continuous on the closed slab. -/
  continuousOn_A : ∀ j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A j p.1 p.2)
    (Icc t₁ t₂ ×ˢ univ)
  /-- The space coefficients are `C¹` in space. -/
  contDiff_A : ∀ j, ∀ t ∈ Ioo t₁ t₂, ContDiff ℝ 1 fun x ↦ of.symm (S.A j t x)
  /-- The zeroth-order coefficient is continuous on the closed slab. -/
  continuousOn_B : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (Icc t₁ t₂ ×ˢ univ)
  /-- The time coefficient is bounded. -/
  exists_bound_A0 : ∃ C, ∀ t ∈ Icc t₁ t₂, ∀ x a b, |S.A0 t x a b| ≤ C
  /-- The space coefficients are bounded. -/
  exists_bound_A : ∀ j, ∃ C, ∀ t ∈ Icc t₁ t₂, ∀ x a b, |S.A j t x a b| ≤ C
  /-- The zeroth-order coefficient is bounded. -/
  exists_bound_B : ∃ C, ∀ t ∈ Icc t₁ t₂, ∀ x a b, |S.B t x a b| ≤ C
  /-- The time derivative of the time coefficient is bounded. -/
  exists_bound_matDt_A0 : ∃ C, ∀ t ∈ Ioo t₁ t₂, ∀ x a b, |matDt S.A0 t x a b| ≤ C
  /-- The derivative of each space coefficient in its own direction is bounded. -/
  exists_bound_matDx_A : ∀ j, ∃ C, ∀ t ∈ Ioo t₁ t₂, ∀ x a b, |matDx (S.A j) j t x a b| ≤ C

namespace LinearSystem.HasBoundedPeriodicCoeffs

private theorem continuous_entry {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2) (Icc t₁ t₂ ×ˢ univ))
    (ht : t ∈ Icc t₁ t₂) (a b : Fin N) : Continuous fun x ↦ M t x a b :=
  ((hM.comp_continuous (Continuous.prodMk_right t) fun _ ↦ ⟨ht, mem_univ _⟩).matrix_elem a b)

private theorem continuousOn_entry {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2) (Icc t₁ t₂ ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) : ContinuousOn (fun t ↦ M t x a b) (Icc t₁ t₂) :=
  (continuous_id.matrix_elem a b).comp_continuousOn
    (hM.comp (Continuous.prodMk_left x).continuousOn fun _ ht ↦ ⟨ht, mem_univ _⟩)

/-- The entries of `A⁰` are multipliers of `L²_Λ` at every time of the slab. -/
theorem isMultiplier_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Icc t₁ t₂)
    (a b : Fin N) : IsMultiplier Λ fun x ↦ S.A0 t x a b :=
  have ⟨_, hC⟩ := hS.exists_bound_A0
  .of_continuous (continuous_entry hS.contDiffOn_A0.continuousOn ht a b)
    (fun ℓ hℓ ↦ (hS.periodic_A0 t ht ℓ hℓ).comp fun M ↦ M a b) fun x ↦ hC t ht x a b

/-- The entries of `Aʲ` are multipliers of `L²_Λ` at every time of the slab. -/
theorem isMultiplier_A (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (j : Fin n) (ht : t ∈ Icc t₁ t₂)
    (a b : Fin N) : IsMultiplier Λ fun x ↦ S.A j t x a b :=
  have ⟨_, hC⟩ := hS.exists_bound_A j
  .of_continuous (continuous_entry (hS.continuousOn_A j) ht a b)
    (fun ℓ hℓ ↦ (hS.periodic_A j t ht ℓ hℓ).comp fun M ↦ M a b) fun x ↦ hC t ht x a b

/-- The entries of `B` are multipliers of `L²_Λ` at every time of the slab. -/
theorem isMultiplier_B (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Icc t₁ t₂)
    (a b : Fin N) : IsMultiplier Λ fun x ↦ S.B t x a b :=
  have ⟨_, hC⟩ := hS.exists_bound_B
  .of_continuous (continuous_entry hS.continuousOn_B ht a b)
    (fun ℓ hℓ ↦ (hS.periodic_B t ht ℓ hℓ).comp fun M ↦ M a b) fun x ↦ hC t ht x a b

/-- At the interior times `A⁰` is `C¹` near every point of space. -/
theorem contDiffAt_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Ioo t₁ t₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) (t, x) :=
  hS.contDiffOn_A0.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)

/-- At the interior times the entries of `A⁰` are differentiable in time, with derivative
`matDt S.A0`. -/
theorem hasDerivAt_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Ioo t₁ t₂)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    HasDerivAt (fun s ↦ S.A0 s x a b) (matDt S.A0 t x a b) t := by
  rw [matDt_apply]
  exact (differentiableAt_entry_fst ((hS.contDiffAt_A0 ht x).differentiableAt one_ne_zero)
    a b).hasDerivAt

/-- The entries of `∂ₜA⁰` are multipliers of `L²_Λ` at every interior time. -/
theorem isMultiplier_matDt_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Ioo t₁ t₂)
    (a b : Fin N) : IsMultiplier Λ fun x ↦ matDt S.A0 t x a b := by
  obtain ⟨C, hC⟩ := hS.exists_bound_matDt_A0
  refine .of_continuous (continuous_iff_continuousAt.2 fun x ↦ ?_) (fun ℓ hℓ x ↦ ?_)
    fun x ↦ hC t ht x a b
  · have h := ((hS.contDiffAt_A0 ht x).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))))
    have h' := (continuousAt_pi.1 (continuousAt_pi.1 h a) b).comp
      (Continuous.prodMk_right t).continuousAt
    refine h'.congr (.of_forall fun y ↦ ?_)
    exact (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M a b) (matDt_eq_fderiv_apply
      ((hS.contDiffAt_A0 ht y).differentiableAt one_ne_zero))).symm
  · simp only [matDt_apply]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hS.periodic_A0 s hs ℓ hℓ x]

/-- At the interior times the entries of `Aʲ` are `C¹` in space. -/
theorem contDiff_A_entry (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (j : Fin n)
    (ht : t ∈ Ioo t₁ t₂) (a b : Fin N) : ContDiff ℝ 1 fun x ↦ S.A j t x a b := by
  simpa only [of_symm_apply] using contDiff_pi.1 (contDiff_pi.1 (hS.contDiff_A j t ht) a) b

/-- The entries of `∂ⱼAʲ` are multipliers of `L²_Λ` at every interior time. -/
theorem isMultiplier_matDx_A (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (j : Fin n)
    (ht : t ∈ Ioo t₁ t₂) (a b : Fin N) : IsMultiplier Λ fun x ↦ matDx (S.A j) j t x a b := by
  obtain ⟨C, hC⟩ := hS.exists_bound_matDx_A j
  refine .of_continuous ?_ (fun ℓ hℓ x ↦ ?_) fun x ↦ hC t ht x a b
  · simp only [matDx_apply]
    exact ((hS.contDiff_A_entry j ht a b).continuous_fderiv one_ne_zero).clm_apply continuous_const
  · have h : (fun y ↦ S.A j t (y + ℓ) a b) = fun y ↦ S.A j t y a b :=
      funext fun y ↦ by rw [hS.periodic_A j t (Ioo_subset_Icc_self ht) ℓ hℓ y]
    simp only [matDx_apply]
    rw [← fderiv_comp_add_right (f := fun y ↦ S.A j t y a b), h]

/-- Bounded periodic coefficients on a slab are so on a shorter slab. -/
theorem mono (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) {s₁ s₂ : ℝ} (h₁ : t₁ ≤ s₁) (h₂ : s₂ ≤ t₂) :
    S.HasBoundedPeriodicCoeffs Λ s₁ s₂ := by
  have hI := Icc_subset_Icc h₁ h₂
  have hO := Ioo_subset_Ioo h₁ h₂
  have hP : Icc s₁ s₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Icc t₁ t₂ ×ˢ univ :=
    prod_mono_left hI
  exact
    { periodic_A0 := fun t ht ↦ hS.periodic_A0 t (hI ht)
      periodic_A := fun j t ht ↦ hS.periodic_A j t (hI ht)
      periodic_B := fun t ht ↦ hS.periodic_B t (hI ht)
      contDiffOn_A0 := hS.contDiffOn_A0.mono hP
      continuousOn_A := fun j ↦ (hS.continuousOn_A j).mono hP
      contDiff_A := fun j t ht ↦ hS.contDiff_A j t (hO ht)
      continuousOn_B := hS.continuousOn_B.mono hP
      exists_bound_A0 := hS.exists_bound_A0.imp fun _ h t ht ↦ h t (hI ht)
      exists_bound_A := fun j ↦ (hS.exists_bound_A j).imp fun _ h t ht ↦ h t (hI ht)
      exists_bound_B := hS.exists_bound_B.imp fun _ h t ht ↦ h t (hI ht)
      exists_bound_matDt_A0 := hS.exists_bound_matDt_A0.imp fun _ h t ht ↦ h t (hO ht)
      exists_bound_matDx_A := fun j ↦ (hS.exists_bound_matDx_A j).imp fun _ h t ht ↦ h t (hO ht) }

end LinearSystem.HasBoundedPeriodicCoeffs

/-- A linear system with constant coefficients has bounded periodic coefficients, for every group of
periods. -/
theorem LinearSystem.hasBoundedPeriodicCoeffs_const (M₀ : Matrix (Fin N) (Fin N) ℝ)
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
  exists_bound_A0 := (exists_abs_apply_le M₀).imp fun _ h _ _ _ ↦ h
  exists_bound_A j := (exists_abs_apply_le (M j)).imp fun _ h _ _ _ ↦ h
  exists_bound_B := (exists_abs_apply_le M').imp fun _ h _ _ _ ↦ h
  exists_bound_matDt_A0 := ⟨0, by simp⟩
  exists_bound_matDx_A _ := ⟨0, by simp⟩

variable [DiscreteTopology Λ]

/-! ### Curves -/

/-- The curve `W` belongs to `C¹([t₁, t₂]; L²_Λ(ℝᴺ)) ∩ C([t₁, t₂]; H¹_Λ(ℝᴺ))`. -/
structure IsSobolevCurve (t₁ t₂ : ℝ) (W : ℝ → sobolevSpaceVec Λ 1 N) : Prop where
  /-- The curve is continuous in `H¹_Λ`. -/
  continuousOn : ContinuousOn W (Icc t₁ t₂)
  /-- The curve is continuously differentiable in `L²_Λ`. -/
  contDiffOn : ContDiffOn ℝ 1 (fun t ↦ inclusionVec N zero_le_one (W t)) (Icc t₁ t₂)

/-- The derivative in `L²_Λ`, within the interval `[t₁, t₂]`, of a curve in `H¹_Λ`. -/
noncomputable def sobolevTimeDeriv (t₁ t₂ : ℝ) (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    sobolevSpaceVec Λ 0 N :=
  derivWithin (fun s ↦ inclusionVec N zero_le_one (W s)) (Icc t₁ t₂) t

/-- The defining formula of `sobolevTimeDeriv`. -/
theorem sobolevTimeDeriv_def (t₁ t₂ : ℝ) (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ W t =
      derivWithin (fun s ↦ inclusionVec N zero_le_one (W s)) (Icc t₁ t₂) t :=
  (rfl)

/-- A derivative in `L²_Λ` of the curve within `[t₁, t₂]` is its time derivative. -/
theorem sobolevTimeDeriv_eq_of_hasDerivWithinAt {W : ℝ → sobolevSpaceVec Λ 1 N}
    {w' : sobolevSpaceVec Λ 0 N} (h : t₁ < t₂) (ht : t ∈ Icc t₁ t₂)
    (hW : HasDerivWithinAt (fun s ↦ inclusionVec N zero_le_one (W s)) w' (Icc t₁ t₂) t) :
    sobolevTimeDeriv t₁ t₂ W t = w' := by
  rw [sobolevTimeDeriv_def]
  exact hW.derivWithin (uniqueDiffOn_Icc h t ht)

/-- Outside the interval the time derivative is zero by convention. -/
theorem sobolevTimeDeriv_of_notMem (W : ℝ → sobolevSpaceVec Λ 1 N) (ht : t ∉ Icc t₁ t₂) :
    sobolevTimeDeriv t₁ t₂ W t = 0 := by
  rw [sobolevTimeDeriv_def]
  exact derivWithin_zero_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

/-- The time derivative depends only on the values of the curve on `[t₁, t₂]`. -/
theorem sobolevTimeDeriv_congr {V W : ℝ → sobolevSpaceVec Λ 1 N} (h : EqOn V W (Icc t₁ t₂))
    (t : ℝ) : sobolevTimeDeriv t₁ t₂ V t = sobolevTimeDeriv t₁ t₂ W t := by
  by_cases ht : t ∈ Icc t₁ t₂
  · rw [sobolevTimeDeriv_def, sobolevTimeDeriv_def]
    exact derivWithin_congr (fun s hs ↦ by rw [h hs]) (by rw [h ht])
  · rw [sobolevTimeDeriv_of_notMem _ ht, sobolevTimeDeriv_of_notMem _ ht]

/-- The time derivative of a constant multiple. -/
@[simp]
theorem sobolevTimeDeriv_const_smul (t₁ t₂ c : ℝ) (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ (fun t ↦ c • W t) t = c • sobolevTimeDeriv t₁ t₂ W t := by
  simp only [sobolevTimeDeriv_def, map_smul]
  exact derivWithin_fun_const_smul_field c _

/-- The time derivative of the negative of a curve. -/
@[simp]
theorem sobolevTimeDeriv_neg (t₁ t₂ : ℝ) (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ (fun t ↦ -W t) t = -sobolevTimeDeriv t₁ t₂ W t := by
  simpa only [neg_one_smul] using sobolevTimeDeriv_const_smul t₁ t₂ (-1) W t

/-- The time derivative of a constant curve vanishes. -/
@[simp]
theorem sobolevTimeDeriv_const (t₁ t₂ : ℝ) (w : sobolevSpaceVec Λ 1 N) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ (fun _ ↦ w) t = 0 := by
  simp only [sobolevTimeDeriv_def, derivWithin_fun_const]

/-- A constant curve is in the class. -/
theorem isSobolevCurve_const (t₁ t₂ : ℝ) (w : sobolevSpaceVec Λ 1 N) :
    IsSobolevCurve t₁ t₂ fun _ ↦ w :=
  ⟨continuousOn_const, contDiffOn_const⟩

namespace IsSobolevCurve

variable {V W : ℝ → sobolevSpaceVec Λ 1 N}

/-- The time derivative of a curve is its derivative within the interval. -/
theorem hasDerivWithinAt (hW : IsSobolevCurve t₁ t₂ W) (ht : t ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun s ↦ inclusionVec N zero_le_one (W s)) (sobolevTimeDeriv t₁ t₂ W t)
      (Icc t₁ t₂) t := by
  rw [sobolevTimeDeriv_def]
  exact (hW.contDiffOn.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- The time derivative of a curve is its derivative at the interior times. -/
theorem hasDerivAt (hW : IsSobolevCurve t₁ t₂ W) (ht : t ∈ Ioo t₁ t₂) :
    HasDerivAt (fun s ↦ inclusionVec N zero_le_one (W s)) (sobolevTimeDeriv t₁ t₂ W t) t :=
  (hW.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The time derivative of a curve is continuous in `L²_Λ`. -/
theorem continuousOn_sobolevTimeDeriv (hW : IsSobolevCurve t₁ t₂ W) :
    ContinuousOn (sobolevTimeDeriv t₁ t₂ W) (Icc t₁ t₂) := by
  rcases lt_or_ge t₁ t₂ with h | h
  · rw [funext (sobolevTimeDeriv_def t₁ t₂ W)]
    exact hW.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl
  · exact (subsingleton_Icc_of_ge h).continuousOn _

/-- A curve that agrees on `[t₁, t₂]` with a curve of the class is in the class. -/
theorem congr (hW : IsSobolevCurve t₁ t₂ W) (h : EqOn V W (Icc t₁ t₂)) : IsSobolevCurve t₁ t₂ V :=
  ⟨hW.continuousOn.congr h, hW.contDiffOn.congr fun t ht ↦ by rw [h ht]⟩

/-- A curve of the class on `[t₁, t₂]` is in the class on a shorter interval. -/
theorem mono (hW : IsSobolevCurve t₁ t₂ W) {s₁ s₂ : ℝ} (h₁ : t₁ ≤ s₁) (h₂ : s₂ ≤ t₂) :
    IsSobolevCurve s₁ s₂ W :=
  ⟨hW.continuousOn.mono (Icc_subset_Icc h₁ h₂), hW.contDiffOn.mono (Icc_subset_Icc h₁ h₂)⟩

/-- The sum of two curves of the class is in the class. -/
theorem add (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) :
    IsSobolevCurve t₁ t₂ fun t ↦ V t + W t :=
  ⟨hV.continuousOn.add hW.continuousOn, by
    simpa only [map_add] using hV.contDiffOn.add hW.contDiffOn⟩

/-- The difference of two curves of the class is in the class. -/
theorem sub (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) :
    IsSobolevCurve t₁ t₂ fun t ↦ V t - W t :=
  ⟨hV.continuousOn.sub hW.continuousOn, by
    simpa only [map_sub] using hV.contDiffOn.sub hW.contDiffOn⟩

/-- A constant multiple of a curve of the class is in the class. -/
theorem const_smul (hW : IsSobolevCurve t₁ t₂ W) (c : ℝ) :
    IsSobolevCurve t₁ t₂ fun t ↦ c • W t :=
  ⟨hW.continuousOn.const_smul c, by
    simpa only [map_smul] using hW.contDiffOn.const_smul c⟩

/-- The negative of a curve of the class is in the class. -/
theorem neg (hW : IsSobolevCurve t₁ t₂ W) : IsSobolevCurve t₁ t₂ fun t ↦ -W t :=
  ⟨hW.continuousOn.neg, by simpa only [map_neg] using hW.contDiffOn.neg⟩

/-- The time derivative of a sum. -/
theorem sobolevTimeDeriv_add (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ (fun t ↦ V t + W t) t =
      sobolevTimeDeriv t₁ t₂ V t + sobolevTimeDeriv t₁ t₂ W t := by
  by_cases ht : t ∈ Icc t₁ t₂
  · simp only [sobolevTimeDeriv_def, map_add]
    exact derivWithin_fun_add (hV.hasDerivWithinAt ht).differentiableWithinAt
      (hW.hasDerivWithinAt ht).differentiableWithinAt
  · simp only [sobolevTimeDeriv_of_notMem _ ht, add_zero]

/-- The time derivative of a difference. -/
theorem sobolevTimeDeriv_sub (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) (t : ℝ) :
    sobolevTimeDeriv t₁ t₂ (fun t ↦ V t - W t) t =
      sobolevTimeDeriv t₁ t₂ V t - sobolevTimeDeriv t₁ t₂ W t := by
  by_cases ht : t ∈ Icc t₁ t₂
  · simp only [sobolevTimeDeriv_def, map_sub]
    exact derivWithin_fun_sub (hV.hasDerivWithinAt ht).differentiableWithinAt
      (hW.hasDerivWithinAt ht).differentiableWithinAt
  · simp only [sobolevTimeDeriv_of_notMem _ ht, sub_zero]

/-- On a shorter interval, endpoints included, a curve has the same time derivative. -/
theorem sobolevTimeDeriv_subset (hW : IsSobolevCurve t₁ t₂ W) {s₁ s₂ : ℝ} (h₁ : t₁ ≤ s₁)
    (h₂ : s₂ ≤ t₂) (hs : s₁ < s₂) (ht : t ∈ Icc s₁ s₂) :
    sobolevTimeDeriv s₁ s₂ W t = sobolevTimeDeriv t₁ t₂ W t :=
  have hI := Icc_subset_Icc h₁ h₂
  sobolevTimeDeriv_eq_of_hasDerivWithinAt hs ht ((hW.hasDerivWithinAt (hI ht)).mono hI)

end IsSobolevCurve

/-! ### The operator -/

/-- The linear operator `A⁰ w' + Σⱼ Aʲ ∂ⱼw + B w` at time `t`, for `w ∈ H¹_Λ` with weak derivatives
`∂ⱼw` and `w' ∈ L²_Λ` in the place of the time derivative. -/
noncomputable def LinearSystem.sobolevApply (S : LinearSystem n N) (t : ℝ)
    (w' : sobolevSpaceVec Λ 0 N) (w : sobolevSpaceVec Λ 1 N) : sobolevSpaceVec Λ 0 N :=
  mulVecL (S.A0 t) w' + ∑ j, mulVecL (S.A j t) (weakDerivVec N j w) +
    mulVecL (S.B t) (inclusionVec N zero_le_one w)

/-- The defining formula of `LinearSystem.sobolevApply`. -/
theorem LinearSystem.sobolevApply_def (S : LinearSystem n N) (t : ℝ) (w' : sobolevSpaceVec Λ 0 N)
    (w : sobolevSpaceVec Λ 1 N) :
    S.sobolevApply t w' w = mulVecL (S.A0 t) w' + ∑ j, mulVecL (S.A j t) (weakDerivVec N j w) +
      mulVecL (S.B t) (inclusionVec N zero_le_one w) :=
  (rfl)

/-- The operator is linear: it maps sums to sums. -/
@[simp]
theorem LinearSystem.sobolevApply_add (S : LinearSystem n N) (t : ℝ)
    (v' w' : sobolevSpaceVec Λ 0 N) (v w : sobolevSpaceVec Λ 1 N) :
    S.sobolevApply t (v' + w') (v + w) = S.sobolevApply t v' v + S.sobolevApply t w' w := by
  simp only [sobolevApply_def, map_add, Finset.sum_add_distrib]
  abel

/-- The operator is linear: it maps multiples to multiples. -/
@[simp]
theorem LinearSystem.sobolevApply_smul (S : LinearSystem n N) (t c : ℝ)
    (w' : sobolevSpaceVec Λ 0 N) (w : sobolevSpaceVec Λ 1 N) :
    S.sobolevApply t (c • w') (c • w) = c • S.sobolevApply t w' w := by
  simp only [sobolevApply_def, map_smul, smul_add, Finset.smul_sum]

/-- The operator is linear: it maps differences to differences. -/
@[simp]
theorem LinearSystem.sobolevApply_sub (S : LinearSystem n N) (t : ℝ)
    (v' w' : sobolevSpaceVec Λ 0 N) (v w : sobolevSpaceVec Λ 1 N) :
    S.sobolevApply t (v' - w') (v - w) = S.sobolevApply t v' v - S.sobolevApply t w' w := by
  simp only [sobolevApply_def, map_sub, Finset.sum_sub_distrib]
  abel

/-- The operator is linear: it maps zero to zero. -/
@[simp]
theorem LinearSystem.sobolevApply_zero (S : LinearSystem n N) (t : ℝ) :
    S.sobolevApply t (0 : sobolevSpaceVec Λ 0 N) 0 = 0 := by
  simp only [sobolevApply_def, map_zero, Finset.sum_const_zero, add_zero]

/-- The operator is linear: it maps negatives to negatives. -/
@[simp]
theorem LinearSystem.sobolevApply_neg (S : LinearSystem n N) (t : ℝ)
    (w' : sobolevSpaceVec Λ 0 N) (w : sobolevSpaceVec Λ 1 N) :
    S.sobolevApply t (-w') (-w) = -S.sobolevApply t w' w := by
  simpa only [neg_one_smul] using S.sobolevApply_smul t (-1) w' w

/-- The curve `L W` in `L²_Λ` for a curve `W` in the class `IsSobolevCurve t₁ t₂`. -/
noncomputable def LinearSystem.sobolevSource (S : LinearSystem n N) (t₁ t₂ : ℝ)
    (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) : sobolevSpaceVec Λ 0 N :=
  S.sobolevApply t (sobolevTimeDeriv t₁ t₂ W t) (W t)

/-- The defining formula of `LinearSystem.sobolevSource`. -/
theorem LinearSystem.sobolevSource_def (S : LinearSystem n N) (t₁ t₂ : ℝ)
    (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    S.sobolevSource t₁ t₂ W t = S.sobolevApply t (sobolevTimeDeriv t₁ t₂ W t) (W t) :=
  (rfl)

/-- At a time of `[t₁, t₂]` the source depends only on the values of the curve on `[t₁, t₂]`. -/
theorem LinearSystem.sobolevSource_congr (S : LinearSystem n N) {V W : ℝ → sobolevSpaceVec Λ 1 N}
    (h : EqOn V W (Icc t₁ t₂)) (ht : t ∈ Icc t₁ t₂) :
    S.sobolevSource t₁ t₂ V t = S.sobolevSource t₁ t₂ W t := by
  rw [sobolevSource_def, sobolevSource_def, sobolevTimeDeriv_congr h, h ht]

/-- The source of a sum of two curves is the sum of their sources. -/
theorem LinearSystem.sobolevSource_add (S : LinearSystem n N) {V W : ℝ → sobolevSpaceVec Λ 1 N}
    (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) (t : ℝ) :
    S.sobolevSource t₁ t₂ (fun t ↦ V t + W t) t =
      S.sobolevSource t₁ t₂ V t + S.sobolevSource t₁ t₂ W t := by
  simp only [sobolevSource_def, hV.sobolevTimeDeriv_add hW, sobolevApply_add]

/-- The source of a difference of two curves is the difference of their sources. -/
theorem LinearSystem.sobolevSource_sub (S : LinearSystem n N) {V W : ℝ → sobolevSpaceVec Λ 1 N}
    (hV : IsSobolevCurve t₁ t₂ V) (hW : IsSobolevCurve t₁ t₂ W) (t : ℝ) :
    S.sobolevSource t₁ t₂ (fun t ↦ V t - W t) t =
      S.sobolevSource t₁ t₂ V t - S.sobolevSource t₁ t₂ W t := by
  simp only [sobolevSource_def, hV.sobolevTimeDeriv_sub hW, sobolevApply_sub]

/-- The source of a constant multiple of a curve is the multiple of its source. -/
@[simp]
theorem LinearSystem.sobolevSource_const_smul (S : LinearSystem n N) (t₁ t₂ c : ℝ)
    (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    S.sobolevSource t₁ t₂ (fun t ↦ c • W t) t = c • S.sobolevSource t₁ t₂ W t := by
  simp only [sobolevSource_def, sobolevTimeDeriv_const_smul, sobolevApply_smul]

/-- The source of the negative of a curve is the negative of its source. -/
@[simp]
theorem LinearSystem.sobolevSource_neg (S : LinearSystem n N) (t₁ t₂ : ℝ)
    (W : ℝ → sobolevSpaceVec Λ 1 N) (t : ℝ) :
    S.sobolevSource t₁ t₂ (fun t ↦ -W t) t = -S.sobolevSource t₁ t₂ W t := by
  simp only [sobolevSource_def, sobolevTimeDeriv_neg, sobolevApply_neg]

/-- The source of the zero curve is zero. -/
@[simp]
theorem LinearSystem.sobolevSource_zero (S : LinearSystem n N) (t₁ t₂ t : ℝ) :
    S.sobolevSource t₁ t₂ (fun _ ↦ (0 : sobolevSpaceVec Λ 1 N)) t = 0 := by
  rw [sobolevSource_def, sobolevTimeDeriv_const, sobolevApply_zero]

/-- On a shorter interval, endpoints included, a curve has the same source. -/
theorem LinearSystem.sobolevSource_subset (S : LinearSystem n N) {W : ℝ → sobolevSpaceVec Λ 1 N}
    (hW : IsSobolevCurve t₁ t₂ W) {s₁ s₂ : ℝ} (h₁ : t₁ ≤ s₁) (h₂ : s₂ ≤ t₂) (hs : s₁ < s₂)
    (ht : t ∈ Icc s₁ s₂) : S.sobolevSource s₁ s₂ W t = S.sobolevSource t₁ t₂ W t := by
  rw [sobolevSource_def, sobolevSource_def, hW.sobolevTimeDeriv_subset h₁ h₂ hs ht]

namespace LinearSystem.HasBoundedPeriodicCoeffs

/-- **The values of the operator**: almost everywhere they are `A⁰ w' + Σⱼ Aʲ ∂ⱼw + B w`. -/
theorem toField_sobolevApply_ae_eq (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂) (ht : t ∈ Icc t₁ t₂)
    (w' : sobolevSpaceVec Λ 0 N) (w : sobolevSpaceVec Λ 1 N) :
    toField (S.sobolevApply t w' w) =ᵐ[volume] fun x ↦ S.A0 t x *ᵥ toField w' x +
      ∑ j, S.A j t x *ᵥ toField (weakDerivVec N j w) x + S.B t x *ᵥ toField w x := by
  rw [sobolevApply_def]
  filter_upwards [toField_add_ae_eq (mulVecL (S.A0 t) w' +
      ∑ j, mulVecL (S.A j t) (weakDerivVec N j w)) (mulVecL (S.B t) (inclusionVec N zero_le_one w)),
    toField_add_ae_eq (mulVecL (S.A0 t) w') (∑ j, mulVecL (S.A j t) (weakDerivVec N j w)),
    toField_finsetSum_ae_eq Finset.univ fun j ↦ mulVecL (S.A j t) (weakDerivVec N j w),
    toField_mulVecL_ae_eq (hS.isMultiplier_A0 ht) w',
    toField_mulVecL_ae_eq (hS.isMultiplier_B ht) (inclusionVec N zero_le_one w),
    ae_all_iff.2 fun j ↦ toField_mulVecL_ae_eq (hS.isMultiplier_A j ht) (weakDerivVec N j w)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, toField_inclusionVec]
  simp only [h₆]

/-- **The operator agrees with the pointwise one on `C¹` fields**: if the values of a curve `W` of
the class are given by a field `u` that is jointly `C¹` on the open slab, then at every interior
time the values of `L W` are `LinearSystem.apply S u`. -/
theorem toField_sobolevSource_ae_eq_apply (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    {W : ℝ → sobolevSpaceVec Λ 1 N} (hW : IsSobolevCurve t₁ t₂ W)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (Ioo t₁ t₂ ×ˢ univ))
    (hWu : ∀ s ∈ Ioo t₁ t₂, toField (W s) =ᵐ[volume] u s) (ht : t ∈ Ioo t₁ t₂) :
    toField (S.sobolevSource t₁ t₂ W t) =ᵐ[volume] S.apply u t := by
  have hut (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 1 (uncurry u) (t, x) :=
    hu.contDiffAt (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem)
  have hux : ContDiff ℝ 1 (u t) := contDiff_iff_contDiffAt.2 fun x ↦
    (hut x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have htime : toField (sobolevTimeDeriv t₁ t₂ W t) =ᵐ[volume] fun x ↦ deriv (fun s ↦ u s x) t := by
    refine toField_ae_eq_of_hasDerivAt (u := u) (hW.hasDerivAt ht) ?_ (.of_forall fun x ↦ ?_)
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simpa only [toField_inclusionVec] using hWu s hs
    · exact (TauCeti.hasDerivAt_slice_left
        ((hut x).differentiableAt one_ne_zero)).differentiableAt.hasDerivAt
  rw [sobolevSource_def]
  filter_upwards [hS.toField_sobolevApply_ae_eq (Ioo_subset_Icc_self ht)
      (sobolevTimeDeriv t₁ t₂ W t) (W t), htime, hWu t ht,
    ae_all_iff.2 (toField_weakDerivVec_ae_eq_fderiv hux (hWu t ht))] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, apply_def]

/-- `A⁰ w` is a continuous curve in `L²_Λ` if `w` is. -/
theorem continuousOn_mulVecL_A0 (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    {w : ℝ → sobolevSpaceVec Λ 0 N} (hw : ContinuousOn w (Icc t₁ t₂)) :
    ContinuousOn (fun t ↦ mulVecL (S.A0 t) (w t)) (Icc t₁ t₂) :=
  have ⟨_, hC⟩ := hS.exists_bound_A0
  continuousOn_mulVecL (fun _ ↦ hS.isMultiplier_A0)
    (fun t ht a b ↦ .of_forall fun x ↦ hC t ht x a b)
    (fun a b ↦ .of_forall fun x ↦ continuousOn_entry hS.contDiffOn_A0.continuousOn x a b) hw

/-- **The operator maps the class `C¹([t₁, t₂]; L²_Λ) ∩ C([t₁, t₂]; H¹_Λ)` to
`C([t₁, t₂]; L²_Λ)`.** -/
theorem continuousOn_sobolevSource (hS : S.HasBoundedPeriodicCoeffs Λ t₁ t₂)
    {W : ℝ → sobolevSpaceVec Λ 1 N} (hW : IsSobolevCurve t₁ t₂ W) :
    ContinuousOn (S.sobolevSource t₁ t₂ W) (Icc t₁ t₂) := by
  simp only [funext (S.sobolevSource_def t₁ t₂ W), sobolevApply_def]
  obtain ⟨_, hC⟩ := hS.exists_bound_B
  refine ((hS.continuousOn_mulVecL_A0 hW.continuousOn_sobolevTimeDeriv).add
    (continuousOn_finsetSum _ fun j _ ↦ ?_)).add
    (continuousOn_mulVecL (fun _ ↦ hS.isMultiplier_B)
      (fun t ht a b ↦ .of_forall fun x ↦ hC t ht x a b)
      (fun a b ↦ .of_forall fun x ↦ continuousOn_entry hS.continuousOn_B x a b)
      ((inclusionVec N zero_le_one).continuous.comp_continuousOn hW.continuousOn))
  obtain ⟨_, hC⟩ := hS.exists_bound_A j
  exact continuousOn_mulVecL (fun _ ↦ hS.isMultiplier_A j)
    (fun t ht a b ↦ .of_forall fun x ↦ hC t ht x a b)
    (fun a b ↦ .of_forall fun x ↦ continuousOn_entry (hS.continuousOn_A j) x a b)
    ((weakDerivVec N j).continuous.comp_continuousOn hW.continuousOn)

end LinearSystem.HasBoundedPeriodicCoeffs

end TauCeti.SymmetricHyperbolic
