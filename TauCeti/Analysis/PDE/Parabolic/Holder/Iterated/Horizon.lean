/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Const
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm

/-!
# The constant of the parabolic Schauder estimate grows with the horizon

On a time slab `E × [a, b]`, the Schauder estimate for the Cauchy problem of
`P u = ∂ₜu - A·D_x²u - B·D_xu - C·u` reads

`‖u‖_{2+α,par} ≤ K (‖P u‖_{α,par} + ‖u(·, a)‖_{C^{2,α}})`,

and similarly at every order `k`. Its constant depends on the length `T = b - a` of the slab:
the estimates proved in Tau Ceti take a bound `T₀` on the horizon
(`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL` in
`TauCeti.Analysis.PDE.Parabolic.Holder.Schauder`, and
`TauCeti.ParabolicCkHolderSpace.exists_norm_le_parabolicOperatorL` in
`TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Solvability`), and for constant coefficients the
constant is `C (1 + T)`
(`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_const` in
`TauCeti.Analysis.PDE.Parabolic.Holder.ConstantCoefficient.CauchyProblem`). This file shows that
the dependence on the horizon cannot be removed from any of these estimates, and that for the
constant-coefficient estimate at order two the linear growth in `T` is the right order.

The witness is the elapsed time `u(x, t) = t - a`. It has no spatial derivatives, so for `C = 0`
and any coefficients `A`, `B` it solves `P u = 1`
(`TauCeti.ParabolicCkHolderSpace.parabolicOperatorL_compSlabTime_apply`), with initial trace `0`,
while `‖u‖ ≥ sup |u| = b - a`. Every constant `K` valid on the slab therefore satisfies
`b - a ≤ K ‖1‖`:

* in `C_b^{2+α,1+α/2}`, where `‖1‖_{α,par} = 1`, the bound is `b - a ≤ K`
  (`TauCeti.ParabolicC2HolderSpace.sub_le_of_forall_norm_le_parabolicOperatorL`);
* in `C_{par,b}^{k+2+α}`, where `‖1‖_{k+α,par} ≤ 2`, it is `b - a ≤ 2 K`
  (`TauCeti.ParabolicCkHolderSpace.sub_le_two_mul_of_forall_norm_le_parabolicOperatorL`).

Consequently the uniform estimates cannot hold with a constant independent of the horizon: for an
ellipticity constant `λ ≥ 0`, the scaled heat operator `∂ₜ - λΔ` has coefficients satisfying the
ellipticity bounds `λ ≤ Λ` and every norm bound `K ≥ λ` (respectively `K ≥ 2λ`), and no single
constant works for it on all slabs `ℝⁿ × [0, T]`
(`TauCeti.ParabolicC2HolderSpace.not_exists_forall_norm_le_euclideanParabolicOperatorL` and
`TauCeti.ParabolicCkHolderSpace.not_exists_forall_norm_le_parabolicOperatorL`).

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (the Schauder estimates for the Cauchy problem on a finite horizon).
-/

public section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b}

/-- A constant `K` with `b - a ≤ K x` for some `x ≥ 0` and `a < b` is nonnegative. -/
private theorem nonneg_of_sub_le_mul {K x : ℝ} (hab : a < b) (hx : 0 ≤ x) (h : b - a ≤ K * x) :
    0 ≤ K :=
  (pos_of_mul_pos_left ((sub_pos.2 hab).trans_le h) hx).le

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with the entries of `μ • 1` has quadratic form `μ ‖ξ‖²`. -/
private theorem toQuadraticForm'_of_apply_eq_smul_one {μ : ℝ} {M : Matrix ι ι ℝ}
    (hM : ∀ i j, M i j = (μ • (1 : Matrix ι ι ℝ)) i j) (ξ : EuclideanSpace ℝ ι) :
    M.toQuadraticForm' ξ = μ * ‖ξ‖ ^ 2 := by
  rw [Matrix.ext hM, PDE.toQuadraticForm'_smul_one]

omit [Fintype ι] in
/-- For `μ ≥ 0`, the entries of `μ • 1` have norm at most `μ`. -/
private theorem norm_smul_one_apply_le {μ : ℝ} (hμ : 0 ≤ μ) (i j : ι) :
    ‖(μ • (1 : Matrix ι ι ℝ)) i j‖ ≤ μ := by
  rw [Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp [abs_of_nonneg hμ, hμ]

end Matrix

namespace ParabolicCkHolderSpace

/- The shortcut instances of the operator files, so that the coefficient types here carry the same
instances as the operators. The order-two Hessian shortcuts are needed for the scalar Hessian
coefficient type of `sub_le_two_mul_of_forall_norm_le_parabolicOperatorL`, whose norm otherwise
arises only as a nested instance problem. -/
attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId
  ParabolicC2HolderSpace.instNormedAddCommGroupContinuousLinearMapRealId
  ParabolicC2HolderSpace.instNormedSpaceRealContinuousLinearMapId
  instNormedAddCommGroupEuclideanCovector
  instNormedSpaceEuclideanCovector instNormedAddCommGroupEuclideanHessian
  instNormedSpaceEuclideanHessian

variable {k : ℕ}

/-- The elapsed time `(x, t) ↦ t - a` on the slab `E × [a, b]`, a map of time alone in every
order. -/
private noncomputable def elapsedTime (hα : α ≤ 1) : ParabolicCkHolderSpace k α E ℝ hab :=
  compSlabTime hα (g := fun t ↦ t - a) (contDiff_id.sub contDiff_const)

private theorem elapsedTime_apply (hα : α ≤ 1) (p : slab (E := E) a b) :
    elapsedTime (k := k) (hab := hab) hα p = (p : ParabolicSpaceTime E).time - a := by
  simp [elapsedTime]

/-- The elapsed time vanishes at the initial time. -/
private theorem spatialTraceL_elapsedTime (hα : α ≤ 1) :
    spatialTraceL ⟨a, left_mem_Icc.2 hab.le⟩ (elapsedTime (k := k) (E := E) (hab := hab) hα) =
      0 :=
  CkHolderSpace.ext fun x ↦ by simp [elapsedTime_apply, time_slabMk]

/-- The elapsed time has supremum at least `b - a`, attained at the final time. -/
private theorem sub_le_norm_elapsedTime (hα : α ≤ 1) :
    b - a ≤ ‖elapsedTime (k := k) (E := E) (hab := hab) hα‖ := by
  have h := (elapsedTime (k := k) (E := E) (hab := hab) hα).norm_apply_le
    (slabMk 0 ⟨b, right_mem_Icc.2 hab.le⟩)
  rwa [elapsedTime_apply, time_slabMk, Real.norm_of_nonneg (sub_nonneg.2 hab.le)] at h

/-- With no zeroth-order term, the elapsed time solves `P u = 1`. -/
private theorem parabolicOperatorL_elapsedTime (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] ℝ) →L[ℝ] ℝ) hab) :
    parabolicOperatorL hα A B 0 (elapsedTime (k := k + 2) hα) = const 1 :=
  ext fun p ↦ by
    rw [elapsedTime, parabolicOperatorL_compSlabTime_apply]
    simp

/-- **The Schauder constant at order `k` is at least half the horizon.** On the slab
`E × [a, b]`, let `P u = ∂ₜu - A·D_x²u - B·D_xu` have no zeroth-order term, with coefficients
`A`, `B` in `C_{par,b}^{k+α}`. If `K` is a constant such that every `u ∈ C_{par,b}^{k+2+α}`
satisfies `‖u‖ ≤ K (‖P u‖ + ‖u(·, a)‖)`, then `b - a ≤ 2 K`. The witness is `u(x, t) = t - a`,
which solves `P u = 1` with initial trace `0`; the factor `2` bounds the norm of the constant `1`
in `C_{par,b}^{k+α}` (`TauCeti.ParabolicCkHolderSpace.norm_const_le`). -/
theorem sub_le_two_mul_of_forall_norm_le_parabolicOperatorL (hα : α ≤ 1)
    (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) hab)
    (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] ℝ) →L[ℝ] ℝ) hab) {K : ℝ}
    (hK : ∀ u : ParabolicCkHolderSpace (k + 2) α E ℝ hab,
      ‖u‖ ≤ K * (‖parabolicOperatorL hα A B 0 u‖ +
        ‖spatialTraceL ⟨a, left_mem_Icc.2 hab.le⟩ u‖)) :
    b - a ≤ 2 * K := by
  have h := (sub_le_norm_elapsedTime hα).trans (hK (elapsedTime hα))
  rw [parabolicOperatorL_elapsedTime, spatialTraceL_elapsedTime, norm_zero, add_zero] at h
  have h1 : ‖(const 1 : ParabolicCkHolderSpace k α E ℝ hab)‖ ≤ 2 := by
    simpa using norm_const_le (k := k) (α := α) (E := E) (hab := hab) (1 : ℝ)
  have hK0 := nonneg_of_sub_le_mul hab (norm_nonneg _) h
  exact h.trans ((mul_le_mul_of_nonneg_left h1 hK0).trans_eq (mul_comm K 2))

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **No Schauder constant at order `k` is uniform in the horizon.** For an ellipticity constant
`λ ≥ 0` and a coefficient bound `K ≥ 2λ`, there is no constant `C` such that on every slab
`ℝⁿ × [0, T]`, for all coefficients in `C_{par,b}^{k+α}` with these bounds, every
`u ∈ C_{par,b}^{k+2+α}` satisfies `‖u‖ ≤ C (‖P u‖ + ‖u(·, 0)‖)`. The scaled heat operator
`∂ₜ - λΔ` has such coefficients, and by `sub_le_two_mul_of_forall_norm_le_parabolicOperatorL` its
constant on `ℝⁿ × [0, T]` is at least `T / 2`. So the bound `T ≤ T₀` on the horizon in
`TauCeti.ParabolicCkHolderSpace.exists_norm_le_parabolicOperatorL` cannot be dropped. -/
theorem not_exists_forall_norm_le_parabolicOperatorL (hα : α ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (k : ℕ) {K : ℝ≥0} (hK : 2 * lam ≤ K) :
    ¬ ∃ C : ℝ, ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T)
      (a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
      (b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
      (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT),
      (∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
      (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
      ∀ u : ParabolicCkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ hT,
        ‖u‖ ≤ C * (‖parabolicOperatorL hα (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) u‖ +
          ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hTC⟩ : ∃ T : ℝ≥0, (T : ℝ) = 2 * |C| + 1 := ⟨⟨2 * |C| + 1, by positivity⟩, rfl⟩
  have hT : (0 : ℝ) < T := by
    rw [hTC]
    positivity
  -- The scaled heat operator: `a = λ • 1`, `b = 0`, `c = 0`.
  set I : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT :=
    fun i j ↦ const ((lam • (1 : Matrix ι ι ℝ)) i j)
  have hI : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ I i j p).toQuadraticForm' ξ := fun p ξ ↦
    (toQuadraticForm'_of_apply_eq_smul_one (fun i j ↦ by simp [I]) ξ).ge
  have hIK : ∀ i j, ‖I i j‖ ≤ K := fun i j ↦
    ((norm_const_le _).trans (mul_le_mul_of_nonneg_left (norm_smul_one_apply_le hlam i j)
      zero_le_two)).trans hK
  have h := sub_le_two_mul_of_forall_norm_le_parabolicOperatorL hα
    (euclideanSecondOrderCoeff I) (euclideanFirstOrderCoeff 0) fun u ↦ by
      simpa using
        hC T hT I 0 0 hI hIK (fun i ↦ by simp) (by simp) u
  rw [hTC] at h
  linarith [le_abs_self C]

end Euclidean

end ParabolicCkHolderSpace

namespace ParabolicC2HolderSpace

-- Reuse the operator module's Hessian shortcuts for instance search in coefficient types.
attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

/-- The elapsed time `(x, t) ↦ t - a` in `C_b^{2+α,1+α/2}(E × [a, b])`. -/
private noncomputable def elapsedTime (hα : α ≤ 1) : ParabolicC2HolderSpace α E ℝ hab :=
  ParabolicCkHolderSpace.equivParabolicC2HolderSpace (ParabolicCkHolderSpace.elapsedTime hα)

private theorem elapsedTime_apply (hα : α ≤ 1) (p : slab (E := E) a b) :
    elapsedTime (hab := hab) hα p = (p : ParabolicSpaceTime E).time - a := by
  rw [elapsedTime, ParabolicCkHolderSpace.equivParabolicC2HolderSpace_apply,
    ParabolicCkHolderSpace.elapsedTime_apply]

/-- The elapsed time vanishes at the initial time. -/
private theorem spatialTraceL_elapsedTime (hα : α ≤ 1) :
    spatialTraceL ⟨a, left_mem_Icc.2 hab.le⟩ (elapsedTime (E := E) (hab := hab) hα) = 0 :=
  CkHolderSpace.ext fun x ↦ by simp [elapsedTime_apply, time_slabMk]

/-- The elapsed time has supremum at least `b - a`, attained at the final time. -/
private theorem sub_le_norm_elapsedTime (hα : α ≤ 1) :
    b - a ≤ ‖elapsedTime (E := E) (hab := hab) hα‖ := by
  have h := ((valueL (elapsedTime (E := E) (hab := hab) hα)).norm_coe_le_norm
    (slabMk 0 ⟨b, right_mem_Icc.2 hab.le⟩)).trans (norm_valueL_le _)
  rwa [valueL_apply, elapsedTime_apply, time_slabMk,
    Real.norm_of_nonneg (sub_nonneg.2 hab.le)] at h

/-- With no zeroth-order term, the elapsed time solves `P u = 1`: it has time derivative `1` and no
spatial derivatives. -/
private theorem parabolicOperatorL_elapsedTime (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ))
    (B : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    parabolicOperatorL hα A B 0 (elapsedTime (hab := hab) hα) = HolderSpace.const 1 :=
  HolderSpace.ext fun p ↦ by
    simp [elapsedTime, parabolicOperatorL_apply, ParabolicCkHolderSpace.elapsedTime,
      ParabolicCkHolderSpace.spatialFDerivBCF_apply]

/-- **The Schauder constant at order two is at least the horizon.** On the slab `E × [a, b]`, let
`P u = ∂ₜu - A·D_x²u - B·D_xu` have no zeroth-order term, with coefficients `A`, `B` in
`C_b^{α,α/2}`. If `K` is a constant such that every `u ∈ C_b^{2+α,1+α/2}` satisfies
`‖u‖ ≤ K (‖P u‖ + ‖u(·, a)‖)`, then `b - a ≤ K`. The witness is `u(x, t) = t - a`, which solves
`P u = 1` with initial trace `0` and has `‖u‖ ≥ b - a`, while `‖1‖_{α,par} = 1`. -/
theorem sub_le_of_forall_norm_le_parabolicOperatorL (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ))
    (B : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) {K : ℝ}
    (hK : ∀ u : ParabolicC2HolderSpace α E ℝ hab,
      ‖u‖ ≤ K * (‖parabolicOperatorL hα A B 0 u‖ +
        ‖spatialTraceL ⟨a, left_mem_Icc.2 hab.le⟩ u‖)) :
    b - a ≤ K := by
  have h := (sub_le_norm_elapsedTime hα).trans (hK (elapsedTime hα))
  rw [parabolicOperatorL_elapsedTime, spatialTraceL_elapsedTime, norm_zero, add_zero] at h
  have h1 := HolderSpace.norm_const_le (α := α) (X := slab (E := E) a b) (1 : ℝ)
  rw [norm_one] at h1
  exact h.trans (mul_le_of_le_one_right (nonneg_of_sub_le_mul hab (norm_nonneg _) h) h1)

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A local shortcut for the norm on covectors, as in
`TauCeti.Analysis.PDE.Parabolic.Holder.Schauder`. -/
private noncomputable local instance instCovectorNorm :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
/-- A local shortcut for scalar operations on covectors. -/
private noncomputable local instance instCovectorSpace :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
/-- A local shortcut for the norm on Euclidean Hessians. -/
private noncomputable local instance instHessianNorm :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
/-- A local shortcut for scalar operations on Euclidean Hessians. -/
private noncomputable local instance instHessianSpace :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance

/-- **No Schauder constant at order two is uniform in the horizon.** For ellipticity constants
`0 ≤ λ ≤ Λ` and a coefficient bound `K ≥ λ`, there is no constant `C` such that on every slab
`ℝⁿ × [0, T]`, for all coefficients in `C_b^{α,α/2}` with these bounds, every
`u ∈ C_b^{2+α,1+α/2}` satisfies `‖u‖ ≤ C (‖P u‖ + ‖u(·, 0)‖)`. The scaled heat operator
`∂ₜ - λΔ` has such coefficients, and by `sub_le_of_forall_norm_le_parabolicOperatorL` its constant
on `ℝⁿ × [0, T]` is at least `T`. So the bound `T ≤ T₀` on the horizon in
`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL` cannot be dropped, and
the growth `C (1 + T)` of the constant-coefficient estimate
`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_const` is of the right
order. -/
theorem not_exists_forall_norm_le_euclideanParabolicOperatorL (hα : α ≤ 1) {lam Lam : ℝ}
    (hlam : 0 ≤ lam) (hLam : lam ≤ Lam) {K : ℝ≥0} (hK : lam ≤ K) :
    ¬ ∃ C : ℝ, ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T)
      (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
      (∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
      (∀ p (ξ : EuclideanSpace ℝ ι),
        (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
        ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα a b c u‖ +
          ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hTC⟩ : ∃ T : ℝ≥0, (T : ℝ) = |C| + 1 := ⟨⟨|C| + 1, by positivity⟩, rfl⟩
  have hT : (0 : ℝ) < T := by
    rw [hTC]
    positivity
  -- The scaled heat operator: `a = λ • 1`, `b = 0`, `c = 0`.
  set I : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ :=
    fun i j ↦ HolderSpace.const ((lam • (1 : Matrix ι ι ℝ)) i j)
  have hI1 : ∀ p (ξ : EuclideanSpace ℝ ι),
      (Matrix.of fun i j ↦ I i j p).toQuadraticForm' ξ = lam * ‖ξ‖ ^ 2 := fun p ξ ↦
    toQuadraticForm'_of_apply_eq_smul_one (fun i j ↦ by simp [I]) ξ
  have hI : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ I i j p).toQuadraticForm' ξ := fun p ξ ↦
    (hI1 p ξ).ge
  have hI' : ∀ p (ξ : EuclideanSpace ℝ ι),
      (Matrix.of fun i j ↦ I i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun p ξ ↦
    (hI1 p ξ).trans_le (mul_le_mul_of_nonneg_right hLam (sq_nonneg _))
  have hIK : ∀ i j, ‖I i j‖ ≤ K := fun i j ↦
    ((HolderSpace.norm_const_le _).trans (norm_smul_one_apply_le hlam i j)).trans hK
  have h := sub_le_of_forall_norm_le_parabolicOperatorL hα
    (euclideanSecondOrderCoeff I) (euclideanFirstOrderCoeff 0) fun u ↦ by
      simpa [euclideanParabolicOperatorL_def] using
        hC T hT I 0 0 hI hI' hIK (fun i ↦ by simp) (by simp) u
  rw [hTC] at h
  linarith [le_abs_self C]

end Euclidean

end ParabolicC2HolderSpace

end TauCeti
