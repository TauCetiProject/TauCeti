/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification
public import TauCeti.Analysis.Optimization.NonlinearProgramming.KKTMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.LocalExtr.Hessian
import TauCeti.Analysis.Optimization.NonlinearProgramming.MangasarianFromovitz
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic

/-!
# The Lagrangian and critical directions of a nonlinear program

The Lagrangian adds to the objective a weighted sum of the constraints. Its Hessian on the
diagonal is the corresponding sum of diagonal Hessians, provided the terms with nonzero
weights are `C²`. The stationarity and sign conditions of a Karush–Kuhn–Tucker multiplier
identify the critical cone: a direction of the linearized cone is critical exactly when it is
stationary for every inequality constraint whose multiplier is positive.

At a local minimum satisfying the linear independence constraint qualification, the Hessian
of the Lagrangian is nonnegative on the critical cone. Abadie's condition holds after moving
the inequalities with positive multipliers into the equality family. On this smaller
feasible set the Lagrangian agrees with the objective, so
`IsLocalMinOn.fderiv_fderiv_self_nonneg` applies to the stationary Lagrangian.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, §2.1, equations (2.4) and (2.11) and Theorem 2.4.
-/

public section

open Filter Set Topology

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Lagrangian for inequality weights `μ` and equality weights `ν`. -/
def lagrangian (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    E → ℝ := fun y ↦ f y + ∑ i, μ i * g i y + ∑ j, ν j * h j y

/-- The value of the Lagrangian is the objective plus the weighted constraint values. -/
@[simp]
theorem lagrangian_apply (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) (y : E) :
    lagrangian f g h μ ν y = f y + ∑ i, μ i * g i y + ∑ j, ν j * h j y := (rfl)

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E} {μ : ι → ℝ} {ν : κ → ℝ}

/-- The Lagrangian equals the objective at any point where all constraints with nonzero weights
vanish. -/
theorem lagrangian_eq_of_eq_zero (hg : ∀ i, μ i ≠ 0 → g i x = 0)
    (hh : ∀ j, ν j ≠ 0 → h j x = 0) : lagrangian f g h μ ν x = f x := by
  have hG : ∑ i, μ i * g i x = 0 := Finset.sum_eq_zero fun i _ ↦
    mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hg i))
  have hH : ∑ j, ν j * h j x = 0 := Finset.sum_eq_zero fun j _ ↦
    mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hh j))
  simp [hG, hH]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of the diagonal Hessian of the objective and the weighted diagonal Hessians of the
constraints. This is the diagonal Hessian of `lagrangian` when the terms with nonzero weights
and the objective are `C²`. -/
noncomputable def lagrangianHessian (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E)
    (μ : ι → ℝ) (ν : κ → ℝ) (d : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x d d + ∑ i, μ i * fderiv ℝ (fderiv ℝ (g i)) x d d +
    ∑ j, ν j * fderiv ℝ (fderiv ℝ (h j)) x d d

/-- Expand the diagonal Lagrangian Hessian into the objective and constraint Hessians. -/
theorem lagrangianHessian_def :
    lagrangianHessian f g h x μ ν d =
      fderiv ℝ (fderiv ℝ f) x d d + ∑ i, μ i * fderiv ℝ (fderiv ℝ (g i)) x d d +
        ∑ j, ν j * fderiv ℝ (fderiv ℝ (h j)) x d d := (rfl)

/-- The derivative of the Lagrangian is the objective derivative plus the weighted constraint
derivatives. Differentiability of a constraint is required only when its weight is nonzero. -/
theorem fderiv_lagrangian (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, μ i ≠ 0 → DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ν j ≠ 0 → DifferentiableAt ℝ (h j) x) :
    fderiv ℝ (lagrangian f g h μ ν) x =
      fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x := by
  have hg' (i : ι) : HasFDerivAt (fun y ↦ μ i * g i y) (μ i • fderiv ℝ (g i) x) x := by
    by_cases hi : μ i = 0
    · simp [hi, hasFDerivAt_const]
    · simpa only [smul_eq_mul] using (hg i hi).hasFDerivAt.fun_const_smul (μ i)
  have hh' (j : κ) : HasFDerivAt (fun y ↦ ν j * h j y) (ν j • fderiv ℝ (h j) x) x := by
    by_cases hj : ν j = 0
    · simp [hj, hasFDerivAt_const]
    · simpa only [smul_eq_mul] using (hh j hj).hasFDerivAt.fun_const_smul (ν j)
  exact ((hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ hg' i)).add
    (HasFDerivAt.fun_sum fun j _ ↦ hh' j)).fderiv

/-- The Lagrangian is `Cⁿ` at a point if the objective and every constraint with nonzero weight
are `Cⁿ` there. -/
theorem contDiffAt_lagrangian {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ n (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ n (h j) x) :
    ContDiffAt ℝ n (lagrangian f g h μ ν) x := by
  unfold lagrangian
  refine (hf.add (ContDiffAt.sum fun i _ ↦ ?_)).add (ContDiffAt.sum fun j _ ↦ ?_)
  · by_cases hi : μ i = 0
    · simp [hi, contDiffAt_const]
    · exact (hg i hi).const_smul (μ i)
  · by_cases hj : ν j = 0
    · simp [hj, contDiffAt_const]
    · exact (hh j hj).const_smul (ν j)

/-- With `C²` objective and constraints of nonzero weight, the iterated derivative of the
Lagrangian on the diagonal is `lagrangianHessian`. -/
theorem fderiv_fderiv_lagrangian_apply_self (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x) :
    fderiv ℝ (fderiv ℝ (lagrangian f g h μ ν)) x d d = lagrangianHessian f g h x μ ν d := by
  have hg' (i : ι) : ContDiffAt ℝ 2 (fun y ↦ μ i * g i y) x := by
    by_cases hi : μ i = 0
    · simp [hi, contDiffAt_const]
    · exact (hg i hi).const_smul (μ i)
  have hh' (j : κ) : ContDiffAt ℝ 2 (fun y ↦ ν j * h j y) x := by
    by_cases hj : ν j = 0
    · simp [hj, contDiffAt_const]
    · exact (hh j hj).const_smul (ν j)
  have hG := ContDiffAt.sum (s := Finset.univ) fun i _ ↦ hg' i
  have hH := ContDiffAt.sum (s := Finset.univ) fun j _ ↦ hh' j
  have heq := fun_iteratedFDeriv_add_apply (i := 2) (hf.add hG) hH
  rw [fun_iteratedFDeriv_add_apply hf hG,
    iteratedFDeriv_fun_sum_apply (fun i _ ↦ hg' i),
    iteratedFDeriv_fun_sum_apply (fun j _ ↦ hh' j)] at heq
  simp only [← smul_eq_mul, iteratedFDeriv_fun_const_smul_apply] at heq
  unfold lagrangian
  simpa only [lagrangianHessian_def, iteratedFDeriv_two_apply, add_apply, sum_apply,
    smul_apply, smul_eq_mul] using
    congrArg (fun A : E [×2]→L[ℝ] ℝ ↦ A (fun _ ↦ d)) heq

/-- For a KKT multiplier, the critical directions are exactly the directions of the linearized
cone that are stationary for the inequality constraints with positive multiplier. -/
theorem IsKKTMultiplier.mem_criticalCone_iff (hm : IsKKTMultiplier f g h x μ ν) :
    d ∈ criticalCone f g h x ↔
      d ∈ linearizedCone g h x ∧ ∀ i, 0 < μ i → fderiv ℝ (g i) x d = 0 := by
  rw [mem_criticalCone, and_congr_right_iff]
  intro hd
  obtain ⟨hg, hh⟩ := mem_linearizedCone.1 hd
  have hst := fderiv_add_sum_add_sum_eq_zero_iff_forall.1 hm.fderiv_add_sum_add_sum_eq_zero d
  simp only [hh, mul_zero, Finset.sum_const_zero, add_zero] at hst
  have hle (i : ι) : μ i * fderiv ℝ (g i) x d ≤ 0 := by
    by_cases hi : g i x = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (hm.nonneg i) (hg i hi)
    · simp [hm.eq_zero_of_ne_zero hi]
  constructor
  · intro hf i hi
    have hsum : ∑ j, μ j * fderiv ℝ (g j) x d = 0 := by
      linarith [hm.fderiv_nonneg_of_mem_linearizedCone hd]
    have hz := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hle j).1 hsum i (Finset.mem_univ i)
    exact (_root_.mul_eq_zero.1 hz).resolve_left hi.ne'
  · intro hg'
    have hsum : ∑ i, μ i * fderiv ℝ (g i) x d = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases (hm.nonneg i).eq_or_lt with hi | hi
      · simp [← hi]
      · simp [hg' i hi]
    linarith

/-- A critical direction is tangent even when the inequalities with positive multipliers
are held at equality. -/
private theorem mem_posTangentConeAt_feasibleSet_inter_of_mem_criticalCone [CompleteSpace E]
    (hx : x ∈ feasibleSet g h) (hl : LICQ g h x) (hm : IsKKTMultiplier f g h x μ ν)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hgs : ∀ i, 0 < μ i → HasStrictFDerivAt (g i) (fderiv ℝ (g i) x) x)
    (hhs : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hd : d ∈ criticalCone f g h x) :
    d ∈ posTangentConeAt (feasibleSet g h ∩ {y | ∀ i, 0 < μ i → g i y = 0}) x := by
  classical
  obtain ⟨hdlin, hdμ⟩ := hm.mem_criticalCone_iff.1 hd
  obtain ⟨hdg, hdh⟩ := mem_linearizedCone.1 hdlin
  obtain ⟨hxg, hxh⟩ := mem_feasibleSet.1 hx
  -- The new equalities are the original equalities and the inequalities with positive weight.
  let I := {i | 0 < μ i}
  let g' : (Iᶜ : Set ι) → E → ℝ := fun i ↦ g i
  let h' : I ⊕ κ → E → ℝ := Sum.elim (fun i ↦ g i) h
  let e : I → {i // g i x = 0} := fun i ↦
    ⟨i, (mul_eq_zero.1 (hm.mul_eq_zero i)).resolve_left i.property.ne'⟩
  have he : Function.Injective e := fun _ _ heq ↦
    Subtype.ext (congrArg (fun j : {i // g i x = 0} ↦ j.val) heq)
  have hli : LinearIndependent ℝ (fun j ↦ fderiv ℝ (h' j) x) := by
    convert (licq_iff.1 hl).comp (Sum.map e id) (he.sumMap Function.injective_id) using 2
    rename_i j
    cases j <;> rfl
  have hx' : x ∈ feasibleSet g' h' := mem_feasibleSet.2
    ⟨fun i ↦ hxg i, fun | .inl i => (e i).property | .inr j => hxh j⟩
  have hstrict : ∀ j, HasStrictFDerivAt (h' j) (fderiv ℝ (h' j) x) x := fun
    | .inl i => hgs i i.property
    | .inr j => hhs j
  -- Prescribe zero on the equalities and -1 on the remaining active inequalities.
  let b : {i // g i x = 0} ⊕ κ → ℝ := Sum.elim (fun i ↦ if 0 < μ i then 0 else -1) 0
  obtain ⟨v, hv⟩ := (licq_iff.1 hl).continuousLinearMap_pi_surjective b
  have hAb := posTangentConeAt_feasibleSet_eq_linearizedCone hx' (fun i ↦ hgc i) hstrict hli
    ⟨v, fun i hi ↦ by
        have hi' : ¬0 < μ i := i.property
        have hvi : fderiv ℝ (g' i) x v = -1 := by
          simpa [g', b, hi'] using congrFun hv (Sum.inl ⟨i, hi⟩)
        exact hvi.trans_lt (by norm_num),
      fun j ↦ by
        cases j with
        | inl i =>
          have hi : 0 < μ i := i.property
          simpa [h', b, e, hi] using congrFun hv (Sum.inl (e i))
        | inr j => simpa [h', b] using congrFun hv (Sum.inr j)⟩
  have ht : d ∈ posTangentConeAt (feasibleSet g' h') x := hAb ▸ mem_linearizedCone.2
    ⟨fun i ↦ hdg i, fun | .inl i => hdμ i i.property | .inr j => hdh j⟩
  refine posTangentConeAt_mono (fun y hy ↦ ?_) ht
  obtain ⟨hyg, hyh⟩ := mem_feasibleSet.1 hy
  have hzero (i : ι) (hi : i ∈ I) : g i y = 0 := hyh (Sum.inl ⟨i, hi⟩)
  refine ⟨mem_feasibleSet.2 ⟨fun i ↦ ?_, fun j ↦ hyh (Sum.inr j)⟩, fun i hi ↦ ?_⟩
  · by_cases hi : i ∈ I
    · exact (hzero i hi).le
    · exact hyg ⟨i, hi⟩
  · exact hzero i hi

/-- **Second-order necessary condition under LICQ.** At a feasible local minimum satisfying
LICQ, the Lagrangian Hessian of a KKT multiplier is nonnegative on the entire critical cone.
The objective and the constraints with nonzero multipliers are `C²` at the point. The inactive
inequalities are continuous there and the equalities with zero multiplier are strictly
differentiable there. -/
theorem _root_.IsLocalMinOn.lagrangianHessian_nonneg_of_licq [CompleteSpace E]
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h) (hl : LICQ g h x)
    (hm : IsKKTMultiplier f g h x μ ν) (hf : ContDiffAt ℝ 2 f x)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hhs : ∀ j, ν j = 0 → HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x)
    (hd : d ∈ criticalCone f g h x) : 0 ≤ lagrangianHessian f g h x μ ν d := by
  let s := feasibleSet g h ∩ {y | ∀ i, 0 < μ i → g i y = 0}
  have hstrict (j : κ) : HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x := by
    by_cases hj : ν j = 0
    · exact hhs j hj
    · exact (hh j hj).hasStrictFDerivAt_fderiv (by simp)
  have ht : d ∈ posTangentConeAt s x := mem_posTangentConeAt_feasibleSet_inter_of_mem_criticalCone
    hx hl hm hgc (fun i hi ↦ (hg i hi.ne').hasStrictFDerivAt_fderiv (by simp)) hstrict hd
  have hs : x ∈ s := ⟨hx, fun i hi ↦ (mul_eq_zero.1 (hm.mul_eq_zero i)).resolve_left hi.ne'⟩
  have heq : f =ᶠ[𝓝[s] x] lagrangian f g h μ ν := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (lagrangian_eq_of_eq_zero (fun i hi ↦ hy.2 i ((hm.nonneg i).lt_of_ne (Ne.symm hi)))
      (fun j _ ↦ (mem_feasibleSet.1 hy.1).2 j)).symm
  have hLmin : IsLocalMinOn (lagrangian f g h μ ν) s x := (hmin.mono inter_subset_left).congr heq hs
  have hLstat : fderiv ℝ (lagrangian f g h μ ν) x = 0 := by
    rw [fderiv_lagrangian (hf.differentiableAt (by simp))
      (fun i hi ↦ (hg i hi).differentiableAt (by simp))
      (fun j hj ↦ (hh j hj).differentiableAt (by simp))]
    exact hm.fderiv_add_sum_add_sum_eq_zero
  rw [← fderiv_fderiv_lagrangian_apply_self hf hg hh]
  exact hLmin.fderiv_fderiv_self_nonneg (contDiffAt_lagrangian hf hg hh) hLstat ht

end TauCeti.NonlinearProgramming
