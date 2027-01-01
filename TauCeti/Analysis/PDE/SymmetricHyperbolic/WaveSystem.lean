/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The wave equation as a symmetric hyperbolic system

A solution `w` of the scalar wave equation `∂ₜ²w = Δw + G` in `n` space dimensions has a space-time
gradient `U = (∂ₜw, ∂₁w, …, ∂ₙw)` that solves the first-order system

`∂ₜU₀ - ∑ⱼ ∂ⱼUⱼ = G`, `∂ₜUₖ - ∂ₖU₀ = 0`.

The first row is the wave equation and the others express the symmetry of the second derivatives.
This file defines the system (`waveSystem`), with time coefficient `A⁰ = 1`, and proves:

* it is symmetric hyperbolic with constant `1` (`isSymmetricHyperbolic_waveSystem`);
* it has propagation speed `1` (`isPropagationSpeed_waveSystem`);
* the space-time gradient of a `C²` solution of the wave equation on `[0, T] × ℝⁿ` is a classical
  solution of it (`isClassicalSolution_waveSystem`).

## References

* K. O. Friedrichs, *Symmetric Hyperbolic Linear Differential Equations* (1954).
* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a).
-/

public section

open Function Matrix Set
open scoped Laplacian

namespace TauCeti.SymmetricHyperbolic

variable {n : ℕ}

/-- The first-order system of the wave equation in `n` space dimensions, for the unknown
`U = (∂ₜw, ∂₁w, …, ∂ₙw)`: the time coefficient is the identity, `Aʲ` has the entries `-1` at
`(0, j + 1)` and `(j + 1, 0)` and zeros elsewhere, and there is no zeroth-order term. -/
def waveSystem (n : ℕ) : LinearSystem n (n + 1) where
  A0 _ _ := 1
  A j _ _ := -(single 0 j.succ 1 + single j.succ 0 1)
  B _ _ := 0

@[simp]
theorem waveSystem_A0 (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (waveSystem n).A0 t x = 1 :=
  (rfl)

theorem waveSystem_A (j : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (waveSystem n).A j t x = -(single 0 j.succ 1 + single j.succ 0 1) :=
  (rfl)

@[simp]
theorem waveSystem_B (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (waveSystem n).B t x = 0 :=
  (rfl)

/-- The spatial part of the system applied to vectors `Vⱼ`, which stand for the derivatives `∂ⱼU`:
the component `0` of `∑ⱼ Aʲ Vⱼ` is `-∑ⱼ (Vⱼ)ⱼ₊₁`, and the component `k + 1` is `-(Vₖ)₀`. -/
theorem sum_waveSystem_A_mulVec (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (V : Fin n → Fin (n + 1) → ℝ) :
    ∑ j, (waveSystem n).A j t x *ᵥ V j = Fin.cons (-∑ j, V j j.succ) fun k ↦ -V k 0 := by
  ext i
  simp only [waveSystem_A, neg_mulVec, add_mulVec, single_mulVec, Finset.sum_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [fun j : Fin n ↦ (Fin.succ_ne_zero j).symm]
  · simp [Function.update_apply, Fin.succ_ne_zero]

/-- The spatial symbol `∑ⱼ dⱼ Aʲ` of the wave system in the direction `d` maps `v` to
`(-∑ⱼ dⱼ vⱼ₊₁, -d₁ v₀, …, -dₙ v₀)`. -/
theorem sum_smul_waveSystem_A_mulVec (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    (∑ j, d j • (waveSystem n).A j t x) *ᵥ v =
      Fin.cons (-∑ j, d j * v j.succ) fun k ↦ -(d k * v 0) := by
  simpa [mulVec_smul, sum_mulVec, smul_mulVec] using sum_waveSystem_A_mulVec t x fun j ↦ d j • v

/-- The wave system is symmetric hyperbolic with constant `1`. -/
theorem isSymmetricHyperbolic_waveSystem : (waveSystem n).IsSymmetricHyperbolic 1 := by
  refine (LinearSystem.isSymmetricHyperbolic_iff _ _).2 ⟨one_pos, fun t x ↦ ⟨?_, fun j ↦ ?_, ?_⟩⟩
  · simp
  · simp [waveSystem_A, IsSymm, add_comm]
  · simp

/-- The wave system has propagation speed `1`. -/
theorem isPropagationSpeed_waveSystem : (waveSystem n).IsPropagationSpeed 1 := by
  refine (LinearSystem.isPropagationSpeed_iff _ _).2 ⟨zero_le_one, fun t x d hd ξ ↦ ?_⟩
  have hquad : ξ ⬝ᵥ ((∑ j, d j • (waveSystem n).A j t x) *ᵥ ξ) =
      -2 * (ξ 0 * ∑ j, d j * ξ j.succ) := by
    simp only [sum_smul_waveSystem_A_mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_neg, Finset.sum_neg_distrib]
    have : ∑ j, ξ j.succ * (d j * ξ 0) = ξ 0 * ∑ j, d j * ξ j.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]
    ring
  -- By the Cauchy–Schwarz inequality, `(∑ⱼ dⱼ ξⱼ₊₁)² ≤ ∑ⱼ ξⱼ₊₁²`.
  have hcs : (∑ j, d j * ξ j.succ) ^ 2 ≤ ∑ j : Fin n, ξ j.succ ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_)
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hd
  have hξ : ξ ⬝ᵥ ξ = ξ 0 ^ 2 + ∑ j : Fin n, ξ j.succ ^ 2 := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [hquad, waveSystem_A0, one_mulVec, hξ, one_mul, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (ξ 0 - ∑ j, d j * ξ j.succ), sq_nonneg (ξ 0 + ∑ j, d j * ξ j.succ)]

/-- The components of a covector on `ℝ × ℝⁿ` along `∂ₜ` and the `∂ⱼ`. -/
private noncomputable def components (n : ℕ) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.apply ℝ ℝ (1, 0)) fun j ↦
    ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1))

private theorem components_apply (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    components n A = Fin.cons (A (1, 0)) fun j ↦ A (0, EuclideanSpace.single j 1) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [components]

/-- The spatial trace of the second derivative in space-time is the Laplacian in space. -/
private theorem sum_fderiv_fderiv_uncurry_eq_laplacian {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hw : ContDiffAt ℝ 2 (uncurry w) (t, x)) :
    ∑ j, fderiv ℝ (fderiv ℝ (uncurry w)) (t, x) (0, EuclideanSpace.single j 1)
      (0, EuclideanSpace.single j 1) = Δ (w t) x := by
  rw [laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (fderiv_fderiv_slice_right_apply hw _ _).symm

/-- **The wave equation as a first-order system.** Let `T > 0` and let `w` be `C²` on the closed
slab `[0, T] × ℝⁿ`, with `∂ₜ²w = Δw + G` at the times `0 < t < T`. Then the space-time gradient
`(∂ₜw, ∂₁w, …, ∂ₙw)`, with derivatives taken within the slab, is a classical solution of the wave
system with the source `(G, 0, …, 0)`. -/
theorem isClassicalSolution_waveSystem {w G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiffOn ℝ 2 (uncurry w) (Icc 0 T ×ˢ univ))
    (hwave : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s ↦ deriv (fun r ↦ w r x) s) t = Δ (w t) x + G t x) :
    (waveSystem n).IsClassicalSolution (fun t x ↦ Fin.cons (G t x) 0) T fun t x ↦
      Fin.cons (fderivWithin ℝ (uncurry w) (Icc 0 T ×ˢ univ) (t, x) (1, 0)) fun j ↦
        fderivWithin ℝ (uncurry w) (Icc 0 T ×ˢ univ) (t, x) (0, EuclideanSpace.single j 1) := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ univ
  set U : ℝ → EuclideanSpace ℝ (Fin n) → Fin (n + 1) → ℝ := fun t x ↦
    Fin.cons (fderivWithin ℝ (uncurry w) S (t, x) (1, 0)) fun j ↦
      fderivWithin ℝ (uncurry w) S (t, x) (0, EuclideanSpace.single j 1)
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ (uncurry w) S) S :=
    hw.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (by norm_num)
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).2 ⟨contDiffOn_pi.2 fun i ↦ ?_,
    fun t ht x ↦ ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hD.clm_apply contDiffOn_const
    · exact hD.clm_apply contDiffOn_const
  have hS : S ∈ nhds (t, x) := prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hw2 : ContDiffAt ℝ 2 (uncurry w) (t, x) := hw.contDiffAt hS
  set H := fderiv ℝ (fderiv ℝ (uncurry w)) (t, x)
  -- Near `(t, x)` the derivative within the slab is the derivative, whose derivative is `H`.
  have hH : HasFDerivAt (fderivWithin ℝ (uncurry w) S) H (t, x) := by
    refine ((hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_nhds_iff.2 hS] with p hp using fderivWithin_of_mem_nhds hp
  -- The derivatives of the components of `U` are entries of `H`.
  have hU : HasFDerivAt (uncurry U) ((components n).comp H) (t, x) := by
    have h : uncurry U = fun p ↦ components n (fderivWithin ℝ (uncurry w) S p) := by
      ext1 ⟨s, y⟩
      rw [components_apply]
      rfl
    rw [h]
    exact (components n).hasFDerivAt.comp (t, x) hH
  have hUt : deriv (fun s ↦ U s x) t = components n (H (1, 0)) := by
    have h := (hasDerivAt_slice_left hU.differentiableAt).deriv
    rw [hU.fderiv] at h
    exact h
  have hUx (j : Fin n) : fderiv ℝ (U t) x (EuclideanSpace.single j 1) =
      components n (H (0, EuclideanSpace.single j 1)) := by
    have h := hU.differentiableAt.fderiv_apply_zero_mk (EuclideanSpace.single j 1)
    rw [hU.fderiv] at h
    exact h.symm
  have hsymm (v v' : ℝ × EuclideanSpace ℝ (Fin n)) : H v v' = H v' v :=
    (hw2.isSymmSndFDerivAt (by simp)).eq v v'
  have htt : H (1, 0) (1, 0) = deriv (fun s ↦ deriv (fun r ↦ w r x) s) t :=
    (fderiv_fderiv_slice_left_apply hw2 1 1).symm.trans (fderiv_fderiv_apply_one_one _ t)
  rw [LinearSystem.apply_def, waveSystem_A0, waveSystem_B, one_mulVec, zero_mulVec, add_zero, hUt]
  simp only [hUx, sum_waveSystem_A_mulVec, components_apply]
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [htt, H, sum_fderiv_fderiv_uncurry_eq_laplacian hw2, hwave t ht x]
  · simp [hsymm (1, 0)]

end TauCeti.SymmetricHyperbolic
