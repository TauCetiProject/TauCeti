/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Derivatives of products of functions of separate coordinates

For functions `φₖ : ℝ → ℝ`, `k ∈ ι`, this file computes second derivatives of the separated
product `F(y) = ∏ₖ φₖ(yₖ)` on `EuclideanSpace ℝ ι`, building on its first partial derivatives
(`TauCeti.fderiv_prod_comp_eval_apply_single`, on `ι → ℝ`). The mixed partials are
`∂ᵢ∂ⱼ F(x) = φᵢ'(xᵢ) φⱼ'(xⱼ) ∏_{k ≠ i, j} φₖ(xₖ)` for `i ≠ j`, and the second derivative of `F` is
bounded when the derivatives of the factors of order at most two are. Products of smooth cutoffs
of the coordinates approximate indicators of orthants, and these formulas give the signs of their
mixed partials needed by Gaussian comparison inequalities.

## Main results

* `TauCeti.iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne`: the mixed partials `∂ᵢ∂ⱼ`,
  `i ≠ j`.
* `TauCeti.exists_bound_iteratedFDeriv_two_prod_comp_eval`: a bound on the second derivative.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivative of `∏ₖ φₖ(yₖ)` on `EuclideanSpace ℝ ι` in the direction `eᵢ` replaces
`φᵢ` by its derivative: `TauCeti.fderiv_prod_comp_eval_apply_single` transported along
`PiLp.continuousLinearEquiv`. -/
private lemma fderiv_prod_comp_eval_apply_euclideanSingle {φ : ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} (hφ : ∀ k, DifferentiableAt ℝ (φ k) (x k)) (i : ι) :
    fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)) x (EuclideanSpace.single i 1) =
      ∏ k, Function.update φ i (deriv (φ i)) k (x k) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have he : (fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)) =
      (fun z : ι → ℝ ↦ ∏ k, φ k (z k)) ∘ e := rfl
  rw [he, e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  exact fderiv_prod_comp_eval_apply_single hφ i

/-- The second partial derivative `∂ᵢ∂ⱼ` of `∏ₖ φₖ(yₖ)`: replace `φⱼ` by its derivative, then the
`i`-th factor of the result by its derivative. -/
private lemma iteratedFDeriv_two_prod_comp_eval_apply_single {φ : ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} (hφ : ∀ k, ContDiffAt ℝ 2 (φ k) (x k)) (i j : ι) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      ∏ k, Function.update (Function.update φ j (deriv (φ j))) i
        (deriv (Function.update φ j (deriv (φ j)) i)) k (x k) := by
  set F := fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)
  have hψ (k : ι) : DifferentiableAt ℝ (Function.update φ j (deriv (φ j)) k) (x k) := by
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      exact ((hφ k).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    · rw [Function.update_of_ne hk]
      exact (hφ k).differentiableAt (by norm_num)
  have hF : ContDiffAt ℝ 2 F x := contDiffAt_prod fun k _ ↦
    (hφ k).comp x (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).contDiff.contDiffAt
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have heval := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)
  have hG : (fun y : EuclideanSpace ℝ ι ↦ ∏ k, Function.update φ j (deriv (φ j)) k (y k)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ F y (EuclideanSpace.single j 1) := by
    have hev : ∀ᶠ y in 𝓝 x, ∀ k, DifferentiableAt ℝ (φ k) (y k) :=
      eventually_all.2 fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).continuous.tendsto
        x).eventually (((hφ k).eventually (by simp)).mono fun t ht ↦
          ht.differentiableAt (by norm_num))
    exact hev.mono fun y hy ↦ (fderiv_prod_comp_eval_apply_euclideanSingle hy j).symm
  have heq := congrArg (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ l (EuclideanSpace.single i 1))
    (heval.congr_of_eventuallyEq hG).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at heq
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← heq, fderiv_prod_comp_eval_apply_euclideanSingle hψ]

/-- The mixed partial derivatives of `∏ₖ φₖ(yₖ)` at a point `x` where each `φₖ` is `C²` at `xₖ`:
for `i ≠ j`, `∂ᵢ∂ⱼ ∏ₖ φₖ(xₖ) = φᵢ'(xᵢ) φⱼ'(xⱼ) ∏_{k ≠ i, j} φₖ(xₖ)`. -/
theorem iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne {φ : ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} (hφ : ∀ k, ContDiffAt ℝ 2 (φ k) (x k)) {i j : ι} (hij : i ≠ j) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      deriv (φ i) (x i) * deriv (φ j) (x j) * ∏ k ∈ (univ.erase i).erase j, φ k (x k) := by
  rw [iteratedFDeriv_two_prod_comp_eval_apply_single hφ, Function.update_of_ne hij,
    ← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  simp only [Function.update_self, Function.update_of_ne hij.symm, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  obtain ⟨hkj, hk⟩ := mem_erase.1 hk
  rw [Function.update_of_ne (ne_of_mem_erase hk), Function.update_of_ne hkj]

omit [DecidableEq ι] in
/-- If the derivatives of order at most two of each `φₖ` are bounded, then so is the second
derivative of `∏ₖ φₖ(yₖ)`. -/
theorem exists_bound_iteratedFDeriv_two_prod_comp_eval {φ : ι → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ 2 (φ k))
    (hb : ∀ k, ∀ m ≤ 2, ∃ C, ∀ t, ‖iteratedFDeriv ℝ m (φ k) t‖ ≤ C) :
    ∃ C, ∀ x : EuclideanSpace ℝ ι,
      ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ∏ k, φ k (y k)) x‖ ≤ C := by
  classical
  choose C hC using fun k ↦ exists_bound_iteratedFDeriv_of_forall_exists_bound 2 (hb k)
  let P (k : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj k
  have hbound (m : ℕ) (hm : m ≤ 2) (j : ι) (x : EuclideanSpace ℝ ι) :
      ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ ι ↦ φ j (y j)) x‖ ≤ C j * ‖P j‖ ^ m := by
    have hcomp : (fun y : EuclideanSpace ℝ ι ↦ φ j (y j)) = φ j ∘ P j := funext fun y ↦ by
      simp [P]
    rw [hcomp, (P j).iteratedFDeriv_comp_right (hφ j) x (by exact_mod_cast hm)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Fin.prod_const]
    gcongr
    exact hC j m hm _
  refine ⟨∑ p ∈ (univ : Finset ι).sym 2, ((p : Multiset ι).countPerms : ℝ) *
    ∏ j, C j * ‖P j‖ ^ ((p : Multiset ι).count j), fun x ↦ ?_⟩
  refine (norm_iteratedFDeriv_prod_le (u := univ) (N := 2)
    (f := fun j y ↦ φ j ((y : EuclideanSpace ℝ ι) j))
    (fun j _ ↦ (hφ j).comp (P j).contDiff) le_rfl).trans ?_
  gcongr with p _ j
  exact hbound _ ((Multiset.count_le_card _ _).trans p.property.le) j x

end TauCeti
