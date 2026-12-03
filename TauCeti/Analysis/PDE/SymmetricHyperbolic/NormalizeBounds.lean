/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Normalize
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Matrix.Rpow.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bounded coefficients of the normalized system

Let `S` be symmetric hyperbolic, and let its coefficients be smooth with bounded derivatives of
every order (the class `C_b^∞`), each matrix coefficient being differentiated and bounded entrywise
as a map into `Fin N → Fin N → ℝ`. Then the coefficients `Aʲ' = P Aʲ P` and
`B' = P (A⁰ ∂ₜP + Σⱼ Aʲ ∂ⱼP + B P)` of the normalized system `S.normalize`, where
`P = (A⁰)^{-1/2}`, are again smooth with bounded derivatives of every order. The time coefficient
of `S.normalize` is the constant `1`.

The inverse square root `P` has bounded derivatives by
`ContDiff.exists_bound_iteratedFDeriv_sqrt_comp`, with the lower bound `λ • 1 ≤ A⁰` given by
symmetric hyperbolicity and the upper bound given by the bound on the values of `A⁰`. The
derivatives `∂ₜP` and `∂ⱼP` are the derivative of `P` applied to fixed vectors, and products and
sums of matrix fields preserve bounded derivatives by the Leibniz rule.

## Main results

* `LinearSystem.IsSymmetricHyperbolic.contDiff_and_exists_bound_iteratedFDeriv_normalize_A`:
  the spatial coefficients of `S.normalize` are `C_b^∞`.
* `LinearSystem.IsSymmetricHyperbolic.contDiff_and_exists_bound_iteratedFDeriv_normalize_B`:
  the zeroth-order coefficient of `S.normalize` is `C_b^∞`.
-/

public section

open Function Matrix
open scoped ContDiff MatrixOrder

namespace TauCeti.SymmetricHyperbolic

section Bounded

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι]

/-- A matrix field is smooth with bounded derivatives of every order, entrywise. -/
private def SmoothBdd (f : X → Matrix ι ι ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x ↦ of.symm (f x)) ∧
    ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun x ↦ of.symm (f x)) x‖ ≤ C

/-- Matrix multiplication on arrays of entries, as a continuous bilinear map. -/
private noncomputable def mulCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((LinearMap.mul ℝ (Matrix ι ι ℝ)).compl₁₂ (ofLinearEquiv ℝ).toLinearMap
      (ofLinearEquiv ℝ).toLinearMap).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)

private theorem mulCLM_apply [DecidableEq ι] (a b : ι → ι → ℝ) :
    mulCLM ι a b = of.symm (of a * of b) :=
  rfl

private theorem SmoothBdd.const (c : Matrix ι ι ℝ) : SmoothBdd (fun _ : X ↦ c) :=
  ⟨contDiff_const, fun m ↦ ⟨‖of.symm c‖, fun x ↦ TauCeti.norm_iteratedFDeriv_const_le m _ x⟩⟩

private theorem SmoothBdd.add {f g : X → Matrix ι ι ℝ} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun x ↦ f x + g x := by
  have hfun : (fun x ↦ of.symm (f x + g x)) = (fun x ↦ of.symm (f x)) + fun x ↦ of.symm (g x) :=
    rfl
  refine ⟨by rw [hfun]; exact hf.1.add hg.1, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 m
  obtain ⟨D, hD⟩ := hg.2 m
  refine ⟨C + D, fun x ↦ ?_⟩
  rw [hfun, iteratedFDeriv_add_apply ((contDiff_infty.1 hf.1 m).contDiffAt)
    ((contDiff_infty.1 hg.1 m).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

private theorem SmoothBdd.sum {κ : Type*} (s : Finset κ) {f : κ → X → Matrix ι ι ℝ}
    (hf : ∀ i ∈ s, SmoothBdd (f i)) : SmoothBdd fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SmoothBdd.const (X := X) (0 : Matrix ι ι ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem SmoothBdd.mul {f g : X → Matrix ι ι ℝ} (hf : SmoothBdd f) (hg : SmoothBdd g) :
    SmoothBdd fun x ↦ f x * g x := by
  classical
  have hfun : (fun x ↦ of.symm (f x * g x)) =
      fun x ↦ mulCLM ι (of.symm (f x)) (of.symm (g x)) := by
    funext x
    rw [mulCLM_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨by rw [hfun]; exact ((mulCLM ι).contDiff.comp hf.1).clm_apply hg.1,
    fun m ↦ ?_⟩
  choose Cf hCf using hf.2
  choose Cg hCg using hg.2
  refine ⟨‖mulCLM ι‖ * ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * max (Cf i) 0 * max (Cg (m - i)) 0, fun x ↦ ?_⟩
  rw [hfun]
  refine ((mulCLM ι).norm_iteratedFDeriv_le_of_bilinear (contDiff_infty.1 hf.1 m)
    (contDiff_infty.1 hg.1 m) x le_rfl).trans ?_
  gcongr with i
  · exact (hCf i x).trans (le_max_left _ _)
  · exact (hCg (m - i) x).trans (le_max_left _ _)

/-- A derivative of a `C_b^∞` field in a fixed direction is `C_b^∞`. -/
private theorem SmoothBdd.fderiv_apply {f : X → Matrix ι ι ℝ} (hf : SmoothBdd f) (v : X) :
    SmoothBdd fun x ↦ of (fderiv ℝ (fun y ↦ of.symm (f y)) x v) := by
  have key (m : ℕ) :=
    (contDiff_infty.1 hf.1 (m + 1)).continuousLinearMap_comp_fderiv_and_exists_bound_iteratedFDeriv
      (fun i _ ↦ hf.2 i) (ContinuousLinearMap.apply ℝ (ι → ι → ℝ) v)
  refine ⟨contDiff_infty.2 fun m ↦ (key m).1, fun m ↦ (key m).2 m le_rfl⟩

/-- Bounds for each order of derivative give one bound for all orders up to `m`. -/
private theorem exists_bound_forall_le_of_forall {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} (h : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C)
    (m : ℕ) : ∃ C, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := h 0
    exact ⟨C, fun i hi x ↦ by rw [Nat.le_zero.1 hi]; exact hC x⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := h (m + 1)
    refine ⟨max C D, fun i hi x ↦ ?_⟩
    rcases Nat.of_le_succ hi with hi | rfl
    · exact (hC i hi x).trans (le_max_left _ _)
    · exact (hD x).trans (le_max_right _ _)

end Bounded

variable {n N : ℕ}

/-- The entrywise time derivative of a differentiable matrix coefficient is its derivative
applied to `(1, 0)`. -/
private theorem matDt_eq_of_fderiv {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    matDt M p.1 p.2 =
      of (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M q.1 q.2)) p (1, 0)) := by
  have h := TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) (hM (p.1, p.2))
  ext a b
  rw [matDt_apply, of_apply]
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h a) b).deriv

/-- The entrywise derivative in the spatial coordinate `j` of a differentiable matrix coefficient
is its derivative applied to `(0, eⱼ)`. -/
private theorem matDx_eq_of_fderiv {M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hM : Differentiable ℝ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M p.1 p.2))
    (j : Fin n) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    matDx M j p.1 p.2 =
      of (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (M q.1 q.2)) p
        (0, EuclideanSpace.single j 1)) := by
  have h := (hM p).hasFDerivAt_slice_snd
  ext a b
  have h' := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h a) b
  rw [matDx_apply, of_apply,
    show (fun y ↦ M p.1 y a b) = fun y ↦ of.symm (M (p.1, y).1 (p.1, y).2) a b from rfl,
    h'.fderiv]
  rfl

namespace LinearSystem.IsSymmetricHyperbolic

variable {S : LinearSystem n N} {lowerBound : ℝ}

/-- Under symmetric hyperbolicity, if `A⁰` is `C_b^∞` then so is `P = (A⁰)^{-1/2}`. -/
private theorem smoothBdd_invSqrtA0 (hS : S.IsSymmetricHyperbolic lowerBound)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C) :
    SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.invSqrtA0 p.1 p.2 := by
  have hlower (p : ℝ × EuclideanSpace ℝ (Fin n)) : lowerBound • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      S.A0 p.1 p.2 :=
    Matrix.le_iff.2 (hS.posSemidef_sub p.1 p.2)
  have hc : 0 < lowerBound := ((S.isSymmetricHyperbolic_iff lowerBound).mp hS).1
  refine ⟨contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ ?_, fun m ↦ ?_⟩
  · simpa [LinearSystem.invSqrtA0_def] using
      S.contDiff_invSqrtA0_apply (fun t x ↦ hS.posDef_A0 t x) hA0 a b
  · obtain ⟨C, hC⟩ := exists_bound_forall_le_of_forall hA0b m
    obtain ⟨C', hC'⟩ := ContDiff.exists_bound_iteratedFDeriv_sqrt_comp
      (contDiff_infty.1 hA0 m) hc hlower hC
    refine ⟨C', fun p ↦ ?_⟩
    simpa only [LinearSystem.invSqrtA0_def] using (hC' m le_rfl p).2

/-- **The spatial coefficients of the normalized system are `C_b^∞`.** If `S` is symmetric
hyperbolic and its coefficients `A⁰` and `Aʲ` are smooth with bounded derivatives of every order,
entrywise, then so are the coefficients `P Aʲ P` of `S.normalize`, where `P = (A⁰)^{-1/2}`. -/
theorem contDiff_and_exists_bound_iteratedFDeriv_normalize_A
    (hS : S.IsSymmetricHyperbolic lowerBound)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C)
    (hA : ∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hAb : ∀ j (m : ℕ), ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) p‖ ≤
        C)
    (j : Fin n) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.A j p.1 p.2)) ∧
      ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.A j p.1 p.2)) p‖ ≤ C := by
  have hP := smoothBdd_invSqrtA0 hS hA0 hA0b
  simp only [LinearSystem.normalize_A]
  exact (hP.mul ⟨hA j, hAb j⟩).mul hP

/-- **The zeroth-order coefficient of the normalized system is `C_b^∞`.** If `S` is symmetric
hyperbolic and its coefficients `A⁰`, `Aʲ` and `B` are smooth with bounded derivatives of every
order, entrywise, then so is the coefficient `P (A⁰ ∂ₜP + Σⱼ Aʲ ∂ⱼP + B P)` of `S.normalize`,
where `P = (A⁰)^{-1/2}`. -/
theorem contDiff_and_exists_bound_iteratedFDeriv_normalize_B
    (hS : S.IsSymmetricHyperbolic lowerBound)
    (hA0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA0b : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) p‖ ≤
        C)
    (hA : ∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hAb : ∀ j (m : ℕ), ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2)) p‖ ≤
        C)
    (hB : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2))
    (hBb : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2)) p‖ ≤
        C) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.B p.1 p.2)) ∧
      ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.normalize.B p.1 p.2)) p‖ ≤ C := by
  have hP := smoothBdd_invSqrtA0 hS hA0 hA0b
  have hPd : Differentiable ℝ
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.invSqrtA0 p.1 p.2) :=
    hP.1.differentiable (by simp)
  have hDt : SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ matDt S.invSqrtA0 p.1 p.2 := by
    simpa only [matDt_eq_of_fderiv hPd] using hP.fderiv_apply (1, 0)
  have hDx (j : Fin n) :
      SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ matDx S.invSqrtA0 j p.1 p.2 := by
    simpa only [matDx_eq_of_fderiv hPd] using hP.fderiv_apply (0, EuclideanSpace.single j 1)
  have hA0' : SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 p.1 p.2 := ⟨hA0, hA0b⟩
  have hA' (j : Fin n) : SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A j p.1 p.2 :=
    ⟨hA j, hAb j⟩
  have hB' : SmoothBdd fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2 := ⟨hB, hBb⟩
  simp only [LinearSystem.normalize_B]
  exact hP.mul (((hA0'.mul hDt).add
    (SmoothBdd.sum Finset.univ fun j _ ↦ (hA' j).mul (hDx j))).add (hB'.mul hP))

end LinearSystem.IsSymmetricHyperbolic

end TauCeti.SymmetricHyperbolic
