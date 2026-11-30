/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Principal flux of a real elliptic coefficient matrix

The vector `principalFlux A ξ` represents the functional `η ↦ ηᵀ A ξ`.
Its inner-product and coordinate formulas identify the weak energy expression
with the flux and its divergence. The construction applies to every real matrix field.
-/

public noncomputable section

open scoped ContDiff InnerProductSpace Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The vector represented by the principal flux functional `η ↦ ηᵀ A ξ`. -/
def principalFlux (A : Matrix ι ι ℝ) (ξ : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((matrixBilinearForm A).flip ξ)

/-- Testing the principal flux recovers the matrix bilinear form in energy order. -/
theorem inner_principalFlux (A : Matrix ι ι ℝ) (ξ η : E) :
    inner ℝ (principalFlux A ξ) η = matrixBilinearForm A η ξ := by
  rw [principalFlux, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]

open scoped Classical in
/-- The `i`-th flux component is the matrix form tested on the `i`-th coordinate vector. -/
theorem principalFlux_apply_eq_matrixBilinearForm (A : Matrix ι ι ℝ) (ξ : E) (i : ι) :
    principalFlux A ξ i = matrixBilinearForm A (EuclideanSpace.single i 1) ξ := by
  rw [← inner_principalFlux, EuclideanSpace.inner_single_right]
  simp

/-- In Euclidean coordinates the principal flux is matrix multiplication. -/
theorem principalFlux_apply (A : Matrix ι ι ℝ) (ξ : E) (i : ι) :
    principalFlux A ξ i = (A *ᵥ (WithLp.ofLp ξ)) i := by
  classical
  rw [principalFlux_apply_eq_matrixBilinearForm, matrixBilinearForm_apply]
  exact single_one_dotProduct i _

/-- Principal flux is additive in its vector argument. -/
@[simp]
theorem principalFlux_add (A : Matrix ι ι ℝ) (ξ η : E) :
    principalFlux A (ξ + η) = principalFlux A ξ + principalFlux A η := by
  simp only [principalFlux, map_add]

/-- The zero vector has zero principal flux. -/
@[simp]
theorem principalFlux_zero (A : Matrix ι ι ℝ) : principalFlux A 0 = 0 := by
  simp only [principalFlux, map_zero]

/-- Negating the vector negates its principal flux. -/
@[simp]
theorem principalFlux_neg (A : Matrix ι ι ℝ) (ξ : E) :
    principalFlux A (-ξ) = -principalFlux A ξ := by
  simp only [principalFlux, map_neg]

/-- Principal flux commutes with real scaling of its vector argument. -/
@[simp]
theorem principalFlux_smul (A : Matrix ι ι ℝ) (c : ℝ) (ξ : E) :
    principalFlux A (c • ξ) = c • principalFlux A ξ := by
  simp only [principalFlux, map_smul]

/-- A `Cᵏ` coefficient field and a `Cᵏ` vector field have `Cᵏ` flux. -/
theorem contDiffOn_principalFlux {k : WithTop ℕ∞} {a : E → Matrix ι ι ℝ} {G : E → E} {s : Set E}
    (ha : ∀ i j, ContDiffOn ℝ k (fun x ↦ a x i j) s) (hG : ContDiffOn ℝ k G s) :
    ContDiffOn ℝ k (fun x ↦ principalFlux (a x) (G x)) s := by
  classical
  apply (contDiffOn_piLp 2).2
  intro i
  simp only [principalFlux_apply_eq_matrixBilinearForm]
  exact contDiffOn_matrixBilinearForm_apply ha contDiffOn_const hG

/-- The classical divergence of a smooth principal flux is smooth on an open set. -/
theorem contDiffOn_principalFlux_divergence {a : E → Matrix ι ι ℝ}
    {G : E → E} {s : Set E} (hs : IsOpen s)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (fun x ↦ LinearMap.trace ℝ E
      (fderiv ℝ (fun x ↦ principalFlux (a x) (G x)) x).toLinearMap) s := by
  have hsmooth : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := by simp
  have hf := (contDiffOn_principalFlux ha hG).fderiv_of_isOpen hs hsmooth
  simpa only [Function.comp_def, traceCLM_apply] using
    (traceCLM ℝ E).contDiff.comp_contDiffOn hf

end TauCeti.PDE
