/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.TaylorSeries
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Taylor expansion of a determinant

Taking the Taylor expansion entrywise commutes with the determinant. This lets one
study the order of vanishing of a determinant by linear algebra over formal power series.
-/

public section

namespace TauCeti

open Matrix

/-- The Taylor series of the determinant of an analytic matrix is the determinant
of the matrix of Taylor series at the same point. -/
theorem taylorSeries_det {𝕜 R n : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] [Fintype n] [DecidableEq n]
    {F : 𝕜 → Matrix n n R} {a : 𝕜} (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) a) :
    taylorSeries (fun z ↦ (F z).det) a =
      (Matrix.of fun i j ↦ taylorSeries (fun z ↦ F z i j) a).det := by
  let p := fun (σ : Equiv.Perm n) (i : n) (z : 𝕜) ↦ F z (σ i) i
  let s := fun σ : Equiv.Perm n ↦ ((Equiv.Perm.sign σ : ℤ) : R)
  have hp (σ : Equiv.Perm n) : AnalyticAt 𝕜 (∏ i, p σ i) a :=
    Finset.analyticAt_prod _ fun i _ ↦ hF _ _
  have he : (fun z ↦ (F z).det) = ∑ σ, (fun _ : 𝕜 ↦ s σ) * (∏ i, p σ i) := by
    funext z
    simp [det_apply', Finset.sum_apply, Finset.prod_apply, p, s]
  rw [he, taylorSeries_sum _ (fun σ _ ↦ analyticAt_const.mul (hp σ)), det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [taylorSeries_mul analyticAt_const (hp σ), taylorSeries_const,
    taylorSeries_prod _ (fun i _ ↦ hF (σ i) i)]
  simp [s]

end TauCeti
