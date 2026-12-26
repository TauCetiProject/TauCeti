/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.Algebra.Ring.Periodic

/-!
# The return map of a reflected periodic path

Let `p` be a continuous path of period `d` in a real Banach algebra, with left Dyson series `Γ`. The
return map `Γ∨ d` of the reflected path `s ↦ -p (-s)`, the coefficient of the equation
`Γ' t = p t * Γ t` run backwards, is the inverse of the return map `Γ d`
(`TauCeti.dysonSeriesLeft_neg_comp_neg_mul_dysonSeriesLeft_of_periodic`,
`TauCeti.dysonSeriesLeft_mul_dysonSeriesLeft_neg_comp_neg_of_periodic`). So for a loop of bounded
operators the eigenvalues of one return map are the inverses of the eigenvalues of the other
(`TauCeti.hasEigenvalue_dysonSeriesLeft_neg_comp_neg_iff_of_periodic`). In particular one has the
eigenvalue `1` exactly when the other does: reversing a periodic linear equation preserves
nondegeneracy.
-/

public section

open Function

namespace TauCeti

section Algebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B} {d : ℝ}

/-- The return map of the reflected path `s ↦ -p (-s)` of a path `p` of period `d` is a left inverse
of the return map of `p`. -/
theorem dysonSeriesLeft_neg_comp_neg_mul_dysonSeriesLeft_of_periodic (hp : Continuous p)
    (hper : Periodic p d) :
    dysonSeriesLeft (fun s ↦ -p (-s)) d * dysonSeriesLeft p d = 1 := by
  rw [dysonSeriesLeft_neg_comp_neg_mul_of_periodic hp hper, sub_self, dysonSeriesLeft_zero]

/-- The return map of the reflected path `s ↦ -p (-s)` of a path `p` of period `d` is a right
inverse of the return map of `p`. -/
theorem dysonSeriesLeft_mul_dysonSeriesLeft_neg_comp_neg_of_periodic (hp : Continuous p)
    (hper : Periodic p d) :
    dysonSeriesLeft p d * dysonSeriesLeft (fun s ↦ -p (-s)) d = 1 := by
  simpa using dysonSeriesLeft_neg_comp_neg_mul_dysonSeriesLeft_of_periodic
    (p := fun s ↦ -p (-s)) (hp.comp continuous_neg).neg (hper.comp_neg.comp Neg.neg)

end Algebra

/-- For a path `M` of bounded operators of period `d`, the return map of the reflected path
`s ↦ -M (-s)` has the eigenvalue `μ ≠ 0` exactly when the return map of `M` has the eigenvalue
`μ⁻¹`. -/
theorem hasEigenvalue_dysonSeriesLeft_neg_comp_neg_iff_of_periodic {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {M : ℝ → X →L[ℝ] X} {d : ℝ}
    (hM : Continuous M) (hper : Periodic M d) (μ : ℝˣ) :
    Module.End.HasEigenvalue
        ((dysonSeriesLeft (fun s ↦ -M (-s)) d : X →L[ℝ] X) : X →ₗ[ℝ] X) μ ↔
      Module.End.HasEigenvalue ((dysonSeriesLeft M d : X →L[ℝ] X) : X →ₗ[ℝ] X)
        (μ⁻¹ : ℝˣ) := by
  -- The two return maps are inverse units.
  let u : (X →L[ℝ] X)ˣ :=
    ⟨dysonSeriesLeft M d, dysonSeriesLeft (fun s ↦ -M (-s)) d,
      dysonSeriesLeft_mul_dysonSeriesLeft_neg_comp_neg_of_periodic hM hper,
      dysonSeriesLeft_neg_comp_neg_mul_dysonSeriesLeft_of_periodic hM hper⟩
  simpa only [Units.coe_map_inv, Units.coe_map, u, Units.inv_mk,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ContinuousLinearMap.toLinearMapRingHom_apply]
    using LinearMap.GeneralLinearGroup.hasEigenvalue_inv_iff
      (Units.map (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := X)).toMonoidHom u) μ

end TauCeti
