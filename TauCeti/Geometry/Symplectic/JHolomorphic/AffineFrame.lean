/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy

/-!
# Affine coordinates in which an almost complex structure is standard at a point

Let `J : E → (E →L[ℝ] E)` be a field of real endomorphisms of a finite-dimensional real normed
space `E`, such as an almost complex structure in a chart, with `J(p)² = -1` at a point `p`. A
real-linear frame `Φ : ℂⁿ → E` with `J(p) Φ = Φ i` gives the affine chart `x ↦ p + Φ x`, in which
`J` becomes a structure `J'` on the complex inner product space `ℂⁿ` that is standard at `0` and as
regular there as `J` is at `p`. The chart carries solutions of the Cauchy–Riemann equation for `J'`
to solutions for `J`, so local statements about `J`-holomorphic discs near `p` reduce to structures
that are standard at the origin.

## Main results

* `ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg`: the affine chart
  and the structure read in it.

The transport of a set of finite Hausdorff measure to these coordinates is in
`TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame.HausdorffMeasure`.
-/

public section

open Complex

/-- **A complex frame adapted to `J` at a point.** Let `J : E → (E →L[ℝ] E)`, on a
finite-dimensional real normed space `E`, be `C^m` at `p` with `J(p)² = -1`. There are a
real-linear isomorphism `Φ : ℂⁿ → E` and the endomorphism field `J'` on `ℂⁿ` read from `J` through
the affine chart `x ↦ p + Φ x`, `Φ (J'(x) v) = J(p + Φ x) (Φ v)`, which is `C^m` at `0`
with `J'(0) v = i v`. For any map `u : ℂ → ℂⁿ`, the `fderiv` of `p + Φ ∘ u` is `Φ ∘ fderiv u`, and
the equation `∂ₛu + J'(u) ∂ₜu = 0`, read with `fderiv`, implies `∂ₛv + J(v) ∂ₜv = 0` for
`v = p + Φ ∘ u`. Where `u` is real differentiable these are its actual derivatives, so the chart
carries solutions of the first equation to solutions of the second. -/
theorem ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_of_apply_apply_eq_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : E → E →L[ℝ] E} {p : E} {m : WithTop ℕ∞} (hJ : ContDiffAt ℝ m J p)
    (hJJ : ∀ v, J p (J p v) = -v) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E)
      (J' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)),
      (∀ x v, Φ (J' x v) = J (p + Φ x) (Φ v)) ∧ ContDiffAt ℝ m J' 0 ∧ (∀ v, J' 0 v = I • v) ∧
      ∀ (u : ℂ → EuclideanSpace ℂ (Fin n)) (z : ℂ),
        fderiv ℝ (fun w ↦ p + Φ (u w)) z = (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L
          fderiv ℝ u z ∧
        (fderiv ℝ u z 1 + J' (u z) (fderiv ℝ u z I) = 0 →
          fderiv ℝ (fun w ↦ p + Φ (u w)) z 1 +
            J (p + Φ (u z)) (fderiv ℝ (fun w ↦ p + Φ (u w)) z I) = 0) := by
  obtain ⟨n, Φ, hΦ⟩ := (J p).exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
    (ContinuousLinearMap.ext hJJ)
  set F := EuclideanSpace ℂ (Fin n)
  set J' : F → F →L[ℝ] F := fun x ↦
    (Φ.symm : E →L[ℝ] F) ∘L J (p + Φ x) ∘L (Φ : F →L[ℝ] E)
  have hΦJ (x v : F) : Φ (J' x v) = J (p + Φ x) (Φ v) := by simp [J']
  have hJ' : ContDiffAt ℝ m J' 0 := by
    have hA : ContDiffAt ℝ m (fun x : F ↦ p + Φ x) 0 := (contDiff_const.add Φ.contDiff).contDiffAt
    refine contDiffAt_const.clm_comp (ContDiffAt.clm_comp ?_ contDiffAt_const)
    exact ContDiffAt.comp (0 : F) (by simpa using hJ) hA
  have hJ'0 (v : F) : J' 0 v = I • v :=
    Φ.injective (by rw [hΦJ, map_zero, add_zero]; simpa using congr($hΦ v))
  -- The derivative of `p + Φ ∘ u` is `Φ` applied to that of `u`.
  have hfd (u : ℂ → F) (z : ℂ) :
      fderiv ℝ (fun w ↦ p + Φ (u w)) z = (Φ : F →L[ℝ] E) ∘L fderiv ℝ u z := by
    rw [fderiv_const_add]
    exact Φ.comp_fderiv
  refine ⟨n, Φ, J', hΦJ, hJ', hJ'0, fun u z ↦ ⟨hfd u z, fun hCR ↦ ?_⟩⟩
  have h := congrArg Φ hCR
  rw [map_add, hΦJ, map_zero] at h
  simpa [hfd u z] using h
