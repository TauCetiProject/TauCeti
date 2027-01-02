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
* `ContinuousLinearEquiv.eventually_apply_apply_eq_neg`: the structure read in affine coordinates
  squares to `-1` near the centre where the original one does near the base point.
* `ContinuousLinearEquiv.symm_apply_add_apply_symm_eq_zero`: the linear Cauchy–Riemann equation
  read in linear coordinates.
* `ContinuousLinearMap.contDiffOn_comp_sub_and_norm_le`: a small disc read in linear coordinates
  centred at a point stays small, with derivative read through the coordinates.

The transport of a set of finite Hausdorff measure to these coordinates is in
`TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame.HausdorffMeasure`.
-/

public section

open Complex Filter Topology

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

namespace ContinuousLinearEquiv

variable {F E : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [AddCommGroup E]
  [Module ℝ E] [TopologicalSpace E]

/-- **A structure read in affine coordinates squares to `-1` near the centre.** If `J'` is read from
`J` through the affine chart `x ↦ p + Φ x`, `Φ (J' x v) = J (p + Φ x) (Φ v)`, and `J² = -1` near
`p`, then `J'² = -1` near `0`. -/
theorem eventually_apply_apply_eq_neg [ContinuousAdd E] (Φ : F ≃L[ℝ] E) {J : E → E →L[ℝ] E}
    {J' : F → F →L[ℝ] F} {p : E} (hΦJ : ∀ x v, Φ (J' x v) = J (p + Φ x) (Φ v))
    (hJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) : ∀ᶠ x in 𝓝 0, ∀ v, J' x (J' x v) = -v := by
  have hA : Tendsto (fun x ↦ p + Φ x) (𝓝 0) (𝓝 p) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hA.eventually hJ] with x hx v
  exact Φ.injective (by rw [hΦJ, hΦJ, hx, map_neg])

/-- **The linear Cauchy–Riemann equation in linear coordinates.** If `Φ : F ≃ E` intertwines `J₁`
and `J₀`, `Φ ∘ J₁ = J₀ ∘ Φ`, and the real-linear map `D : ℂ → E` satisfies `D 1 + J₀ (D i) = 0`,
then `Φ⁻¹ ∘ D` satisfies the equation for `J₁`. -/
theorem symm_apply_add_apply_symm_eq_zero (Φ : F ≃L[ℝ] E) {J₁ : F →L[ℝ] F} {J₀ : E →L[ℝ] E}
    (hΦ : ∀ v, Φ (J₁ v) = J₀ (Φ v)) {D : ℂ →L[ℝ] E} (hD : D 1 + J₀ (D I) = 0) :
    Φ.symm (D 1) + J₁ (Φ.symm (D I)) = 0 :=
  Φ.injective (by simpa [hΦ] using hD)

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A small disc read in linear coordinates.** Let `V : ℂ → E` be `C¹` on the unit disc, and
there within `r / (‖Ψ‖ + 1)` of a point `x₀`, with derivative bounded by `r / (‖Ψ‖ + 1)`. Read in
the coordinates `x ↦ Ψ (x - x₀)` of a continuous linear map `Ψ : E → F`, the disc is `C¹` on the
unit disc, there within `r` of `0`, with derivative `Ψ ∘ V'` bounded by `r`. -/
theorem contDiffOn_comp_sub_and_norm_le (Ψ : E →L[ℝ] F) {V : ℂ → E} {x₀ : E} {r : ℝ}
    (hV : ContDiffOn ℝ 1 V (Metric.ball 0 1))
    (hVr : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖V z - x₀‖ < r / (‖Ψ‖ + 1))
    (hDV : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r / (‖Ψ‖ + 1)) :
    ContDiffOn ℝ 1 (fun w ↦ Ψ (V w - x₀)) (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖Ψ (V z - x₀)‖ < r ∧ ‖fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z‖ ≤ r ∧
        fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z = Ψ ∘L fderiv ℝ V z := by
  refine ⟨Ψ.contDiff.comp_contDiffOn (hV.sub contDiffOn_const), fun z hz ↦ ?_⟩
  have hd : fderiv ℝ (fun w ↦ Ψ (V w - x₀)) z = Ψ ∘L fderiv ℝ V z :=
    (Ψ.hasFDerivAt.comp z (((hV.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt.sub_const x₀)).fderiv
  have h1 := (lt_div_iff₀ (by positivity)).1 (hVr z hz)
  have h2 := (le_div_iff₀ (by positivity)).1 (hDV z hz)
  refine ⟨?_, hd ▸ ?_, hd⟩
  · linarith [Ψ.le_opNorm (V z - x₀), norm_nonneg (V z - x₀)]
  · linarith [Ψ.opNorm_comp_le (fderiv ℝ V z), norm_nonneg (fderiv ℝ V z)]

end ContinuousLinearMap
