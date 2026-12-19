/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.InnerProductSpace.OrientedJacobian

/-!
# Loops of symmetric maps of `ℂ` and propagators of determinant one

Identify `ℂ` with the Euclidean plane, with its real inner product and its area form
`ω(v, w) = Im (conj v * w)` (`Complex.orientation.areaForm`). A path `S` of real-linear maps of
`ℂ` that are symmetric for the inner product gives the linear equation `w' = i S(t) w`, the form in
which the normal operators of orbit tori and the asymptotic operators of Floer theory are written
in a unitary trivialization. This file relates the symmetry of `S` to the determinant of the
propagator `Ψ = dysonSeriesLeft (i S)` of this equation.

* A real-linear map `S` of `ℂ` is symmetric exactly when `i S` is skew for `ω`,
  `ω (i S v) w + ω v (i S w) = 0`
  (`TauCeti.areaForm_I_smul_add_areaForm_I_smul_eq_zero_iff`).
* Hence the propagator of a continuous path of symmetric maps preserves `ω`, and since
  `ω (A v) (A w) = det A * ω v w`, it has determinant one at all times
  (`TauCeti.det_dysonSeriesLeft_eq_one`). In particular the return map of a periodic loop of
  symmetric maps has determinant one.
* Conversely, a differentiable path `Ψ` of invertible maps of determinant one is the propagator of
  its generator `G = Ψ' Ψ⁻¹`, and `G = i S` for the symmetric map `S = -i G`
  (`TauCeti.inner_neg_I_smul_apply_eq_inner_apply_of_det_eq_one`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.2 (the symplectic linear group and its Lie algebra).
-/

public section

noncomputable section

open Complex Topology
open scoped RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

namespace TauCeti

/-! ### Symmetric maps and the area form of `ℂ` -/

section AreaForm

/-- The area form `ω(v, w) = Im (conj v * w)` of `ℂ` is multiplied by the determinant under a
real-linear map: `ω (A v) (A w) = det A * ω v w`. -/
private theorem areaForm_apply_apply (A : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    Complex.orientation.areaForm (A v) (A w) =
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * Complex.orientation.areaForm v w := by
  have h := Complex.orientation.areaForm_comp_eq Complex.orientation (A : ℂ →ₗ[ℝ] ℂ) v w
  rwa [Orientation.orientedJacobian_self] at h

/-- **Symmetric maps are the skew maps for the area form, rotated.** A real-linear map `S` of
`ℂ` is symmetric for the real inner product exactly when `i S` is skew for the area form
`ω(v, w) = Im (conj v * w)`: `ω (i S v) w + ω v (i S w) = 0`. -/
theorem areaForm_I_smul_add_areaForm_I_smul_eq_zero_iff (S : ℂ →L[ℝ] ℂ) :
    (∀ v w, Complex.orientation.areaForm (I • S v) w +
        Complex.orientation.areaForm v (I • S w) = 0) ↔
      ∀ v w, ⟪S v, w⟫ = ⟪v, S w⟫ := by
  -- Multiplication by `i` is the rotation `J` of `ℂ`, and `ω (J x) y = -⟪x, y⟫`.
  have hJ (x : ℂ) : I • x = Complex.orientation.rightAngleRotation x := by
    rw [Complex.rightAngleRotation, smul_eq_mul]
  have key (v w : ℂ) : Complex.orientation.areaForm (I • S v) w +
      Complex.orientation.areaForm v (I • S w) = ⟪v, S w⟫ - ⟪S v, w⟫ := by
    rw [hJ, hJ, Orientation.areaForm_rightAngleRotation_left,
      Orientation.areaForm_rightAngleRotation_right]
    ring
  simp only [key, sub_eq_zero, eq_comm (a := ⟪_, S _⟫)]

/-- **The propagator of a symmetric loop has determinant one.** For a continuous path `S` of
symmetric real-linear maps of `ℂ`, the propagator `Ψ = dysonSeriesLeft (i S)` of `w' = i S(t) w`
has `det Ψ(t) = 1` for every `t`: it preserves the area form of `ℂ`. In particular the return map
of a loop of symmetric maps has determinant one. -/
theorem det_dysonSeriesLeft_eq_one {S : ℝ → ℂ →L[ℝ] ℂ} (hS : Continuous S)
    (hsym : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫) (t : ℝ) :
    LinearMap.det ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := by
  have hM : Continuous fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (I • ContinuousLinearMap.id ℝ ℂ)).continuous.comp hS
  have hpres := apply_dysonSeriesLeft_apply_dysonSeriesLeft hM Complex.orientation.areaForm'
    (fun r v w ↦ by
      simpa using (areaForm_I_smul_add_areaForm_I_smul_eq_zero_iff (S r)).2 (hsym r) v w) t 1 I
  simp only [Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap'] at hpres
  rw [areaForm_apply_apply, Complex.areaForm] at hpres
  simpa using hpres

/-- **A path of determinant one is the propagator of a loop of symmetric maps.** Let `Ψ` be a
path of real-linear maps of `ℂ` of determinant one near `t`, invertible at `t`, with derivative
`Ψ'` at `t`. Then its generator `G = Ψ' Ψ(t)⁻¹` at `t` is `i S` for the symmetric map `S = -i G`. -/
theorem inner_neg_I_smul_apply_eq_inner_apply_of_det_eq_one {Ψ : ℝ → ℂ →L[ℝ] ℂ}
    {Ψ' : ℂ →L[ℝ] ℂ} {t : ℝ} (hΨ : HasDerivAt Ψ Ψ' t)
    (hdet : ∀ᶠ s in 𝓝 t, LinearMap.det (Ψ s : ℂ →ₗ[ℝ] ℂ) = 1) (hu : IsUnit (Ψ t)) (v w : ℂ) :
    ⟪-I • (Ψ' * Ring.inverse (Ψ t)) v, w⟫ = ⟪v, -I • (Ψ' * Ring.inverse (Ψ t)) w⟫ := by
  set G := Ψ' * Ring.inverse (Ψ t)
  -- `ω (Ψ x) (Ψ y) = ω x y` for all times, so its derivative `ω (Ψ' x) (Ψ y) + ω (Ψ x) (Ψ' y)`
  -- vanishes; at `x = Ψ⁻¹ a`, `y = Ψ⁻¹ b` this is `ω (G a) b + ω a (G b)`.
  have hskew (a b : ℂ) : Complex.orientation.areaForm (G a) b +
      Complex.orientation.areaForm a (G b) = 0 := by
    set x := Ring.inverse (Ψ t) a
    set y := Ring.inverse (Ψ t) b
    have happ (z : ℂ) : HasDerivAt (fun s ↦ Ψ s z) (Ψ' z) t := by
      simpa using hΨ.clm_apply (hasDerivAt_const t z)
    have hconst : ∀ᶠ s in 𝓝 t, Complex.orientation.areaForm' (Ψ s x) (Ψ s y) =
        Complex.orientation.areaForm x y := hdet.mono fun s hs ↦ by
      rw [Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap', areaForm_apply_apply,
        hs, one_mul]
    have hd : HasDerivAt (fun s ↦ Complex.orientation.areaForm' (Ψ s x) (Ψ s y))
        (Complex.orientation.areaForm' (Ψ t x) (Ψ' y) +
          Complex.orientation.areaForm' (Ψ' x) (Ψ t y)) t :=
      Complex.orientation.areaForm'.hasDerivAt_of_bilinear (fun _ ↦ happ x) (fun _ ↦ happ y)
    have h0 : HasDerivAt (fun s ↦ Complex.orientation.areaForm' (Ψ s x) (Ψ s y)) 0 t :=
      (hasDerivAt_const t (Complex.orientation.areaForm x y)).congr_of_eventuallyEq hconst
    have hinv (z : ℂ) : Ψ t (Ring.inverse (Ψ t) z) = z := by
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu,
        one_apply_eq_self]
    have := hd.unique h0
    rw [add_comm] at this
    simpa only [Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap', hinv, G,
      mul_apply_eq_comp, x, y] using this
  -- `G = i S` for `S = -i G`, so `S` is symmetric.
  have hGS (z : ℂ) : I • (-I • G z) = G z := by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have h := (areaForm_I_smul_add_areaForm_I_smul_eq_zero_iff (-I • G)).1
    (fun a b ↦ by simpa only [smul_apply, hGS] using hskew a b) v w
  simpa only [smul_apply] using h

end AreaForm

end TauCeti
