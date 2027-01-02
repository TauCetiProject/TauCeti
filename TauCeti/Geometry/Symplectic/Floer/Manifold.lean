/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Floer.Energy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The Floer energy density and pointwise energy identity for manifold targets

For a map `u : ℝ × ℝ → M` and a Hamiltonian one-form `K = Ks ds + Kt dt`, the
perturbed derivative takes values in the actual tangent space `T_(u z) M`. Its symplectic
area density satisfies

`ω(du - X_K) = ω(du) + d(K(u)) - R_K(u)`.

Here `R_K = ∂s Kt - ∂t Ks - {Ks, Kt}` uses the intrinsic Hamiltonian vector fields, with convention
`ι_(X_H) ω = dH`. The curvature of a cylindrical perturbation `K = H_t dt`, with no `ds` component
and independent of `s`, vanishes (`TauCeti.SmoothTwoForm.hamiltonianCurvature_cylindrical`). For a
nondegenerate two-form on a finite-dimensional model, the identity holds for differentiable maps and
jointly differentiable Hamiltonians on the domain times the manifold. Neither closedness of the
two-form nor the Floer equation is needed for this pointwise identity. For solutions of the equation
the density is nonnegative under tameness, and is half the standard quadratic energy density. The
almost complex structure may be chosen independently at each domain point, as is needed for
domain-dependent perturbations.

For integrated versions of the energy identity (over rectangles, compactly supported perturbations,
and compact regions), see `TauCeti.Geometry.Symplectic.Floer.Manifold.Integral`. For naturality and
change-of-variables formulas under changes of domain coordinates, see
`TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback`. On a vector-space target with constant form
these definitions recover the vector-space ones of `TauCeti.Geometry.Symplectic.Floer.Energy`.

## Main definitions

* `SmoothTwoForm.hamiltonianCurvature`: the curvature `R_K = ∂s Kt - ∂t Ks - {Ks, Kt}`.
* `SmoothTwoForm.perturbedMFDeriv`: the intrinsic perturbed derivative `du - X_K`.
* `SmoothTwoForm.floerEnergyDensity`: the symplectic area density `ω(du - X_K)`.

## Main results

* `SmoothTwoForm.hamiltonianCurvature_cylindrical`: the curvature of `K = H_t dt` vanishes.
* `SmoothTwoForm.eval₂_mfderiv_stdComplexLine`: the symplectic area density written as `ω.eval₂`
  on the derivatives of `u` along the standard complex line is `ω(du(1, 0), du(0, 1))`.
* `MDifferentiableAt.mfderiv_stdComplexLineImag_eq_curveVelocity`: the derivative `∂ₜu(s, t)` is
  the velocity of the curve `t ↦ u(s, t)`.
* `SmoothTwoForm.eval₂_mfderiv_eq_of_isComplexLinearMap`: for a solution of the Floer equation
  `∂ₛu + J (∂ₜu - X_K(u)) = 0`, the area density is `ω(∂ₜu, J ∂ₜu) + ω(J X_K(u), ∂ₜu)`.
* `SmoothTwoForm.hamiltonianCurvature_congr_of_eventuallyEq`,
  `SmoothTwoForm.hamiltonianCurvature_continuation`: the curvature is local in the domain, and a
  continuation perturbation `K = β(s) H_t dt` has curvature `β'(s) H_t`.
* `SmoothTwoForm.hamiltonianCurvature_eq_deriv_mul_of_eventuallyEq`: a datum which is the
  continuation datum `β(s) H(t) dt` near a point has curvature `β'(s) H(t)` there.
* `SmoothTwoForm.hamiltonianCurvature_eq_zero_of_cylindrical`: the curvature vanishes along a line
  near which the perturbation is cylindrical; the vector-space case is
  `SymplecticForm.hamiltonianCurvature_eq_zero_of_cylindrical`.
* `SmoothTwoForm.hamiltonianCurvature_add_const`, `SmoothTwoForm.perturbedMFDeriv_add_const`,
  `SmoothTwoForm.floerEnergyDensity_add_const`: adding a target-independent one-form to the
  perturbation adds its exterior derivative to the curvature, and changes neither the Floer
  equation nor the energy density.
* `SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_iff`,
  `SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_left_iff`: the perturbed derivative is
  complex linear exactly when the coordinate Floer equation holds.
* `SmoothTwoForm.floerEnergyDensity_nonneg` and
  `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_nonneg`: for tamed structures the
  energy density of a solution, and its energy over every measurable set, are nonnegative.
* `SmoothTwoForm.IsNondegenerate.floerEnergyDensity_eq`: the pointwise energy identity.
* `SmoothTwoForm.IsNondegenerate.floerEnergyDensity_eq_symplecticFormAt`: the energy density of a
  solution is `ω(a, J a)` for `a = ∂ₛu - X_{K_s}(u)`.
* `SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_eq_symplecticFormAt`,
  `SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`,
  `SmoothTwoForm.continuous_hamiltonianCurvature_zero_left_comp` and
  `SmoothTwoForm.IsNondegenerate.continuous_floerEnergyDensity_zero_left`: for a perturbation
  `K = K_t dt`, the energy density `ω(η, J η)` of a solution, with `η = ∂_t u - X_{K_t}(u)`, its
  nonnegativity, and continuity of the curvature and of the energy density.
* `SmoothTwoForm.tendsto_perturbedMFDeriv`, `SmoothTwoForm.tendsto_floerEnergyDensity` and
  `SmoothTwoForm.continuousOn_floerEnergyDensity`: tangent-bundle limits and continuity.
* `SmoothTwoForm.hamiltonianCurvature_comp_add_right`,
  `SmoothTwoForm.perturbedMFDeriv_comp_add_right`,
  `SmoothTwoForm.floerEnergyDensity_comp_add_right`,
  `SmoothTwoForm.floerEnergyDensity_cylindrical_comp_add_right`: translations of the domain
  translate the curvature, the perturbed derivative and the energy density; the integrated
  statements are in `TauCeti.Geometry.Symplectic.Floer.Manifold.Translation`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  on Hamiltonian perturbations, curvature, and the energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8.
-/

public noncomputable section

open Function
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The curvature `∂s Kt - ∂t Ks - {Ks, Kt}` of a Hamiltonian one-form with manifold target. -/
def hamiltonianCurvature (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (z : ℝ × ℝ) (x : M) : ℝ :=
  fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal -
    fderiv ℝ (fun w ↦ Ks w x) z stdComplexLineImag - ω.poissonBracket (Ks z) (Kt z) x

/-- The defining curvature formula, separating domain derivatives and target Poisson bracket. -/
theorem hamiltonianCurvature_def (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (z : ℝ × ℝ) (x : M) : ω.hamiltonianCurvature Ks Kt z x =
      fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ Ks w x) z stdComplexLineImag - ω.poissonBracket (Ks z) (Kt z) x :=
  (rfl)

/-- Without a `ds` component, the curvature of `K = K_t dt` is `∂_s K_t`. -/
theorem hamiltonianCurvature_zero_left (ω : SmoothTwoForm I M) (Kt : ℝ × ℝ → M → ℝ)
    (z : ℝ × ℝ) (x : M) : ω.hamiltonianCurvature (fun _ _ ↦ 0) Kt z x =
      fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal := by
  simp only [hamiltonianCurvature_def, poissonBracket_def, hamiltonianVectorField_const,
    Pi.zero_apply, SmoothBundleForm.eval₂_apply]
  -- The bracket pairs the zero vector field of the zero Hamiltonian with `X_{K_t}`.
  rw [ContinuousAlternatingMap.map_coord_zero _ 0 rfl]
  simp

/-- A cylindrical perturbation `K = H_t dt`, independent of `s`, has zero curvature. -/
theorem hamiltonianCurvature_cylindrical (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (z : ℝ × ℝ)
    (x : M) : ω.hamiltonianCurvature (fun _ _ ↦ 0) (fun w ↦ H w.2) z x = 0 := by
  rw [hamiltonianCurvature_zero_left, stdComplexLineReal_eq]
  exact fderiv_comp_snd_apply_mk_zero (fun t ↦ H t x) z 1

/-- The intrinsic perturbed derivative `du - X_K`, valued in `T_(u z) M`.
As with `mfderiv`, using this as an actual differential requires differentiability of `u`. -/
def perturbedMFDeriv (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] TangentSpace I (u z) :=
  -- On the model domain the tangent space is definitionally `ℝ × ℝ`; the type
  -- annotation supplies this identification before forming differences of maps.
  let du : ℝ × ℝ →L[ℝ] TangentSpace I (u z) := mfderiv 𝓘(ℝ, ℝ × ℝ) I u z
  du - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Ks z) (u z)) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Kt z) (u z))

/-- Evaluation of the perturbed derivative on a domain tangent vector. -/
theorem perturbedMFDeriv_apply (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (z v : ℝ × ℝ) :
    ω.perturbedMFDeriv Ks Kt u z v = mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v -
      v.1 • ω.hamiltonianVectorField (Ks z) (u z) -
      v.2 • ω.hamiltonianVectorField (Kt z) (u z) :=
  (rfl)

/-- The real-coordinate component is `∂s u - X_(Ks)`. -/
@[simp]
theorem perturbedMFDeriv_apply_stdComplexLineReal (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal - ω.hamiltonianVectorField (Ks z) (u z) := by
  simp [perturbedMFDeriv_apply]

/-- The imaginary-coordinate component is `∂t u - X_(Kt)`. -/
@[simp]
theorem perturbedMFDeriv_apply_stdComplexLineImag (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z) := by
  simp [perturbedMFDeriv_apply]

/-- The perturbed derivative is complex linear exactly when the coordinate Floer equation
`∂s u - X_(Ks) + J (∂t u - X_(Kt)) = 0` holds in the target tangent fiber. -/
theorem isComplexLinearMap_perturbedMFDeriv_iff (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (J : AlmostComplexStructure (TangentSpace I (u z))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal - ω.hamiltonianVectorField (Ks z) (u z) +
        J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (Kt z) (u z)) = 0 := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, perturbedMFDeriv_apply_stdComplexLineReal,
    perturbedMFDeriv_apply_stdComplexLineImag]
  constructor
  · intro h
    rw [h, AlmostComplexStructure.apply_apply, add_neg_cancel]
  · intro h
    rw [add_eq_zero_iff_eq_neg] at h
    rw [h, map_neg, AlmostComplexStructure.apply_apply, neg_neg]

/-- With no `ds` perturbation, the perturbed derivative of `u` at `z` is complex linear for `J`
exactly when the coordinate Floer equation `∂_s u + J (∂_t u - X_{K_t}(u)) = 0` holds at `z`. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_left_iff {ω : SmoothTwoForm I M}
    {Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u z))} :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) Kt u z).toLinearMap ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
        J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (Kt z) (u z)) = 0 := by
  simpa using ω.isComplexLinearMap_perturbedMFDeriv_iff (fun _ _ ↦ 0) Kt u z J

/-- The perturbed derivative at `z` only depends on the values `K_s(z)` and `K_t(z)` of the
perturbation at `z`, not on its derivatives. -/
theorem perturbedMFDeriv_congr_perturbation (ω : SmoothTwoForm I M)
    {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hs : Ks z = Ks' z)
    (ht : Kt z = Kt' z) : ω.perturbedMFDeriv Ks Kt u z = ω.perturbedMFDeriv Ks' Kt' u z :=
  ContinuousLinearMap.ext fun v ↦ by rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, hs, ht]

/-- **The perturbed derivative of a translate.** The perturbed derivative of `w ↦ u (w + v)` for
the translated data `w ↦ K (w + v)` at `z` is the perturbed derivative of `u` for `K` at `z + v`. -/
theorem perturbedMFDeriv_comp_add_right (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (v z : ℝ × ℝ) :
    ω.perturbedMFDeriv (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) (fun w ↦ u (w + v)) z =
      ω.perturbedMFDeriv Ks Kt u (z + v) := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, mfderiv_comp_add_right]
  -- The two sides differ only in how the tangent spaces at `u (z + v)` are written.
  rfl

/-- The symplectic area density of `du - X_K` for a manifold target. -/
def floerEnergyDensity (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ :=
  SmoothBundleForm.eval₂ ω (u z) (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal)
    (ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag)

/-- Floer energy density is the two-form evaluated on the two perturbed coordinate derivatives. -/
theorem floerEnergyDensity_def (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) : ω.floerEnergyDensity Ks Kt u z =
      SmoothBundleForm.eval₂ ω (u z) (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal)
        (ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag) :=
  (rfl)

/-- The Floer energy density at `z` only depends on the values `K_s(z)` and `K_t(z)` of the
perturbation at `z`, not on its derivatives. -/
theorem floerEnergyDensity_congr_perturbation (ω : SmoothTwoForm I M)
    {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hs : Ks z = Ks' z)
    (ht : Kt z = Kt' z) : ω.floerEnergyDensity Ks Kt u z = ω.floerEnergyDensity Ks' Kt' u z := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def, ω.perturbedMFDeriv_congr_perturbation u hs ht]

/-- At a point where the perturbation vanishes, the Floer energy density is the symplectic area
density `ω(∂_s u, ∂_t u)`. -/
theorem floerEnergyDensity_of_eq_zero (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    (u : ℝ × ℝ → M) {z : ℝ × ℝ} (hs : Ks z = fun _ ↦ 0) (ht : Kt z = fun _ ↦ 0) :
    ω.floerEnergyDensity Ks Kt u z =
      SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) := by
  simp [floerEnergyDensity_def, hs, ht, hamiltonianVectorField_const]

/-- For the zero perturbation the Floer energy density is the symplectic area density
`ω(∂_s u, ∂_t u)`. -/
@[simp]
theorem floerEnergyDensity_zero (ω : SmoothTwoForm I M) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z =
      SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) :=
  ω.floerEnergyDensity_of_eq_zero u rfl rfl

/-- The `eval₂` form of `ω` on the derivatives of `u` along the real and imaginary directions of
the standard complex line is `ω` on `du (1, 0)` and `du (0, 1)`. -/
theorem eval₂_mfderiv_stdComplexLine (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M} (z : ℝ × ℝ) :
    (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) =
      ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  rw [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The derivative `∂ₜu` of a map `u` of the plane, that is its differential in the imaginary
direction of the standard complex line, is the velocity of the curve `t ↦ u (s, t)`. -/
theorem _root_.MDifferentiableAt.mfderiv_stdComplexLineImag_eq_curveVelocity {u : ℝ × ℝ → M}
    {s t : ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag =
      Manifold.curveVelocity I (fun t ↦ u (s, t)) t := by
  rw [stdComplexLineImag_eq]
  exact (Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hu).symm

/-- **The area density along a Floer cylinder.** If `u` solves the Floer equation
`∂ₛu + J (∂ₜu - X_K(u)) = 0` at `z`, then its area density there is
`ω(∂ₛu, ∂ₜu) = ω(∂ₜu, J ∂ₜu) + ω(J X_K(u), ∂ₜu)`. -/
theorem eval₂_mfderiv_eq_of_isComplexLinearMap {ω : SmoothTwoForm I M} {Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} {J : AlmostComplexStructure (TangentSpace I (u z))}
    (hu : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) Kt u z).toLinearMap) :
    ω.eval₂ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) =
      ω.eval₂ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)
          (J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)) +
        ω.eval₂ (u z) (J (ω.hamiltonianVectorField (Kt z) (u z)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) := by
  have h := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 hu
  rw [map_sub, ← eq_neg_iff_add_eq_zero, neg_sub] at h
  rw [h, SmoothBundleForm.eval₂_swap ω (u z) _ (J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag))]
  simp only [← flat_apply, map_sub, sub_apply]
  ring

/-- Translating a map and its perturbation data by `v` translates the Floer energy density by
`v`. -/
theorem floerEnergyDensity_comp_add_right (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (v z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) (fun w ↦ u (w + v)) z =
      ω.floerEnergyDensity Ks Kt u (z + v) := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def, perturbedMFDeriv_comp_add_right]

/-- For the cylindrical perturbation `K = H_t dt`, the energy density of the translate
`(s, t) ↦ u(s + c, t)` at `z` is the energy density of `u` at `z + (c, 0)`. -/
theorem floerEnergyDensity_cylindrical_comp_add_right (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (u : ℝ × ℝ → M) (c : ℝ) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (z + (c, 0)) := by
  simpa using ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) u (c, 0) z

section Continuity

open Filter Set Topology

/-- **Convergence of perturbed derivatives.** Let the derivatives of maps `u i` at points
`z i → z₀` converge in the tangent bundle, `du_i(z i) e → L e` over `x₀`, and let the Hamiltonian
vector fields of `K` be continuous at `(z₀, x₀)` as maps into the tangent bundle. Then the perturbed
derivatives `(du_i - X_K)(z i) e` converge in the tangent bundle to
`L e - e.1 • X_{K_s}(z₀, x₀) - e.2 • X_{K_t}(z₀, x₀)`. -/
theorem tendsto_perturbedMFDeriv (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ} {ι : Type*}
    {l : Filter ι} {u : ι → ℝ × ℝ → M} {z : ι → ℝ × ℝ} {z₀ : ℝ × ℝ} {x₀ : M}
    {L : ℝ × ℝ →L[ℝ] TangentSpace I x₀} (hz : Tendsto z l (𝓝 z₀))
    (hL : ∀ e, Tendsto (fun i ↦ (⟨u i (z i), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) (z i) e⟩ :
      TangentBundle I M)) l (𝓝 ⟨x₀, L e⟩))
    (hXs : ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M)) (z₀, x₀))
    (hXt : ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M)) (z₀, x₀))
    (e : ℝ × ℝ) :
    Tendsto (fun i ↦ (⟨u i (z i), ω.perturbedMFDeriv Ks Kt (u i) (z i) e⟩ :
      TangentBundle I M)) l (𝓝 ⟨x₀, L e - e.1 • ω.hamiltonianVectorField (Ks z₀) x₀ -
        e.2 • ω.hamiltonianVectorField (Kt z₀) x₀⟩) := by
  -- Convergence in the tangent bundle is convergence of the coordinates at `x₀`, which are linear
  -- in the vectors.
  set T := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  obtain ⟨hx, hD⟩ := (T.tendsto_mk_nhds_mk_iff ℝ hx₀).1 (hL e)
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (z₀, x₀)) :=
    ((T.tendsto_mk_nhds_mk_iff ℝ hx₀).1 (hK.tendsto.comp (hz.prodMk_nhds hx))).2
  refine (T.tendsto_mk_nhds_mk_iff ℝ hx₀).2 ⟨hx, ?_⟩
  simp only [perturbedMFDeriv_apply, map_sub, map_smul]
  exact (hD.sub ((hX hXs).const_smul e.1)).sub ((hX hXt).const_smul e.2)

/-- **Convergence of Floer energy densities.** If the derivatives of `u i` at `z i → z₀` converge
in the tangent bundle to that of `v` at `z₀`, and the Hamiltonian vector fields of `K` are
continuous at `(z₀, v z₀)` into the tangent bundle, the energy densities converge to that of `v`. -/
theorem tendsto_floerEnergyDensity (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ} {ι : Type*}
    {l : Filter ι} {u : ι → ℝ × ℝ → M} {z : ι → ℝ × ℝ} {z₀ : ℝ × ℝ} {v : ℝ × ℝ → M}
    (hz : Tendsto z l (𝓝 z₀))
    (hdu : ∀ e, Tendsto (fun i ↦ (⟨u i (z i), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) (z i) e⟩ :
      TangentBundle I M)) l (𝓝 ⟨v z₀, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z₀ e⟩))
    (hXs : ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M)) (z₀, v z₀))
    (hXt : ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M)) (z₀, v z₀)) :
    Tendsto (fun i ↦ ω.floerEnergyDensity Ks Kt (u i) (z i)) l
      (𝓝 (ω.floerEnergyDensity Ks Kt v z₀)) := by
  have hP (e : ℝ × ℝ) := ω.tendsto_perturbedMFDeriv hz hdu hXs hXt e
  simp only [floerEnergyDensity_def, SmoothBundleForm.eval₂_apply]
  refine (ω.isSmoothForm.of_le (by simp)).tendsto_apply
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp (hdu 0))
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  -- `convert` matches the limits in `hP` up to the tangent-space instances of the unfolded form.
  · convert hP stdComplexLineReal using 3 <;> exact perturbedMFDeriv_apply ..
  · convert hP stdComplexLineImag using 3 <;> exact perturbedMFDeriv_apply ..

/-- **Continuity of the Floer energy density, for a manifold target.** If `u` is `C¹` on an open
set `U` of the domain and the Hamiltonian vector fields of the perturbation `K = K_s ds + K_t dt`
are continuous on `U × M` as maps into the tangent bundle, then the Floer energy density of `u` is
continuous on `U`. The vector-space case is `SymplecticForm.continuousOn_floerEnergyDensity`. -/
theorem continuousOn_floerEnergyDensity (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hXs : ContinuousOn (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M)) (U ×ˢ univ))
    (hXt : ContinuousOn (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M)) (U ×ˢ univ)) :
    ContinuousOn (ω.floerEnergyDensity Ks Kt u) U := by
  intro z hz
  have hUM := (hU.prod isOpen_univ).mem_nhds (mk_mem_prod hz (mem_univ (u z)))
  have hD (e : ℝ × ℝ) : Tendsto (fun z' ↦ (⟨u z', mfderiv 𝓘(ℝ, ℝ × ℝ) I u z' e⟩ :
      TangentBundle I M)) (𝓝 z) (𝓝 ⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z e⟩) :=
    (((hu.contMDiffAt (hU.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.continuousAt.comp
        (continuous_id.prodMk continuous_const).continuousAt)).tendsto
  exact (ω.tendsto_floerEnergyDensity (u := fun _ ↦ u) tendsto_id hD (hXs.continuousAt hUM)
    (hXt.continuousAt hUM)).mono_left nhdsWithin_le_nhds

end Continuity

section Pointwise

variable {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {z : ℝ × ℝ}

/-- The pointwise energy identity for a manifold target: symplectic area plus the exterior
derivative of `K(u)`, minus Hamiltonian curvature. -/
theorem IsNondegenerate.floerEnergyDensity_eq [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hKs : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (uncurry Ks) (z, u z))
    (hKt : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (uncurry Kt) (z, u z)) :
    ω.floerEnergyDensity Ks Kt u z =
      SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) +
      (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) -
      ω.hamiltonianCurvature Ks Kt z (u z) := by
  rw [floerEnergyDensity_def, hamiltonianCurvature_def, poissonBracket_def,
    perturbedMFDeriv_apply_stdComplexLineReal, perturbedMFDeriv_apply_stdComplexLineImag,
    fderiv_comp_graph_apply_of_mdifferentiableAt hu hKt,
    fderiv_comp_graph_apply_of_mdifferentiableAt hu hKs]
  -- The Hamiltonian contractions are precisely the target terms of the chain rule.
  have hs := hω.eval₂_hamiltonianVectorField (Ks z) (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)
  have ht : SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (ω.hamiltonianVectorField (Kt z) (u z)) =
        -mvfderiv I (Kt z) (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal) := by
    rw [SmoothBundleForm.eval₂_swap, hω.eval₂_hamiltonianVectorField]
  simp only [← SmoothForm.bilinFormAt_apply, map_sub, LinearMap.sub_apply] at hs ht ⊢
  rw [hs, ht]
  ring

/-- On a solution the density is half the standard quadratic energy density of the perturbed
derivative. The almost complex structure here is a structure on a single tangent fiber. -/
theorem floerEnergyDensity_eq_stdComplexLineEnergyDensity_div_two
    {J : AlmostComplexStructure (TangentSpace I (u z))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) (hω : ω.IsNondegenerate) :
    ω.floerEnergyDensity Ks Kt u z =
      (hω.symplecticFormAt (u z)).stdComplexLineEnergyDensity J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap / 2 := by
  rw [h.stdComplexLineEnergyDensity_eq_two_mul_symplecticForm]
  simp only [floerEnergyDensity_def, IsNondegenerate.symplecticFormAt_apply,
    ContinuousLinearMap.coe_coe]
  ring

/-- A Floer solution has nonnegative energy density for a tamed structure on the target fiber. -/
theorem floerEnergyDensity_nonneg {J : AlmostComplexStructure (TangentSpace I (u z))}
    (hω : ω.IsNondegenerate) (hJ : (hω.symplecticFormAt (u z)).Tames J)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z := by
  simpa only [floerEnergyDensity_def, IsNondegenerate.symplecticFormAt_apply,
    ContinuousLinearMap.coe_coe] using
      h.symplecticForm_apply_stdComplexLineReal_stdComplexLineImag_nonneg hJ

/-- The energy over a measurable set `U` of a solution of the Floer equation on `U` is nonnegative,
for almost complex structures tamed by `ω`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_nonneg (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : MeasurableSet U) (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    0 ≤ ∫ z in U, ω.floerEnergyDensity Ks Kt u z :=
  MeasureTheory.setIntegral_nonneg hU fun z hz ↦
    floerEnergyDensity_nonneg hω (hJt z hz _) (hfl z hz)

/-- **The energy density of a Floer solution is `ω(a, J a)`.** If `u` solves the Floer equation
`(du - X_K)^{0,1} = 0` at `z` for a structure `J` on `T_(u z) M`, then the Floer energy density
of `u` at `z` is `ω(a, J a)` for `a = ∂ₛu - X_{K_s}`, since `∂ₜu - X_{K_t} = J a`. -/
theorem IsNondegenerate.floerEnergyDensity_eq_symplecticFormAt (hω : ω.IsNondegenerate)
    {J : AlmostComplexStructure (TangentSpace I (u z))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ω.floerEnergyDensity Ks Kt u z = hω.symplecticFormAt (u z)
      (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal)
      (J (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal)) := by
  have him : ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag =
      J (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal) := by
    simpa only [ContinuousLinearMap.coe_coe] using h.apply_stdComplexLineImag
  rw [floerEnergyDensity_def, him, IsNondegenerate.symplecticFormAt_apply]

/-- For a solution of the Floer equation `∂_s u + J η = 0` with `η = ∂_t u - X_{K_t}(u)`, for a
perturbation `K = K_t dt` without `ds` component, the energy density at `z` is `ω(η, J η)`. -/
theorem IsNondegenerate.floerEnergyDensity_zero_left_eq_symplecticFormAt
    (hω : ω.IsNondegenerate) {J : AlmostComplexStructure (TangentSpace I (u z))}
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Kt z) (u z)) = 0) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z =
      hω.symplecticFormAt (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z))
        (J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (Kt z) (u z))) := by
  set η := mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)
  have hs : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = -J η :=
    eq_neg_of_add_eq_zero_left hfloer
  have hρ : ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z =
      hω.symplecticFormAt (u z) (-J η) η := by
    rw [floerEnergyDensity_def, perturbedMFDeriv_apply_stdComplexLineImag,
      perturbedMFDeriv_apply_stdComplexLineReal, hs, hamiltonianVectorField_const, Pi.zero_apply,
      sub_zero, IsNondegenerate.symplecticFormAt_apply]
  rw [hρ, ← (hω.symplecticFormAt (u z)).neg_eq (J η)]
  simp

/-- For a solution of the Floer equation `∂_s u + J (∂_t u - X_{K_t}(u)) = 0` at `(s, t)`, for a
perturbation `K = K_t dt` without `ds` component, the energy density at `(s, t)` is the energy form
`ω(v, J v)` of the velocity `v = ∂_s u` of the curve `u(·, t)`. -/
theorem IsNondegenerate.symplecticFormAt_curveVelocity_eq_floerEnergyDensity
    (hω : ω.IsNondegenerate) {s t : ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, t))
    {J : AlmostComplexStructure (TangentSpace I (u (s, t)))}
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag -
        ω.hamiltonianVectorField (Kt (s, t)) (u (s, t))) = 0) :
    hω.symplecticFormAt (u (s, t)) (Manifold.curveVelocity I (fun s ↦ u (s, t)) s)
        (J (Manifold.curveVelocity I (fun s ↦ u (s, t)) s)) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u (s, t) := by
  have hv := Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) hu
  rw [← stdComplexLineReal_eq] at hv
  have h := hω.floerEnergyDensity_eq_symplecticFormAt
    (isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2 hfloer)
  rw [hv]
  simpa [perturbedMFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const] using h.symm

/-- A solution of the Floer equation `∂_s u + J (∂_t u - X_{K_t}(u)) = 0` for a perturbation
`K = K_t dt` without `ds` component has nonnegative energy density at `z` when `J` is tamed by `ω`
at `u z`. -/
theorem IsNondegenerate.floerEnergyDensity_zero_left_nonneg (hω : ω.IsNondegenerate)
    {J : AlmostComplexStructure (TangentSpace I (u z))} (hJ : (hω.symplecticFormAt (u z)).Tames J)
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Kt z) (u z)) = 0) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z :=
  floerEnergyDensity_nonneg hω hJ <|
    (ω.isComplexLinearMap_perturbedMFDeriv_iff _ _ u z J).2 (by simpa using hfloer)

/-- For a `C¹` map `u` and a `C¹` family of Hamiltonians `K_t`, the curvature `∂_s K_t` of the
perturbation `K = K_t dt`, evaluated along `u`, is continuous. -/
theorem continuous_hamiltonianCurvature_zero_left_comp
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Continuous fun z ↦ ω.hamiltonianCurvature (fun _ _ ↦ 0) Kt z (u z) := by
  simp only [hamiltonianCurvature_zero_left]
  -- The derivative of `w ↦ K_t(w, u z)` at `w = z` depends continuously on `z`.
  have h : ContDiff ℝ 1 (uncurry fun z w ↦ Kt w (u z)) := contMDiff_iff_contDiff.mp <|
    hKt.comp (contDiff_snd.contMDiff.prodMk (hu.comp contDiff_fst.contMDiff))
  exact (h.fderiv (n := 0) contDiff_id (by norm_num)).continuous.clm_apply continuous_const

/-- For a `C¹` map `u` and a `C¹` family of Hamiltonians `K_t`, the Floer energy density of the
perturbation `K = K_t dt` is continuous. -/
theorem IsNondegenerate.continuous_floerEnergyDensity_zero_left [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u) := by
  -- The three terms of the pointwise energy identity are continuous.
  have hK : ContDiff ℝ 1 fun w ↦ Kt w (u w) :=
    contMDiff_iff_contDiff.mp (hKt.comp (contMDiff_id.prodMk hu))
  have hdK : Continuous fun z ↦ fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine (((continuous_eval₂_mfderiv ω hu).add hdK).sub
    (continuous_hamiltonianCurvature_zero_left_comp (ω := ω) hKt hu)).congr fun z ↦ ?_
  rw [hω.floerEnergyDensity_eq ((hu z).mdifferentiableAt one_ne_zero)
    (contMDiffAt_const.mdifferentiableAt one_ne_zero) ((hKt _).mdifferentiableAt one_ne_zero)]
  simp

end Pointwise

/-! ### Local formulas for the curvature -/

section Curvature

open Filter Topology

/-- The curvature only depends on the germs of the perturbation data at the domain point. -/
theorem hamiltonianCurvature_congr_of_eventuallyEq (ω : SmoothTwoForm I M)
    {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ} {z : ℝ × ℝ} (hs : Ks =ᶠ[𝓝 z] Ks') (ht : Kt =ᶠ[𝓝 z] Kt') :
    ω.hamiltonianCurvature Ks Kt z = ω.hamiltonianCurvature Ks' Kt' z := by
  funext x
  have hs' : (fun w ↦ Ks w x) =ᶠ[𝓝 z] fun w ↦ Ks' w x := hs.mono fun _ hw ↦ congrFun hw x
  have ht' : (fun w ↦ Kt w x) =ᶠ[𝓝 z] fun w ↦ Kt' w x := ht.mono fun _ hw ↦ congrFun hw x
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def, hs'.fderiv_eq, ht'.fderiv_eq,
    hs.eq_of_nhds, ht.eq_of_nhds]

/-- Translating the perturbation data by `v` translates the curvature by `v`. -/
theorem hamiltonianCurvature_comp_add_right (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (v z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) z x =
      ω.hamiltonianCurvature Ks Kt (z + v) x := by
  simp only [hamiltonianCurvature_def]
  rw [fderiv_comp_add_right (f := fun w ↦ Kt w x), fderiv_comp_add_right (f := fun w ↦ Ks w x)]

/-- If both components of a Hamiltonian one-form vanish near a domain point, its curvature
vanishes there. No differentiability assumption is needed. -/
theorem hamiltonianCurvature_eq_zero_of_eventuallyEq_zero (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {z : ℝ × ℝ} (hs : Ks =ᶠ[𝓝 z] 0) (ht : Kt =ᶠ[𝓝 z] 0) (x : M) :
    ω.hamiltonianCurvature Ks Kt z x = 0 := by
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht]
  simp [hamiltonianCurvature_def]

/-- If both components of a Hamiltonian one-form vanish off a closed domain set, its curvature
also vanishes off that set. No differentiability assumption is needed. -/
theorem hamiltonianCurvature_eq_zero_of_notMem (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} (hD : IsClosed D)
    (hs : ∀ z ∉ D, Ks z = 0) (ht : ∀ z ∉ D, Kt z = 0)
    {z : ℝ × ℝ} (hz : z ∉ D) (x : M) : ω.hamiltonianCurvature Ks Kt z x = 0 := by
  have h : ∀ᶠ w in 𝓝 z, w ∉ D := hD.isOpen_compl.mem_nhds hz
  exact ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero
    (h.mono fun w hw ↦ hs w hw) (h.mono fun w hw ↦ ht w hw) x

/-- Adding a perturbation supported in a closed set inside an open region where the original
one-form vanishes adds their curvatures exactly: there are no mixed Poisson-bracket terms. -/
theorem hamiltonianCurvature_add_of_eq_zero_on (ω : SmoothTwoForm I M)
    {Ks Kt δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}
    (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hδs : ∀ z ∉ D, δs z = 0) (hδt : ∀ z ∉ D, δt z = 0) (z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature (fun w y ↦ Ks w y + δs w y) (fun w y ↦ Kt w y + δt w y) z x =
      ω.hamiltonianCurvature Ks Kt z x + ω.hamiltonianCurvature δs δt z x := by
  by_cases hz : z ∈ D
  · have hs : Ks =ᶠ[𝓝 z] 0 := eventually_of_mem (hU.mem_nhds (hDU hz)) hKs
    have ht : Kt =ᶠ[𝓝 z] 0 := eventually_of_mem (hU.mem_nhds (hDU hz)) hKt
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq
      (Ks' := δs) (Kt' := δt)
      (hs.mono fun w hw ↦ by simp [hw]) (ht.mono fun w hw ↦ by simp [hw]),
      ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero hs ht x, zero_add]
  · have hs : δs =ᶠ[𝓝 z] 0 := eventually_of_mem (hD.isOpen_compl.mem_nhds hz) hδs
    have ht : δt =ᶠ[𝓝 z] 0 := eventually_of_mem (hD.isOpen_compl.mem_nhds hz) hδt
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq
      (Ks' := Ks) (Kt' := Kt)
      (hs.mono fun w hw ↦ by simp [hw]) (ht.mono fun w hw ↦ by simp [hw]),
      ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero hs ht x, add_zero]

/-- The zero perturbation has zero curvature. -/
@[simp]
theorem hamiltonianCurvature_zero (ω : SmoothTwoForm I M) (z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (fun _ _ ↦ 0) z x = 0 := by
  simp [hamiltonianCurvature_def]

/-- A continuation perturbation `K = β(s) H_t dt` has curvature `β'(s) H_t`. -/
theorem hamiltonianCurvature_continuation (ω : SmoothTwoForm I M) {β : ℝ → ℝ} {H : ℝ → M → ℝ}
    {z : ℝ × ℝ} {x : M} (hβ : DifferentiableAt ℝ β z.1)
    (hH : DifferentiableAt ℝ (fun t ↦ H t x) z.2) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (fun w y ↦ β w.1 * H w.2 y) z x =
      deriv β z.1 * H z.2 x := by
  simp only [hamiltonianCurvature_def, poissonBracket_const_left, fderiv_const_apply,
    zero_apply, sub_zero]
  exact fderiv_mul_apply_stdComplexLineReal (h := fun t ↦ H t x) hβ hH

/-- A datum `K = K_s ds + K_t dt` which near `z` is the continuation datum `β(s) H(t) dt` has
curvature `β'(s) H(t)` at `z`. -/
theorem hamiltonianCurvature_eq_deriv_mul_of_eventuallyEq (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {β : ℝ → ℝ} {H : ℝ → M → ℝ} {z : ℝ × ℝ} {x : M}
    (hs : Ks =ᶠ[𝓝 z] 0) (ht : Kt =ᶠ[𝓝 z] fun w y ↦ β w.1 * H w.2 y)
    (hβ : DifferentiableAt ℝ β z.1) (hH : DifferentiableAt ℝ (fun t ↦ H t x) z.2) :
    ω.hamiltonianCurvature Ks Kt z x = deriv β z.1 * H z.2 x := by
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht]
  exact ω.hamiltonianCurvature_continuation hβ hH

/-- A datum `K = K_s ds + K_t dt` with `K_s = 0` and `K_t` independent of `s` near the line
`s = c` has zero curvature along that line. -/
theorem hamiltonianCurvature_eq_zero_of_cylindrical (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {c : ℝ} (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (t : ℝ) (x : M) :
    ω.hamiltonianCurvature Ks Kt (c, t) x = 0 := by
  have hfst : Tendsto Prod.fst (𝓝 ((c, t) : ℝ × ℝ)) (𝓝 c) := continuous_fst.tendsto (c, t)
  have hs : Ks =ᶠ[𝓝 (c, t)] fun _ _ ↦ 0 := by
    filter_upwards [hfst.eventually hKs] with w hw
    funext x
    simpa using congrFun (hw w.2) x
  have ht : Kt =ᶠ[𝓝 (c, t)] fun w ↦ Kt (c, w.2) := by
    filter_upwards [hfst.eventually hKt] with w hw
    simpa using hw w.2
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht]
  exact ω.hamiltonianCurvature_cylindrical (fun t ↦ Kt (c, t)) (c, t) x

end Curvature

section TargetIndependent

/-! ### Target-independent perturbations

Adding to `K` a one-form `k = k_s ds + k_t dt` whose components are functions of the domain point
alone changes no Hamiltonian vector field. The perturbed derivative, and with it the Floer equation
and the energy density, are unchanged, while the curvature changes by the exterior derivative
`∂_s k_t - ∂_t k_s` of `k`. Normalizing the Hamiltonians on the ends by functions of time is the
main example. These are the manifold-target versions of the identities of
`TauCeti.Geometry.Symplectic.Floer.Energy`. -/

/-- The curvature of a target-independent perturbation `k = k_s ds + k_t dt` is the exterior
derivative `∂_s k_t - ∂_t k_s`; the Poisson bracket term vanishes. -/
@[simp]
theorem hamiltonianCurvature_const (ω : SmoothTwoForm I M) (ks kt : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (x : M) : ω.hamiltonianCurvature (fun w _ ↦ ks w) (fun w _ ↦ kt w) z x =
      fderiv ℝ kt z stdComplexLineReal - fderiv ℝ ks z stdComplexLineImag := by
  simp [hamiltonianCurvature_def]

/-- Adding a target-independent one-form to the perturbation adds its exterior derivative to the
curvature: `R_{K + k} = R_K + ∂_s k_t - ∂_t k_s`, at a point where the components are
differentiable in the domain. -/
theorem hamiltonianCurvature_add_const (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    {ks kt : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {x : M} (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z)
    (hKt : DifferentiableAt ℝ (fun w ↦ Kt w x) z) (hks : DifferentiableAt ℝ ks z)
    (hkt : DifferentiableAt ℝ kt z) :
    ω.hamiltonianCurvature (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) z x =
      ω.hamiltonianCurvature Ks Kt z x +
        ω.hamiltonianCurvature (fun w _ ↦ ks w) (fun w _ ↦ kt w) z x := by
  rw [hamiltonianCurvature_const, hamiltonianCurvature_def, hamiltonianCurvature_def,
    fderiv_fun_add hKt hkt, fderiv_fun_add hKs hks]
  simp only [add_apply, poissonBracket_add_const_left,
    poissonBracket_add_const_right]
  ring

/-- Adding a target-independent one-form to the perturbation does not change the perturbed
derivative, so a map solves the Floer equation for `K + k` exactly when it solves it for `K`. -/
@[simp]
theorem perturbedMFDeriv_add_const (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (ks kt : ℝ × ℝ → ℝ) (u : ℝ × ℝ → M) :
    ω.perturbedMFDeriv (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) u =
      ω.perturbedMFDeriv Ks Kt u := by
  funext z
  simp only [perturbedMFDeriv, hamiltonianVectorField_add_const]

/-- Adding a target-independent one-form to the perturbation does not change the Floer energy
density. -/
@[simp]
theorem floerEnergyDensity_add_const (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (ks kt : ℝ × ℝ → ℝ) (u : ℝ × ℝ → M) :
    ω.floerEnergyDensity (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) u =
      ω.floerEnergyDensity Ks Kt u := by
  funext z
  rw [floerEnergyDensity_def, floerEnergyDensity_def, perturbedMFDeriv_add_const]

end TargetIndependent

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A constant smooth two-form has the same Hamiltonian curvature as the vector-space form. -/
@[simp]
theorem hamiltonianCurvature_constSmooth (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (x : V) :
    ω.constSmooth.hamiltonianCurvature Ks Kt z x = ω.hamiltonianCurvature Ks Kt z x := by
  rw [SmoothTwoForm.hamiltonianCurvature_def, hamiltonianCurvature_def,
    poissonBracket_constSmooth]

/-- Under the canonical target tangent identification the intrinsic perturbed derivative
for a constant form is the vector-space perturbed derivative. -/
theorem fromTangentSpace_perturbedMFDeriv_constSmooth_apply (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z v : ℝ × ℝ) :
    NormedSpace.fromTangentSpace (u z) (ω.constSmooth.perturbedMFDeriv Ks Kt u z v) =
      ω.perturbedFDeriv Ks Kt u z v := by
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u z
        ((NormedSpace.fromTangentSpace z).symm v) =
      (NormedSpace.fromTangentSpace (u z)).symm (fderiv ℝ u z v) := by
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hd' := congrArg (NormedSpace.fromTangentSpace (u z)) hd
  rw [ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply] at hd'
  rw [SmoothTwoForm.perturbedMFDeriv_apply, map_sub, map_sub, map_smul, map_smul,
    perturbedFDeriv_apply, hd']
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
    hamiltonianVectorField_constSmooth, hamiltonianVectorField_constSmooth]

/-- For a constant form, `perturbedMFDeriv` is `perturbedFDeriv` (`fromTangentSpace` is `id`). -/
theorem toLinearMap_perturbedMFDeriv_constSmooth (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : (ω.constSmooth.perturbedMFDeriv Ks Kt u z).toLinearMap =
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) :=
  LinearMap.ext (ω.fromTangentSpace_perturbedMFDeriv_constSmooth_apply Ks Kt u z)

/-- The intrinsic energy density for a constant form agrees with the vector-space density. -/
@[simp]
theorem floerEnergyDensity_constSmooth (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.constSmooth.floerEnergyDensity Ks Kt u z = ω.floerEnergyDensity Ks Kt u z := by
  rw [SmoothTwoForm.floerEnergyDensity_def, floerEnergyDensity_def,
    fromTangentSpace_constSmooth_apply, fromTangentSpace_perturbedMFDeriv_constSmooth_apply,
    fromTangentSpace_perturbedMFDeriv_constSmooth_apply]

/-- For a constant form, the intrinsic symplectic area density of a map of the plane is the
vector-space area density `ω(∂_s u, ∂_t u)`. -/
theorem eval₂_constSmooth_mfderiv_stdComplexLine (ω : SymplecticForm V) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    SmoothBundleForm.eval₂ ω.constSmooth (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u z stdComplexLineImag) =
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) := by
  rw [← SmoothTwoForm.floerEnergyDensity_zero, floerEnergyDensity_constSmooth,
    floerEnergyDensity_zero]

open Filter Topology in
/-- A datum `K = K_s ds + K_t dt` on a symplectic vector space with `K_s = 0` and `K_t` independent
of `s` near the line `s = c` has zero curvature along that line. This is the constant-form case of
`TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_cylindrical`. -/
theorem hamiltonianCurvature_eq_zero_of_cylindrical (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {c : ℝ} (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (t : ℝ) (x : V) :
    ω.hamiltonianCurvature Ks Kt (c, t) x = 0 := by
  simpa only [hamiltonianCurvature_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_eq_zero_of_cylindrical hKs hKt t x

end TauCeti.SymplecticForm
