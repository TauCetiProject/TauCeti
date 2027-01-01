/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Geometry.Symplectic.Hamiltonian.Transport
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Curvature of Hamiltonian perturbations and the Floer energy identity

Inhomogeneous Floer equations on a Riemann surface with coordinates `z = (s, t)` are perturbed by
a Hamiltonian-valued one-form `K = K_s ds + K_t dt`, given here by two families of Hamiltonians
`Ks Kt : ℝ × ℝ → V → ℝ` on a symplectic vector space `(V, ω)`. Writing `X_F` for the Hamiltonian
vector field (`ω(X_F, ·) = dF`) and `{F, G} = ω(X_F, X_G)` for the Poisson bracket, we define:

* the *curvature* `R_K = ∂_s K_t - ∂_t K_s - {K_s, K_t}`, a function of `(z, x)`;
* the *perturbed derivative* `du - X_K = du - ds ⊗ X_{K_s}(u) - dt ⊗ X_{K_t}(u)` of a map
  `u : ℝ × ℝ → V`;
* the *Floer energy density* `ω(∂_s u - X_{K_s}(u), ∂_t u - X_{K_t}(u))`.

The Floer equation `(du - X_K)^{0,1} = 0` says that the perturbed derivative is complex linear for
the standard complex structure on `ℝ × ℝ`, or in coordinates
`∂_s u - X_{K_s}(u) + J (∂_t u - X_{K_t}(u)) = 0`. Since the energy density is by definition
the symplectic area density of the perturbed derivative, for solutions it is nonnegative under
tameness (`SymplecticForm.floerEnergyDensity_nonneg`) and is half the metric energy density
`|du - X_K|²`, by `IsComplexLinearMap.stdComplexLineEnergyDensity_eq_two_mul_symplecticForm`.
For a merely tame `J` the form `ω(·, J ·)` is not a metric, so the energy is compared with the norm
instead: if `c ‖v‖² ≤ ω(v, J v)` and `‖J v‖ ≤ M ‖v‖`, the energy density of a solution bounds
`c (‖∂_s u - X_{K_s}‖² + ‖∂_t u - X_{K_t}‖²)` up to the factor `1 + M²`, pointwise and after
integration. Such constants exist uniformly over a compact set of tamed structures
(`IsCompact.exists_pos_forall_mul_norm_sq_le`), so on a compact window of tamed structures the
energy bounds the `L²` norm of the perturbed derivative.

The main result is the energy identity: pointwise,
`ω(∂_s u - X_{K_s}, ∂_t u - X_{K_t}) = ω(∂_s u, ∂_t u) + d(K(u)) - R_K(u)`,
where `d(K(u)) = ∂_s (K_t(u)) - ∂_t (K_s(u))` is the exterior derivative of the pulled-back
one-form `K(u) = K_s(u) ds + K_t(u) dt`. Integrated over a rectangle using Stokes' formula,
the energy is the symplectic area plus the boundary integral of `K(u)` minus the integral of the
curvature. Curvature bounds therefore turn into energy bounds. For a cylindrical perturbation
`K = H_t dt`, the curvature vanishes; for the perturbation `K = H_{(s, t)} dt` of a homotopy of
Hamiltonians, it is `∂_s H_{(s, t)}`, and in particular for a continuation perturbation
`K = β(s) H_t dt` it is `β'(s) H_t`.

## Main definitions

* `TauCeti.SymplecticForm.hamiltonianCurvature`: the curvature `R_K`.
* `TauCeti.SymplecticForm.hamiltonianOneForm`: the vector-valued one-form
  `X_K = ds ⊗ X_{K_s} + dt ⊗ X_{K_t}`.
* `TauCeti.SymplecticForm.perturbedFDeriv`: the perturbed derivative `du - X_K`.
* `TauCeti.SymplecticForm.floerEnergyDensity`: the Floer energy density.

## Main results

* `SymplecticForm.floerEnergyDensity_eq`: the pointwise energy identity.
* `SymplecticForm.floerEnergyDensity_nonneg`: the energy density of a solution is nonnegative,
  so its energy is monotone in the domain
  (`SymplecticForm.setIntegral_floerEnergyDensity_mono_set`).
* `SymplecticForm.floerEnergyDensity_eq_zero_iff`: under tameness, the energy density of a
  solution vanishes exactly where the perturbed derivative does.
* `SymplecticForm.perturbedFDeriv_eq_zero_of_setLIntegral_eq_zero`: a solution of zero energy over
  an open set has vanishing perturbed derivative there.
* `SymplecticForm.mul_norm_sq_add_norm_sq_perturbedFDeriv_le_mul_floerEnergyDensity` and
  `SymplecticForm.setLIntegral_norm_sq_add_norm_sq_perturbedFDeriv_le`: the energy controls the
  perturbed derivative, pointwise and in `L²`.
* `SymplecticForm.norm_fderiv_stdComplexLineReal_sq_le`: the energy density and the Hamiltonian
  vector field control `‖∂_s u‖²`.
* `SymplecticForm.integral_floerEnergyDensity`: the energy identity on a rectangle.
* `SymplecticForm.exists_mem_Icc_mul_setIntegral_floerEnergyDensity_le`: some slice of a
  rectangle has at most the average energy.
* `SymplecticForm.floerEnergyDensity_add_hamiltonianCurvature_eq`: for a `C²` map, the energy
  density plus the curvature is the exterior derivative of the one-form `K(u) + λ(u)`, where
  `λₓ(v) = ½ ω(x, v)` is the primitive of `ω`; this globalizes the energy identity to domains
  that are not rectangles.
* `SymplecticForm.isComplexLinearMap_perturbedFDeriv_iff`: the coordinate form of the Floer
  equation.
* `SymplecticForm.IsSymplectomorphism.perturbedFDeriv_comp`,
  `SymplecticForm.IsSymplectomorphism.isComplexLinearMap_perturbedFDeriv_comp_iff`: a continuous
  linear symplectomorphism `e` carries the perturbed derivative of `u` for `K` to that of `e ∘ u`
  for `K ∘ e⁻¹`, and so carries solutions of the Floer equation for `J` to solutions for the
  transported complex structure.
* `SymplecticForm.hamiltonianCurvature_zero_left`,
  `SymplecticForm.hamiltonianCurvature_cylindrical`,
  `SymplecticForm.hamiltonianCurvature_homotopy`,
  `SymplecticForm.hamiltonianCurvature_continuation`: the curvature of perturbations without `ds`
  component. Its local form along a line near which the perturbation is cylindrical is
  `SymplecticForm.hamiltonianCurvature_eq_zero_of_cylindrical`, the constant-form case of the
  manifold statement in `TauCeti.Geometry.Symplectic.Floer.Manifold`.
* `SymplecticForm.hamiltonianCurvature_autonomous`,
  `SymplecticForm.floerEnergyDensity_fun_const`,
  `SymplecticForm.floerEnergyDensity_fun_const_add_hamiltonianCurvature`: for a perturbation
  `F ds + G dt` that does not depend on the domain point (as opposed to the target-independent
  case `SymplecticForm.hamiltonianCurvature_const`), the curvature is `-{F, G}`; a constant map
  has energy density `{K_s, K_t}`, so at constant maps the energy identity holds with no
  regularity assumption.
* `SymplecticForm.perturbedFDeriv_add_const`, `SymplecticForm.floerEnergyDensity_add_const`,
  `SymplecticForm.hamiltonianCurvature_add_const`: adding a target-independent one-form
  `k = k_s ds + k_t dt` to `K` changes neither the perturbed derivative nor the energy density,
  and adds `∂_s k_t - ∂_t k_s` to the curvature (`SymplecticForm.hamiltonianCurvature_const`).
* `SymplecticForm.hamiltonianCurvature_congr_of_eventuallyEq`,
  `SymplecticForm.hamiltonianCurvature_comp_add_right`: the curvature is local in the domain and
  commutes with domain translations (so data that agree on an open set have the same integrated
  curvature over it, `SymplecticForm.setLIntegral_enorm_hamiltonianCurvature_congr_of_isOpen`),
  and likewise for the perturbed derivative
  (`SymplecticForm.perturbedFDeriv_congr_of_eventuallyEq`,
  `SymplecticForm.perturbedFDeriv_comp_add_right`, so a translate in `s` of a Floer cylinder is
  again one, `SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_add_right`) and the energy
  density
  (`SymplecticForm.floerEnergyDensity_congr_of_eventuallyEq`,
  `SymplecticForm.floerEnergyDensity_comp_add_right`,
  `SymplecticForm.floerEnergyDensity_cylindrical_comp_add_right`), so that data and maps invariant
  under a translation have invariant energy density
  (`SymplecticForm.periodic_floerEnergyDensity`).
* `SymplecticForm.continuousOn_hamiltonianCurvature_family`: the curvature of a family of data
  which is `C¹` over an open set of pairs `(p, z)` of a parameter and a domain point is continuous
  in `(p, z, x)`; `SymplecticForm.continuousOn_hamiltonianCurvature_comp` is the continuity of the
  curvature of one datum along a map.
* `SymplecticForm.continuousAt_apply_sub_stdComplexLine`: the energy-density pairing
  `ω((L - X) e₁, (L - X) e₂)` is continuous in `L` and `X`.
* `SymplecticForm.tendsto_floerEnergyDensity`,
  `SymplecticForm.setLIntegral_floerEnergyDensity_le_liminf`: the energy density depends
  continuously on the derivative of the map and the Hamiltonian term, also for data varying along
  the sequence, so the energy is lower semicontinuous under pointwise convergence of these
  (Fatou's lemma), and `SymplecticForm.setLIntegral_floerEnergyDensity_le_liminf_family` applies
  this to a smooth family of data along convergent parameters, with
  `SymplecticForm.contDiffOn_hamiltonianOneForm_family`;
  `SymplecticForm.integrableOn_floerEnergyDensity_and_setIntegral_le_of_tendsto` bounds the
  energy of the limit by a bound on the energies along the sequence;
  `SymplecticForm.tendstoLocallyUniformlyOn_floerEnergyDensity` gives locally uniform convergence of
  the energy densities under locally uniform convergence of values and derivatives.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8, on inhomogeneous
  pseudoholomorphic maps and their energy.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace TauCeti

/-- The `∂_s` derivative of a product `β(s) h(t)` is `β'(s) h(t)`. This is the domain part of the
curvature of a continuation perturbation `K = β(s) H_t dt`, for any target. -/
theorem fderiv_mul_apply_stdComplexLineReal {β h : ℝ → ℝ} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z.1) (hh : DifferentiableAt ℝ h z.2) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ β w.1 * h w.2) z stdComplexLineReal = deriv β z.1 * h z.2 := by
  have hβ' : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1)
      ((fderiv ℝ β z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    hβ.hasFDerivAt.comp z hasFDerivAt_fst
  have hh' : HasFDerivAt (fun w : ℝ × ℝ ↦ h w.2)
      ((fderiv ℝ h z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hh.hasFDerivAt.comp z hasFDerivAt_snd
  have hmul : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1 * h w.2)
      (β z.1 • (fderiv ℝ h z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        h z.2 • (fderiv ℝ β z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    hβ'.mul hh'
  rw [hmul.fderiv]
  simp [stdComplexLineReal]
  ring

/-- The `∂_s` derivative of a family `H_t(x)` independent of `s` vanishes. This is the domain part
of the curvature of a cylindrical perturbation `K = H_t dt`, for any target. -/
theorem fderiv_cylindrical_apply_stdComplexLineReal {X G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (H : ℝ → X → G) (z : ℝ × ℝ) (x : X) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ H w.2 x) z stdComplexLineReal = 0 := by
  rw [stdComplexLineReal_eq]
  exact fderiv_comp_snd_apply_mk_zero (fun t ↦ H t x) z 1

end TauCeti

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Curvature

/-- The curvature `R_K = ∂_s K_t - ∂_t K_s - {K_s, K_t}` of the Hamiltonian perturbation one-form
`K = K_s ds + K_t dt`, at the domain point `z = (s, t)` and the target point `x`. -/
noncomputable def hamiltonianCurvature (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (z : ℝ × ℝ) (x : V) : ℝ :=
  fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal - fderiv ℝ (fun w ↦ Ks w x) z stdComplexLineImag -
    ω.poissonBracket (Ks z) (Kt z) x

theorem hamiltonianCurvature_def (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ)
    (x : V) :
    ω.hamiltonianCurvature Ks Kt z x =
      fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ Ks w x) z stdComplexLineImag - ω.poissonBracket (Ks z) (Kt z) x :=
  (rfl)

/-- Without a `ds` component, the curvature of `K = K_t dt` is `∂_s K_t`. -/
theorem hamiltonianCurvature_zero_left (ω : SymplecticForm V) (Kt : ℝ × ℝ → V → ℝ)
    (z : ℝ × ℝ) (x : V) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) Kt z x =
      fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal := by
  simp [hamiltonianCurvature_def]

/-- A cylindrical perturbation `K = H_t dt`, independent of `s`, has zero curvature. -/
theorem hamiltonianCurvature_cylindrical (ω : SymplecticForm V) (H : ℝ → V → ℝ) (z : ℝ × ℝ)
    (x : V) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (fun w ↦ H w.2) z x = 0 := by
  rw [hamiltonianCurvature_zero_left]
  exact fderiv_cylindrical_apply_stdComplexLineReal H z x

/-- **The curvature of a homotopy of Hamiltonians.** A perturbation `K = H_{(s, t)} dt` without
`ds` component, given by a family `H_{(s, t)}` of Hamiltonians, has curvature `∂_s H_{(s, t)}`. -/
theorem hamiltonianCurvature_homotopy (ω : SymplecticForm V) {H : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ}
    {x : V} (hH : DifferentiableAt ℝ (fun w ↦ H w x) z) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) H z x = deriv (fun s ↦ H (s, z.2) x) z.1 := by
  rw [hamiltonianCurvature_zero_left, stdComplexLineReal_eq]
  exact fderiv_apply_mk_one_zero hH

/-- A continuation perturbation `K = β(s) H_t dt` has curvature `β'(s) H_t`. -/
theorem hamiltonianCurvature_continuation (ω : SymplecticForm V) {β : ℝ → ℝ} {H : ℝ → V → ℝ}
    {z : ℝ × ℝ} {x : V} (hβ : DifferentiableAt ℝ β z.1)
    (hH : DifferentiableAt ℝ (fun t ↦ H t x) z.2) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (fun w y ↦ β w.1 * H w.2 y) z x =
      deriv β z.1 * H z.2 x := by
  rw [ω.hamiltonianCurvature_homotopy
    ((hβ.comp z differentiableAt_fst).mul (hH.comp z differentiableAt_snd))]
  exact deriv_mul_const hβ (H z.2 x)

omit [FiniteDimensional ℝ V] in
/-- The cylindrical perturbation `K = H_t dt` of a `Cⁿ` time-dependent Hamiltonian is `Cⁿ`. -/
theorem contDiff_uncurry_cylindrical {n : WithTop ℕ∞} {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ n (uncurry H)) : ContDiff ℝ n (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
  hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

/-- The curvature only depends on the germs of the perturbation data at the domain point. -/
theorem hamiltonianCurvature_congr_of_eventuallyEq (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} (hs : Ks =ᶠ[𝓝 z] Ks') (ht : Kt =ᶠ[𝓝 z] Kt') :
    ω.hamiltonianCurvature Ks Kt z = ω.hamiltonianCurvature Ks' Kt' z := by
  ext x
  have hs' : (fun w ↦ Ks w x) =ᶠ[𝓝 z] fun w ↦ Ks' w x := hs.mono fun _ hw ↦ congrFun hw x
  have ht' : (fun w ↦ Kt w x) =ᶠ[𝓝 z] fun w ↦ Kt' w x := ht.mono fun _ hw ↦ congrFun hw x
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def, hs'.fderiv_eq, ht'.fderiv_eq,
    hs.eq_of_nhds, ht.eq_of_nhds]

/-- Perturbation data that agree on an open set have the same integrated curvature over it. -/
theorem setLIntegral_enorm_hamiltonianCurvature_congr_of_isOpen (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hs : EqOn Ks Ks' U)
    (ht : EqOn Kt Kt' U) (u : ℝ × ℝ → V) :
    ∫⁻ z in U, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ =
      ∫⁻ z in U, ‖ω.hamiltonianCurvature Ks' Kt' z (u z)‖ₑ :=
  setLIntegral_congr_fun hU.measurableSet fun z hz ↦ by
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hs.eventuallyEq_of_mem (hU.mem_nhds hz))
      (ht.eventuallyEq_of_mem (hU.mem_nhds hz))]

/-- If both components of a Hamiltonian one-form vanish near a domain point, its curvature
vanishes there. No differentiability assumption is needed. -/
theorem hamiltonianCurvature_eq_zero_of_eventuallyEq_zero (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ}
    (hs : Ks =ᶠ[𝓝 z] 0) (ht : Kt =ᶠ[𝓝 z] 0) (x : V) :
    ω.hamiltonianCurvature Ks Kt z x = 0 := by
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht]
  simp [hamiltonianCurvature_def]

/-- If both components of a Hamiltonian one-form vanish off a closed domain set, its curvature
also vanishes off that set. No differentiability assumption is needed. -/
theorem hamiltonianCurvature_eq_zero_of_notMem (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {D : Set (ℝ × ℝ)} (hD : IsClosed D)
    (hs : ∀ z ∉ D, Ks z = 0) (ht : ∀ z ∉ D, Kt z = 0)
    {z : ℝ × ℝ} (hz : z ∉ D) (x : V) : ω.hamiltonianCurvature Ks Kt z x = 0 := by
  have h : ∀ᶠ w in 𝓝 z, w ∉ D := hD.isOpen_compl.mem_nhds hz
  exact ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero
    (h.mono fun w hw ↦ hs w hw) (h.mono fun w hw ↦ ht w hw) x

/-- Adding a perturbation supported in a closed set inside an open region where the original
one-form vanishes adds their curvatures exactly: there are no mixed Poisson-bracket terms. -/
theorem hamiltonianCurvature_add_of_eq_zero_on (ω : SymplecticForm V)
    {Ks Kt δs δt : ℝ × ℝ → V → ℝ} {D U : Set (ℝ × ℝ)}
    (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hKs : ∀ z ∈ U, Ks z = 0) (hKt : ∀ z ∈ U, Kt z = 0)
    (hδs : ∀ z ∉ D, δs z = 0) (hδt : ∀ z ∉ D, δt z = 0) (z : ℝ × ℝ) (x : V) :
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

/-- A perturbation `K = F ds + G dt` that does not depend on the domain point has curvature
`R_K = -{F, G}`: only the Poisson bracket term remains. -/
@[simp]
theorem hamiltonianCurvature_autonomous (ω : SymplecticForm V) (F G : V → ℝ)
    (z : ℝ × ℝ) (x : V) :
    ω.hamiltonianCurvature (fun _ ↦ F) (fun _ ↦ G) z x = -ω.poissonBracket F G x := by
  simp [hamiltonianCurvature_def]

/-- Curvature commutes with translations of the domain. -/
theorem hamiltonianCurvature_comp_add_right (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (v z : ℝ × ℝ) (x : V) :
    ω.hamiltonianCurvature (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) z x =
      ω.hamiltonianCurvature Ks Kt (z + v) x := by
  simp only [hamiltonianCurvature_def]
  rw [fderiv_comp_add_right (f := fun w ↦ Kt w x), fderiv_comp_add_right (f := fun w ↦ Ks w x)]

end Curvature

section Differential

/-- The perturbed derivative `du - X_K` of a map `u` at `z`, for the perturbation one-form
`K = K_s ds + K_t dt`: it sends a tangent vector `(a, b)` to `du(a, b) - a X_{K_s} - b X_{K_t}`,
with the Hamiltonian vector fields evaluated at `u z`. -/
noncomputable def perturbedFDeriv (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] V :=
  fderiv ℝ u z - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Ks z) (u z)) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Kt z) (u z))

theorem perturbedFDeriv_apply (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (z v : ℝ × ℝ) :
    ω.perturbedFDeriv Ks Kt u z v =
      fderiv ℝ u z v - v.1 • ω.hamiltonianVectorField (Ks z) (u z) -
        v.2 • ω.hamiltonianVectorField (Kt z) (u z) :=
  (rfl)

/-- The Hamiltonian vector field `X_K = ds ⊗ X_{K_s} + dt ⊗ X_{K_t}` of the perturbation one-form
`K = K_s ds + K_t dt`, at the domain point `z` and the target point `x`: it sends a tangent vector
`(a, b)` of the domain to `a X_{K_s}(x) + b X_{K_t}(x)`. -/
noncomputable def hamiltonianOneForm (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (z : ℝ × ℝ) (x : V) : ℝ × ℝ →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Ks z) x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Kt z) x)

@[simp]
theorem hamiltonianOneForm_apply (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ)
    (x : V) (v : ℝ × ℝ) :
    ω.hamiltonianOneForm Ks Kt z x v =
      v.1 • ω.hamiltonianVectorField (Ks z) x + v.2 • ω.hamiltonianVectorField (Kt z) x :=
  (rfl)

/-- On an open set of `P × ((ℝ × ℝ) × V)`, the Hamiltonian one-form of a family of perturbations
`K_p`, jointly `C^(n+1)` in the parameter `p`, the domain point and the target point, is jointly
`Cⁿ`. -/
theorem contDiffOn_hamiltonianOneForm (ω : SymplecticForm V) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → V → ℝ} {W : Set (P × ((ℝ × ℝ) × V))}
    {n : WithTop ℕ∞} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ (n + 1) (fun q : P × ((ℝ × ℝ) × V) ↦ Ks q.1 q.2.1 q.2.2) W)
    (hKt : ContDiffOn ℝ (n + 1) (fun q : P × ((ℝ × ℝ) × V) ↦ Kt q.1 q.2.1 q.2.2) W) :
    ContDiffOn ℝ n
      (fun q : P × ((ℝ × ℝ) × V) ↦ ω.hamiltonianOneForm (Ks q.1) (Kt q.1) q.2.1 q.2.2) W := by
  have hX {K : P → ℝ × ℝ → V → ℝ}
      (hK : ContDiffOn ℝ (n + 1) (fun q : P × ((ℝ × ℝ) × V) ↦ K q.1 q.2.1 q.2.2) W) :
      ContDiffOn ℝ n
        (fun q : P × ((ℝ × ℝ) × V) ↦ ω.hamiltonianVectorField (K q.1 q.2.1) q.2.2) W := by
    intro q hq
    have h := ω.contDiffAt_hamiltonianVectorField_uncurry
      (K := fun a : P × (ℝ × ℝ) ↦ K a.1 a.2) (p := (q.1, q.2.1)) (x := q.2.2)
      (((hK q hq).contDiffAt (hW.mem_nhds hq)).comp ((q.1, q.2.1), q.2.2)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)))
    exact (h.comp q ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
      ).contDiffWithinAt
  exact (contDiffOn_const.smulRight (hX hKs)).add (contDiffOn_const.smulRight (hX hKt))

/-- On an open set of `(ℝ × ℝ) × V`, the Hamiltonian one-form of a `C^(n+1)` perturbation is
`Cⁿ`. -/
theorem contDiffOn_uncurry_hamiltonianOneForm (ω : SymplecticForm V) {Ks Kt : ℝ × ℝ → V → ℝ}
    {W : Set ((ℝ × ℝ) × V)} {n : WithTop ℕ∞} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ (n + 1) (uncurry Ks) W) (hKt : ContDiffOn ℝ (n + 1) (uncurry Kt) W) :
    ContDiffOn ℝ n (uncurry (ω.hamiltonianOneForm Ks Kt)) W :=
  (ω.contDiffOn_hamiltonianOneForm (P := ℝ) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
    (W := univ ×ˢ W) (isOpen_univ.prod hW) (hKs.comp contDiffOn_snd fun _ hq ↦ hq.2)
    (hKt.comp contDiffOn_snd fun _ hq ↦ hq.2)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn fun _ hp ↦ ⟨mem_univ _, hp⟩

/-- On an open set `W` of pairs `(p, z)` of a parameter and a domain point, the Hamiltonian one-form
of a family of perturbations `K_p`, jointly `C^(n+1)` on `W × V`, is jointly `Cⁿ` on `W × V`. -/
theorem contDiffOn_hamiltonianOneForm_family (ω : SymplecticForm V) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → V → ℝ} {W : Set (P × (ℝ × ℝ))}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hKs : ContDiffOn ℝ (n + 1) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (n + 1) (uncurry (uncurry Kt)) (W ×ˢ univ)) :
    ContDiffOn ℝ n (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianOneForm (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) (W ×ˢ univ) := by
  have ha {m : WithTop ℕ∞} : ContDiff ℝ m fun q : P × ((ℝ × ℝ) × V) ↦ ((q.1, q.2.1), q.2.2) := by
    fun_prop
  exact (ω.contDiffOn_hamiltonianOneForm (Ks := Ks) (Kt := Kt)
    ((hW.prod isOpen_univ).preimage (ha (m := 0)).continuous)
    (hKs.comp ha.contDiffOn (mapsTo_preimage _ _))
    (hKt.comp ha.contDiffOn (mapsTo_preimage _ _))).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn fun q hq ↦ hq

/-- The perturbed derivative is `du - X_K(u)`. -/
theorem perturbedFDeriv_eq_sub (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    ω.perturbedFDeriv Ks Kt u z = fderiv ℝ u z - ω.hamiltonianOneForm Ks Kt z (u z) := by
  ext <;> simp [perturbedFDeriv_apply]

/-- The perturbed derivative of a constant map is `-X_K` at its value. -/
@[simp]
theorem perturbedFDeriv_fun_const (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (x : V)
    (z : ℝ × ℝ) :
    ω.perturbedFDeriv Ks Kt (fun _ ↦ x) z = -ω.hamiltonianOneForm Ks Kt z x := by
  simp [perturbedFDeriv_eq_sub]

/-- The `∂_s` component of the perturbed derivative is `∂_s u - X_{K_s}(u)`. -/
@[simp]
theorem perturbedFDeriv_apply_stdComplexLineReal (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.perturbedFDeriv Ks Kt u z stdComplexLineReal =
      fderiv ℝ u z stdComplexLineReal - ω.hamiltonianVectorField (Ks z) (u z) := by
  simp [perturbedFDeriv_apply]

/-- The `∂_t` component of the perturbed derivative is `∂_t u - X_{K_t}(u)`. -/
@[simp]
theorem perturbedFDeriv_apply_stdComplexLineImag (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.perturbedFDeriv Ks Kt u z stdComplexLineImag =
      fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z) := by
  simp [perturbedFDeriv_apply]

/-- **The Floer equation in coordinates.** The perturbed derivative is complex linear, that is
`(du - X_K)^{0,1} = 0`, exactly when `∂_s u - X_{K_s}(u) + J (∂_t u - X_{K_t}(u)) = 0`. -/
theorem isComplexLinearMap_perturbedFDeriv_iff (ω : SymplecticForm V)
    (J : AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) ↔
      fderiv ℝ u z stdComplexLineReal - ω.hamiltonianVectorField (Ks z) (u z) +
        J (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) = 0 := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, perturbedFDeriv_apply_stdComplexLineReal,
    perturbedFDeriv_apply_stdComplexLineImag]
  constructor
  · intro h
    rw [h, AlmostComplexStructure.apply_apply, add_neg_cancel]
  · intro h
    rw [add_eq_zero_iff_eq_neg] at h
    rw [h, map_neg, AlmostComplexStructure.apply_apply, neg_neg]

/-- The perturbed derivative commutes with translations of the domain: translating the map and
the perturbation data by `v` translates the perturbed derivative by `v`. -/
theorem perturbedFDeriv_comp_add_right (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (v z : ℝ × ℝ) :
    ω.perturbedFDeriv (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) (fun w ↦ u (w + v)) z =
      ω.perturbedFDeriv Ks Kt u (z + v) := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [perturbedFDeriv_apply, fderiv_comp_add_right]

/-- The translate `(s, t) ↦ u(s + s₀, t)` of a map `u` solves the Floer equation of a Hamiltonian
`H_t` for an almost complex structure `J_t(x)` at `w` when `u` solves it at `w + (s₀, 0)`. So a
translate of a Floer cylinder is again one. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_add_right {ω : SymplecticForm V}
    {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} (s₀ : ℝ) (w : ℝ × ℝ)
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (w + (s₀, 0)).2 (u (w + (s₀, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (w + (s₀, 0)) : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J w.2 (u (w + (s₀, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (s₀, 0))) w :
        ℝ × ℝ →ₗ[ℝ] V) := by
  have h := ω.perturbedFDeriv_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s₀, 0) w
  simp only [Prod.snd_add, add_zero] at h
  have h2 : (w + (s₀, (0 : ℝ))).2 = w.2 := by rw [Prod.snd_add, add_zero]
  rw [h, ← h2]
  exact hfl

/-- The perturbed derivative at `z` only depends on the germ of the map at `z`. -/
theorem perturbedFDeriv_congr_of_eventuallyEq (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u u' : ℝ × ℝ → V} {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] u') :
    ω.perturbedFDeriv Ks Kt u z = ω.perturbedFDeriv Ks Kt u' z := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [perturbedFDeriv_apply, h.fderiv_eq, h.eq_of_nhds]

/-- The perturbed derivative at `z` only depends on the components of the perturbation at `z`. -/
theorem perturbedFDeriv_congr (ω : SymplecticForm V) {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hs : Ks z = Ks' z) (ht : Kt z = Kt' z) :
    ω.perturbedFDeriv Ks Kt u z = ω.perturbedFDeriv Ks' Kt' u z := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [perturbedFDeriv_apply, hs, ht]

/-- The perturbed derivative `du - X_K` at `z` depends on the perturbation only through the germs of
its components at the target point `u z`. -/
theorem perturbedFDeriv_congr_data_of_eventuallyEq (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hs : Ks z =ᶠ[𝓝 (u z)] Ks' z)
    (ht : Kt z =ᶠ[𝓝 (u z)] Kt' z) :
    ω.perturbedFDeriv Ks Kt u z = ω.perturbedFDeriv Ks' Kt' u z :=
  ContinuousLinearMap.ext fun a ↦ by
    simp only [perturbedFDeriv_apply, ω.hamiltonianVectorField_congr_of_eventuallyEq hs,
      ω.hamiltonianVectorField_congr_of_eventuallyEq ht]

section Transport

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W} {e : V ≃L[ℝ] W}

/-- **Linear symplectomorphisms carry perturbed derivatives.** If `e : (V, ω₁) → (W, ω₂)` is a
continuous linear symplectomorphism, the perturbed derivative of `e ∘ u` for the perturbation
`K ∘ e⁻¹` is `e` composed with the perturbed derivative of `u` for `K`. -/
theorem IsSymplectomorphism.perturbedFDeriv_comp
    (he : IsSymplectomorphism ω₁ ω₂ e.toLinearEquiv) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    ω₂.perturbedFDeriv (fun w ↦ Ks w ∘ e.symm) (fun w ↦ Kt w ∘ e.symm) (e ∘ u) z =
      (e : V →L[ℝ] W).comp (ω₁.perturbedFDeriv Ks Kt u z) := by
  have hX (K : V → ℝ) : ω₂.hamiltonianVectorField (K ∘ e.symm) (e (u z)) =
      e (ω₁.hamiltonianVectorField K (u z)) :=
    (he.map_hamiltonianVectorField K (u z)).symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [perturbedFDeriv_apply, e.comp_fderiv, hX]

/-- **Linear symplectomorphisms carry Floer solutions.** If `e : (V, ω₁) → (W, ω₂)` is a
continuous linear symplectomorphism, then `u` solves the Floer equation for `J` and `K` at `z`
exactly when `e ∘ u` solves it for the transported complex structure and `K ∘ e⁻¹`. -/
theorem IsSymplectomorphism.isComplexLinearMap_perturbedFDeriv_comp_iff
    (he : IsSymplectomorphism ω₁ ω₂ e.toLinearEquiv) (J : AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J.transport e.toLinearEquiv)
        (ω₂.perturbedFDeriv (fun w ↦ Ks w ∘ e.symm) (fun w ↦ Kt w ∘ e.symm) (e ∘ u) z :
          ℝ × ℝ →ₗ[ℝ] W) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω₁.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [he.perturbedFDeriv_comp, ← e.toLinearEquiv.symm_symm,
    LinearEquiv.isComplexLinearMap_transport_symm_iff]
  convert Iff.rfl using 2
  ext <;> simp

end Transport

end Differential

section Density

/-- The Floer energy density `ω(∂_s u - X_{K_s}(u), ∂_t u - X_{K_t}(u))` of a map `u` at `z`:
the symplectic area density of the perturbed derivative. -/
noncomputable def floerEnergyDensity (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  ω (ω.perturbedFDeriv Ks Kt u z stdComplexLineReal)
    (ω.perturbedFDeriv Ks Kt u z stdComplexLineImag)

theorem floerEnergyDensity_def (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    ω.floerEnergyDensity Ks Kt u z =
      ω (ω.perturbedFDeriv Ks Kt u z stdComplexLineReal)
        (ω.perturbedFDeriv Ks Kt u z stdComplexLineImag) :=
  (rfl)

/-- For the zero perturbation the Floer energy density is the symplectic area density
`ω(∂_s u, ∂_t u)`. -/
@[simp]
theorem floerEnergyDensity_zero (ω : SymplecticForm V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z =
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) := by
  simp [floerEnergyDensity_def, perturbedFDeriv_apply_stdComplexLineReal,
    perturbedFDeriv_apply_stdComplexLineImag]

/-- The Floer energy density of a constant map is the Poisson bracket `{K_s, K_t}` at its value:
`ω(-X_{K_s}, -X_{K_t}) = ω(X_{K_s}, X_{K_t})`. -/
@[simp]
theorem floerEnergyDensity_fun_const (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ) (x : V)
    (z : ℝ × ℝ) :
    ω.floerEnergyDensity Ks Kt (fun _ ↦ x) z = ω.poissonBracket (Ks z) (Kt z) x := by
  simp [floerEnergyDensity_def, poissonBracket_def]

/-- **The energy identity at a constant map.** The Floer energy density of a constant map plus the
curvature is the exterior derivative `∂_s K_t - ∂_t K_s` of the perturbation at its value, with no
regularity assumption. This is the constant-map case of the pointwise energy identity
`floerEnergyDensity_eq`, where `∂_s u = ∂_t u = 0`, holding without its differentiability
hypotheses. -/
theorem floerEnergyDensity_fun_const_add_hamiltonianCurvature (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (x : V) (z : ℝ × ℝ) :
    ω.floerEnergyDensity Ks Kt (fun _ ↦ x) z + ω.hamiltonianCurvature Ks Kt z x =
      fderiv ℝ (fun w ↦ Kt w x) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ Ks w x) z stdComplexLineImag := by
  rw [floerEnergyDensity_fun_const, hamiltonianCurvature_def]
  ring

/-- The Floer energy density commutes with translations of the domain. -/
theorem floerEnergyDensity_comp_add_right (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (v z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) (fun w ↦ u (w + v)) z =
      ω.floerEnergyDensity Ks Kt u (z + v) := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def, perturbedFDeriv_comp_add_right]

/-- If the perturbation and the map are invariant under the translation of the domain by `v`, then
so is the Floer energy density. -/
theorem periodic_floerEnergyDensity (ω : SymplecticForm V) {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {v : ℝ × ℝ} (hKs : Function.Periodic Ks v) (hKt : Function.Periodic Kt v)
    (hu : Function.Periodic u v) : Function.Periodic (ω.floerEnergyDensity Ks Kt u) v := fun z ↦ by
  have hKs' : (fun w ↦ Ks (w + v)) = Ks := funext hKs
  have hKt' : (fun w ↦ Kt (w + v)) = Kt := funext hKt
  have hu' : (fun w ↦ u (w + v)) = u := funext hu
  rw [← ω.floerEnergyDensity_comp_add_right, hKs', hKt', hu']

/-- For the cylindrical perturbation `K = H_t dt`, the energy density of the translate
`(s, t) ↦ u(s + c, t)` at `z` is the energy density of `u` at `z + (c, 0)`. -/
theorem floerEnergyDensity_cylindrical_comp_add_right (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (c : ℝ) (z : ℝ × ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) z =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (z + (c, 0)) := by
  simpa using ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) u (c, 0) z

/-- The Floer energy density at `z` only depends on the germ of the map at `z`. -/
theorem floerEnergyDensity_congr_of_eventuallyEq (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u u' : ℝ × ℝ → V} {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] u') :
    ω.floerEnergyDensity Ks Kt u z = ω.floerEnergyDensity Ks Kt u' z := by
  rw [floerEnergyDensity_def, floerEnergyDensity_def,
    ω.perturbedFDeriv_congr_of_eventuallyEq Ks Kt h]

/-- The Floer energy density at `z` only depends on the values `K_s(z)` and `K_t(z)` of the
perturbation at `z`, not on its derivatives. -/
theorem floerEnergyDensity_congr_perturbation (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hs : Ks z = Ks' z)
    (ht : Kt z = Kt' z) :
    ω.floerEnergyDensity Ks Kt u z = ω.floerEnergyDensity Ks' Kt' u z := by
  simp only [floerEnergyDensity_def, perturbedFDeriv_apply_stdComplexLineReal,
    perturbedFDeriv_apply_stdComplexLineImag, hs, ht]

variable {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}

/-- **The pointwise energy identity.** The Floer energy density is the symplectic area density
`ω(∂_s u, ∂_t u)`, plus the exterior derivative `∂_s (K_t(u)) - ∂_t (K_s(u))` of the pulled-back
one-form `K(u)`, minus the curvature `R_K(u)`. -/
theorem floerEnergyDensity_eq (ω : SymplecticForm V) (hu : DifferentiableAt ℝ u z)
    (hKs : DifferentiableAt ℝ (uncurry Ks) (z, u z))
    (hKt : DifferentiableAt ℝ (uncurry Kt) (z, u z)) :
    ω.floerEnergyDensity Ks Kt u z =
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) -
        ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The chain rule along the graph of `u`, and the domain slices, for `K = Ks` and `K = Kt`.
  have hgraph (K : ℝ × ℝ → V → ℝ) (hK : DifferentiableAt ℝ (uncurry K) (z, u z)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K w (u w)) z v =
        fderiv ℝ (uncurry K) (z, u z) (v, 0) + fderiv ℝ (K z) (u z) (fderiv ℝ u z v) :=
    fderiv_comp_graph_apply (f := uncurry K) hu hK v
  have hslice (K : ℝ × ℝ → V → ℝ) (hK : DifferentiableAt ℝ (uncurry K) (z, u z)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K w (u z)) z v = fderiv ℝ (uncurry K) (z, u z) (v, 0) :=
    congrArg (· v) (fderiv_slice_left (f := uncurry K) hK)
  rw [floerEnergyDensity_def, hamiltonianCurvature_def, poissonBracket_def,
    perturbedFDeriv_apply_stdComplexLineReal, perturbedFDeriv_apply_stdComplexLineImag,
    hgraph Kt hKt, hgraph Ks hKs, hslice Kt hKt, hslice Ks hKs]
  -- Contracting the Hamiltonian vector fields with `du` gives the target derivatives of `K`.
  have hs : ω.toBilinForm (ω.hamiltonianVectorField (Ks z) (u z))
      (fderiv ℝ u z stdComplexLineImag) = fderiv ℝ (Ks z) (u z) (fderiv ℝ u z stdComplexLineImag) :=
    ω.apply_hamiltonianVectorField _ _ _
  have ht : ω.toBilinForm (fderiv ℝ u z stdComplexLineReal)
      (ω.hamiltonianVectorField (Kt z) (u z)) =
        -fderiv ℝ (Kt z) (u z) (fderiv ℝ u z stdComplexLineReal) := by
    rw [← ω.apply_hamiltonianVectorField, ω.neg_eq]
  simp only [map_sub, LinearMap.sub_apply]
  rw [hs, ht]
  ring

/-- **Nonnegativity of the Floer energy density.** If the perturbed derivative of `u` at `z` is
complex linear for an almost complex structure `J` tamed by `ω`, that is if `u` solves the Floer
equation at `z`, then the Floer energy density at `z` is nonnegative. -/
theorem floerEnergyDensity_nonneg (ω : SymplecticForm V) {J : AlmostComplexStructure V}
    (hJ : ω.Tames J)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z := by
  simpa only [floerEnergyDensity_def, ContinuousLinearMap.coe_coe] using
    h.symplecticForm_apply_stdComplexLineReal_stdComplexLineImag_nonneg hJ

/-- The Floer energy density of a solution of the Floer equation
`∂_s u + J (∂_t u - X_{K_t}(u)) = 0` at `z`, for the perturbation `K = K_t dt` with a
domain-dependent Hamiltonian `K_t`, is nonnegative when `J` is tamed by `ω`. -/
theorem floerEnergyDensity_zero_left_nonneg (ω : SymplecticForm V)
    {J : AlmostComplexStructure V} (hJ : ω.Tames J)
    (hfloer : fderiv ℝ u z stdComplexLineReal +
      J (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (Kt z) (u z)) = 0) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) Kt u z :=
  ω.floerEnergyDensity_nonneg hJ <|
    (ω.isComplexLinearMap_perturbedFDeriv_iff J _ _ u z).2 (by simpa using hfloer)

/-- For a solution of the Floer equation at `z`, the `t`-component of the perturbed derivative is
`J` applied to its `s`-component `a = ∂_s u - X_{K_s}`, so the Floer energy density is
`ω(a, J a)`. -/
theorem floerEnergyDensity_eq_of_isComplexLinearMap (ω : SymplecticForm V)
    {J : AlmostComplexStructure V}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerEnergyDensity Ks Kt u z =
      ω (ω.perturbedFDeriv Ks Kt u z stdComplexLineReal)
        (J (ω.perturbedFDeriv Ks Kt u z stdComplexLineReal)) := by
  rw [floerEnergyDensity_def]
  exact congrArg _ h.apply_stdComplexLineImag

/-- For a solution of the Floer equation with `J` tamed by `ω`, the Floer energy density at `z`
vanishes exactly when the perturbed derivative `du - X_K` vanishes at `z`. -/
theorem floerEnergyDensity_eq_zero_iff (ω : SymplecticForm V) {J : AlmostComplexStructure V}
    (hJ : ω.Tames J)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerEnergyDensity Ks Kt u z = 0 ↔ ω.perturbedFDeriv Ks Kt u z = 0 := by
  -- The metric energy density of a solution is twice its Floer energy density.
  rw [← ω.stdComplexLineEnergyDensity_toLinearMap_eq_zero_iff hJ,
    h.stdComplexLineEnergyDensity_eq_two_mul_symplecticForm, floerEnergyDensity_def]
  simp only [ContinuousLinearMap.coe_coe, mul_eq_zero, two_ne_zero, false_or]

/-- **Coercivity of the Floer energy density.** Let `u` solve the Floer equation at `z` for an
almost complex structure `J` with `c ‖v‖² ≤ ω(v, J v)` and `‖J v‖ ≤ M ‖v‖` for all `v`, where
`0 ≤ c`. Then the energy density controls both components of the perturbed derivative:
`c (‖∂_s u - X_{K_s}‖² + ‖∂_t u - X_{K_t}‖²) ≤ (1 + M²) ω(∂_s u - X_{K_s}, ∂_t u - X_{K_t})`.
For `J` ranging over a compact set of tamed structures, uniform constants `c > 0` and `M` exist
by `IsCompact.exists_pos_forall_mul_norm_sq_le` and the boundedness of compact sets. -/
theorem mul_norm_sq_add_norm_sq_perturbedFDeriv_le_mul_floerEnergyDensity
    (ω : SymplecticForm V) {J : AlmostComplexStructure V} {c M : ℝ} (hc : 0 ≤ c)
    (hJc : ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J v)) (hJM : ∀ v, ‖J v‖ ≤ M * ‖v‖)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    c * (‖ω.perturbedFDeriv Ks Kt u z stdComplexLineReal‖ ^ 2 +
        ‖ω.perturbedFDeriv Ks Kt u z stdComplexLineImag‖ ^ 2) ≤
      (1 + M ^ 2) * ω.floerEnergyDensity Ks Kt u z := by
  rw [ω.floerEnergyDensity_eq_of_isComplexLinearMap h]
  set a := ω.perturbedFDeriv Ks Kt u z stdComplexLineReal
  -- The `t`-component is `J a`, of norm at most `M ‖a‖`, and `ω(a, J a)` dominates `c ‖a‖²`.
  have hM : ‖ω.perturbedFDeriv Ks Kt u z stdComplexLineImag‖ ^ 2 ≤ M ^ 2 * ‖a‖ ^ 2 := by
    rw [show ω.perturbedFDeriv Ks Kt u z stdComplexLineImag = J a from
      h.apply_stdComplexLineImag, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hJM a) 2
  nlinarith [hJc a, mul_le_mul_of_nonneg_left hM hc, sq_nonneg M, sq_nonneg ‖a‖]

/-- **The energy density bounds the derivative.** Let `u` solve the Floer equation at `z` for an
almost complex structure `J` with `c ‖v‖² ≤ ω(v, J v)` for all `v`, where `0 < c`. Then `∂_s u` is
controlled by the energy density and the Hamiltonian vector field:
`‖∂_s u‖² ≤ 2 / c · ω(∂_s u - X_{K_s}, ∂_t u - X_{K_t}) + 2 ‖X_{K_s}(u)‖²`. -/
theorem norm_fderiv_stdComplexLineReal_sq_le (ω : SymplecticForm V)
    {J : AlmostComplexStructure V} {c : ℝ} (hc : 0 < c) (hJc : ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J v))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 ≤
      2 / c * ω.floerEnergyDensity Ks Kt u z +
        2 * ‖ω.hamiltonianVectorField (Ks z) (u z)‖ ^ 2 := by
  rw [ω.floerEnergyDensity_eq_of_isComplexLinearMap h, perturbedFDeriv_apply_stdComplexLineReal]
  -- `c ‖∂ₛu - X_{K_s}‖²` is at most the energy density `ω(∂ₛu - X_{K_s}, J (∂ₛu - X_{K_s}))`.
  exact norm_sq_le_of_mul_norm_sub_sq_le hc (hJc _)

/-- **The energy density plus the curvature is exact.** For a `C²` map `u` into a symplectic
vector space and a perturbation `K = K_s ds + K_t dt`, the Floer energy density plus the
curvature `R_K(u)` is the exterior derivative `∂_s α_t - ∂_t α_s` of the one-form
`α = K(u) + λ(u)`, where `λₓ(v) = ½ ω(x, v)` is the primitive of `ω`. -/
theorem floerEnergyDensity_add_hamiltonianCurvature_eq (ω : SymplecticForm V)
    (hu : ContDiffAt ℝ 2 u z) (hKs : DifferentiableAt ℝ (uncurry Ks) (z, u z))
    (hKt : DifferentiableAt ℝ (uncurry Kt) (z, u z)) :
    ω.floerEnergyDensity Ks Kt u z + ω.hamiltonianCurvature Ks Kt z (u z) =
      fderiv ℝ (fun w ↦ Kt w (u w) + 1 / 2 * ω (u w) (fderiv ℝ u w stdComplexLineImag)) z
          stdComplexLineReal -
        fderiv ℝ (fun w ↦ Ks w (u w) + 1 / 2 * ω (u w) (fderiv ℝ u w stdComplexLineReal)) z
          stdComplexLineImag := by
  have hu₁ : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hgraph {K : ℝ × ℝ → V → ℝ} (hK : DifferentiableAt ℝ (uncurry K) (z, u z)) :
      DifferentiableAt ℝ (fun w ↦ K w (u w)) z :=
    hK.comp (f := fun w ↦ (w, u w)) z (differentiableAt_id.prodMk hu₁)
  -- The derivative of `w ↦ ω(u w, ∂_v u w)` in the direction `e`.
  have hL (v : ℝ × ℝ) : HasFDerivAt (fun w ↦ ω (u w) (fderiv ℝ u w v)) _ z :=
    ω.toBilinForm.toContinuousBilinearMap.hasFDerivAt_bilinear_fderiv_apply hu v
  have hL' (v e : ℝ × ℝ) : fderiv ℝ (fun w ↦ ω (u w) (fderiv ℝ u w v)) z e =
      ω (fderiv ℝ u z e) (fderiv ℝ u z v) + ω (u z) (fderiv ℝ (fderiv ℝ u) z e v) := by
    rw [(hL v).fderiv]
    simp [add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ u) z stdComplexLineReal stdComplexLineImag =
      fderiv ℝ (fderiv ℝ u) z stdComplexLineImag stdComplexLineReal :=
    hu.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField]) _ _
  rw [fderiv_fun_add (hgraph hKt) ((hL _).differentiableAt.const_mul _),
    fderiv_fun_add (hgraph hKs) ((hL _).differentiableAt.const_mul _),
    fderiv_const_mul (hL _).differentiableAt, fderiv_const_mul (hL _).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul, hL', hsymm]
  rw [ω.floerEnergyDensity_eq hu₁ hKs hKt]
  linear_combination (-1 / 2 : ℝ) *
    ω.neg_eq (fderiv ℝ u z stdComplexLineImag) (fderiv ℝ u z stdComplexLineReal)

end Density

section TargetIndependent

/-! ### Target-independent perturbations

Adding to `K` a one-form `k = k_s ds + k_t dt` whose components are functions of the domain point
alone changes no Hamiltonian vector field. The perturbed derivative, and with it the Floer equation
and the energy density, are unchanged, while the curvature changes by the exterior derivative
`∂_s k_t - ∂_t k_s` of `k`. Normalizing the Hamiltonians on the ends by functions of time is the
main example. -/

/-- The curvature of a target-independent perturbation `k = k_s ds + k_t dt` is the exterior
derivative `∂_s k_t - ∂_t k_s`; the Poisson bracket term vanishes. -/
@[simp]
theorem hamiltonianCurvature_const (ω : SymplecticForm V) (ks kt : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (x : V) :
    ω.hamiltonianCurvature (fun w _ ↦ ks w) (fun w _ ↦ kt w) z x =
      fderiv ℝ kt z stdComplexLineReal - fderiv ℝ ks z stdComplexLineImag := by
  simp [hamiltonianCurvature_def]

/-- A target-independent perturbation has no Hamiltonian vector fields, so its perturbed
derivative is the derivative of the map. -/
@[simp]
theorem perturbedFDeriv_const (ω : SymplecticForm V) (ks kt : ℝ × ℝ → ℝ) (u : ℝ × ℝ → V) :
    ω.perturbedFDeriv (fun w _ ↦ ks w) (fun w _ ↦ kt w) u = fderiv ℝ u := by
  funext z
  simp [perturbedFDeriv]

/-- Adding a target-independent one-form to the perturbation adds its exterior derivative to the
curvature: `R_{K + k} = R_K + ∂_s k_t - ∂_t k_s`, at a point where the components are
differentiable in the domain. -/
theorem hamiltonianCurvature_add_const (ω : SymplecticForm V) {Ks Kt : ℝ × ℝ → V → ℝ}
    {ks kt : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {x : V} (hKs : DifferentiableAt ℝ (fun w ↦ Ks w x) z)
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

/-- Adding a target-independent one-form to the perturbation does not change the Hamiltonian
one-form `X_K`. -/
@[simp]
theorem hamiltonianOneForm_add_const (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (ks kt : ℝ × ℝ → ℝ) :
    ω.hamiltonianOneForm (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) =
      ω.hamiltonianOneForm Ks Kt := by
  funext z x
  simp only [hamiltonianOneForm, hamiltonianVectorField_add_const]

/-- Adding a target-independent one-form to the perturbation does not change the perturbed
derivative, so a map solves the Floer equation for `K + k` exactly when it solves it for `K`. -/
@[simp]
theorem perturbedFDeriv_add_const (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (ks kt : ℝ × ℝ → ℝ) (u : ℝ × ℝ → V) :
    ω.perturbedFDeriv (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) u =
      ω.perturbedFDeriv Ks Kt u := by
  funext z
  simp only [perturbedFDeriv, hamiltonianVectorField_add_const]

/-- Adding a target-independent one-form to the perturbation does not change the Floer energy
density. -/
@[simp]
theorem floerEnergyDensity_add_const (ω : SymplecticForm V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (ks kt : ℝ × ℝ → ℝ) (u : ℝ × ℝ → V) :
    ω.floerEnergyDensity (fun w y ↦ Ks w y + ks w) (fun w y ↦ Kt w y + kt w) u =
      ω.floerEnergyDensity Ks Kt u := by
  funext z
  rw [floerEnergyDensity_def, floerEnergyDensity_def, perturbedFDeriv_add_const]

end TargetIndependent

section Integral

variable {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- For a map and perturbation data that are `C¹` over an open set `U` of the domain, the Floer
energy density is continuous on `U`. -/
theorem continuousOn_floerEnergyDensity (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) :
    ContinuousOn (ω.floerEnergyDensity Ks Kt u) U := by
  have hdu := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  refine (ω.continuousOn_apply_comp
    ((hdu.clm_apply (continuousOn_const (c := stdComplexLineReal))).sub
      (ω.continuousOn_hamiltonianVectorField_comp_of_contDiffOn hu.continuousOn hKs))
    ((hdu.clm_apply (continuousOn_const (c := stdComplexLineImag))).sub
      (ω.continuousOn_hamiltonianVectorField_comp_of_contDiffOn hu.continuousOn hKt))).congr
    fun z _ ↦ ?_
  simp only [floerEnergyDensity_def, perturbedFDeriv_apply_stdComplexLineReal,
    perturbedFDeriv_apply_stdComplexLineImag, Pi.sub_apply]

/-- For a map and perturbation data that are `C¹` over an open set `U` of the domain, the Floer
energy density is integrable over every compact subset of `U`. -/
theorem integrableOn_floerEnergyDensity (ω : SymplecticForm V) {U K : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) K :=
  ((ω.continuousOn_floerEnergyDensity hU hu hKs hKt).mono hKU).integrableOn_compact hK

/-- **Zero energy gives `du = X_K`.** Let `u` and the perturbation data `Ks`, `Kt` be `C¹` over an
open set `U` of the domain, and let `u` solve the Floer equation there for almost complex structures
`J z` tamed by `ω`. If the energy of `u` over `U` vanishes, the perturbed derivative `du - X_K`
vanishes at every point of `U`. -/
theorem perturbedFDeriv_eq_zero_of_setLIntegral_eq_zero (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) (hJ : ∀ z ∈ U, ω.Tames (J z))
    (hfloer : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (h0 : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) = 0) {z : ℝ × ℝ}
    (hz : z ∈ U) : ω.perturbedFDeriv Ks Kt u z = 0 := by
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn (ω.continuousOn_floerEnergyDensity hU hu hKs hKt)
  -- A continuous function with zero integral over an open set vanishes there.
  have h := Measure.eqOn_open_of_ae_eq
    ((lintegral_eq_zero_iff' (hc.aemeasurable hU.measurableSet)).1 h0) hU hc
    continuous_zero.continuousOn hz
  exact (ω.floerEnergyDensity_eq_zero_iff (hJ z hz) (hfloer z hz)).1 <|
    le_antisymm (ENNReal.ofReal_eq_zero.1 h) (ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz))

/-- **The energy-density pairing is continuous.** The Floer energy density is the pairing
`ω((L - X) e₁, (L - X) e₂)` with `L = du(z)` and `X = X_K(z, u z)`. If `L` and `X` depend on a
parameter continuously at `y`, then so does this pairing. -/
theorem continuousAt_apply_sub_stdComplexLine (ω : SymplecticForm V) {Y : Type*}
    [TopologicalSpace Y] {L X : Y → ℝ × ℝ →L[ℝ] V} {y : Y} (hL : ContinuousAt L y)
    (hX : ContinuousAt X y) :
    ContinuousAt (fun y ↦ ω ((L y - X y) stdComplexLineReal) ((L y - X y) stdComplexLineImag))
      y := by
  have hPa (a : ℝ × ℝ) : ContinuousAt (fun y ↦ (L y - X y) a) y :=
    (ContinuousLinearMap.apply ℝ V a).continuous.continuousAt.comp (hL.sub hX)
  exact (ω.continuous_apply_comp (p := fun q : V × V ↦ q.1) continuous_fst
    continuous_snd).continuousAt.comp ((hPa stdComplexLineReal).prodMk (hPa stdComplexLineImag))

/-- **The energy density depends continuously on the derivative and the Hamiltonian term.** Let
`K'ₙ` be perturbation data varying with the index. If `X_{K'ₙ}(z, uₙ z) → X_K(z, v z)` and
`duₙ(z) → dv(z)`, then the Floer energy densities `ω(∂ₛuₙ - X_{K'_{s,n}}, ∂ₜuₙ - X_{K'_{t,n}})` at
`z` converge to that of `v`. For data `K'ₙ = K` that do not vary, the first hypothesis holds when
`X_K(z, ·)` is continuous at `v z` and `uₙ(z) → v(z)`. -/
theorem tendsto_floerEnergyDensity (ω : SymplecticForm V) {ι : Type*} {l : Filter ι}
    {Ks' Kt' : ι → ℝ × ℝ → V → ℝ} {u : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hX : Tendsto (fun n ↦ ω.hamiltonianOneForm (Ks' n) (Kt' n) z (u n z)) l
      (𝓝 (ω.hamiltonianOneForm Ks Kt z (v z))))
    (hdu : Tendsto (fun n ↦ fderiv ℝ (u n) z) l (𝓝 (fderiv ℝ v z))) :
    Tendsto (fun n ↦ ω.floerEnergyDensity (Ks' n) (Kt' n) (u n) z) l
      (𝓝 (ω.floerEnergyDensity Ks Kt v z)) := by
  have hc := ω.continuousAt_apply_sub_stdComplexLine
    (y := (ω.hamiltonianOneForm Ks Kt z (v z), fderiv ℝ v z))
    (L := fun p : (ℝ × ℝ →L[ℝ] V) × (ℝ × ℝ →L[ℝ] V) ↦ p.2) (X := Prod.fst) continuousAt_snd
    continuousAt_fst
  simpa only [floerEnergyDensity_def, perturbedFDeriv_eq_sub, Function.comp_def] using
    hc.tendsto.comp (hX.prodMk_nhds hdu)

/-- **Locally uniform convergence of the energy densities.** If `uₙ → v` and `duₙ → dv` locally
uniformly on an open set `U` on which `v` and `dv` are continuous, and `X_K` is jointly continuous
at the points `(z, v z)` of the graph of `v` over `U`, then the Floer energy densities of the `uₙ`
converge to that of `v` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity (ω : SymplecticForm V) {ι : Type*}
    {l : Filter ι} {u : ι → ℝ × ℝ → V} {v : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hv : ContinuousOn v U) (hdv : ContinuousOn (fderiv ℝ v) U)
    (hX : ∀ z ∈ U, ContinuousAt (uncurry (ω.hamiltonianOneForm Ks Kt)) (z, v z))
    (hu : TendstoLocallyUniformlyOn u v l U)
    (hdu : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) l U) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u n))
      (ω.floerEnergyDensity Ks Kt v) l U := by
  -- The energy density of `w` at `z` is `G (z, w z, dw z)`, for a map `G` continuous at the
  -- points of the graph of `(v, dv)` over `U`.
  set G : (ℝ × ℝ) × V × (ℝ × ℝ →L[ℝ] V) → ℝ := fun p ↦
    ω ((p.2.2 - ω.hamiltonianOneForm Ks Kt p.1 p.2.1) stdComplexLineReal)
      ((p.2.2 - ω.hamiltonianOneForm Ks Kt p.1 p.2.1) stdComplexLineImag)
  have hG (w : ℝ × ℝ → V) : ω.floerEnergyDensity Ks Kt w = fun z ↦ G (z, w z, fderiv ℝ w z) := by
    funext z
    simp only [G, floerEnergyDensity_def, perturbedFDeriv_eq_sub]
  simp only [hG]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hu hdu ⊢
  intro C hCU hC
  refine IsCompact.comp_tendstoUniformlyOn (f := fun z ↦ (z, v z, fderiv ℝ v z))
    (hC.image_of_continuousOn ((continuousOn_id.prodMk (hv.prodMk hdv)).mono hCU)) ?_
    ((hu C hCU hC).prodMk_same (hdu C hCU hC)).graph
  rintro _ ⟨z, hz, rfl⟩
  exact ω.continuousAt_apply_sub_stdComplexLine continuousAt_snd.snd
    (ContinuousAt.comp (g := uncurry (ω.hamiltonianOneForm Ks Kt))
      (f := fun p : (ℝ × ℝ) × V × (ℝ × ℝ →L[ℝ] V) ↦ (p.1, p.2.1)) (hX z (hCU hz))
      (continuousAt_fst.prodMk continuousAt_snd.fst))

/-- **Lower semicontinuity of the Floer energy.** Let `K'ₙ` be perturbation data varying with the
index, and `uₙ` maps whose Floer energy densities for `K'ₙ` are almost everywhere measurable on a
measurable set `S`. If `X_{K'ₙ}(z, uₙ z) → X_K(z, v z)` and `duₙ(z) → dv(z)` for `z ∈ S`, then the
energy of `v` for `K` over `S` is at most the lower limit of the energies of the `uₙ`. For data
`K'ₙ = K` that do not vary, the first hypothesis holds when `X_K(z, ·)` is continuous at `v z` and
`uₙ(z) → v(z)`. -/
theorem setLIntegral_floerEnergyDensity_le_liminf (ω : SymplecticForm V)
    {S : Set (ℝ × ℝ)} {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hS : MeasurableSet S)
    (hX : ∀ z ∈ S, Tendsto (fun n ↦ ω.hamiltonianOneForm (Ks' n) (Kt' n) z (u n z)) atTop
      (𝓝 (ω.hamiltonianOneForm Ks Kt z (v z))))
    (hmeas : ∀ n, AEMeasurable
      (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (Ks' n) (Kt' n) (u n) z)) (volume.restrict S))
    (hdu : ∀ z ∈ S, Tendsto (fun n ↦ fderiv ℝ (u n) z) atTop (𝓝 (fderiv ℝ v z))) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤
      liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal
        (ω.floerEnergyDensity (Ks' n) (Kt' n) (u n) z)) atTop := by
  have hlim (z : ℝ × ℝ) (hz : z ∈ S) :
      Tendsto (fun n ↦ ENNReal.ofReal (ω.floerEnergyDensity (Ks' n) (Kt' n) (u n) z)) atTop
        (𝓝 (ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z))) :=
    ENNReal.tendsto_ofReal (ω.tendsto_floerEnergyDensity (hX z hz) (hdu z hz))
  calc ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z)
      = ∫⁻ z in S, liminf (fun n ↦
          ENNReal.ofReal (ω.floerEnergyDensity (Ks' n) (Kt' n) (u n) z)) atTop :=
        setLIntegral_congr_fun hS fun z hz ↦ ((hlim z hz).liminf_eq).symm
    _ ≤ _ := lintegral_liminf_le' hmeas

/-- **Lower semicontinuity of the energy for a family of data.** If parameters `p_n → p₀` and `C¹`
maps `u_n → v` in `C¹`, locally uniformly on `U`, then the energy of `v` at `p₀` over a measurable
`S ⊆ U` is at most the `liminf` of the energies of `u_n` at `p_n`. -/
theorem setLIntegral_floerEnergyDensity_le_liminf_family (ω : SymplecticForm V) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → V → ℝ}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) {C : Set P} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ)) {p : ℕ → P} (hp : ∀ n, p n ∈ C)
    {p₀ : P} (hp₀ : p₀ ∈ C) (hpp₀ : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) {v : ℝ × ℝ → V}
    (hconv : TendstoLocallyUniformlyOn u v atTop U)
    (hdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U)
    {S : Set (ℝ × ℝ)} (hSU : S ⊆ U) (hS : MeasurableSet S) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v z) ≤
      liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal
        (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) z)) atTop := by
  have hX := ω.contDiffOn_hamiltonianOneForm_family (Ks := Ks) (Kt := Kt) (n := 1) hW hKs hKt
  have hm (n : ℕ) : MapsTo (Prod.mk (p n)) U W := fun _ hz ↦ hCU ⟨hp n, hz⟩
  -- The Hamiltonian terms converge pointwise, as `X` is continuous in the parameter too.
  refine ω.setLIntegral_floerEnergyDensity_le_liminf (Ks' := fun n ↦ Ks (p n))
    (Kt' := fun n ↦ Kt (p n)) hS (fun z hz ↦ ?_) (fun n ↦ ?_)
    fun z hz ↦ hdconv.tendsto_at (hSU hz)
  · exact (hX.continuousOn.continuousAt ((hW.prod isOpen_univ).mem_nhds
      ⟨hCU ⟨hp₀, hSU hz⟩, mem_univ _⟩)).tendsto.comp
        ((hpp₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hconv.tendsto_at (hSU hz)))
  · exact (((ω.continuousOn_floerEnergyDensity hU (hu n)
      ((hKs.of_le one_le_two).comp_prodMap_prodMk_right (hm n))
      ((hKt.of_le one_le_two).comp_prodMap_prodMk_right (hm n))).aemeasurable
        hU.measurableSet).ennreal_ofReal).mono_set hSU

/-- **The energy of a limit is at most the energies along the sequence.** Let `uₙ` be maps whose
energy densities are nonnegative on a measurable set `S` and integrable over `S`, with energies at
most `E`. If `uₙ → v` and `duₙ → dv` pointwise on `S`, and `X_K(z, ·)` is continuous at `v z` for
`z ∈ S`, then the energy density of `v` is integrable over `S` and the energy of `v` over `S` is at
most `E`. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_of_tendsto (ω : SymplecticForm V)
    {S : Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {E : ℝ} (hS : MeasurableSet S)
    (hX : ∀ z ∈ S, ContinuousAt (ω.hamiltonianOneForm Ks Kt z) (v z))
    (hnn : ∀ n, ∀ z ∈ S, 0 ≤ ω.floerEnergyDensity Ks Kt (u n) z)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) S)
    (hE : ∀ n, ∫ z in S, ω.floerEnergyDensity Ks Kt (u n) z ≤ E)
    (hu : ∀ z ∈ S, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hdu : ∀ z ∈ S, Tendsto (fun n ↦ fderiv ℝ (u n) z) atTop (𝓝 (fderiv ℝ v z))) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt v) S ∧
      ∫ z in S, ω.floerEnergyDensity Ks Kt v z ≤ E := by
  have hint' : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) S :=
    .of_forall hint
  have hnn' : ∀ᶠ n in atTop, 0 ≤ᵐ[volume.restrict S] ω.floerEnergyDensity Ks Kt (u n) :=
    .of_forall fun n ↦ ae_restrict_of_forall_mem hS (hnn n)
  have hlim := ae_restrict_of_forall_mem (μ := volume) hS fun z hz ↦
    ω.tendsto_floerEnergyDensity (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt)
      ((hX z hz).tendsto.comp (hu z hz)) (hdu z hz)
  have hE' : ∃ᶠ n in atTop, ∫ z in S, ω.floerEnergyDensity Ks Kt (u n) z ≤ E := .of_forall hE
  exact ⟨TauCeti.integrable_of_tendsto_of_integral_le hint' hnn' hlim hE',
    TauCeti.integral_le_of_tendsto_of_integral_le hint' hnn' hlim hE'⟩

/-- On an open set `W` of pairs `(p, z)` of a parameter and a domain point, the curvature of a
family of perturbations `K_p`, jointly `C¹` on `W × V`, is continuous on `W × V`. -/
theorem continuousOn_hamiltonianCurvature_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {Ks Kt : P → ℝ × ℝ → V → ℝ}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 1 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry (uncurry Kt)) (W ×ˢ univ)) :
    ContinuousOn (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianCurvature (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) (W ×ˢ univ) := by
  have hWV := hW.prod (isOpen_univ (X := V))
  -- The domain derivatives of `K_p` are restrictions of its joint derivative.
  have hslice (K : P → ℝ × ℝ → V → ℝ) (hK : ContDiffOn ℝ 1 (uncurry (uncurry K)) (W ×ˢ univ))
      {q : (P × (ℝ × ℝ)) × V} (hq : q ∈ W ×ˢ (univ : Set V)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K q.1.1 w q.2) q.1.2 v =
        fderiv ℝ (uncurry (uncurry K)) q ((0, v), 0) := by
    have hd := ((hK.differentiableOn one_ne_zero q hq).differentiableAt
      (hWV.mem_nhds hq)).hasFDerivAt
    have hg : HasFDerivAt (fun w : ℝ × ℝ ↦ (((q.1.1, w), q.2) : (P × (ℝ × ℝ)) × V))
        (((0 : ℝ × ℝ →L[ℝ] P).prod (.id ℝ _)).prod 0) q.1.2 :=
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _)
    exact congrArg (· v) (hd.comp q.1.2 hg).fderiv
  have hD (K : P → ℝ × ℝ → V → ℝ) (hK : ContDiffOn ℝ 1 (uncurry (uncurry K)) (W ×ˢ univ)) :=
    hK.continuousOn_fderiv_of_isOpen hWV le_rfl
  have hX := (ω.contDiffOn_hamiltonianOneForm_family (n := 0) hW (by simpa using hKs)
    (by simpa using hKt)).continuousOn
  refine (((hD Kt hKt).clm_apply (continuousOn_const (c := ((0, stdComplexLineReal), 0)))).sub
    ((hD Ks hKs).clm_apply (continuousOn_const (c := ((0, stdComplexLineImag), 0))))).sub
      (ω.continuousOn_apply_comp (hX.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
        (hX.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))) |>.congr fun q hq ↦ ?_
  simp only [hamiltonianCurvature_def, poissonBracket_def, hslice Ks hKs hq, hslice Kt hKt hq,
    hamiltonianOneForm_apply, one_smul, zero_smul, add_zero, zero_add, Pi.sub_apply]

/-- For perturbation data that is `C¹` over an open set `U` of the domain, the curvature evaluated
along a map continuous on `U` is continuous on `U`. -/
theorem continuousOn_hamiltonianCurvature_comp (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) :
    ContinuousOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) U := by
  -- Regard the data as a family which does not depend on its parameter in `ℝ`.
  exact (ω.continuousOn_hamiltonianCurvature_family (P := ℝ) (Ks := fun _ ↦ Ks)
    (Kt := fun _ ↦ Kt) (isOpen_univ.prod hU) (hKs.comp_prodMap_snd univ)
    (hKt.comp_prodMap_snd univ)).comp
    ((continuousOn_const (c := (0 : ℝ)).prodMk continuousOn_id).prodMk hu)
    fun _ hz ↦ ⟨⟨mem_univ _, hz⟩, mem_univ _⟩

/-- For `C¹` perturbation data, the curvature evaluated along a continuous map is continuous. -/
theorem continuous_hamiltonianCurvature_comp (ω : SymplecticForm V) (hu : Continuous u)
    (hKs : ContDiff ℝ 1 (uncurry Ks)) (hKt : ContDiff ℝ 1 (uncurry Kt)) :
    Continuous fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z) :=
  continuousOn_univ.mp <| ω.continuousOn_hamiltonianCurvature_comp isOpen_univ hu.continuousOn
    (by simpa using hKs.contDiffOn) (by simpa using hKt.contDiffOn)

/-- **The energy identity on a rectangle.** For a map `u` and perturbation data that are `C¹` over
an open neighbourhood of a rectangle `[a₁, b₁] × [a₂, b₂]`, the integral of the Floer energy
density over the rectangle is the symplectic area, plus the integral of the pulled-back one-form
`K(u) = K_s(u) ds + K_t(u) dt` over the positively oriented boundary, minus the integral of the
curvature `R_K(u)`. -/
theorem integral_floerEnergyDensity (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) {a b : ℝ × ℝ} (hab : a ≤ b)
    (habU : Icc a b ⊆ U) :
    ∫ z in Icc a b, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc a b, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        ((∫ s in a.1..b.1, Ks (s, a.2) (u (s, a.2))) + (∫ t in a.2..b.2, Kt (b.1, t) (u (b.1, t))) -
          (∫ s in a.1..b.1, Ks (s, b.2) (u (s, b.2))) -
          ∫ t in a.2..b.2, Kt (a.1, t) (u (a.1, t))) -
        ∫ z in Icc a b, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The pulled-back components `K_s(u)` and `K_t(u)`, to which Green's theorem applies.
  have hmem {z : ℝ × ℝ} (hz : z ∈ U) : (z, u z) ∈ U ×ˢ (univ : Set V) := ⟨hz, mem_univ _⟩
  have hf : ContDiffOn ℝ 1 (fun w ↦ Kt w (u w)) U :=
    hKt.comp (contDiffOn_id.prodMk hu) fun _ hz ↦ hmem hz
  have hg : ContDiffOn ℝ 1 (fun w ↦ Ks w (u w)) U :=
    hKs.comp (contDiffOn_id.prodMk hu) fun _ hz ↦ hmem hz
  have hKdiff {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ)) {z : ℝ × ℝ}
      (hz : z ∈ U) : DifferentiableAt ℝ (uncurry K) (z, u z) :=
    (hK.differentiableOn one_ne_zero _ (hmem hz)).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds (hmem hz))
  have hderiv : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
      fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag) (Icc a b) :=
    integrableOn_fderiv_sub_fderiv_Icc hU hg hf habU
  -- The remaining terms of the pointwise identity are integrable.
  have hdu' : ContinuousOn (fderiv ℝ u) (Icc a b) :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono habU
  have harea : IntegrableOn
      (fun z ↦ ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) (Icc a b) :=
    (ω.continuousOn_apply_comp (hdu'.clm_apply continuousOn_const)
      (hdu'.clm_apply continuousOn_const)).integrableOn_compact isCompact_Icc
  have hcurv : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (Icc a b) :=
    ((ω.continuousOn_hamiltonianCurvature_comp hU hu.continuousOn hKs hKt).mono
      habU).integrableOn_compact isCompact_Icc
  have hsum : IntegrableOn (fun z ↦
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) +
        (fderiv ℝ (fun w ↦ Kt w (u w)) z stdComplexLineReal -
          fderiv ℝ (fun w ↦ Ks w (u w)) z stdComplexLineImag)) (Icc a b) :=
    harea.add hderiv
  rw [setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ω.floerEnergyDensity_eq
      ((hu.differentiableOn one_ne_zero z (habU hz)).differentiableAt (hU.mem_nhds (habU hz)))
      (hKdiff hKs (habU hz)) (hKdiff hKt (habU hz)),
    integral_sub hsum hcurv, integral_add harea hderiv, stdComplexLineReal_eq,
    stdComplexLineImag_eq, integral_fderiv_sub_fderiv_Icc hU hg hf hab habU]

/-- **Monotonicity of the energy in the domain.** If `u` solves the Floer equation on a measurable
set `t` for almost complex structures `J z` tamed by `ω`, and the Floer energy density is
integrable on `t`, then the energy over every subset `s` of `t` is at most the energy over `t`. -/
theorem setIntegral_floerEnergyDensity_mono_set (ω : SymplecticForm V) {s t : Set (ℝ × ℝ)}
    (hst : s ⊆ t) (ht : MeasurableSet t) (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) t)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ t, ω.Tames (J z))
    (h : ∀ z ∈ t, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫ z in s, ω.floerEnergyDensity Ks Kt u z ≤ ∫ z in t, ω.floerEnergyDensity Ks Kt u z :=
  setIntegral_mono_set hint
    (ae_restrict_of_forall_mem ht fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (h z hz))
    (Eventually.of_forall hst)

/-- **The energy controls the perturbed derivative in `L²`.** Let `u` solve the Floer equation on
a measurable set `U` for domain-dependent almost complex structures `J z` satisfying
`c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` on `U`, with `0 < c`. Then the integral over `U` of
`‖∂_s u - X_{K_s}‖² + ‖∂_t u - X_{K_t}‖²` is at most `(1 + M²) / c` times the energy over `U`.
No measurability of the integrands is assumed. -/
theorem setLIntegral_norm_sq_add_norm_sq_perturbedFDeriv_le (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) {J : ℝ × ℝ → AlmostComplexStructure V} {c M : ℝ}
    (hc : 0 < c) (hJc : ∀ z ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ U, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (h : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in U, ENNReal.ofReal (‖ω.perturbedFDeriv Ks Kt u z stdComplexLineReal‖ ^ 2 +
        ‖ω.perturbedFDeriv Ks Kt u z stdComplexLineImag‖ ^ 2) ≤
      ENNReal.ofReal ((1 + M ^ 2) / c) *
        ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hU fun z hz => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  exact ω.mul_norm_sq_add_norm_sq_perturbedFDeriv_le_mul_floerEnergyDensity hc.le (hJc z hz)
    (hJM z hz) (h z hz)

variable {U : Set (ℝ × ℝ)} {s : ℝ}

/-- **A slice of at most average energy.** Let `u` and the perturbation data `Ks`, `Kt` be `C¹`
over an open set `U` containing the rectangle `[s, s + h] × [0, 1]`, with `h > 0`. Then some slice
`σ ∈ [s, s + h]` has energy at most the average energy of the rectangle:
`h ∫₀¹ e(σ, t) dt ≤ ∫_{[s, s + h] × [0, 1]} e`. -/
theorem exists_mem_Icc_mul_setIntegral_floerEnergyDensity_le (ω : SymplecticForm V)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) {h : ℝ} (hh : 0 < h)
    (hR : Icc s (s + h) ×ˢ Icc (0 : ℝ) 1 ⊆ U) :
    ∃ σ ∈ Icc s (s + h), h * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity Ks Kt u (σ, t) ≤
      ∫ z in Icc s (s + h) ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z := by
  simpa only [add_sub_cancel_left] using exists_mem_Icc_mul_setIntegral_slice_le_setIntegral_rect
    (lt_add_of_pos_right s hh)
    (ω.integrableOn_floerEnergyDensity hU hu hKs hKt (isCompact_Icc.prod isCompact_Icc) hR)

end Integral

end TauCeti.SymplecticForm
