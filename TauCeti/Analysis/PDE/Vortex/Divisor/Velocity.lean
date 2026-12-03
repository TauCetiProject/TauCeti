/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
public import TauCeti.Analysis.PDE.Vortex.Gauge.Cohomology
public import TauCeti.Analysis.PDE.Vortex.Kernel.Tangent
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# The velocity of the family of plane vortices over the divisor space

For `c ∈ ℂᵐ`, `m ≥ 1`, the normalized vortex `y_c` (`TauCeti.Vortex.normalizedVortex`) is the
framed degree-`m` plane vortex whose zero divisor has the symmetric coordinates `c`, put in the
gauge whose section has the fixed winding phase at infinity. It depends smoothly on `c`, jointly in
the point (`TauCeti.Vortex.contDiff_normalizedVortex_uncurry`) and in every Sobolev space
(`TauCeti.Vortex.SobolevFieldSpace.contDiff_subRef_normalizedVortex`). This file computes its
velocity `∂_v y_c = w ↦ ∂_v (c ↦ y_c (w))` in a direction `v ∈ ℂᵐ`, in terms of the kernel of the
gauge-fixed operator `L_{y_c} = d₀* ⊕ d₁` and its divisor coordinates
`E : ker L_{y_c} ≃ ℂᵐ` (`TauCeti.Vortex.normalizedVortexKernelEquiv`, the divisor coordinates
`TauCeti.Vortex.gaugeFixedKernelEquivCoeff` at `y_c`), which identify the kernel
with the tangent space of `Sym^m ℂ` through the divisor variation
(`TauCeti.Vortex.IsDivisorVariation`):

`∂_v y_c = E⁻¹ v + d₀ u`

for a phase `u` in `H^(k+2)`
(`TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection`).
So the abstract identification of `ker L_{y_c}` with the tangent space of the divisor space is the
derivative of the family of vortices, up to an infinitesimal gauge transformation, collisions of
zeros included. In particular the velocity is an infinitesimal gauge transformation only when
`v = 0` (`TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_gaugeDirection_iff`): the normalized
family is transverse to the gauge orbits.

The proof assembles three facts about the velocity.

* **It solves the linearized equation.** For any jointly `C²` family of plane fields `F_q` that
  solve the vortex equation near a parameter `p`, the velocity `∂_v F_p` satisfies
  `d₁ ∂_v F_p = 0` at `F_p` (`TauCeti.Vortex.linearizedEquation_fderiv_eq_zero`): differentiate the
  equation in the parameter, swapping the parameter and spatial derivatives
  (`TauCeti.fderiv_fderiv_slice_apply_comm`).
* **It lies in every Sobolev space.** The coordinates of `y_c - x_m` form a smooth family in
  `H^s(ℂ)⁴`, whose continuous representatives
  (`TauCeti.Vortex.SobolevFieldSpace.toZeroAtInfty_subRef_apply`) therefore have parameter
  derivatives in `H^s(ℂ)` (`BesselPotentialSpace.fderiv_apply_mem_realSobolevFunctions`), so the
  velocity lies in
  `H^s(ℂ)⁴` for every `s` (`TauCeti.Vortex.fderiv_normalizedVortex_mem_sobolevFields`). With the
  first point, it is a cocycle of the deformation complex at `y_c`, so it differs from an element
  of `ker L_{y_c}` by a coboundary `d₀ u`
  (`TauCeti.Vortex.exists_sub_gaugeDirection_mem_gaugeFixedKernel`).
* **Its divisor variation is `v`.** The section of `y_c` is `H_c P_c`, with `P_c` the monic
  polynomial with lower coefficients `c` and `H_c` jointly smooth and nowhere zero. Its velocity is
  `∂_v H_c P_c + H_c R_v`, where `R_v = ∂_v P_c` is the polynomial with coefficients `v`
  (`TauCeti.Polynomial.fderiv_eval_monicOfCoeff_apply`), so its divisor variation is `R_v`
  (`TauCeti.Vortex.isDivisorVariation_fderiv_of_sectionValue_eq_mul`,
  `TauCeti.Vortex.isDivisorVariation_fderiv_normalizedVortex`). Coboundaries have divisor
  variation zero (`TauCeti.Vortex.isDivisorVariation_gaugeDirection`), and `E` is characterized by
  the divisor variation (`TauCeti.Vortex.gaugeFixedKernelEquivDegreeLT_eq_iff`).

**The gauge velocity.** The phase `u` is determined by the velocity: a `C²` phase tending to zero
at infinity whose infinitesimal gauge transformation lies in the kernel of `L_{y_c}` vanishes,
since it solves `d₀* d₀ u = -Δu + (|α|² / 4) u = 0`
(`TauCeti.Vortex.eq_zero_of_gaugeAdjoint_gaugeDirection_eq_zero`). So there is exactly one such
phase `u = u_c(v)`, the **gauge velocity** (`TauCeti.Vortex.gaugeVelocity`), with

`∂_v y_c = E⁻¹ v + d₀ u_c(v)`

(`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`,
`TauCeti.Vortex.gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel`). By uniqueness it is
real-linear in `v`, and it lies in every Sobolev space `H^s(ℂ)`, so it is smooth
(`TauCeti.Vortex.gaugeVelocity_mem_realSobolevFunctions`, `TauCeti.Vortex.contDiff_gaugeVelocity`).
Since `E⁻¹ v` is in Coulomb gauge, `d₀* E⁻¹ v = 0`, the gauge velocity is the decaying solution of
the gauge Laplacian equation `d₀* d₀ u = d₀* ∂_v y_c`
(`TauCeti.Vortex.gaugeAdjoint_gaugeDirection_gaugeVelocity`,
`TauCeti.Vortex.gaugeVelocity_eq_of_gaugeAdjoint_gaugeDirection_eq`), and it vanishes exactly when
the velocity is itself in the kernel of `L_{y_c}` (`TauCeti.Vortex.gaugeVelocity_eq_zero_iff`).
Along a moving divisor `σ`, the gauge velocities of `∂_s σ` and `∂_t σ` are the gauge part of the
defect of the moving vortices
(`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq`).

## Main definitions

* `TauCeti.Vortex.normalizedVortexKernelEquiv`: the divisor coordinates
  `E : ker L_{y_c} ≃ ℂᵐ` of the kernel of the gauge-fixed operator at `y_c`.
* `TauCeti.Vortex.gaugeVelocity`: the gauge velocity `u_c(v)`, real-linear in `v`.

## Main results

* `TauCeti.Vortex.isDivisorVariation_fderiv_normalizedVortex`: the velocity of `y_c` in the
  direction `v` has divisor variation the polynomial with coefficients `v`.
* `TauCeti.Vortex.fderiv_normalizedVortex_mem_sobolevFields`: the velocity of `y_c` lies in
  `H^s(ℂ)⁴` for every `s`.
* `TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection`: `∂_v y_c = E⁻¹ v + d₀ u`.
* `TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_gaugeDirection_iff`: `∂_v y_c` is an
  infinitesimal gauge transformation exactly when `v = 0`.
* `TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`:
  `∂_v y_c = E⁻¹ v + d₀ u_c(v)`.
* `TauCeti.Vortex.gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel`,
  `TauCeti.Vortex.gaugeVelocity_eq_of_gaugeAdjoint_gaugeDirection_eq`: the gauge velocity is the
  only decaying `C²` phase with `∂_v y_c - d₀ u ∈ ker L_{y_c}`, and the only decaying `C²` solution
  of `d₀* d₀ u = d₀* ∂_v y_c`.
* `TauCeti.Vortex.contDiff_gaugeVelocity`, `TauCeti.Vortex.gaugeVelocity_mem_realSobolevFunctions`:
  it is smooth and lies in every `H^s(ℂ)`.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* T. M. Samols, *Vortex scattering*, Comm. Math. Phys. 145 (1992), 149–179.
-/

public section

noncomputable section

open Complex Filter Topology Polynomial MeasureTheory Module TemperedDistribution
open scoped ContDiff BesselPotentialSpace

namespace TauCeti.Vortex

/-! ### The divisor variation of the velocity -/

section DivisorVariation

variable {m : ℕ}

open TauCeti.Polynomial in
/-- The section of the normalized vortex `y_c` is `g_c exp (u_c) P_c`. -/
private theorem sectionValue_normalizedVortex (c : Fin m → ℂ) (w : ℂ) :
    sectionValue (normalizedVortex c) w =
      ((polynomialGauge c w : ℂ) * (Real.exp (backgroundAmplitude (monicOfCoeff c).eval w +
        reducedSolution (monicOfCoeff c) w) : ℂ)) * (monicOfCoeff c).eval w := by
  rw [normalizedVortex_def, sectionValue_gaugeTransform, sectionValue_polynomialVortex, mul_assoc]

/-- The normalized vortices are differentiable in the divisor coordinates at every point. -/
theorem differentiableAt_normalizedVortex_apply (c : Fin m → ℂ) (w : ℂ) :
    DifferentiableAt ℝ (fun c' ↦ normalizedVortex c' w) c :=
  (contDiff_normalizedVortex_uncurry.differentiable (by simp) (c, w)).hasFDerivAt_slice_fst
    |>.differentiableAt

open TauCeti.Polynomial in
/-- **The velocity of the normalized vortices moves the divisor by its coordinates.** The
velocity `∂_v y_c` of the normalized vortices in the direction `v ∈ ℂᵐ` has divisor variation the
polynomial with coefficients `v`, the velocity of the monic polynomial `P_c` with lower
coefficients `c`. -/
theorem isDivisorVariation_fderiv_normalizedVortex (c v : Fin m → ℂ) :
    IsDivisorVariation (normalizedVortex c) (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v)
      ((Sym.coeffEquiv ℂ m).symm c : Multiset ℂ) ((degreeLTEquiv ℂ m).symm v) := by
  have hP : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ (monicOfCoeff p.1).eval p.2 :=
    (contDiff_eval_monicOfCoeff contDiff_fst contDiff_snd).restrict_scalars ℝ
  refine isDivisorVariation_fderiv_of_sectionValue_eq_mul
    (H := fun c' w ↦ (polynomialGauge c' w : ℂ) * (Real.exp (backgroundAmplitude
      (monicOfCoeff c').eval w + reducedSolution (monicOfCoeff c') w) : ℂ))
    (differentiableAt_normalizedVortex_apply c)
    ?_ (fun w ↦ mul_ne_zero (Circle.coe_ne_zero _) (by exact_mod_cast (Real.exp_pos _).ne'))
    sectionValue_normalizedVortex
    (fun w ↦ ((hasFDerivAt_eval_monicOfCoeff c w).restrictScalars ℝ).differentiableAt)
    (fun w ↦ ?_) ?_
  · exact (contDiff_polynomialGauge.mul (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      ((contDiff_parametric_backgroundAmplitude (f := fun c' ↦ (monicOfCoeff c').eval) hP).add
        contDiff_reducedSolution_monicOfCoeff)))).of_le (by simp)
  · rw [((hasFDerivAt_eval_monicOfCoeff c w).restrictScalars ℝ).fderiv,
      ContinuousLinearMap.coe_restrictScalars', ← (hasFDerivAt_eval_monicOfCoeff c w).fderiv,
      fderiv_eval_monicOfCoeff_apply]
  · rw [← Sym.toMonic_coeffEquiv_symm, Sym.coe_toMonic, ofMultiset_apply]

end DivisorVariation

/-! ### The velocity in the kernel of the gauge-fixed operator -/

section NormalizedVortex

open BesselPotentialSpace TauCeti.Polynomial

variable {m : ℕ}

/-- **The velocity of the normalized vortices lies in every Sobolev space.** The derivative
`w ↦ ∂_v y_c (w)` of the normalized vortices `y_c` in the divisor coordinates `c`, in the direction
`v`, lies in `H^s(ℂ)⁴` for every `s`. -/
theorem fderiv_normalizedVortex_mem_sobolevFields (hm : 0 < m) (c v : Fin m → ℂ) (s : ℝ) :
    (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) ∈ sobolevFields s := by
  refine sobolevFields_mono (le_max_left s 2) (mem_sobolevFields.2 fun j ↦ ?_)
  have hs : finrank ℝ ℂ < 2 * max s 2 := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith [le_max_right s 2]
  have hU : ContDiff ℝ ∞ fun c' ↦
      (SobolevFieldSpace.normalizedVortex hm default (max s 2) c').subRef j :=
    contDiff_pi.1 (SobolevFieldSpace.contDiff_subRef_normalizedVortex hm default
      (by positivity)) j
  have h := fderiv_apply_mem_realSobolevFunctions hs (hU.differentiable (by simp) c)
    (g := fun c' w ↦ normalizedVortex c' w j - referenceField default m w j)
    (fun c' w ↦ by
      rw [SobolevFieldSpace.toZeroAtInfty_subRef_apply hs, SobolevFieldSpace.coe_normalizedVortex])
    v
  convert h using 2 with w
  rw [fderiv_sub_const, (differentiableAt_normalizedVortex_apply c w).fderiv_piLp_apply]

/-- The velocity of the normalized vortices is smooth in the point. -/
private theorem contDiff_fderiv_normalizedVortex (c v : Fin m → ℂ) :
    ContDiff ℝ ∞ fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (w : ℂ) (c' : Fin m → ℂ) ↦ normalizedVortex c' w) :=
    contDiff_normalizedVortex_uncurry.comp (contDiff_snd.prodMk contDiff_fst)
  exact (h.fderiv contDiff_const le_rfl).clm_apply contDiff_const

/-- **The divisor coordinates of the kernel at a normalized vortex.** For `m ≥ 1`, the real-linear
isomorphism `E : ker L_{y_c} ≃ ℂᵐ` sending an element of the kernel of the gauge-fixed operator at
the normalized vortex `y_c` to the coefficients of its divisor variation: the divisor coordinates
`TauCeti.Vortex.gaugeFixedKernelEquivCoeff` at `y_c`. -/
def normalizedVortexKernelEquiv (hm : 0 < m) (c : Fin m → ℂ) :
    gaugeFixedKernel (normalizedVortex c) ≃ₗ[ℝ] (Fin m → ℂ) :=
  gaugeFixedKernelEquivCoeff (contDiff_normalizedVortex c)
    (fun w ↦ by simp [equation_normalizedVortex hm c w]) (tendsto_normSq_normalizedVortex hm c)
    (isZeroMultiplicity_sectionValue_normalizedVortex c)

/-- The divisor coordinates at `y_c` are `TauCeti.Vortex.gaugeFixedKernelEquivCoeff` at `y_c`. -/
theorem normalizedVortexKernelEquiv_def (hm : 0 < m) (c : Fin m → ℂ) :
    normalizedVortexKernelEquiv hm c =
      gaugeFixedKernelEquivCoeff (contDiff_normalizedVortex c)
        (fun w ↦ by simp [equation_normalizedVortex hm c w]) (tendsto_normSq_normalizedVortex hm c)
        (isZeroMultiplicity_sectionValue_normalizedVortex c) :=
  (rfl)

/-- **The divisor coordinates are the coefficients of the divisor variation.** An element `y` of
the kernel of `L_{y_c}` has divisor coordinates `v` exactly when the polynomial with coefficients
`v` is a divisor variation of `y` at the divisor with symmetric coordinates `c`. -/
theorem normalizedVortexKernelEquiv_eq_iff (hm : 0 < m) {c : Fin m → ℂ}
    {y : gaugeFixedKernel (normalizedVortex c)} {v : Fin m → ℂ} :
    normalizedVortexKernelEquiv hm c y = v ↔ IsDivisorVariation (normalizedVortex c) y
      ((Sym.coeffEquiv ℂ m).symm c : Multiset ℂ) ((degreeLTEquiv ℂ m).symm v) := by
  rw [normalizedVortexKernelEquiv_def, gaugeFixedKernelEquivCoeff_apply,
    ← LinearEquiv.eq_symm_apply, gaugeFixedKernelEquivDegreeLT_eq_iff]

/-- The kernel element with divisor coordinates `v` has divisor variation the polynomial with
coefficients `v`. -/
theorem isDivisorVariation_normalizedVortexKernelEquiv_symm (hm : 0 < m) (c v : Fin m → ℂ) :
    IsDivisorVariation (normalizedVortex c) ((normalizedVortexKernelEquiv hm c).symm v)
      ((Sym.coeffEquiv ℂ m).symm c : Multiset ℂ) ((degreeLTEquiv ℂ m).symm v) :=
  (normalizedVortexKernelEquiv_eq_iff hm).1 (LinearEquiv.apply_symm_apply _ v)

/-- In divisor coordinates the complex structure `J` of the kernel is multiplication by `i`. -/
@[simp]
theorem normalizedVortexKernelEquiv_symm_I_smul (hm : 0 < m) (c v : Fin m → ℂ) :
    (normalizedVortexKernelEquiv hm c).symm (I • v) =
      gaugeFixedKernelAlmostComplexStructure (normalizedVortex c)
        ((normalizedVortexKernelEquiv hm c).symm v) :=
  gaugeFixedKernelEquivCoeff_symm_I_smul _ _ _ _ v

/-- **The velocity of the normalized vortices is the kernel field of its divisor coordinates, up
to gauge.** Let `y_c` be the normalized vortex with divisor coefficients `c ∈ ℂᵐ`, `m ≥ 1`, and let
`E : ker L_{y_c} ≃ ℂᵐ` be the divisor coordinates of the kernel of its gauge-fixed operator
(`TauCeti.Vortex.normalizedVortexKernelEquiv`). For every direction `v ∈ ℂᵐ` and every `k ≥ 3`, the
velocity `∂_v y_c` of the family is the kernel field `E⁻¹ v` plus an infinitesimal gauge
transformation `d₀ u` with `u ∈ H^(k+2)` of class `C³`. -/
theorem exists_fderiv_normalizedVortex_eq_add_gaugeDirection (hm : 0 < m) {k : ℕ} (hk : 3 ≤ k)
    (c v : Fin m → ℂ) :
    ∃ u ∈ realSobolevFunctions ℂ (k + 2) 2, ContDiff ℝ 3 u ∧
      (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) =
        ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) +
          gaugeDirection (normalizedVortex c) u := by
  set δ := fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v
  have hsol := equation_normalizedVortex hm c
  -- The velocity is a cocycle of the deformation complex.
  have hcoc : δ ∈ deformationCocycles (normalizedVortex c) k := mem_deformationCocycles.2
    ⟨fderiv_normalizedVortex_mem_sobolevFields hm c v _,
      (contDiff_fderiv_normalizedVortex c v).of_le (by simp), fun w ↦
        linearizedEquation_fderiv_eq_zero
          (contDiff_normalizedVortex_uncurry.contDiffAt.of_le (by simp))
          (.of_forall fun c' ↦ equation_normalizedVortex hm c' w) v⟩
  obtain ⟨u, hu, hu3, hK⟩ := exists_sub_gaugeDirection_mem_gaugeFixedKernel hk
    (normalizedVortex_mem_framedFieldSpace hm default c _) (contDiff_normalizedVortex c).continuous
    hsol hcoc
  refine ⟨u, hu, hu3, ?_⟩
  -- Its harmonic representative has divisor variation `v`.
  have hdiv : IsDivisorVariation (normalizedVortex c) (δ - gaugeDirection (normalizedVortex c) u)
      ((Sym.coeffEquiv ℂ m).symm c : Multiset ℂ) ((degreeLTEquiv ℂ m).symm v) := by
    have h := (isDivisorVariation_fderiv_normalizedVortex c v).add
      ((isDivisorVariation_gaugeDirection _ hu3.continuous _).smul (-1))
    simpa [sub_eq_add_neg] using h
  have hE : (normalizedVortexKernelEquiv hm c).symm v = ⟨_, (Submodule.mem_inf.1 hK).left⟩ := by
    rw [LinearEquiv.symm_apply_eq, eq_comm, normalizedVortexKernelEquiv_eq_iff]
    exact hdiv
  rw [hE]
  simp

/-- **The normalized family is transverse to the gauge orbits.** For `m ≥ 1` and `k ≥ 3`, the
velocity `∂_v y_c` of the normalized vortices is an infinitesimal gauge transformation `d₀ u`, with
`u ∈ H^(k+2)` of class `C³`, only for `v = 0`. -/
theorem exists_fderiv_normalizedVortex_eq_gaugeDirection_iff (hm : 0 < m) {k : ℕ} (hk : 3 ≤ k)
    (c v : Fin m → ℂ) :
    (∃ u ∈ realSobolevFunctions ℂ (k + 2) 2, ContDiff ℝ 3 u ∧
      (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) =
        gaugeDirection (normalizedVortex c) u) ↔ v = 0 := by
  refine ⟨fun ⟨u', hu', hu'3, hδ'⟩ ↦ ?_, fun hv ↦ ⟨0, zero_mem _, contDiff_const, ?_⟩⟩
  · obtain ⟨u, hu, hu3, hδ⟩ := exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm hk c v
    set E := normalizedVortexKernelEquiv hm c
    -- `E⁻¹ v = d₀ (u' - u)` is a coboundary in the kernel of `L_{y_c}`, hence zero.
    have hB : (E.symm v : ℂ → EuclideanSpace ℝ (Fin 4)) ∈
        deformationCoboundaries (normalizedVortex c) k := by
      refine mem_deformationCoboundaries.2 ⟨u' - u, sub_mem hu' hu, hu'3.sub hu3, funext fun w ↦ ?_⟩
      rw [gaugeDirection_sub _ (hu'3.differentiable (by simp) w) (hu3.differentiable (by simp) w),
        ← congrFun hδ' w, congrFun hδ w]
      simp
    have h0 := eq_zero_of_mem_gaugeFixedKernel_of_mem_deformationCoboundaries (E.symm v).property hB
    simpa using congrArg E (Subtype.ext h0 : E.symm v = 0)
  · subst hv
    rw [gaugeDirection_zero]
    ext w : 1
    simp

end NormalizedVortex

/-! ### The gauge velocity -/

section GaugeVelocity

variable {m : ℕ}

/-- A phase `u` of `TauCeti.Vortex.exists_fderiv_normalizedVortex_eq_add_gaugeDirection` at the
Sobolev order `k = 3`. It is unique (`gaugeVelocityAux_eq`), so `gaugeVelocity` is linear. -/
private def gaugeVelocityAux (hm : 0 < m) (c v : Fin m → ℂ) : ℂ → ℝ :=
  (exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm le_rfl c v).choose

private theorem gaugeVelocityAux_spec (hm : 0 < m) (c v : Fin m → ℂ) :
    gaugeVelocityAux hm c v ∈ realSobolevFunctions ℂ ((3 : ℕ) + 2) 2 ∧
      ContDiff ℝ 3 (gaugeVelocityAux hm c v) ∧
      (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) =
        ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) +
          gaugeDirection (normalizedVortex c) (gaugeVelocityAux hm c v) :=
  (exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm le_rfl c v).choose_spec

private theorem fderiv_normalizedVortex_apply_eq_gaugeVelocityAux (hm : 0 < m)
    (c v : Fin m → ℂ) (z : ℂ) :
    fderiv ℝ (fun c' ↦ normalizedVortex c' z) c v =
      ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) z +
        gaugeDirection (normalizedVortex c) (gaugeVelocityAux hm c v) z := by
  simpa using congrFun (gaugeVelocityAux_spec hm c v).2.2 z

private theorem tendsto_gaugeVelocityAux (hm : 0 < m) (c v : Fin m → ℂ) :
    Tendsto (gaugeVelocityAux hm c v) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_of_mem_realSobolevFunctions
    (by rw [Complex.finrank_real_complex]; norm_num) (gaugeVelocityAux_spec hm c v).1
    (gaugeVelocityAux_spec hm c v).2.1.continuous

/-- The phase of `gaugeVelocityAux` is the only `C²` phase `u` tending to zero at infinity for
which `∂_v y_c - d₀ u` lies in the kernel of `L_{y_c}`. -/
private theorem gaugeVelocityAux_eq (hm : 0 < m) {c v : Fin m → ℂ} {u : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hlim : Tendsto u (cocompact ℂ) (𝓝 0))
    (hK : (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) -
      gaugeDirection (normalizedVortex c) u ∈ gaugeFixedKernel (normalizedVortex c)) :
    gaugeVelocityAux hm c v = u := by
  set x := normalizedVortex c
  set u₀ := gaugeVelocityAux hm c v
  have hu₀ : ContDiff ℝ 2 u₀ := (gaugeVelocityAux_spec hm c v).2.1.of_le (by norm_num)
  -- `d₀ (u₀ - u)` is the difference of two elements of the kernel of `L_x`.
  have hd : gaugeDirection x (u₀ - u) =
      ((fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) - gaugeDirection x u) -
        ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) := by
    funext z
    rw [gaugeDirection_sub x (hu₀.differentiable (by simp) z) (hu.differentiable (by simp) z)]
    simp only [Pi.sub_apply, fderiv_normalizedVortex_apply_eq_gaugeVelocityAux hm c v z]
    abel
  have hK' : gaugeDirection x (u₀ - u) ∈ gaugeFixedKernel x := by
    rw [hd]
    exact sub_mem hK (Subtype.prop _)
  refine sub_eq_zero.1 (eq_zero_of_gaugeAdjoint_gaugeDirection_eq_zero x (hu₀.sub hu)
    (by simpa only [sub_zero, Pi.sub_def] using (tendsto_gaugeVelocityAux hm c v).sub hlim)
    fun z ↦ ?_)
  simpa using congrArg (· 0) ((mem_gaugeFixedKernel.1 hK').2.2 z)

/-- **The gauge velocity of the normalized vortices.** For `m ≥ 1`, the velocity `∂_v y_c` of the
normalized vortices in a direction `v ∈ ℂᵐ` is the kernel field `E⁻¹ v` of its divisor coordinates
plus an infinitesimal gauge transformation `d₀ u`
(`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`). Among phases
tending to zero at infinity, `u` is unique
(`TauCeti.Vortex.gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel`): it is the solution
of the Coulomb condition `d₀* d₀ u = d₀* ∂_v y_c`
(`TauCeti.Vortex.gaugeVelocity_eq_of_gaugeAdjoint_gaugeDirection_eq`). This is the phase `u`, as a
real-linear function of the direction `v`. -/
def gaugeVelocity (hm : 0 < m) (c : Fin m → ℂ) : (Fin m → ℂ) →ₗ[ℝ] ℂ → ℝ where
  toFun := gaugeVelocityAux hm c
  map_add' v v' := by
    have hu := (gaugeVelocityAux_spec hm c v).2.1
    have hu' := (gaugeVelocityAux_spec hm c v').2.1
    refine gaugeVelocityAux_eq hm ((hu.add hu').of_le (by norm_num))
      (by simpa only [add_zero, Pi.add_def] using
        (tendsto_gaugeVelocityAux hm c v).add (tendsto_gaugeVelocityAux hm c v'))
      ?_
    convert Subtype.prop ((normalizedVortexKernelEquiv hm c).symm (v + v')) using 1
    funext z
    simp only [Pi.sub_apply, map_add, Submodule.coe_add, Pi.add_apply,
      gaugeDirection_add _ (hu.differentiable (by simp) z) (hu'.differentiable (by simp) z),
      fderiv_normalizedVortex_apply_eq_gaugeVelocityAux hm c v z,
      fderiv_normalizedVortex_apply_eq_gaugeVelocityAux hm c v' z]
    abel
  map_smul' t v := by
    have hu := (gaugeVelocityAux_spec hm c v).2.1
    refine gaugeVelocityAux_eq hm ((hu.const_smul t).of_le (by norm_num))
      (by simpa only [smul_zero, Pi.smul_def, RingHom.id_apply] using
        (tendsto_gaugeVelocityAux hm c v).const_smul t) ?_
    convert Subtype.prop ((normalizedVortexKernelEquiv hm c).symm (t • v)) using 1
    funext z
    simp only [Pi.sub_apply, map_smul, Submodule.coe_smul, Pi.smul_apply, gaugeDirection_smul,
      fderiv_normalizedVortex_apply_eq_gaugeVelocityAux hm c v z, RingHom.id_apply, smul_add]
    abel

/-- **The velocity of the normalized vortices in Coulomb gauge.** For `m ≥ 1`, the velocity
`∂_v y_c` of the normalized vortices is the kernel field `E⁻¹ v` of its divisor coordinates plus
the infinitesimal gauge transformation of the gauge velocity `u = gaugeVelocity hm c v`. -/
theorem fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity (hm : 0 < m)
    (c v : Fin m → ℂ) :
    (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) =
      ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) +
        gaugeDirection (normalizedVortex c) (gaugeVelocity hm c v) :=
  (gaugeVelocityAux_spec hm c v).2.2

/-- **Uniqueness of the gauge velocity.** For `m ≥ 1`, the gauge velocity is the only `C²` phase
`u` tending to zero at infinity such that `∂_v y_c - d₀ u` lies in the kernel of the gauge-fixed
operator at `y_c`. -/
theorem gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel (hm : 0 < m)
    {c v : Fin m → ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hlim : Tendsto u (cocompact ℂ) (𝓝 0))
    (hK : (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) -
      gaugeDirection (normalizedVortex c) u ∈ gaugeFixedKernel (normalizedVortex c)) :
    gaugeVelocity hm c v = u :=
  gaugeVelocityAux_eq hm hu hlim hK

/-- The gauge velocity lies in every Sobolev space `H^s(ℂ)`. -/
theorem gaugeVelocity_mem_realSobolevFunctions (hm : 0 < m) (c v : Fin m → ℂ) (s : ℝ) :
    gaugeVelocity hm c v ∈ realSobolevFunctions ℂ s 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  obtain ⟨u, hu, hu3, hδ⟩ :=
    exists_fderiv_normalizedVortex_eq_add_gaugeDirection hm (k := k + 3) (by omega) c v
  have hs : (finrank ℝ ℂ : ℝ) < 2 * (((k + 3 : ℕ) : ℝ) + 2) := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith [k.cast_nonneg (α := ℝ)]
  have heq : gaugeVelocity hm c v = u :=
    gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel hm (hu3.of_le (by norm_num))
      (tendsto_cocompact_of_mem_realSobolevFunctions hs hu hu3.continuous)
      (by rw [hδ, add_sub_cancel_right]; exact Subtype.prop _)
  rw [heq]
  exact realSobolevFunctions_mono (by norm_num) (by norm_num) (by push_cast; linarith) hu

/-- The gauge velocity is smooth. -/
theorem contDiff_gaugeVelocity (hm : 0 < m) (c v : Fin m → ℂ) :
    ContDiff ℝ ∞ (gaugeVelocity hm c v) :=
  contDiff_infty.2 fun n ↦ contDiff_of_mem_realSobolevFunctions (s := n + 2)
    (by rw [Complex.finrank_real_complex]; push_cast; linarith)
    (gaugeVelocity_mem_realSobolevFunctions hm c v _)
    (gaugeVelocityAux_spec hm c v).2.1.continuous

/-- The gauge velocity tends to zero at infinity. -/
theorem tendsto_gaugeVelocity (hm : 0 < m) (c v : Fin m → ℂ) :
    Tendsto (gaugeVelocity hm c v) (cocompact ℂ) (𝓝 0) :=
  tendsto_gaugeVelocityAux hm c v

/-- **The Coulomb condition.** For `m ≥ 1`, the gauge velocity `u` solves
`d₀* d₀ u = d₀* ∂_v y_c` at the normalized vortex `y_c`: the kernel field `E⁻¹ v` is in Coulomb
gauge. -/
theorem gaugeAdjoint_gaugeDirection_gaugeVelocity (hm : 0 < m) (c v : Fin m → ℂ) (z : ℂ) :
    gaugeAdjoint (normalizedVortex c)
        (gaugeDirection (normalizedVortex c) (gaugeVelocity hm c v)) z =
      gaugeAdjoint (normalizedVortex c)
        (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) z := by
  have hκ := mem_gaugeFixedKernel.1 ((normalizedVortexKernelEquiv hm c).symm v).prop
  have hd : ContDiff ℝ 2 (gaugeDirection (normalizedVortex c) (gaugeVelocity hm c v)) :=
    contDiff_gaugeDirection ((contDiff_normalizedVortex c).of_le (by simp))
      ((contDiff_gaugeVelocity hm c v).of_le (by simp))
  rw [fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm c v,
    gaugeAdjoint_add _ (hκ.1.differentiable (by simp) z) (hd.differentiable (by simp) z)]
  have h0 : gaugeAdjoint (normalizedVortex c)
      ((normalizedVortexKernelEquiv hm c).symm v : ℂ → EuclideanSpace ℝ (Fin 4)) z = 0 := by
    simpa using congrArg (· 0) (hκ.2.2 z)
  rw [h0, zero_add]

/-- **The gauge velocity solves the gauge Laplacian equation uniquely.** For `m ≥ 1`, the gauge
velocity is the only `C²` phase `u` tending to zero at infinity with `d₀* d₀ u = d₀* ∂_v y_c` at the
normalized vortex `y_c`. -/
theorem gaugeVelocity_eq_of_gaugeAdjoint_gaugeDirection_eq (hm : 0 < m) {c v : Fin m → ℂ}
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hlim : Tendsto u (cocompact ℂ) (𝓝 0))
    (h : ∀ z, gaugeAdjoint (normalizedVortex c) (gaugeDirection (normalizedVortex c) u) z =
      gaugeAdjoint (normalizedVortex c) (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) z) :
    gaugeVelocity hm c v = u := by
  set x := normalizedVortex c
  have hu₀ : ContDiff ℝ 2 (gaugeVelocity hm c v) := (contDiff_gaugeVelocity hm c v).of_le (by simp)
  refine sub_eq_zero.1 (eq_zero_of_gaugeAdjoint_gaugeDirection_eq_zero x (hu₀.sub hu)
    (by simpa only [sub_zero, Pi.sub_def] using (tendsto_gaugeVelocity hm c v).sub hlim) fun z ↦ ?_)
  have h₀ := gaugeAdjoint_gaugeDirection x (hu₀.contDiffAt (x := z))
  have h₁ := gaugeAdjoint_gaugeDirection x (hu.contDiffAt (x := z))
  have hC := gaugeAdjoint_gaugeDirection_gaugeVelocity hm c v z
  have hw : ContDiff ℝ 2 (gaugeVelocity hm c v - u) := hu₀.sub hu
  rw [gaugeAdjoint_gaugeDirection x hw.contDiffAt,
    hu₀.contDiffAt.laplacian_sub hu.contDiffAt, Pi.sub_apply]
  linear_combination -h₀ + h₁ + hC - h z

/-- For `m ≥ 1`, the gauge velocity in the direction `v` vanishes exactly when the velocity
`∂_v y_c` lies in the kernel of the gauge-fixed operator at `y_c`, that is, when it is in Coulomb
gauge. -/
theorem gaugeVelocity_eq_zero_iff (hm : 0 < m) (c v : Fin m → ℂ) :
    gaugeVelocity hm c v = 0 ↔
      (fun w ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' w) c v) ∈
        gaugeFixedKernel (normalizedVortex c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ gaugeVelocity_eq_of_sub_gaugeDirection_mem_gaugeFixedKernel hm
    contDiff_zero_fun tendsto_const_nhds (by rwa [gaugeDirection_zero, sub_zero])⟩
  rw [fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm c v, h, gaugeDirection_zero,
    add_zero]
  exact Subtype.prop _

end GaugeVelocity

end TauCeti.Vortex
