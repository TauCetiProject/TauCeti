/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The energy identity on the pair of pants

Let `K` be a `C¹` Hamiltonian perturbation datum on the pair of pants `S = ℂ ∖ {0, 1}` which is
`H_q(t) dt` beyond some height `T₀` on each of its three ends, for continuous period-one
Hamiltonians `H_q`, and let `u` be a `C²` map from `S` to a symplectic vector space `(V, ω)`.
Assume that on each end `q` the actions `A_{H_q}` of the loops `t ↦ u(φ_q(s, t))`
(`TauCeti.SymplecticForm.hamiltonianAction`) converge to a limit `A_q` as the signed longitudinal
coordinate `±s` tends to infinity. This file proves the energy identity of the pair-of-pants
product,

`E(u) = A₀ + A₁ - A_∞ - ∫_S R_K(u)`,

where `E(u)` is the integral of the Floer energy density and `R_K` is the curvature of `K`. It
holds when the energy density and the curvature term are integrable, and also when the energy
density is merely nonnegative, as it is for a solution of the Floer equation, and the curvature
term is integrable; then the energy is finite. The two positive ends at `0` and `1` are the inputs
and the negative end at `∞` is the output. The actions cap each loop by the cone over it, which
fixes the area convention. Two caps of a loop differ by a sphere, and every sphere in `V` has area
zero because the symplectic form of a vector space is exact, `ω = dλ`. So the actions do not
depend on the caps, and the spherical correction `ω(A)` of a product coefficient vanishes.

Below the height `T₀`, `K` is only required to be `C¹`; beyond `T₀` it must equal `H_q(t) dt`.
The identity therefore covers the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation`, the family obtained from it by inserting continuation
necks on the ends, and its sums with compactly supported variations of the Hamiltonian term in the
core of `S`, such as the variations used to achieve transversality.

The counterpart for a manifold target `(M, ω)`, where `ω` need not be exact and the symplectic
area `∫ u^*ω` stays a separate term, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold`. Both files share the
smooth truncation cutoff `TauCeti.Floer.truncationCutoff` from
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff`.

## Main results

* `SymplecticForm.integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm`:
  the energy identity for an integrable energy density, in terms of the limits of the end-loop
  actions.
* `SymplecticForm.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm`,
  `SymplecticForm.integrable_floerEnergyDensity_of_eq_smul_endAngularForm`: the energy identity
  for a nonnegative energy density, which is then integrable.
* `SymplecticForm.integral_floerEnergyDensity_pairOfPantsPerturbation_eq_sum_hamiltonianAction`:
  the energy identity for the pair-of-pants perturbation.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8, on perturbation data on
  surfaces with strip-like ends and their energy.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/- Proof outline. The proof does not need Stokes' theorem on the non-rectangular core of `S`.
Pointwise, the energy density plus the curvature is the exterior derivative of the one-form
`α = K(u) + λ(u)`, where `λₓ(v) = ½ ω(x, v)` is the primitive of `ω`
(`TauCeti.SymplecticForm.floerEnergyDensity_add_hamiltonianCurvature_eq`). Multiply by the smooth
cutoff `χ_T = ∏_q (1 - β(±s_q - T))` (`TauCeti.Floer.truncationCutoff`), which is compactly
supported in `S` and equal to `1` away from the parts `±s_q > T` of the ends. Integration by parts
on the plane gives `∫ χ_T (e + R_K(u)) = -∫ dχ_T ∧ α` for the energy density `e`. The two-form
`dχ_T ∧ α` is supported in the collars `T ≤ ±s_q ≤ T + 1`, where `K = H_q dt` once `T ≥ T₀`.
Transported to the coordinates of the ends, the collar integrals are the averages
`±∫ β'(±s - T) A_{H_q}(s) ds` of the loop actions. Letting `T → ∞`, dominated convergence and the
convergence of the actions give the identity. For a nonnegative energy density, monotone
convergence replaces dominated convergence on the energy side, since `χ_T` increases with `T`. -/

section Parts

variable {K : ℂ → V → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → V}

/-- The `ds` component `K_s(u) + ½ ω(u, ∂_s u)` of the one-form `α = K(u) + λ(u)` on the pair of
pants, in the global coordinate. -/
private noncomputable def primitiveS (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  K (Complex.equivRealProdCLM.symm z) (u z) 1 +
    1 / 2 * ω (u z) (fderiv ℝ u z stdComplexLineReal)

/-- The `dt` component `K_t(u) + ½ ω(u, ∂_t u)` of the one-form `α = K(u) + λ(u)` on the pair of
pants, in the global coordinate. -/
private noncomputable def primitiveT (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  K (Complex.equivRealProdCLM.symm z) (u z) Complex.I +
    1 / 2 * ω (u z) (fderiv ℝ u z stdComplexLineImag)

omit [FiniteDimensional ℝ V] in
/-- The perturbation evaluated along a `C¹` map is `C¹` on the thrice-punctured sphere. -/
private theorem contDiffAt_perturbation_comp
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hu : ContDiffAt ℝ 1 u z) (v : ℂ) :
    ContDiffAt ℝ 1 (fun z ↦ K (Complex.equivRealProdCLM.symm z) (u z) v) z :=
  (hK _ hz (u z) v).comp (f := fun z ↦ (z, u z)) z (contDiffAt_id.prodMk hu)

private theorem contDiffOn_primitiveS (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) :
    ContDiffOn ℝ 1 (primitiveS ω K u) thricePuncturedSphereReal := fun z hz ↦ by
  have hu' := hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  exact ((contDiffAt_perturbation_comp hK hz (hu'.of_le one_le_two) 1).add
    (contDiffAt_const.mul (ω.toBilinForm.toContinuousBilinearMap.contDiffAt_bilinear_fderiv_apply
      hu' _))).contDiffWithinAt

private theorem contDiffOn_primitiveT (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) :
    ContDiffOn ℝ 1 (primitiveT ω K u) thricePuncturedSphereReal := fun z hz ↦ by
  have hu' := hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  exact ((contDiffAt_perturbation_comp hK hz (hu'.of_le one_le_two) _).add
    (contDiffAt_const.mul (ω.toBilinForm.toContinuousBilinearMap.contDiffAt_bilinear_fderiv_apply
      hu' _))).contDiffWithinAt

/-- On the thrice-punctured sphere, the energy density plus the curvature of the perturbation `K`
is the exterior derivative of `α = K(u) + λ(u)`. -/
private theorem floerEnergyDensity_add_hamiltonianCurvature_eq_primitive (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z +
      ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
        (u z) =
      fderiv ℝ (primitiveT ω K u) z stdComplexLineReal -
        fderiv ℝ (primitiveS ω K u) z stdComplexLineImag :=
  -- `primitiveS` and `primitiveT` are by definition the components of `α` in the general identity.
  ω.floerEnergyDensity_add_hamiltonianCurvature_eq
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    ((hK _ hz _ _).differentiableAt one_ne_zero)
    ((hK _ hz _ _).differentiableAt one_ne_zero)

/-- The two-form `dχ ∧ α` for the cutoff `χ` at height `T` and the one-form `α = K(u) + λ(u)`,
evaluated on `(∂_s, ∂_t)`. -/
private noncomputable def boundaryForm (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (u : ℝ × ℝ → V) (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ (truncationCutoff T) z stdComplexLineReal * primitiveT ω K u z -
    fderiv ℝ (truncationCutoff T) z stdComplexLineImag * primitiveS ω K u z

private theorem integrable_boundaryForm (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (T : ℝ) :
    Integrable (boundaryForm ω K u T) :=
  (integrable_fderiv_truncationCutoff_mul T _
    ((contDiffOn_primitiveT ω hK hu).continuousOn.locallyIntegrableOn
      isOpen_thricePuncturedSphereReal.measurableSet)).sub
    (integrable_fderiv_truncationCutoff_mul T _
    ((contDiffOn_primitiveS ω hK hu).continuousOn.locallyIntegrableOn
      isOpen_thricePuncturedSphereReal.measurableSet))

/-- **Integration by parts against the cutoff.** The energy density plus the curvature, weighted by
the cutoff at height `T`, integrates to minus the integral of `dχ ∧ α`, for the one-form
`α = K(u) + λ(u)`. -/
private theorem integral_truncationCutoff_mul_eq (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (T : ℝ) :
    ∫ z, truncationCutoff T z * (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z +
      ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
        (u z)) =
      -∫ z, boundaryForm ω K u T z := by
  have hS := contDiffOn_primitiveS ω hK hu
  have hT := contDiffOn_primitiveT ω hK hu
  have hχS : tsupport (truncationCutoff T) ⊆ thricePuncturedSphereReal := fun z hz ↦
    mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff hz
  calc _ = ∫ z, (truncationCutoff T z * fderiv ℝ (primitiveT ω K u) z stdComplexLineReal -
        truncationCutoff T z * fderiv ℝ (primitiveS ω K u) z stdComplexLineImag) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        by_cases hz : z ∈ thricePuncturedSphereReal
        · rw [floerEnergyDensity_add_hamiltonianCurvature_eq_primitive ω hK hu hz, mul_sub]
        · have h0 : truncationCutoff T z = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχS h)
          simp [h0]
    _ = _ := by
        rw [integral_sub (integrable_truncationCutoff_mul_fderiv T hT _)
          (integrable_truncationCutoff_mul_fderiv T hS _),
          integral_truncationCutoff_mul_fderiv T hT,
          integral_truncationCutoff_mul_fderiv T hS]
        simp only [boundaryForm]
        rw [integral_sub (integrable_fderiv_truncationCutoff_mul T _
          (hT.continuousOn.locallyIntegrableOn isOpen_thricePuncturedSphereReal.measurableSet))
          (integrable_fderiv_truncationCutoff_mul T _
            (hS.continuousOn.locallyIntegrableOn isOpen_thricePuncturedSphereReal.measurableSet))]
        ring

end Parts

section Ends

variable {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {u : ℝ × ℝ → V} {T₀ : ℝ}

omit [FiniteDimensional ℝ V] in
/-- **The boundary term in end coordinates.** On the end `q`, for `T ≥ 0` with `K = H_q dt`
beyond height `T₀ ≤ T`, the two-form `dχ ∧ α`, transported to the coordinates of the end with its
Jacobian, is `-±β'(±s - T) (H_q(t, u_q) + ½ ω(u_q, ∂_t u_q))` for `u_q = u ∘ φ_q`. -/
private theorem abs_det_mul_wedge_endChart (ω : SymplecticForm V)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {T : ℝ}
    (hT : 0 ≤ T) (hT₀ : T₀ ≤ T) {q : Puncture} {ζ : ℝ × ℝ} (hζ : 0 < q.endSign * ζ.1) :
    |(fderiv ℝ (endChart q) ζ).det| *
        (fderiv ℝ (truncationCutoff T) (endChart q ζ) stdComplexLineReal *
            primitiveT ω K u (endChart q ζ) -
          fderiv ℝ (truncationCutoff T) (endChart q ζ) stdComplexLineImag *
            primitiveS ω K u (endChart q ζ)) =
      -(q.endSign * deriv smoothTransition (q.endSign * ζ.1 - T) *
        (H q ζ.2 (u (endChart q ζ)) +
          1 / 2 * ω (u (endChart q ζ)) (fderiv ℝ (u ∘ endChart q) ζ stdComplexLineImag))) := by
  set L := fderiv ℝ (endChart q) ζ
  set x := u (endChart q ζ)
  have hw := endChart_mem_thricePuncturedSphereReal hζ.le
  have hφ : DifferentiableAt ℝ (endChart q) ζ := (hasFDerivAt_endChart q ζ).differentiableAt
  have hu₁ : DifferentiableAt ℝ u (endChart q ζ) :=
    (hu.differentiableOn (by norm_num) _ hw).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hw)
  -- The pulled-back one-form `α ∘ dφ` on `∂_t` is `K` in end coordinates plus `½ ω(u_q, ∂_t u_q)`.
  have hdu (e : ℝ × ℝ) : fderiv ℝ u (endChart q ζ) e =
      e.1 • fderiv ℝ u (endChart q ζ) stdComplexLineReal +
        e.2 • fderiv ℝ u (endChart q ζ) stdComplexLineImag := by
    simpa using (fderiv ℝ u (endChart q ζ) : ℝ × ℝ →ₗ[ℝ] V).apply_stdComplexLine e
  have hα : (L stdComplexLineImag).1 * primitiveS ω K u (endChart q ζ) +
      (L stdComplexLineImag).2 * primitiveT ω K u (endChart q ζ) =
        perturbationPullback (endChart q)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ x +
          1 / 2 * ω x (fderiv ℝ (u ∘ endChart q) ζ stdComplexLineImag) := by
    rw [fderiv_comp ζ hu₁ hφ, ContinuousLinearMap.comp_apply, hdu, perturbationPullback_apply]
    simp only [primitiveS, primitiveT, map_add, map_smul, smul_eq_mul]
    ring
  rw [abs_det_mul_fderiv_truncationCutoff_wedge_endChart hT hζ.le, hα]
  -- Where `β'(±s - T) ≠ 0`, the end coordinate satisfies `±s ≥ T ≥ T₀`, so `K = H_q dt` there.
  by_cases hs : T₀ ≤ q.endSign * ζ.1
  · rw [perturbationPullback_endChart_stdComplexLineImag_of_le (hKH q) (hH q) hs]
  · rw [smoothTransition.deriv_of_nonpos (by linarith)]
    ring

/-- On the end `q`, the integral over one period of `H_q(t, u_q) + ½ ω(u_q, ∂_t u_q)` is the
action of the loop `t ↦ u_q(s, t)`, for `u_q = u ∘ φ_q`. -/
private theorem integral_Ico_eq_hamiltonianAction (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {q : Puncture} {s : ℝ}
    (hs : 0 < q.endSign * s) :
    ∫ t in Ico (-1 / 2 : ℝ) (1 / 2), (H q t (u (endChart q (s, t))) +
        1 / 2 * ω (u (endChart q (s, t))) (fderiv ℝ (u ∘ endChart q) (s, t) stdComplexLineImag)) =
      ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t))) := by
  set x : ℝ → V := fun t ↦ u (endChart q (s, t)) with hx
  have huq (t : ℝ) : ContDiffAt ℝ 2 (u ∘ endChart q) (s, t) :=
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (endChart_mem_thricePuncturedSphereReal (z := (s, t)) hs.le))).comp (s, t)
      (contDiff_endChart q 2).contDiffAt
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (s, t)) stdComplexLineImag t := by
    simpa [stdComplexLineImag_eq] using HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  have hderiv (t : ℝ) : deriv x t = fderiv ℝ (u ∘ endChart q) (s, t) stdComplexLineImag :=
    (((huq t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hper : Periodic x 1 := fun t ↦ by simp only [x, endChart_add_one]
  -- The integrand is continuous and periodic, so its integral over any period is the same.
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦
    ((huq t).continuousAt).comp (continuous_const.prodMk continuous_id).continuousAt
  have hdxc : Continuous (deriv x) := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    simp only [funext hderiv]
    exact (((huq t).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
  have hHc : Continuous fun t ↦ H q t (x t) :=
    (hHc q).comp (continuous_id.prodMk hxc)
  have hωc : Continuous fun t ↦ ω (x t) (deriv x t) := ω.continuous_apply_comp hxc hdxc
  have hG : Periodic (fun t ↦ H q t (x t) + 1 / 2 * ω (x t) (deriv x t)) 1 := fun t ↦ by
    simp only [hper t, hper.deriv t, hH q t]
  calc _ = ∫ t in (-1 / 2 : ℝ)..(-1 / 2 + 1), (H q t (x t) + 1 / 2 * ω (x t) (deriv x t)) := by
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc,
          show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        simp only [hderiv]
        simp only [hx]
    _ = ∫ t in (0 : ℝ)..(0 + 1), (H q t (x t) + 1 / 2 * ω (x t) (deriv x t)) :=
        hG.intervalIntegral_add_eq _ _
    _ = _ := by
        rw [zero_add, intervalIntegral.integral_add (hHc.intervalIntegrable _ _)
          ((hωc.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
          hamiltonianAction_def, loopArea_def]
        ring

/-- **The boundary term on one end.** For `T ≥ 2` with `K = H_q dt` beyond height `T₀ ≤ T`, the
integral of `dχ ∧ α` over the end `q` is `-±∫ β'(±s - T) A_q(s) ds`, where `A_q(s)` is the action
of the loop `t ↦ u(φ_q(s, t))`; the weighted actions are integrable. -/
private theorem integral_image_endChart_boundaryForm (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T) (hT₀ : T₀ ≤ T)
    (q : Puncture) :
    ∫ z in endChart q '' endStrip q, boundaryForm ω K u T z =
        -(q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
          ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t)))) ∧
      Integrable fun s ↦ deriv smoothTransition (q.endSign * s - T) *
        ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t))) :=
  integral_image_endChart_eq_of_aeEq
    (fun ζ ↦ -(q.endSign * deriv smoothTransition (q.endSign * ζ.1 - T) *
      (H q ζ.2 (u (endChart q ζ)) +
        1 / 2 * ω (u (endChart q ζ)) (fderiv ℝ (u ∘ endChart q) ζ stdComplexLineImag))))
    (integrable_boundaryForm ω hK hu T).integrableOn
    ((ae_restrict_iff' (measurableSet_endStrip q)).2 <| ae_of_all _ fun ζ hζ ↦ by
      dsimp only
      rw [smul_eq_mul, boundaryForm]
      exact abs_det_mul_wedge_endChart ω hKH hH hu (by linarith) hT₀
        (endSign_mul_pos_of_mem_endStrip hζ))
    (by
      filter_upwards [ae_restrict_mem
        (measurableSet_lt measurable_const (measurable_const.mul measurable_id))] with s hs
      have hs' : 0 < q.endSign * s := by
        have : 1 / 2 < q.endSign * s := hs
        linarith
      rw [integral_neg, integral_const_mul, integral_Ico_eq_hamiltonianAction ω hH hHc hu hs']
      ring)
    <| ae_of_all _ fun s hs ↦ by
      have : q.endSign * s ≤ 1 / 2 := not_lt.1 hs
      simp [smoothTransition.deriv_of_nonpos (by linarith : q.endSign * s - T ≤ 0)]

omit [FiniteDimensional ℝ V] in
/-- Away from the three end strips the boundary term vanishes. -/
private theorem boundaryForm_eq_zero (ω : SymplecticForm V) {T : ℝ} (hT : 2 ≤ T) {z : ℝ × ℝ}
    (hz : z ∉ ⋃ q, endChart q '' endStrip q) : boundaryForm ω K u T z = 0 := by
  simp [boundaryForm, fderiv_truncationCutoff_eq_zero (by linarith : 1 / 2 ≤ T) hz]

/-- **The truncated energy identity.** For `T ≥ 2` with `K = H_q dt` beyond height `T₀ ≤ T`, the
energy density plus the curvature, weighted by the cutoff at height `T`, integrates to the signed
sum over the three ends of the actions `A_q(s)` of the loops `t ↦ u(φ_q(s, t))`, averaged against
`β'(±s - T)`. -/
private theorem integral_truncationCutoff_mul_eq_sum (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T) (hT₀ : T₀ ≤ T) :
    ∫ z, truncationCutoff T z * (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z +
      ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) =
      ∑ q, q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
        ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t))) := by
  rw [integral_truncationCutoff_mul_eq ω hK hu T,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ boundaryForm_eq_zero ω hT hz,
    integral_iUnion_fintype (fun q ↦ measurable_image_of_fderivWithin (measurableSet_endStrip q)
      (fun ζ _ ↦ (hasFDerivAt_endChart q ζ).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (injOn_endChart q))
      pairwise_disjoint_image_endChart
      fun q ↦ (integrable_boundaryForm ω hK hu T).integrableOn]
  simp only [fun q ↦ (integral_image_endChart_boundaryForm ω hK hKH hH hHc hu hT hT₀ q).1,
    Finset.sum_neg_distrib, neg_neg]

end Ends

section Limit

variable {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {u : ℝ × ℝ → V} {T₀ : ℝ}

/-- The energy density of a `C²` map is continuous on `S` for data which is `C¹` there. -/
private theorem continuousOn_floerEnergyDensity_thricePuncturedSphereReal (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) :
    ContinuousOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
  ω.continuousOn_floerEnergyDensity isOpen_thricePuncturedSphereReal (hu.of_le one_le_two)
    (fun p hp ↦ (hK p.1 hp.1 p.2 1).contDiffWithinAt)
    (fun p hp ↦ (hK p.1 hp.1 p.2 Complex.I).contDiffWithinAt)

/-- As the height tends to infinity, the actions on the ends averaged against `β'(±s - T)` tend to
the limiting actions. -/
private theorem tendsto_sum_integral_deriv_smoothTransition_mul (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) {A : Puncture → ℝ}
    (hA : ∀ q, Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (A q))) :
    Tendsto (fun T ↦ ∑ q, q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
      ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t)))) atTop
      (𝓝 (∑ q, q.endSign * A q)) :=
  tendsto_finsetSum _ fun q _ ↦ by
    have h := smoothTransition.tendsto_integral_deriv_mul_sub_mul
      (by simpa only [Puncture.inv_endSign] using hA q)
      (eventually_ge_atTop (max 2 T₀) |>.mono fun T hT ↦
        (integral_image_endChart_boundaryForm ω hK hKH hH hHc hu (le_of_max_le_left hT)
          (le_of_max_le_right hT) q).2)
    rw [abs_endSign, inv_one, one_mul] at h
    exact h.const_mul _

/-- **The energy identity for perturbations that are cylindrical on the ends.** Let `K` be a
perturbation datum on `S = ℂ ∖ {0, 1}` which is `C¹` jointly in the domain and target points, with
components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t`, and
which is `H_q(t) dt` beyond the height `T₀` on each end `q`, for continuous period-one
Hamiltonians `H_q`. Let `u` be a `C²` map from `S` to a symplectic vector space whose Floer energy
density and curvature term `R_K(u)` are integrable. Suppose that on each end `q` the actions of the
loops `t ↦ u(φ_q(s, t))` tend to `A_q` as `±s → ∞`. Then the energy of `u` is
`E = A₀ + A₁ - A_∞ - ∫ R_K(u)`.

On the compact part of `S` below the height `T₀` the datum is only required to be `C¹`: this
covers the pair-of-pants perturbation, its family with continuation necks, and its sums with
compactly supported variations. -/
theorem integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm
    (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {A : Puncture → ℝ}
    (hA : ∀ q, Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (A q))) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∑ q, q.endSign * A q - ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  set f : ℝ × ℝ → ℝ := fun z ↦ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z +
    ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)
  have hf : Integrable f := hE.add hR
  -- As `T → ∞`, the truncated energies tend to the full integral by dominated convergence.
  have hlhs := tendsto_integral_truncationCutoff_mul hf
  have heq : ∫ z, f z = ∑ q, q.endSign * A q :=
    tendsto_nhds_unique (hlhs.congr' (eventually_ge_atTop (max 2 T₀) |>.mono fun T hT ↦
      integral_truncationCutoff_mul_eq_sum ω hK hKH hH hHc hu (le_of_max_le_left hT)
        (le_of_max_le_right hT)))
      (tendsto_sum_integral_deriv_smoothTransition_mul ω hK hKH hH hHc hu hA)
  rw [← heq, integral_add hE hR]
  ring

/-- **The energy identity on the pair of pants.** Let `K` be the pair-of-pants perturbation of
period-one `C¹` Hamiltonians `H_q` on the ends of `S = ℂ ∖ {0, 1}`, with components
`K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t`, and let `u` be a
`C²` map from `S` to a symplectic vector space whose Floer energy density and curvature term
`R_K(u)` are integrable. Suppose that on each end `q` the actions of the loops
`t ↦ u(φ_q(s, t))` tend to `A_q` as `±s → ∞`. Then the energy of `u` is
`E = A₀ + A₁ - A_∞ - ∫ R_K(u)`: the actions at the two positive (input) ends minus the action at
the negative (output) end, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_eq_sum_hamiltonianAction
    (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {A : Puncture → ℝ}
    (hA : ∀ q, Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (A q))) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∑ q, q.endSign * A q - ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z
        (u z) :=
  integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm ω
    (fun _ hz x v ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v)
    (fun _ _ x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hu hE hR hA

/-- **The energy identity for a nonnegative energy density.** Under the hypotheses of
`integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm`, suppose that
the Floer energy density of `u` is nonnegative on `S`, as it is for a solution of the Floer
equation with tame almost complex structures. Then no integrability of the energy density is
needed: the energy of `u`, as a Lebesgue integral, is `E = A₀ + A₁ - A_∞ - ∫ R_K(u)`, and in
particular it is finite. -/
theorem lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {A : Puncture → ℝ}
    (hA : ∀ q, Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (A q))) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
      ENNReal.ofReal (∑ q, q.endSign * A q - ∫ z, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) := by
  have hKs (v : ℂ) : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := fun p hp ↦ (hK p.1 hp.1 p.2 v).contDiffWithinAt
  have he' : ContinuousOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
    continuousOn_floerEnergyDensity_thricePuncturedSphereReal ω hK hu
  have hr' := ω.continuousOn_hamiltonianCurvature_comp isOpen_thricePuncturedSphereReal
    hu.continuousOn (hKs 1) (hKs Complex.I)
  have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) + max 2 T₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hid (n : ℕ) : ∫ z, truncationCutoff (n + max 2 T₀) z * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∑ q, q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - (n + max 2 T₀)) *
        ω.hamiltonianAction (H q) (fun t ↦ u (endChart q (s, t)))) -
        ∫ z, truncationCutoff (n + max 2 T₀) z * ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
    rw [← integral_truncationCutoff_mul_eq_sum ω hK hKH hH hHc hu
      (by linarith [n.cast_nonneg (α := ℝ), le_max_left 2 T₀])
      (by linarith [n.cast_nonneg (α := ℝ), le_max_right 2 T₀]), eq_sub_iff_add_eq,
      ← integral_add (integrable_truncationCutoff_mul _ (he'.locallyIntegrableOn
        isOpen_thricePuncturedSphereReal.measurableSet))
        (integrable_truncationCutoff_mul _ (hr'.locallyIntegrableOn
        isOpen_thricePuncturedSphereReal.measurableSet))]
    simp only [mul_add]
  refine tendsto_nhds_unique
    (tendsto_ofReal_integral_truncationCutoff_mul (max 2 T₀)
      (ae_mem_thricePuncturedSphereReal.mono he)
      fun _ ↦ integrable_truncationCutoff_mul _ (he'.locallyIntegrableOn
        isOpen_thricePuncturedSphereReal.measurableSet)) ?_
  simp only [hid]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (((tendsto_sum_integral_deriv_smoothTransition_mul ω hK hKH hH hHc hu hA).comp hT).sub
      ((tendsto_integral_truncationCutoff_mul hR).comp hT))

/-- **A nonnegative energy density is integrable.** Under the hypotheses of
`lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm`, the Floer energy density of `u` is
integrable, so `integral_floerEnergyDensity_eq_sum_hamiltonianAction_of_eq_smul_endAngularForm`
applies to it. -/
theorem integrable_floerEnergyDensity_of_eq_smul_endAngularForm (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHc : ∀ q, Continuous (uncurry (H q)))
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {A : Puncture → ℝ}
    (hA : ∀ q, Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (A q))) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  refine ⟨?_, ?_⟩
  · -- The energy density is continuous on `S`, whose complement is null.
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
    exact (continuousOn_floerEnergyDensity_thricePuncturedSphereReal ω hK hu).aestronglyMeasurable
      isOpen_thricePuncturedSphereReal.measurableSet
  · rw [HasFiniteIntegral, lintegral_congr_ae (g := fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)) (by
        filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
        exact Real.eNorm_eq_ofReal (he z hz)),
      lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm ω hK hKH hH hHc hu he hR hA]
    exact ENNReal.ofReal_lt_top

end Limit

end TauCeti.SymplecticForm
