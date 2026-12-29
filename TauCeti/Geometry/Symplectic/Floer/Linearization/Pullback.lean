/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Geometry.Symplectic.Cayley.Tangent
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Instances.Real.TSupport

/-!
# The linearized Floer operator under holomorphic changes of domain coordinates

A Riemann surface with cylindrical ends, such as the pair of pants, carries no global coordinate,
and the Fredholm theory of the linearized Floer operator on it is assembled chart by chart: an
affine chart on the compact part, and the cylinder coordinates `(s, t)` on each end, where the
operator converges to a translation-invariant one. This file shows how the coordinate operators of
`TauCeti.Geometry.Symplectic.Floer.Linearization.Basic` change under a holomorphic change of domain
coordinates `φ : ℝ × ℝ → ℝ × ℝ`, so that the operator read in one chart can be compared with the
operator read in another.

Let `dφ_w` be complex linear, so that it is multiplication by a complex number `a + i b`, with
`(a, b) = dφ_w (1, 0)` and `det dφ_w = a² + b²`. The perturbation datum pulls back to
`φ^*K` (`TauCeti.Floer.perturbationPullback`), the almost complex structures to
`J(φ w, ·)`, the map to `u ∘ φ` and the direction to `ξ ∘ φ`. Then:

* **The nonlinear operator.** The Floer operator `F(u) = ∂ₛu - X_{K_s} + J (∂ₜu - X_{K_t})` of the
  pulled-back data is `(a - b J) F(u)(φ w)`
  (`TauCeti.SymplecticForm.floerOperator_perturbationPullback`). Multiplication by `a - b J` is
  multiplication by the complex conjugate of `a + i b` in the complex structure `J`. In
  particular the Floer equation `F(u) = 0` is preserved, as in
  `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_perturbationPullback`, and since
  `a - b J` is invertible when `dφ_w ≠ 0`, the two equations have the same solutions
  (`TauCeti.SymplecticForm.floerOperator_perturbationPullback_eq_zero_iff`).
* **The linearized operator.** At a solution of the Floer equation, the linearized operator of the
  pulled-back data in the direction `ξ ∘ φ` is again `(a - b J)` times the linearized operator
  in the direction `ξ` at `φ w`
  (`TauCeti.SymplecticForm.floerLinearization_perturbationPullback`). Here the Floer equation is
  needed: the term `(dJ ξ)(∂ₜu - X_{K_t})` of the linearization involves only the `∂ₜ` part of the
  perturbed derivative, and it transforms correctly because `∂ₛu - X_{K_s} = -J (∂ₜu - X_{K_t})`
  and because the derivative of a family of complex structures anticommutes with them
  (`TauCeti.AlmostComplexStructure.mem_tangentSpace_of_hasFDerivAt`).
* **The `L²` norm of the linearized operator is conformally invariant.** For the form
  `g(v, v) = ω(v, J v)` of `TauCeti.SymplecticForm.associatedBilinForm`,
  `g((a - b J) v, (a - b J) v) = (a² + b²) g(v, v)`, so the value of `g` on the linearized operator
  scales by the Jacobian determinant `det dφ_w`
  (`TauCeti.SymplecticForm.associatedBilinForm_floerLinearization_perturbationPullback`). With the
  change of variables formula, the integral of `g(D ξ, D ξ)` over a region is the same computed in
  either chart (`TauCeti.SymplecticForm.integral_associatedBilinForm_floerLinearization_image`).
* **The `L²` norm in the ambient norm.** Since `|a - b J|` is comparable to `|dφ_w|`, with
  constants depending only on a bound `M` for `J`, the ambient norm of the linearized operator
  scales by `det dφ_w` up to the factor `1 + M²`
  (`TauCeti.SymplecticForm.norm_floerLinearization_perturbationPullback_sq_le`,
  `TauCeti.SymplecticForm.det_mul_norm_floerLinearization_sq_le`). Over a set `s` on which `φ` is
  injective, along a solution,
  `∫_s ‖D'_{u ∘ φ}(ξ ∘ φ)‖² ≤ (1 + M²) ∫_{φ '' s} ‖D_u ξ‖²` and conversely
  (`TauCeti.SymplecticForm.setIntegral_norm_floerLinearization_perturbationPullback_sq_le`,
  `TauCeti.SymplecticForm.setIntegral_image_norm_floerLinearization_sq_le`).

* **The formal adjoint.** A covector field `η` is read in the new coordinates as the
  `(0, 1)`-form `η'(w) = η (φ w) ∘ (a + b J)` (`TauCeti.Floer.covectorPullback`), with `a`, `b`
  and `J` taken at `w`, `φ w` and `(φ w, u (φ w))`. At a solution of the Floer equation, and for
  `φ` of class `C²` and holomorphic near `w`, the formal adjoint of the pulled-back data on `η'` is
  the Jacobian determinant `det dφ_w = a² + b²` times the formal adjoint on `η` at `φ w`
  (`TauCeti.SymplecticForm.floerLinearizationAdjoint_perturbationPullback`). The proof uses the
  zeroth-order coefficient `a C - b J C` of the pulled-back operator
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_perturbationPullback`) and the Cauchy–Riemann
  equations for `w ↦ (a, b)`, which follow from the symmetry of the second derivative of `φ`
  (`TauCeti.isComplexLinearMap_fderiv_fderiv_apply_stdComplexLineReal`). So the transformation
  law of the adjoint carries the factor `a² + b²` that the `L²` pairing `∫ η (D ξ)` acquires under
  the change of variables, and no derivative of `J`. On a cylindrical end, where `J ∘ φ` is an end
  structure and `φ` has period one in `t`, the form `η'` is `C^n` when the end structure, `u` and
  `η` are, and has period one
  (`TauCeti.Floer.contDiff_covectorPullback_of_eqOn`,
  `TauCeti.Floer.covectorPullback_add_snd_of_periodic_snd`). It depends on the map `u` only on
  the support of `η` (`TauCeti.Floer.covectorPullback_congr_map_of_support`). For a holomorphic
  chart the norms of
  `η'(w)` and `η (φ w)` agree up to the Jacobian and the factor `(1 + ‖J‖)²`
  (`TauCeti.Floer.det_mul_norm_sq_le_and_norm_covectorPullback_realChart_sq_le`), so where
  `det dφ > 0` and `‖J‖ ≤ B`, `|det dφ| ‖η ∘ φ‖²` is at most `(1 + B)²` times the energy density of
  `η'` (`TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart`).

Away from solutions, `floerLinearization_perturbationPullback_eq_sub` gives the correction
`-b (dJ ξ) F(u)` for endomorphism-valued families with `J² = -1` near the target point. For the
zeroth-order coefficient it is `-b (dJ(·)) F(u)`
(`TauCeti.SymplecticForm.floerLinearizationCoeff_perturbationPullback_eq_sub`), and the formal
adjoint acquires the correction `-b η' ∘ (dJ(·)) F(u)`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint_perturbationPullback_eq_sub`); this is how
the transformation laws apply to approximate solutions such as pre-glued maps.

These are the identities through which the end estimates of the linearized operator on a cylinder
(`TauCeti.Geometry.Symplectic.Floer.EndLinearization`) apply on the ends of a punctured domain.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  and Section 8.1, on the linearized operator and on Hamiltonian perturbations as one-forms on
  the domain.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the linearized operator on surfaces with
  cylindrical ends.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The covector field `η` read in the coordinates of a holomorphic map `φ`, as a `(0, 1)`-form:
at `w` it is `η (φ w)` composed with `a + b J(φ w, u (φ w))`, multiplication by the complex
derivative `a + i b` of `φ` at `w` in the complex structure `J`, where `(a, b) = dφ_w (1, 0)`.
This is how the formal adjoint transforms under `φ`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint_perturbationPullback`). -/
noncomputable def covectorPullback (φ : ℝ × ℝ → ℝ × ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (u : ℝ × ℝ → V) (η : ℝ × ℝ → V →L[ℝ] ℝ) (w : ℝ × ℝ) : V →L[ℝ] ℝ :=
  (η (φ w)).comp ((fderiv ℝ φ w stdComplexLineReal).1 • (1 : V →L[ℝ] V) +
    (fderiv ℝ φ w stdComplexLineReal).2 • J (φ w) (u (φ w)))

theorem covectorPullback_apply (φ : ℝ × ℝ → ℝ × ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (u : ℝ × ℝ → V) (η : ℝ × ℝ → V →L[ℝ] ℝ) (w : ℝ × ℝ) :
    covectorPullback φ J u η w =
      (η (φ w)).comp ((fderiv ℝ φ w stdComplexLineReal).1 • (1 : V →L[ℝ] V) +
        (fderiv ℝ φ w stdComplexLineReal).2 • J (φ w) (u (φ w))) :=
  (rfl)

/-- The pulled-back covector field is `C^n` when `η ∘ φ` is, and the factor
`a + b J(φ ·, u ∘ φ)` is `C^n` on an open set containing the support of `η ∘ φ`. -/
theorem contDiff_covectorPullback_of_contDiffOn {φ : ℝ × ℝ → ℝ × ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {n : WithTop ℕ∞}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hM : ContDiffOn ℝ n (fun ζ ↦ (fderiv ℝ φ ζ stdComplexLineReal).1 • (1 : V →L[ℝ] V) +
      (fderiv ℝ φ ζ stdComplexLineReal).2 • J (φ ζ) (u (φ ζ))) U)
    (hηφ : ContDiff ℝ n (η ∘ φ)) (hsupp : tsupport (η ∘ φ) ⊆ U) :
    ContDiff ℝ n (covectorPullback φ J u η) := by
  have h := (ContinuousLinearMap.compL ℝ V V ℝ).flip.contDiff_of_tsupport_subset_right hM
    hηφ.contDiffOn hU hsupp
  rwa [funext (covectorPullback_apply φ J u η)]

/-- The pulled-back covector field is `a η + b (η ∘ J)`, with `η` and `J` taken at `φ w`. -/
theorem covectorPullback_eq_add (φ : ℝ × ℝ → ℝ × ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (u : ℝ × ℝ → V) (η : ℝ × ℝ → V →L[ℝ] ℝ) (w : ℝ × ℝ) :
    covectorPullback φ J u η w = (fderiv ℝ φ w stdComplexLineReal).1 • η (φ w) +
      (fderiv ℝ φ w stdComplexLineReal).2 • (η (φ w)).comp (J (φ w) (u (φ w))) := by
  rw [covectorPullback_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- Pulling back commutes with multiplying the covector field by a scalar function `f`, which is
read at `φ w`. -/
@[simp]
theorem covectorPullback_fun_smul (φ : ℝ × ℝ → ℝ × ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (u : ℝ × ℝ → V) (f : ℝ × ℝ → ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) (w : ℝ × ℝ) :
    covectorPullback φ J u (fun z ↦ f z • η z) w = f (φ w) • covectorPullback φ J u η w := by
  simp only [covectorPullback_apply, ContinuousLinearMap.smul_comp]

/-- The pulled-back covector field vanishes at `w` when `η` vanishes at `φ w`. -/
theorem covectorPullback_eq_zero_of_apply_eq_zero (φ : ℝ × ℝ → ℝ × ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V) {η : ℝ × ℝ → V →L[ℝ] ℝ} {w : ℝ × ℝ}
    (h : η (φ w) = 0) : covectorPullback φ J u η w = 0 := by
  simp only [covectorPullback_apply, h, ContinuousLinearMap.zero_comp]

/-- The pulled-back covector field depends on the map only on the support of the covector field. -/
theorem covectorPullback_congr_map_of_support (φ : ℝ × ℝ → ℝ × ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    {u u' : ℝ × ℝ → V} (η : ℝ × ℝ → V →L[ℝ] ℝ) (h : ∀ z ∈ support η, u z = u' z) :
    covectorPullback φ J u η = covectorPullback φ J u' η := by
  funext w
  by_cases hw : φ w ∈ support η
  · rw [covectorPullback_apply, covectorPullback_apply, h _ hw]
  · rw [covectorPullback_eq_zero_of_apply_eq_zero _ _ _ (notMem_support.1 hw),
      covectorPullback_eq_zero_of_apply_eq_zero _ _ _ (notMem_support.1 hw)]

/-- The pulled-back covector field has period `c` in the second coordinate when `φ` has, as an end
chart `(s, t) ↦ φ (s, t)` of a cylindrical end does for `c = 1`. -/
theorem covectorPullback_add_snd_of_periodic_snd {φ : ℝ × ℝ → ℝ × ℝ} {c : ℝ}
    (hφ : ∀ s t, φ (s, t + c) = φ (s, t)) (J : ℝ × ℝ → V → V →L[ℝ] V) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) (s t : ℝ) :
    covectorPullback φ J u η (s, t + c) = covectorPullback φ J u η (s, t) := by
  simp only [covectorPullback_apply, hφ, fderiv_add_snd_of_periodic_snd hφ]

/-- The pulled-back covector field is `C^n` when `η ∘ φ` is `C^n`, and on an open set `U`
containing the support of `η ∘ φ` the map `φ` is `C^(n+1)`, the structure `J ∘ φ` agrees with a
jointly `C^n` family `J_e` and `u` is `C^n` at `φ ζ`. This is how a covector field supported far
out on a cylindrical end, where `J` is an end structure `J_e(t)`, reads in the end chart. -/
theorem contDiff_covectorPullback_of_eqOn {φ : ℝ × ℝ → ℝ × ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Je : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {n : WithTop ℕ∞}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hφ : ∀ ζ ∈ U, ContDiffAt ℝ (n + 1) φ ζ)
    (hJe : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ Je p.1 p.2) (hJeq : EqOn (J ∘ φ) Je U)
    (hu : ∀ ζ ∈ U, ContDiffAt ℝ n u (φ ζ)) (hηφ : ContDiff ℝ n (η ∘ φ))
    (hsupp : tsupport (η ∘ φ) ⊆ U) :
    ContDiff ℝ n (covectorPullback φ J u η) := by
  refine contDiff_covectorPullback_of_contDiffOn hU (fun ζ hζ ↦ ?_) hηφ hsupp
  have hA : ContDiffAt ℝ n (fun ζ' ↦ fderiv ℝ φ ζ' stdComplexLineReal) ζ :=
    ((hφ ζ hζ).fderiv_right le_rfl).clm_apply contDiffAt_const
  -- Near `ζ ∈ U` the factor `a + b J(φ ·, u ∘ φ)` is `a + b J_e(·, u ∘ φ)`, which is `C^n`.
  have hJζ : ContDiffAt ℝ n (fun ζ' ↦ Je ζ' (u (φ ζ'))) ζ :=
    hJe.contDiffAt.comp ζ (contDiffAt_id.prodMk ((hu ζ hζ).comp ζ
      ((hφ ζ hζ).of_le le_self_add)))
  refine (ContDiffAt.congr_of_eventuallyEq ((hA.fst.smul
    (contDiffAt_const (c := (1 : V →L[ℝ] V)))).add (hA.snd.smul hJζ)) ?_).contDiffWithinAt
  filter_upwards [hU.mem_nhds hζ] with ζ' hζ'
  simp only [Pi.smul_apply', ← hJeq hζ', Function.comp_apply]

variable [FiniteDimensional ℝ V] in
/-- Far out in the chart `ψ`, where `ψ` is `C³`, `J` is a `C²` family `J_e(t)` and `u` is `C²`, a
`C²` covector field `η` vanishing in the chart outside a band `(R, b) × ℝ` with `R > R₁` reads in
the chart as a `C²` form `η (ψ ·) ∘ (a + b J)` (`TauCeti.Floer.covectorPullback`). -/
theorem contDiff_covectorPullback_of_chart {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ} (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 3 ψ ζ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2)
    {u : ℝ × ℝ → V} (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 u (ψ ζ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) {R b : ℝ} (hR : R₁ < R)
    (hvan : ∀ s t, s ∉ Ioo R b → η (ψ (s, t)) = 0) :
    ContDiff ℝ 2
      (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) := by
  -- Before the height `R > R₁` the form `η ∘ ψ` vanishes near every point.
  have hvan₀ (ζ : ℝ × ℝ) (hζ : ζ.1 ≤ R₁) : η ∘ ψ =ᶠ[𝓝 ζ] 0 :=
    eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc (f := η ∘ ψ) hvan
      fun h ↦ lt_irrefl _ ((hζ.trans_lt hR).trans_le h.1)
  refine contDiff_covectorPullback_of_eqOn (U := {ζ | R₁ < ζ.1})
    (Je := fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
    (isOpen_lt continuous_const continuous_fst) hψ
    (hJe.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    (fun ζ hζ ↦ by simp only [Function.comp_apply, hJeq ζ hζ]) hu
    (contDiff_iff_contDiffAt.2 fun ζ ↦ ?_) fun ζ hζ ↦ not_le.1 fun h ↦
      notMem_tsupport_iff_eventuallyEq.2 (hvan₀ ζ h) hζ
  rcases lt_or_ge R₁ ζ.1 with hζ | hζ
  · exact hη.contDiffAt.comp ζ ((hψ ζ hζ).of_le (by norm_num))
  · exact contDiffAt_const.congr_of_eventuallyEq (hvan₀ ζ hζ)

/-- The pulled-back covector field is `C^n` when `φ` is `C^(n+1)`, `η` is `C^n` with support in a
set `S`, and on `S` the map `u` is `C^n` and `J` is `C^n` along `u`: near a point whose image lies
off the support of `η`, the pulled-back field vanishes. -/
theorem contDiff_covectorPullback {φ : ℝ × ℝ → ℝ × ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {n : WithTop ℕ∞} {S : Set (ℝ × ℝ)}
    (hφ : ContDiff ℝ (n + 1) φ) (hJ : ∀ z ∈ S, ContDiffAt ℝ n (uncurry J) (z, u z))
    (hu : ∀ z ∈ S, ContDiffAt ℝ n u z) (hη : ContDiff ℝ n η) (hηS : tsupport η ⊆ S) :
    ContDiff ℝ n (covectorPullback φ J u η) := by
  refine contDiff_iff_contDiffAt.2 fun ζ ↦ ?_
  have hφn : ContDiffAt ℝ n φ ζ := (hφ.of_le le_self_add).contDiffAt
  by_cases hζ : φ ζ ∈ tsupport η
  · have hS := hηS hζ
    have hdφ : ContDiffAt ℝ n (fun w ↦ fderiv ℝ φ w stdComplexLineReal) ζ :=
      ((hφ.fderiv_right le_rfl).clm_apply contDiff_const).contDiffAt
    have hJu : ContDiffAt ℝ n (fun w ↦ J (φ w) (u (φ w))) ζ :=
      (hJ _ hS).comp (f := fun w ↦ (φ w, u (φ w))) ζ (hφn.prodMk ((hu _ hS).comp ζ hφn))
    rw [show covectorPullback φ J u η = _ from funext (covectorPullback_apply φ J u η)]
    exact (hη.contDiffAt.comp ζ hφn).clm_comp ((hdφ.fst.smul
      (contDiffAt_const (c := (1 : V →L[ℝ] V)))).add (hdφ.snd.smul hJu))
  · refine contDiffAt_const (c := (0 : V →L[ℝ] ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage hφ.continuous).mem_nhds hζ]
      with ζ' hζ'
    exact covectorPullback_eq_zero_of_apply_eq_zero φ J u (image_eq_zero_of_notMem_tsupport hζ')

/-- **Covectors through a holomorphic chart.** Let `φ = realChart f`, where `f` has complex
derivative `f' ≠ 0` at `ζ`, so that `det dφ_ζ = a² + b² = |f'|²`. The form
`η'(ζ) = η (φ ζ) ∘ (a + b J)` (`TauCeti.Floer.covectorPullback`) and the covector `η (φ ζ)` have
comparable norms: `det dφ_ζ ‖η (φ ζ)‖² ≤ (1 + ‖J‖)² ‖η'(ζ)‖²` and
`‖η'(ζ)‖² ≤ (1 + ‖J‖)² det dφ_ζ ‖η (φ ζ)‖²`, where `J` is the structure at `(φ ζ, u (φ ζ))`. -/
theorem det_mul_norm_sq_le_and_norm_covectorPullback_realChart_sq_le [FiniteDimensional ℝ V]
    {f : ℂ → ℂ} {f' : ℂ} {ζ : ℝ × ℝ} (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm ζ))
    (hf' : f' ≠ 0) (J : ℝ × ℝ → V → AlmostComplexStructure V) (u : ℝ × ℝ → V)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    (fderiv ℝ (TauCeti.Complex.realChart f) ζ).det *
        ‖η (TauCeti.Complex.realChart f ζ)‖ ^ 2 ≤
      (1 + ‖(J (TauCeti.Complex.realChart f ζ)
          (u (TauCeti.Complex.realChart f ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖covectorPullback (TauCeti.Complex.realChart f)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η ζ‖ ^ 2 ∧
    ‖covectorPullback (TauCeti.Complex.realChart f)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η ζ‖ ^ 2 ≤
      (1 + ‖(J (TauCeti.Complex.realChart f ζ)
          (u (TauCeti.Complex.realChart f ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ((fderiv ℝ (TauCeti.Complex.realChart f) ζ).det *
          ‖η (TauCeti.Complex.realChart f ζ)‖ ^ 2) := by
  set φ := TauCeti.Complex.realChart f
  set J₁ := J (φ ζ) (u (φ ζ))
  set NJ := ‖J₁.toLinearMap.toContinuousLinearMap‖
  set a := (fderiv ℝ φ ζ stdComplexLineReal).1
  set b := (fderiv ℝ φ ζ stdComplexLineReal).2
  set θ := η (φ ζ)
  have hab : a ^ 2 + b ^ 2 = (fderiv ℝ φ ζ).det := by
    rw [← TauCeti.Complex.sq_add_sq_fderiv_realChart hf, ← stdComplexLineReal_eq]
  have hdet : 0 < (fderiv ℝ φ ζ).det := by
    rw [TauCeti.Complex.det_fderiv_realChart hf]
    exact Complex.normSq_pos.2 hf'
  set r := √(fderiv ℝ φ ζ).det
  have hr : 0 < r := Real.sqrt_pos.2 hdet
  have hr2 : r ^ 2 = (fderiv ℝ φ ζ).det := Real.sq_sqrt hdet.le
  have hpull : covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η ζ =
      θ.comp (a • 1 + b • J₁.toLinearMap.toContinuousLinearMap) :=
    covectorPullback_apply _ _ _ _ _
  rw [hpull]
  constructor
  · have hJζ := J₁.mul_opNorm_le_opNorm_comp_smul_add_smul θ (a := a) (b := b) (r := r)
      (by rw [hr2, hab]) hr
    calc (fderiv ℝ φ ζ).det * ‖θ‖ ^ 2 = (r * ‖θ‖) * (r * ‖θ‖) := by rw [← hr2]; ring
      _ ≤ ((1 + NJ) * ‖θ.comp (a • 1 + b • J₁.toLinearMap.toContinuousLinearMap)‖) *
          ((1 + NJ) * ‖θ.comp (a • 1 + b • J₁.toLinearMap.toContinuousLinearMap)‖) :=
          mul_le_mul hJζ hJζ (by positivity) (by positivity)
      _ = _ := by ring
  · -- `‖a + b J‖ ≤ |a| + |b| ‖J‖ ≤ r (1 + ‖J‖)`.
    have ha : |a| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
    have hb : |b| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
    have hM : ‖a • (1 : V →L[ℝ] V) + b • J₁.toLinearMap.toContinuousLinearMap‖ ≤ r * (1 + NJ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : ‖(1 : V →L[ℝ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg J₁.toLinearMap.toContinuousLinearMap,
        norm_nonneg (1 : V →L[ℝ] V)]
    calc ‖θ.comp (a • 1 + b • J₁.toLinearMap.toContinuousLinearMap)‖ ^ 2 ≤
          (‖θ‖ * (r * (1 + NJ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((θ.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))) 2
      _ = _ := by rw [← hr2]; ring

/-- **The `L²` density on the band of a holomorphic chart.** Let `φ = realChart f` be the real chart
of a map `f` with complex derivative at `ζ` and `det dφ > 0` there, and let `‖J‖ ≤ B` at `φ ζ`
along `u`. Then `|det dφ| ‖η ∘ φ‖²` is at most `(1 + B)²` times the `W^{1,2}` energy density of the
pulled-back form `η' = η (φ ·) ∘ (a + b J)` at `ζ`. This is the pointwise comparison by which the
energy of `η'` on an end bounds the `L²` norm of `η` on the image of the end. -/
theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart [FiniteDimensional ℝ V]
    {f : ℂ → ℂ} {f' : ℂ} {ζ : ℝ × ℝ} (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm ζ))
    (hdet : 0 < (fderiv ℝ (TauCeti.Complex.realChart f) ζ).det)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (u : ℝ × ℝ → V) (η : ℝ × ℝ → V →L[ℝ] ℝ) {B : ℝ}
    (hB : ‖(J (TauCeti.Complex.realChart f ζ)
      (u (TauCeti.Complex.realChart f ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    |(fderiv ℝ (TauCeti.Complex.realChart f) ζ).det| *
        ‖η (TauCeti.Complex.realChart f ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (TauCeti.Complex.realChart f)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ := by
  have hf' := Complex.normSq_pos.1 (by rw [← TauCeti.Complex.det_fderiv_realChart hf]; exact hdet)
  exact abs_det_mul_norm_sq_le_mul_sobolevDensity hdet
    (det_mul_norm_sq_le_and_norm_covectorPullback_realChart_sq_le hf hf' J u η).1 (norm_nonneg _)
    hB

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {φ : ℝ × ℝ → ℝ × ℝ} {Ks Kt : ℝ × ℝ → V → ℝ} {u ξ : ℝ × ℝ → V} {w : ℝ × ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V}

/-- **Holomorphic changes of coordinates multiply the Floer operator by `a - b J`.** Let `dφ_w` be
complex linear, with `(a, b) = dφ_w (1, 0)`. The Floer operator of `u ∘ φ` for the pulled-back
datum `φ^*K` and the structures `J(φ w, ·)` is `a F(u) - b J F(u)`, where `F(u)` is the Floer
operator of `u` for `K` and `J` at `φ w`. -/
theorem floerOperator_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w))) :
    ω.floerOperator (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w stdComplexLineReal).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 • J (φ w) (u (φ w))
          (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (φ w)) := by
  set P := ω.perturbedFDeriv Ks Kt u (φ w)
  set a := (fderiv ℝ φ w stdComplexLineReal).1
  set b := (fderiv ℝ φ w stdComplexLineReal).2
  have hP (v : ℝ × ℝ) : P v = v.1 • P stdComplexLineReal + v.2 • P stdComplexLineImag :=
    P.apply_stdComplexLine v
  -- The perturbed derivative of `u ∘ φ` is `P ∘ dφ_w`.
  have hP' (v : ℝ × ℝ) : fderiv ℝ (u ∘ φ) w v - v.1 • ω.hamiltonianVectorField
      (perturbationPullback φ Ks Kt stdComplexLineReal w) (u (φ w)) - v.2 •
        ω.hamiltonianVectorField (perturbationPullback φ Ks Kt stdComplexLineImag w) (u (φ w)) =
      P (fderiv ℝ φ w v) := by
    rw [← ContinuousLinearMap.comp_apply, ← ω.perturbedFDeriv_perturbationPullback hφ hu hKs hKt,
      perturbedFDeriv_apply, comp_apply]
  have h1 := hP' stdComplexLineReal
  have h2 := hP' stdComplexLineImag
  simp only [stdComplexLineReal_fst, stdComplexLineReal_snd, stdComplexLineImag_fst,
    stdComplexLineImag_snd, one_smul, zero_smul, sub_zero] at h1 h2
  have hLi : fderiv ℝ φ w stdComplexLineImag = (-b, a) := by
    simpa only [ContinuousLinearMap.coe_coe] using hφJ.apply_stdComplexLineImag_eq
  rw [floerOperator_def, floerOperator_def, comp_apply, h1, h2, hLi,
    hP (fderiv ℝ φ w stdComplexLineReal), hP (-b, a),
    ← perturbedFDeriv_apply_stdComplexLineReal ω Ks Kt u (φ w),
    ← perturbedFDeriv_apply_stdComplexLineImag ω Ks Kt u (φ w)]
  simp only [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, map_neg,
    AlmostComplexStructure.apply_apply, neg_smul]
  module

/-- Under a change of domain coordinates `φ` with complex linear derivative `dφ_w ≠ 0`, `u ∘ φ`
solves the Floer equation for the pulled back data at `w` exactly when `u` solves it at `φ w`. -/
theorem floerOperator_perturbationPullback_eq_zero_iff (ω : SymplecticForm V)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hφ₀ : fderiv ℝ φ w ≠ 0) (hu : DifferentiableAt ℝ u (φ w))
    (hKs : DifferentiableAt ℝ (Ks (φ w)) (u (φ w)))
    (hKt : DifferentiableAt ℝ (Kt (φ w)) (u (φ w))) :
    ω.floerOperator (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w = 0 ↔
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) = 0 := by
  rw [ω.floerOperator_perturbationPullback (differentiableAt_of_fderiv_ne_zero hφ₀) hφJ hu hKs
    hKt]
  exact (J (φ w) (u (φ w))).smul_sub_smul_apply_eq_zero_iff
    (hφJ.sq_add_sq_ne_zero (ContinuousLinearMap.coe_injective.ne hφ₀))

/-- **A solution read in a holomorphic chart.** Let `ψ` be differentiable at `ζ` with
complex-linear derivative, and let the perturbation, differentiable in the target point, pull back
at `ζ` to the cylindrical datum `H(t) dt`, with structures `J_e(t)` at `ψ ζ`. If `u` solves the
Floer equation at `ψ ζ`, then `u ∘ ψ` solves that of `(J_e, 0, H)` at `ζ`. -/
theorem floerOperator_comp_eq_zero_of_perturbationPullback (ω : SymplecticForm V)
    {Je : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hJζ : J (ψ ζ) = Je ζ.2) (hKs : ContDiff ℝ 2 (Ks (ψ ζ))) (hKt : ContDiff ℝ 2 (Kt (ψ ζ)))
    (hKs₀ : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKtH : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = H ζ.2)
    (hu : DifferentiableAt ℝ u (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ ψ) ζ = 0 := by
  have h := ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback hψ hu
    (hKs.differentiable two_ne_zero _) (hKt.differentiable two_ne_zero _) hψJ hF
  rw [hJζ, ω.perturbedFDeriv_congr (Ks' := fun _ _ ↦ 0) (Kt' := fun p ↦ H p.2) (u ∘ ψ) hKs₀
    hKtH] at h
  exact (ω.floerOperator_eq_zero_iff (fun p ↦ Je p.2) _ _ _ _).2 h

/-- **Holomorphic changes of coordinates multiply the linearized Floer operator by `a - b J`.** Let
`dφ_w` be complex linear, with `(a, b) = dφ_w (1, 0)`, and let `u` solve the Floer equation at
`φ w`. The linearized Floer operator along `u ∘ φ` for the pulled-back datum `φ^*K` and the
structures `J(φ w, ·)`, in the direction `ξ ∘ φ`, is `a D ξ - b J D ξ`, where `D ξ` is the
linearized operator along `u` for `K` and `J`, in the direction `ξ`, at `φ w`. -/
theorem floerLinearization_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hξ : DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0) :
    ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w =
      (fderiv ℝ φ w stdComplexLineReal).1 • ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 • J (φ w) (u (φ w)) (ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ (φ w)) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ φ w stdComplexLineReal = (a, b) := ⟨_, _, rfl⟩
  have hLi : fderiv ℝ φ w stdComplexLineImag = (-b, a) := by
    simpa only [ContinuousLinearMap.coe_coe, hab] using hφJ.apply_stdComplexLineImag_eq
  -- Derivatives of the reparametrized maps, expanded on the columns of `dφ_w`.
  have hcol {f : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f (φ w)) (v : ℝ × ℝ) :
      fderiv ℝ (f ∘ φ) w v = (fderiv ℝ φ w v).1 • fderiv ℝ f (φ w) stdComplexLineReal +
        (fderiv ℝ φ w v).2 • fderiv ℝ f (φ w) stdComplexLineImag := by
    rw [fderiv_comp w hf hφ, ContinuousLinearMap.comp_apply]
    exact (fderiv ℝ f (φ w)).apply_stdComplexLine (fderiv ℝ φ w v)
  -- The derivative of the family of complex structures anticommutes with it.
  have hdJ (v : V) : fderiv ℝ (fun y ↦ (J (φ w) y).toLinearMap.toContinuousLinearMap) (u (φ w))
      (ξ (φ w)) (J (φ w) (u (φ w)) v) = -J (φ w) (u (φ w))
        (fderiv ℝ (fun y ↦ (J (φ w) y).toLinearMap.toContinuousLinearMap) (u (φ w))
          (ξ (φ w)) v) :=
    AlmostComplexStructure.mem_tangentSpace_iff_apply.1
      (AlmostComplexStructure.fderiv_mem_tangentSpace (u (φ w)) (ξ (φ w))) v
  -- The Floer equation at `φ w`: `∂ₛu - X_{K_s} = -J (∂ₜu - X_{K_t})`.
  have hP : fderiv ℝ u (φ w) stdComplexLineReal - ω.hamiltonianVectorField (Ks (φ w)) (u (φ w)) =
      -J (φ w) (u (φ w)) (fderiv ℝ u (φ w) stdComplexLineImag -
        ω.hamiltonianVectorField (Kt (φ w)) (u (φ w))) := by
    rw [floerOperator_def] at hF
    exact eq_neg_of_add_eq_zero_left hF
  -- So the slice defect `∂ₜ(u ∘ φ) - X_{(φ^*K)_t}` is `(b J + a) (∂ₜu - X_{K_t})`.
  have hdefect : fderiv ℝ (u ∘ φ) w stdComplexLineImag -
      ω.hamiltonianVectorField (perturbationPullback φ Ks Kt stdComplexLineImag w) (u (φ w)) =
      b • J (φ w) (u (φ w)) (fderiv ℝ u (φ w) stdComplexLineImag -
          ω.hamiltonianVectorField (Kt (φ w)) (u (φ w))) +
        a • (fderiv ℝ u (φ w) stdComplexLineImag -
          ω.hamiltonianVectorField (Kt (φ w)) (u (φ w))) := by
    calc _ = (-b) • (fderiv ℝ u (φ w) stdComplexLineReal -
          ω.hamiltonianVectorField (Ks (φ w)) (u (φ w))) + a • (fderiv ℝ u (φ w)
            stdComplexLineImag - ω.hamiltonianVectorField (Kt (φ w)) (u (φ w))) := by
          rw [hcol hu, ω.hamiltonianVectorField_perturbationPullback (hKs.self_of_nhds)
            hKt.self_of_nhds, hLi]
          module
      _ = _ := by
          rw [hP]
          module
  rw [floerLinearization_def, floerLinearization_def, comp_apply, comp_apply, hdefect,
    ω.fderiv_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt,
    ω.fderiv_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt, hcol hξ, hcol hξ, hab,
    hLi]
  simp only [LinearMap.coe_toContinuousLinearMap', map_add, map_sub, map_smul,
    add_apply, smul_apply, hdJ,
    AlmostComplexStructure.apply_apply]
  module

/-- **The linearized Floer operator is conformally covariant in `L²`.** Under the hypotheses of
`TauCeti.SymplecticForm.floerLinearization_perturbationPullback`, the value of the form
`g(v, v) = ω(v, J v)` on the linearized operator of the pulled-back data at `w` is the Jacobian
determinant of `φ` times its value on the linearized operator of the original data at `φ w`. -/
theorem associatedBilinForm_floerLinearization_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hξ : DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0) :
    ω.associatedBilinForm (J (φ w) (u (φ w)))
        (ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback φ Ks Kt stdComplexLineReal)
          (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w)
        (ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback φ Ks Kt stdComplexLineReal)
          (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w) =
      (fderiv ℝ φ w).det * ω.associatedBilinForm (J (φ w) (u (φ w)))
        (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ
          (φ w))
        (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ
          (φ w)) := by
  rw [ω.floerLinearization_perturbationPullback hφ hφJ hu hξ hKs hKt hXs hXt hF,
    ContinuousLinearMap.det, hφJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  set a := (fderiv ℝ φ w stdComplexLineReal).1
  set b := (fderiv ℝ φ w stdComplexLineReal).2
  set Jx := J (φ w) (u (φ w))
  set D := ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ
    (φ w)
  -- `J (a D - b J D) = b D + a J D`, and only the mixed term of `ω` survives.
  have hJD : Jx (a • D - b • Jx D) = b • D + a • Jx D := by
    simp only [map_sub, map_smul, AlmostComplexStructure.apply_apply, smul_neg]
    abel
  rw [associatedBilinForm_apply, hJD, sub_eq_add_neg, ← neg_smul, ω.apply_smul_add_smul,
    associatedBilinForm_apply]
  ring

/-- **The linearized operator is conformally bounded under a change of coordinates.** Under the
hypotheses of `TauCeti.SymplecticForm.floerLinearization_perturbationPullback`, the norm of the
linearization in the coordinates `w`, squared, is at most `(1 + M²) det dφ_w` times that in the
coordinates `φ w`, squared, where `M` bounds the norm of `J(φ w, u(φ w))`. -/
theorem norm_floerLinearization_perturbationPullback_sq_le (ω : SymplecticForm V) {M : ℝ}
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hξ : DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0)
    (hM : ‖(J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap‖ ≤ M) :
    ‖ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w‖ ^ 2 ≤
      (1 + M ^ 2) * (fderiv ℝ φ w).det *
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ (φ w)‖ ^ 2 := by
  rw [ω.floerLinearization_perturbationPullback hφ hφJ hu hξ hKs hKt hXs hXt hF,
    ContinuousLinearMap.det, hφJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  set a := (fderiv ℝ φ w stdComplexLineReal).1
  set b := (fderiv ℝ φ w stdComplexLineReal).2
  have h := ContinuousLinearMap.norm_smul_add_smul_apply_sq_le _ hM a (-b)
    (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ (φ w))
  rwa [neg_sq, neg_smul, ← sub_eq_add_neg] at h

/-- **The linearized operator is conformally bounded below under a change of coordinates.** Under
the hypotheses of `TauCeti.SymplecticForm.floerLinearization_perturbationPullback`, `det dφ_w`
times the norm of the linearization in the coordinates `φ w`, squared, is at most `1 + M²` times
that in the coordinates `w`, squared, where `M` bounds the norm of `J(φ w, u(φ w))`. -/
theorem det_mul_norm_floerLinearization_sq_le (ω : SymplecticForm V) {M : ℝ}
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hξ : DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0)
    (hM : ‖(J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap‖ ≤ M) :
    (fderiv ℝ φ w).det *
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ (φ w)‖ ^ 2 ≤
      (1 + M ^ 2) *
        ‖ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback φ Ks Kt stdComplexLineReal)
          (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w‖ ^ 2 := by
  rw [ω.floerLinearization_perturbationPullback hφ hφJ hu hξ hKs hKt hXs hXt hF,
    ContinuousLinearMap.det, hφJ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  set a := (fderiv ℝ φ w stdComplexLineReal).1
  set b := (fderiv ℝ φ w stdComplexLineReal).2
  set D := ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    Ks Kt u ξ (φ w)
  set D' := a • D - b • J (φ w) (u (φ w)) D
  have hD : a • D' + b • J (φ w) (u (φ w)) D' = (a ^ 2 + b ^ 2) • D :=
    (J (φ w) (u (φ w))).smul_add_smul_apply_smul_sub_smul a b D
  have h : ‖a • D' + b • J (φ w) (u (φ w)) D'‖ ^ 2 ≤ (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖D'‖ ^ 2 :=
    ContinuousLinearMap.norm_smul_add_smul_apply_sq_le _ hM a b D'
  rw [hD, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at h
  rcases (by positivity : 0 ≤ a ^ 2 + b ^ 2).eq_or_lt with h₀ | hpos
  · rw [← h₀, zero_mul]
    positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (a ^ 2 + b ^ 2) * ((a ^ 2 + b ^ 2) * ‖D‖ ^ 2) = (a ^ 2 + b ^ 2) ^ 2 * ‖D‖ ^ 2 := by ring
    _ ≤ (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖D'‖ ^ 2 := h
    _ = (a ^ 2 + b ^ 2) * ((1 + M ^ 2) * ‖D'‖ ^ 2) := by ring

variable {s : Set (ℝ × ℝ)}

/-- **Invariance of the `L²` norm of the linearized operator under holomorphic changes of
coordinates.** Let `φ` be injective on a measurable set `s`, with complex-linear derivative at the
points of `s`, and let `u` solve the Floer equation on `φ '' s`. Then the integral of
`g(D ξ, D ξ) = ω(D ξ, J D ξ)` over `φ '' s`, for the linearized operator `D` along `u`, equals
the integral over `s` of the same quantity for the linearized operator along `u ∘ φ` of the
pulled-back data, in the direction `ξ ∘ φ`. -/
theorem integral_associatedBilinForm_floerLinearization_image (ω : SymplecticForm V)
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hφJ : ∀ w ∈ s, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ∀ w ∈ s, DifferentiableAt ℝ u (φ w)) (hξ : ∀ w ∈ s, DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ∀ w ∈ s,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) = 0) :
    ∫ z in φ '' s, ω.associatedBilinForm (J z (u z))
        (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z)
        (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z) =
      ∫ w in s, ω.associatedBilinForm (J (φ w) (u (φ w)))
        (ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback φ Ks Kt stdComplexLineReal)
          (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w)
        (ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback φ Ks Kt stdComplexLineReal)
          (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    have hdet : 0 ≤ (fderiv ℝ φ w).det := by
      rw [ContinuousLinearMap.det, (hφJ w hw).det_eq_sq_add_sq]
      positivity
    rw [abs_of_nonneg hdet, smul_eq_mul,
      ω.associatedBilinForm_floerLinearization_perturbationPullback (hφ w hw) (hφJ w hw)
        (hu w hw) (hξ w hw) (hKs w hw) (hKt w hw) (hXs w hw) (hXt w hw) (hF w hw)]

/-- **Comparison of the ambient `L²` norm of the linearized operator under holomorphic changes of
coordinates, upper bound.** Let `φ` be injective on a measurable set `s`, with complex linear
derivative, and let `u` solve the Floer equation on `φ '' s`, with `J` bounded by `M` there. Then
the `L²` norm over `s` of the linearization along `u ∘ φ` for the pulled back data, applied to
`ξ ∘ φ`, squared, is at most `1 + M²` times the `L²` norm of `D_u ξ` over `φ '' s`, squared. -/
theorem setIntegral_norm_floerLinearization_perturbationPullback_sq_le (ω : SymplecticForm V)
    {M : ℝ} (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hφJ : ∀ w ∈ s, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ∀ w ∈ s, DifferentiableAt ℝ u (φ w)) (hξ : ∀ w ∈ s, DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ∀ w ∈ s,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) = 0)
    (hM : ∀ w ∈ s, ‖(J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap‖ ≤ M)
    (hint : IntegrableOn (fun z ↦ ‖ω.floerLinearization
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) (φ '' s)) :
    ∫ w in s, ‖ω.floerLinearization (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w‖ ^ 2 ≤
      (1 + M ^ 2) * ∫ z in φ '' s, ‖ω.floerLinearization
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2 := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hφ' (w : ℝ × ℝ) (hw : w ∈ s) : HasFDerivWithinAt φ (fderiv ℝ φ w) s w :=
    (hφ w hw).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hφ' hinj, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
    ((((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hφ' hinj _).1
      hint).const_mul (1 + M ^ 2))) ((ae_restrict_iff' hs).2 (Eventually.of_forall fun w hw ↦ ?_))
  dsimp only
  rw [smul_eq_mul, ContinuousLinearMap.det, abs_of_nonneg (hφJ w hw).det_nonneg, ← mul_assoc]
  exact ω.norm_floerLinearization_perturbationPullback_sq_le (hφ w hw) (hφJ w hw) (hu w hw)
    (hξ w hw) (hKs w hw) (hKt w hw) (hXs w hw) (hXt w hw) (hF w hw) (hM w hw)

/-- **Comparison of the ambient `L²` norm of the linearized operator under holomorphic changes of
coordinates, lower bound.** Let `φ` be injective on a measurable set `s`, with complex linear
derivative, and let `u` solve the Floer equation on `φ '' s`, with `J` bounded by `M` there. Then
the `L²` norm of `D_u ξ` over `φ '' s`, squared, is at most `1 + M²` times the `L²` norm over `s`
of the linearization along `u ∘ φ` for the pulled back data, applied to `ξ ∘ φ`, squared. -/
theorem setIntegral_image_norm_floerLinearization_sq_le (ω : SymplecticForm V) {M : ℝ}
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hφJ : ∀ w ∈ s, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ∀ w ∈ s, DifferentiableAt ℝ u (φ w)) (hξ : ∀ w ∈ s, DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ w ∈ s, ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : ∀ w ∈ s, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ∀ w ∈ s,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) = 0)
    (hM : ∀ w ∈ s, ‖(J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap‖ ≤ M)
    (hint : IntegrableOn (fun w ↦ ‖ω.floerLinearization
      (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
      (perturbationPullback φ Ks Kt stdComplexLineReal)
      (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w‖ ^ 2) s) :
    ∫ z in φ '' s, ‖ω.floerLinearization
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2 ≤
      (1 + M ^ 2) * ∫ w in s, ‖ω.floerLinearization
        (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w‖ ^ 2 := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hφ' (w : ℝ × ℝ) (hw : w ∈ s) : HasFDerivWithinAt φ (fderiv ℝ φ w) s w :=
    (hφ w hw).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hφ' hinj, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
    (hint.const_mul (1 + M ^ 2)) ((ae_restrict_iff' hs).2 (Eventually.of_forall fun w hw ↦ ?_))
  dsimp only
  rw [smul_eq_mul, ContinuousLinearMap.det, abs_of_nonneg (hφJ w hw).det_nonneg]
  exact ω.det_mul_norm_floerLinearization_sq_le (hφ w hw) (hφJ w hw) (hu w hw) (hξ w hw)
    (hKs w hw) (hKt w hw) (hXs w hw) (hXt w hw) (hF w hw) (hM w hw)

section

variable {J : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Naturality of the linearized Floer operator.** Let `dφ_w` be complex linear, with
`dφ_w (1, 0) = (a, b)`, let `J² = -1` near `u (φ w)` and let the Hamiltonians be differentiable near
`u (φ w)` with Hamiltonian vector fields differentiable there. Then the linearization along
`u ∘ φ` in the direction `ξ ∘ φ`, for the structures `J ∘ φ` and the pulled-back datum `φ^*K`, is

`D_{u ∘ φ}(ξ ∘ φ)(w) = (a - b J) D_u ξ(φ w) - b (dJ(u) ξ) F_K(u)(φ w)`,

where `J` and its target derivative `dJ` are taken at `(φ w, u (φ w))` and `ξ` at `φ w`. -/
theorem floerLinearization_perturbationPullback_eq_sub (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w)) (hξ : DifferentiableAt ℝ ξ (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hJ : ∀ᶠ y in 𝓝 (u (φ w)), J (φ w) y * J (φ w) y = -1) :
    ω.floerLinearization (fun w' ↦ J (φ w')) (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) (ξ ∘ φ) w =
      (fderiv ℝ φ w stdComplexLineReal).1 • ω.floerLinearization J Ks Kt u ξ (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          J (φ w) (u (φ w)) (ω.floerLinearization J Ks Kt u ξ (φ w)) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          fderiv ℝ (J (φ w)) (u (φ w)) (ξ (φ w)) (ω.floerOperator J Ks Kt u (φ w)) := by
  have hA (v : V) : J (φ w) (u (φ w)) (J (φ w) (u (φ w)) v) = -v := by
    simpa using congrArg (fun L : V →L[ℝ] V ↦ L v) hJ.self_of_nhds
  -- The target derivative of `J` anticommutes with `J`.
  have hanti (v : V) : J (φ w) (u (φ w)) (fderiv ℝ (J (φ w)) (u (φ w)) (ξ (φ w)) v) +
      fderiv ℝ (J (φ w)) (u (φ w)) (ξ (φ w)) (J (φ w) (u (φ w)) v) = 0 := by
    simpa using congrArg (fun L : V →L[ℝ] V ↦ L v)
      (mul_fderiv_add_fderiv_mul_eq_zero (𝕜 := ℝ) hJ (ξ (φ w)))
  -- The slice defect `∂t (u ∘ φ) - X_{(φ^*K)_t}` is the perturbed derivative of `u` on `(-b, a)`.
  have hP := congrArg (fun L : ℝ × ℝ →L[ℝ] V ↦ L stdComplexLineImag)
    (ω.perturbedFDeriv_perturbationPullback hφ hu hKs.self_of_nhds hKt.self_of_nhds)
  simp only [perturbedFDeriv_apply_stdComplexLineImag, ContinuousLinearMap.comp_apply,
    comp_apply] at hP
  -- The column `(-b, a)` in the standard real basis.
  have hφ' : fderiv ℝ φ w stdComplexLineImag =
      -(fderiv ℝ φ w stdComplexLineReal).2 • stdComplexLineReal +
        (fderiv ℝ φ w stdComplexLineReal).1 • stdComplexLineImag := by
    simpa [stdComplexLineReal, stdComplexLineImag] using hφJ.apply_stdComplexLineImag_eq
  simp only [hφ', map_add, map_smul] at hP
  have hξ' := (fderiv ℝ ξ (φ w) : ℝ × ℝ →ₗ[ℝ] V).apply_stdComplexLine
    (fderiv ℝ φ w stdComplexLineReal)
  simp only [ContinuousLinearMap.coe_coe] at hξ'
  -- Expand both linearizations and the Floer operator in these coordinates.
  rw [floerLinearization_def]
  simp only [comp_apply]
  rw [hP, fderiv_comp w hξ hφ, ω.fderiv_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt,
    ω.fderiv_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt, floerLinearization_def,
    floerOperator_eq_perturbedFDeriv]
  simp only [ContinuousLinearMap.comp_apply, hξ', hφ', _root_.add_apply, _root_.smul_apply,
    perturbedFDeriv_apply_stdComplexLineImag, perturbedFDeriv_apply_stdComplexLineReal, map_add,
    map_sub, map_smul, hA, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    stdComplexLineReal_fst, stdComplexLineReal_snd, stdComplexLineImag_fst,
    stdComplexLineImag_snd]
  -- What remains is `b (J dJ + dJ J)` applied to the slice defect `∂t u - X_{K_t}(u)`.
  linear_combination (norm := module)
    (fderiv ℝ φ w stdComplexLineReal).2 • hanti (fderiv ℝ u (φ w) stdComplexLineImag) -
      (fderiv ℝ φ w stdComplexLineReal).2 •
        hanti (ω.hamiltonianVectorField (Kt (φ w)) (u (φ w)))

end

/-! ### The formal adjoint -/

section Adjoint

variable {η : ℝ × ℝ → V →L[ℝ] ℝ}

/-- **The zeroth-order coefficient under a holomorphic change of coordinates, off solutions.**
Let `dφ_w` be complex linear, with `(a, b) = dφ_w (1, 0)`, and let the Hamiltonians be
differentiable near `u (φ w)` with Hamiltonian vector fields differentiable there. Then the
zeroth-order part of the linearized operator of the pulled-back data at `w` is
`a C - b J C - b (dJ(·)) F(u)`, for the zeroth-order part `C` of the linearized operator at `φ w`,
the target derivative `dJ` of `J(φ w, ·)` at `u (φ w)` and the Floer operator `F(u)` at `φ w`. -/
theorem floerLinearizationCoeff_perturbationPullback_eq_sub (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w))) :
    ω.floerLinearizationCoeff (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          ((J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap.comp (ω.floerLinearizationCoeff
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w))) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦ (J (φ w) y).toLinearMap.toContinuousLinearMap) (u (φ w))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
              (φ w)) := by
  ext v
  -- On the constant direction `v` the linearized operator is its zeroth-order part.
  have h := ω.floerLinearization_perturbationPullback_eq_sub
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ξ := fun _ ↦ v) hφ hφJ hu
    (differentiableAt_const v) hKs hKt hXs hXt
    (.of_forall fun y ↦ (J (φ w) y).toContinuousLinearMap_mul_self)
  have hc : (fun _ : ℝ × ℝ ↦ v) ∘ φ = fun _ ↦ v := rfl
  simp only [hc, floerLinearization_eq_add] at h
  simpa using h

/-- **The zeroth-order coefficient under a holomorphic change of coordinates.** Under the
hypotheses of `floerLinearization_perturbationPullback`, the zeroth-order part of the linearized
operator of the pulled-back data at `w` is `a C - b J C`, for the zeroth-order part `C` of the
linearized operator at `φ w` and `(a, b) = dφ_w (1, 0)`. -/
theorem floerLinearizationCoeff_perturbationPullback (ω : SymplecticForm V)
    (hφ : DifferentiableAt ℝ φ w)
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0) :
    ω.floerLinearizationCoeff (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          ((J (φ w) (u (φ w))).toLinearMap.toContinuousLinearMap.comp (ω.floerLinearizationCoeff
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w))) := by
  rw [ω.floerLinearizationCoeff_perturbationPullback_eq_sub hφ hφJ hu hKs hKt hXs hXt, hF,
    map_zero, smul_zero, sub_zero]

/-- **The formal adjoint under a holomorphic change of coordinates, off solutions.** Let `φ` be
`C²` at `w` with complex-linear derivative near `w`, with `(a, b) = dφ_w (1, 0)`. Read the
covector field `η` in the new coordinates as the `(0, 1)`-form
`η' (w') = η (φ w') ∘ (a + b J(φ w', u (φ w')))` (`TauCeti.Floer.covectorPullback`). Then the
formal adjoint of the linearized Floer operator of the pulled-back data along `u ∘ φ`, applied to
`η'` at `w`, is `det dφ_w = a² + b²` times the formal adjoint along `u` applied to `η` at `φ w`,
minus `b η'(w) ∘ (dJ(·)) F(u)`, for the target derivative `dJ` of `J(φ w, ·)` at `u (φ w)` and the
Floer operator `F(u)` at `φ w`. -/
theorem floerLinearizationAdjoint_perturbationPullback_eq_sub (ω : SymplecticForm V)
    (hφ : ContDiffAt ℝ 2 φ w)
    (hφJ : ∀ᶠ w' in 𝓝 w, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hη : DifferentiableAt ℝ η (φ w))
    (hJu : DifferentiableAt ℝ (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) (φ w)) :
    ω.floerLinearizationAdjoint (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ)
        (covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) w =
      (fderiv ℝ φ w).det • ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η (φ w) -
        (fderiv ℝ φ w stdComplexLineReal).2 •
          (covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η w).comp
            ((fderiv ℝ (fun y ↦ (J (φ w) y).toLinearMap.toContinuousLinearMap) (u (φ w))).flip
              (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
                (φ w))) := by
  have hφd : DifferentiableAt ℝ φ w := hφ.differentiableAt (by norm_num)
  have hφJw := hφJ.self_of_nhds
  set Ψ : ℝ × ℝ → V →L[ℝ] ℝ := fun z ↦ (η z).comp (J z (u z)).toLinearMap.toContinuousLinearMap
  set A : ℝ × ℝ → ℝ × ℝ := fun w' ↦ fderiv ℝ φ w' stdComplexLineReal
  -- The pulled-back field is `a (η ∘ φ) + b (Ψ ∘ φ)` for `Ψ = η ∘ J`, and since `J² = -1` its
  -- composite with `J` is `a (Ψ ∘ φ) - b (η ∘ φ)`.
  have hηe : covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η =
      fun w' ↦ (A w').1 • η (φ w') + (A w').2 • Ψ (φ w') := funext (covectorPullback_eq_add _ _ u η)
  have hηeJ : (fun w' ↦ (covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      u η w').comp ((J (φ w') ((u ∘ φ) w')).toLinearMap.toContinuousLinearMap)) =
      fun w' ↦ (A w').1 • Ψ (φ w') - (A w').2 • η (φ w') := by
    ext w' v
    simp [covectorPullback_apply, Ψ, A, sub_eq_add_neg]
  -- The derivatives of the composites with `φ` and of the coefficients `a`, `b`.
  have hA : DifferentiableAt ℝ A w :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hηφ : HasFDerivAt (fun w' ↦ η (φ w')) ((fderiv ℝ η (φ w)).comp (fderiv ℝ φ w)) w :=
    hη.hasFDerivAt.comp w hφd.hasFDerivAt
  have hΨφ : HasFDerivAt (fun w' ↦ Ψ (φ w')) ((fderiv ℝ Ψ (φ w)).comp (fderiv ℝ φ w)) w :=
    (hη.clm_comp hJu).hasFDerivAt.comp w hφd.hasFDerivAt
  have ha := hA.hasFDerivAt.fst
  have hb := hA.hasFDerivAt.snd
  have hLi : fderiv ℝ φ w stdComplexLineImag = (-(A w).2, (A w).1) := by
    simpa only [ContinuousLinearMap.coe_coe] using hφJw.apply_stdComplexLineImag_eq
  have hCR := (isComplexLinearMap_fderiv_fderiv_apply_stdComplexLineReal hφ
    hφJ).apply_stdComplexLineImag_eq
  simp only [ContinuousLinearMap.coe_coe] at hCR
  have hdet : (fderiv ℝ φ w).det = (A w).1 ^ 2 + (A w).2 ^ 2 := by
    rw [ContinuousLinearMap.det, hφJw.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe]
  rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, hηeJ, hηe,
    ((ha.fun_smul hηφ).fun_add (hb.fun_smul hΨφ)).fderiv,
    ((ha.fun_smul hΨφ).fun_sub (hb.fun_smul hηφ)).fderiv,
    ω.floerLinearizationCoeff_perturbationPullback_eq_sub hφd hφJw hu hKs hKt hXs hXt, hdet]
  -- Expand everything on a vector; the derivatives of `a` and `b` cancel by the Cauchy–Riemann
  -- equations.
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, hLi, A,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.add_comp]
  rw [(fderiv ℝ η (φ w)).apply_stdComplexLine (fderiv ℝ φ w stdComplexLineReal),
    (fderiv ℝ η (φ w)).apply_stdComplexLine (-_, _),
    (fderiv ℝ Ψ (φ w)).apply_stdComplexLine (fderiv ℝ φ w stdComplexLineReal),
    (fderiv ℝ Ψ (φ w)).apply_stdComplexLine (-_, _)]
  simp only [Ψ, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.apply_apply, map_neg,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', hCR]
  ring


/-- **Holomorphic changes of coordinates multiply the formal adjoint by the Jacobian.** Let `φ` be
`C²` at `w` with complex-linear derivative near `w`, with `(a, b) = dφ_w (1, 0)`, and let `u` solve
the Floer equation at `φ w`. Read the covector field `η` in the new coordinates as the
`(0, 1)`-form `η' (w') = η (φ w') ∘ (a + b J(φ w', u (φ w')))` (`TauCeti.Floer.covectorPullback`).
Then the formal adjoint of the linearized Floer operator of the pulled-back data along `u ∘ φ`,
applied to `η'` at `w`, is `det dφ_w = a² + b²` times the formal adjoint along `u` applied to `η`
at `φ w`. -/
theorem floerLinearizationAdjoint_perturbationPullback (ω : SymplecticForm V)
    (hφ : ContDiffAt ℝ 2 φ w)
    (hφJ : ∀ᶠ w' in 𝓝 w, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w' : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : DifferentiableAt ℝ u (φ w))
    (hKs : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u (φ w)), DifferentiableAt ℝ (Kt (φ w)) y)
    (hXs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (φ w))) (u (φ w)))
    (hXt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (φ w))) (u (φ w)))
    (hF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (φ w) =
      0)
    (hη : DifferentiableAt ℝ η (φ w))
    (hJu : DifferentiableAt ℝ (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) (φ w)) :
    ω.floerLinearizationAdjoint (fun w' y ↦ (J (φ w') y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ)
        (covectorPullback φ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) w =
      (fderiv ℝ φ w).det • ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η (φ w) := by
  rw [ω.floerLinearizationAdjoint_perturbationPullback_eq_sub hφ hφJ hu hKs hKt hXs hXt hη hJu, hF,
    map_zero, ContinuousLinearMap.comp_zero, smul_zero, sub_zero]

end Adjoint

end TauCeti.SymplecticForm
