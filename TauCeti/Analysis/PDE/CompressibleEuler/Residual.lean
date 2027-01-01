/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Euclidean.LinearMap

/-!
# The residual of the compressible Euler equations

Let `U = (ρ, v, s)` be a state and let `A` be a linear map from the spacetime `ℝ × ℝⁿ` to the space
of states, thought of as the derivative of a fluid field with value `U`. The *residual* of the
compressible Euler system in material form is

    ℰ(U, A) = (Bρ + ρ div v, Bv + ρ⁻¹ ∇P, Bs),

where `B = ∂ₜ + v · ∇` is the material derivative and `∇P = ∂_ρP ∇ρ + ∂_sP ∇s`, all derivatives
being read off from `A`. It is linear in `A`. Its values at the derivatives `ζ ⊗ Y`, for a covector
`ζ` and a state `Y`, are the *symbol* of the system in material form.

Let `D` be a set of unique differentiability. A `C¹` field on `D` with admissible states is a
classical solution exactly when the residual of its derivative vanishes. The equations hold up to
the boundary by continuity: a field which is `C¹` with admissible states on `D` and a classical
solution on a subset `D₀` dense in `D` is a classical solution on `D`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.residual`: the residual, a linear map in the
  derivative.
* `TauCeti.CompressibleEuler.EquationOfState.residualL`,
  `TauCeti.CompressibleEuler.EquationOfState.residualVariation`: the residual as a smooth function
  of the state with values in continuous linear maps, and its derivative.
* `TauCeti.CompressibleEuler.EquationOfState.materialSymbol`: the symbol in material form.
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_iff_residual`: on a set of unique
  differentiability, classical solutions are the `C¹` admissible fields of zero residual.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.of_subset_closure`: extension of the
  equations to the boundary.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the Euler equations in material form.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

namespace EquationOfState

variable (e : EquationOfState)

/-- The residual `(Bρ + ρ div v, Bv + ρ⁻¹ (∂_ρP ∇ρ + ∂_sP ∇s), Bs)` of the compressible Euler system
in material form at a state `U = (ρ, v, s)`, as a linear function of the derivative `A` of the
field. The material derivative is `A (1, v)`. -/
noncomputable def residual (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin n) × ℝ where
  toFun A := ((A (1, U.2.1)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2.1 i,
    (A (1, U.2.1)).2.1 + ∑ i, (e.pressureVariation U (A (0, EuclideanSpace.single i 1)) / U.1) •
      EuclideanSpace.single i 1,
    (A (1, U.2.1)).2.2)
  map_add' A A' := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Finset.sum_add_distrib]
      ring
    · simp only [add_apply, Prod.fst_add, Prod.snd_add, pressureVariation_add, add_div, add_smul,
        Finset.sum_add_distrib]
      abel
  map_smul' a A := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      ring
    · simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, pressureVariation_smul, smul_add,
        Finset.smul_sum, smul_smul, mul_div_assoc, RingHom.id_apply]

/-- The formula for the residual. -/
theorem residual_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residual U A =
      ((A (1, U.2.1)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2.1 i,
        (A (1, U.2.1)).2.1 + ∑ i,
          (e.pressureVariation U (A (0, EuclideanSpace.single i 1)) / U.1) •
            EuclideanSpace.single i 1,
        (A (1, U.2.1)).2.2) := (rfl)

/-- The vector `ρ⁻¹ Σᵢ (∂ᵢP) eᵢ` represents the functional `w ↦ ρ⁻¹ ∂_w P`. -/
private theorem inner_sum_pressureVariation_smul_single (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪∑ i, (e.pressureVariation U (A (0, EuclideanSpace.single i 1)) / U.1) •
        EuclideanSpace.single i (1 : ℝ), w⟫ = (U.1)⁻¹ * e.pressureVariation U (A (0, w)) := by
  have h : e.pressureVariation U (A (0, w)) =
      ∑ i, w i * e.pressureVariation U (A (0, EuclideanSpace.single i 1)) := by
    have hA : A (0, w) = ∑ i, w i • A (0, EuclideanSpace.single i 1) :=
      (A.comp (.inr ℝ ℝ _)).apply_eq_sum_single w
    rw [hA]
    simp only [pressureVariation_def, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

/-- The velocity component of the residual, tested against a spatial vector `w`, is
`⟪Bv, w⟫ + ρ⁻¹ ∂_w P`. -/
theorem inner_residual_snd_fst (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(e.residual U A).2.1, w⟫ =
      ⟪(A (1, U.2.1)).2.1, w⟫ + (U.1)⁻¹ * e.pressureVariation U (A (0, w)) := by
  simp only [residual_apply, inner_add_left, inner_sum_pressureVariation_smul_single]

/-- The residual of the derivative `dt ⊗ Y` is `Y`: the Euler system in material form is solved for
the time derivative. -/
@[simp]
theorem residual_fst_smulRight (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residual U ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight Y) = Y := by
  simp [residual_apply]

/-! ### Dependence on the state -/

/-- The residual at the state `U` as a continuous linear map on derivatives. -/
noncomputable def residualL (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  LinearMap.toContinuousLinearMap (e.residual U)

/-- The continuous linear map `residualL` has the values of the residual. -/
@[simp]
theorem residualL_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residualL U A = e.residual U A := (rfl)

/-- The set of admissible states is open. -/
theorem isOpen_setOf_mem_domain :
    IsOpen {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ | (U.1, U.2.2) ∈ e.domain} :=
  e.isOpen_domain.preimage (by fun_prop)

/-- The residual is a smooth function of the admissible state. -/
theorem contDiffOn_residualL :
    ContDiffOn ℝ ∞ (e.residualL (n := n)) {U | (U.1, U.2.2) ∈ e.domain} := by
  have hz : ContDiffOn ℝ ∞ (fun U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ (U.1, U.2.2))
      {U | (U.1, U.2.2) ∈ e.domain} := by fun_prop
  have hP := e.contDiffOn_densityDerivative.comp hz fun _ h ↦ h
  have hS := e.contDiffOn_entropyDerivative.comp hz fun _ h ↦ h
  have hρ : ∀ U ∈ {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ | (U.1, U.2.2) ∈ e.domain}, U.1 ≠ 0 :=
    fun U hU ↦ (e.domain_subset hU).1.ne'
  have hfst : ContDiffOn ℝ ∞ (fun U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ U.1)
      {U | (U.1, U.2.2) ∈ e.domain} := contDiff_fst.contDiffOn
  refine contDiffOn_clm_apply.2 fun A ↦ ?_
  have hA : ContDiffOn ℝ ∞ (fun U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ A (1, U.2.1))
      {U | (U.1, U.2.2) ∈ e.domain} := by fun_prop
  simp only [residualL_apply, residual_apply, pressureVariation_def]
  refine ContDiffOn.prodMk (hA.fst.add (hfst.mul contDiffOn_const))
    (ContDiffOn.prodMk (hA.snd.fst.add (ContDiffOn.sum fun i _ ↦ ?_)) hA.snd.snd)
  exact (((hP.mul contDiffOn_const).add (hS.mul contDiffOn_const)).div hfst hρ).smul
    contDiffOn_const

/-- The derivative of the residual in the state: `e.residualVariation U Y A` is the derivative at
`U` in the direction `Y` of `V ↦ e.residual V A`. -/
noncomputable def residualVariation (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  fderiv ℝ e.residualL U

/-- The variation of the residual is the derivative of `residualL`. -/
theorem residualVariation_def (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residualVariation U = fderiv ℝ e.residualL U := (rfl)

variable {e} in
/-- At an admissible state, the residual of a fixed derivative `A` has the derivative
`Y ↦ e.residualVariation U Y A`. -/
theorem hasFDerivAt_residual {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : (U.1, U.2.2) ∈ e.domain)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    HasFDerivAt (fun V ↦ e.residual V A) ((e.residualVariation U).flip A) U := by
  have h := ((e.contDiffOn_residualL.contDiffAt
    (e.isOpen_setOf_mem_domain.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const A U)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h
  exact h

variable {e} in
/-- The variation of the residual is jointly continuous in the admissible state, the direction and
the derivative. -/
theorem continuousOn_residualVariation {T : Type*} [TopologicalSpace T] {t : Set T}
    {U Y : T → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {A : T → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : ContinuousOn U t) (hmU : ∀ q ∈ t, ((U q).1, (U q).2.2) ∈ e.domain)
    (hY : ContinuousOn Y t) (hA : ContinuousOn A t) :
    ContinuousOn (fun q ↦ e.residualVariation (U q) (Y q) (A q)) t :=
  e.contDiffOn_residualL.continuousOn_fderiv_apply_apply e.isOpen_setOf_mem_domain (by simp) hU hmU
    hY hA

/-! ### The symbol in material form -/

/-- The symbol of the compressible Euler system in material form at the state `U` and the covector
`ζ`: the residual of the derivative `ζ ⊗ Y`, as a linear function of the state `Y`. -/
noncomputable def materialSymbol (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  e.residual U ∘ₗ ζ.smulRightₗ

/-- The symbol is the residual of the derivative `ζ ⊗ Y`. -/
theorem materialSymbol_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.materialSymbol U ζ Y = e.residual U (ζ.smulRight Y) := (rfl)

/-- If `k` is the vector representing the spatial part of `ζ`, the symbol maps `Y = (r, y, σ)` to
`(ζ (1, v) r + ρ ⟪k, y⟫, ζ (1, v) y + ρ⁻¹ (∂_ρP r + ∂_sP σ) k, ζ (1, v) σ)`. -/
theorem materialSymbol_apply_of_inner_eq (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : ∀ w, ⟪k, w⟫ = ζ (0, w)) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.materialSymbol U ζ Y = (ζ (1, U.2.1) * Y.1 + U.1 * ⟪k, Y.2.1⟫,
      ζ (1, U.2.1) • Y.2.1 + ((U.1)⁻¹ * e.pressureVariation U Y) • k, ζ (1, U.2.1) * Y.2.2) := by
  rw [materialSymbol_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hζ : ζ (0, Y.2.1) = ∑ i, Y.2.1 i • ζ (0, EuclideanSpace.single i 1) :=
      (ζ.comp (.inr ℝ ℝ _)).apply_eq_sum_single Y.2.1
    rw [hk, hζ]
    simp only [residual_apply, ContinuousLinearMap.smulRight_apply, Prod.smul_fst, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_residual_snd_fst]
    simp only [ContinuousLinearMap.smulRight_apply, Prod.smul_fst, Prod.smul_snd,
      pressureVariation_smul, inner_add_left, real_inner_smul_left, hk]
    ring
  · simp only [residual_apply, ContinuousLinearMap.smulRight_apply, Prod.smul_snd, smul_eq_mul]

/-! ### Classical solutions -/

variable {e} {D D₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- Let `q` be a point at which derivatives within `D` are unique, and let a field be differentiable
within `D` at `q` with an admissible state. Then the residual of its derivative vanishes exactly
when the Euler equations in material form hold at `q`. -/
theorem residual_fderivWithin_eq_zero_iff {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : UniqueDiffWithinAt ℝ D q) (hd : DifferentiableWithinAt ℝ U D q)
    (hmem : ((U q).1, (U q).2.2) ∈ e.domain) :
    e.residual (U q) (fderivWithin ℝ U D q) = 0 ↔
      (fderivWithin ℝ U D q (1, (U q).2.1)).1 =
          -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ = -((U q).1)⁻¹ *
            fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w)) ∧
        (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 = 0 := by
  have hP := e.inner_sum_pressureVariation_smul_single (U q) (fderivWithin ℝ U D q)
  simp only [fderivWithin_pressure_apply hq hd hmem]
  rw [residual_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]
  refine and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ (and_congr_left fun _ ↦ ?_)
  rw [← sub_neg_eq_add, sub_eq_zero]
  refine ⟨fun h w ↦ by rw [h, inner_neg_left, hP w, neg_mul],
    fun h ↦ ext_inner_right ℝ fun w ↦ ?_⟩
  rw [h w, inner_neg_left, hP w, neg_mul]

/-- **Classical solutions are the fields of zero residual**, among the `C¹` fields with admissible
states on a set of unique differentiability. -/
theorem isSolution_iff_residual (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) :
    e.IsSolution D U ↔ ∀ q ∈ D, e.residual (U q) (fderivWithin ℝ U D q) = 0 := by
  have h (q) (hq : q ∈ D) := residual_fderivWithin_eq_zero_iff (e := e) (hD q hq)
    (hU.differentiableOn one_ne_zero q hq) (hmem q hq)
  exact ⟨fun H q hq ↦ (h q hq).2 ⟨H.mass q hq, H.momentum q hq, H.entropy q hq⟩,
    fun H ↦ ⟨hD, hU, hmem, fun q hq ↦ ((h q hq).1 (H q hq)).1,
      fun q hq ↦ ((h q hq).1 (H q hq)).2.1, fun q hq ↦ ((h q hq).1 (H q hq)).2.2⟩⟩

/-- The residual of the derivative of a classical solution vanishes. -/
theorem IsSolution.residual_eq_zero (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ D) : e.residual (U q) (fderivWithin ℝ U D q) = 0 :=
  (isSolution_iff_residual h.uniqueDiffOn h.contDiffOn h.mem_domain).1 h q hq

/-- On a set of unique differentiability, the residual of a `C¹` field with admissible states is
continuous. -/
theorem continuousOn_residual (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) :
    ContinuousOn (fun q ↦ e.residual (U q) (fderivWithin ℝ U D q)) D := by
  have hc : ContinuousOn U D := hU.continuousOn
  have hA : ContinuousOn (fderivWithin ℝ U D) D := hU.continuousOn_fderivWithin hD le_rfl
  have hz : ContinuousOn (fun q ↦ ((U q).1, (U q).2.2)) D := hc.fst.prodMk hc.snd.snd
  have hP : ContinuousOn (fun q ↦ e.densityDerivative ((U q).1, (U q).2.2)) D :=
    e.contDiffOn_densityDerivative.continuousOn.comp hz hmem
  have hS : ContinuousOn (fun q ↦ e.entropyDerivative ((U q).1, (U q).2.2)) D :=
    e.contDiffOn_entropyDerivative.continuousOn.comp hz hmem
  have hρ (q) (hq : q ∈ D) : (U q).1 ≠ 0 := (e.domain_subset (hmem q hq)).1.ne'
  have hB : ContinuousOn (fun q ↦ fderivWithin ℝ U D q (1, (U q).2.1)) D :=
    hA.clm_apply (continuousOn_const.prodMk hc.snd.fst)
  have hi (i : Fin n) :
      ContinuousOn (fun q ↦ fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)) D :=
    hA.clm_apply continuousOn_const
  simp only [residual_apply, pressureVariation_def]
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ hB.snd.snd)
  · exact hB.fst.add (hc.fst.mul (continuousOn_finsetSum _ fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn
        (hi i).snd.fst))
  · exact hB.snd.fst.add (continuousOn_finsetSum _ fun i _ ↦
      (((hP.mul (hi i).fst).add (hS.mul (hi i).snd.snd)).div hc.fst hρ).smul continuousOn_const)

/-- **The Euler equations extend to the boundary.** Let `D` be a set of unique differentiability. A
field which is `C¹` with admissible states on `D` and a classical solution on a subset `D₀` dense in
`D` is a classical solution on `D`. For instance, `D₀` may be an open set on one side of a
hypersurface and `D` its union with a piece of the hypersurface. -/
theorem IsSolution.of_subset_closure (h : e.IsSolution D₀ U) (hD : UniqueDiffOn ℝ D)
    (hU : ContDiffOn ℝ 1 U D) (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hsub : D₀ ⊆ D) (hcl : D ⊆ closure D₀) : e.IsSolution D U := by
  refine (isSolution_iff_residual hD hU hmem).2 ?_
  have h₀ : EqOn (fun q ↦ e.residual (U q) (fderivWithin ℝ U D q)) (fun _ ↦ 0) D₀ := by
    intro q hq
    have hd : fderivWithin ℝ U D₀ q = fderivWithin ℝ U D q :=
      fderivWithin_subset hsub (h.uniqueDiffOn q hq)
        (hU.differentiableOn one_ne_zero q (hsub hq))
    simpa only [hd] using h.residual_eq_zero hq
  exact fun q hq ↦ h₀.of_subset_closure (continuousOn_residual hD hU hmem) continuousOn_const
    hsub hcl hq

end EquationOfState

end TauCeti.CompressibleEuler
