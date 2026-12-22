/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Regular-point comparison for covariant-jet equations

This file is the regular-domain adapter between a monic covariant differential equation and the
native uniqueness theorem for analytic first-order complex systems.  The functions making up a
covariant jet are actual functions, and their derivative identities are actual-function inputs;
agreement of finitely many Fourier coefficients is deliberately absent from the interface.

The order is written as `n + 1`, so it is positive by construction.  The final derivative uses
the monic relation to eliminate the next jet, while the earlier derivatives shift to the next
coordinate.  The resulting system is homogeneous and linear.

The coordinate adapter consumes the changing-weight Serre iterates and their proved triangular
expansion. Since the ordinary jet already includes `(2πi)⁻ʲ`, its change matrix has diagonal one
and determinant one. For an analytic germ at a point of the upper half-plane, the forward
identity and its inverse show that normalized ordinary and covariant initial jets contain exactly
the same information. No coordinate identity is assumed.

This work was aided by Muse Spark and Codex. The reused normalized-jet supplier also credits
Claude; no new Claude review has been run for this repair.

## References

* Native changing-weight iterate and normalized-jet APIs:
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate`,
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.OrdinaryIterate`, and
  `TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet`.
* Terry Gannon, _The theory of vector-valued modular forms for the modular group_,
  arXiv:1310.4458, §2.4, as cited by those suppliers.
-/

public noncomputable section

open Complex Finset Metric Set
open scoped BigOperators Matrix Topology

namespace TauCeti

/-- The first `n + 1` entries of an actual covariant-jet family. -/
@[expose] def covariantJet {n : ℕ} (J : Fin (n + 1) → ℂ → ℂ) (z : ℂ) : Fin (n + 1) → ℂ :=
  fun j ↦ J j z

/-- The coordinate of an actual covariant jet is the corresponding scalar function. -/
@[simp] theorem covariantJet_apply {n : ℕ} (J : Fin (n + 1) → ℂ → ℂ) (z : ℂ)
    (j : Fin (n + 1)) : covariantJet J z j = J j z :=
  rfl

/-- The ordinary jet normalized by powers of `(2πi)⁻¹`.  This is the normalization in which a
Serre derivative has leading coefficient one. -/
def normalizedOrdinaryJet {n : ℕ} (y : ℂ → ℂ) (z : ℂ) : Fin (n + 1) → ℂ :=
  fun j ↦ (2 * (Real.pi : ℂ) * I)⁻¹ ^ j.val * iteratedDeriv j.val y z

/-- The rows of the covariant companion operator. -/
def covariantCompanionRows {n : ℕ} (scale : ℂ)
    (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    Fin (n + 1) → ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) :=
  Fin.lastCases
    ((scale * drift z (Fin.last n)) • ContinuousLinearMap.proj (R := ℂ) (Fin.last n) -
      ∑ j, (scale * coeff z j) • ContinuousLinearMap.proj (R := ℂ) j)
    (fun j ↦ scale • ContinuousLinearMap.proj (R := ℂ) j.succ +
      (scale * drift z j.castSucc) • ContinuousLinearMap.proj (R := ℂ) j.castSucc)

/-- The first-order companion operator attached to the covariant-jet identities.  Here `drift j`
is the coefficient `(k + 2j) E₂ / 12`, `scale` converts the normalized derivative to the ordinary
derivative, and `coeff` contains the coefficients of the exact monic relation. -/
def covariantCompanion {n : ℕ} (scale : ℂ) (drift coeff : ℂ → Fin (n + 1) → ℂ) (z : ℂ) :
    (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ :=
  ContinuousLinearMap.pi (covariantCompanionRows scale drift coeff z)

/-- Holomorphic scalar coefficients give an analytic first-order companion system. -/
theorem analyticAt_covariantCompanion {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {z₀ : ℂ}
    (hdrift : ∀ j, AnalyticAt ℂ (fun z ↦ drift z j) z₀)
    (hcoeff : ∀ j, AnalyticAt ℂ (fun z ↦ coeff z j) z₀) :
    AnalyticAt ℂ (covariantCompanion scale drift coeff) z₀ := by
  have hscale : AnalyticAt ℂ (fun _ : ℂ ↦ scale) z₀ := analyticAt_const
  have hproj (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun _ : ℂ ↦ (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := analyticAt_const
  have hdriftRow (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun z ↦ (scale * drift z j) • (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := by
    apply ((hscale.mul <| hdrift j).smul <| hproj j).congr
    exact Filter.Eventually.of_forall fun z ↦ by rfl
  have hcoeffRow (j : Fin (n + 1)) : AnalyticAt ℂ
      (fun z ↦ (scale * coeff z j) • (ContinuousLinearMap.proj (R := ℂ) j :
        (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ := by
    apply ((hscale.mul <| hcoeff j).smul <| hproj j).congr
    exact Filter.Eventually.of_forall fun z ↦ by rfl
  have hlast : AnalyticAt ℂ
      (fun z ↦ (scale * drift z (Fin.last n)) •
          (ContinuousLinearMap.proj (R := ℂ) (Fin.last n) :
            (Fin (n + 1) → ℂ) →L[ℂ] ℂ) -
        ∑ j, (scale * coeff z j) • (ContinuousLinearMap.proj (R := ℂ) j :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ :=
    (hdriftRow (Fin.last n)).sub <| Finset.analyticAt_fun_sum _ fun j _ ↦ hcoeffRow j
  have hstep (j : Fin n) : AnalyticAt ℂ
      (fun z ↦ scale • (ContinuousLinearMap.proj (R := ℂ) j.succ :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ) +
        (scale * drift z j.castSucc) • (ContinuousLinearMap.proj (R := ℂ) j.castSucc :
          (Fin (n + 1) → ℂ) →L[ℂ] ℂ)) z₀ :=
    analyticAt_const.add <| hdriftRow j.castSucc
  have hrows : AnalyticAt ℂ (covariantCompanionRows scale drift coeff) z₀ :=
    AnalyticAt.pi <| Fin.lastCases
      (by
        apply hlast.congr
        exact Filter.Eventually.of_forall fun z ↦ by
          simp [covariantCompanionRows])
      fun j ↦ by
        apply (hstep j).congr
        exact Filter.Eventually.of_forall fun z ↦ by
          simp [covariantCompanionRows]
  have hpi := (ContinuousLinearMap.piEquivL ℂ (Fin (n + 1) → ℂ) (fun _ ↦ ℂ)).toContinuousLinearMap
    |>.analyticAt (covariantCompanionRows scale drift coeff z₀)
  exact hpi.comp_of_eq hrows (by ext z v; rfl)

/-- The scalar covariant-jet derivative identities and the exact monic relation assemble into the
native first-order companion system. -/
theorem hasDerivAt_covariantJet {n : ℕ} {scale : ℂ}
    {drift coeff : ℂ → Fin (n + 1) → ℂ} {J : Fin (n + 1) → ℂ → ℂ} {z : ℂ}
    (hstep : ∀ j : Fin n, HasDerivAt (J j.castSucc)
      (scale * (J j.succ z + drift z j.castSucc * J j.castSucc z)) z)
    (hlast : HasDerivAt (J (Fin.last n))
      (scale * drift z (Fin.last n) * J (Fin.last n) z -
        ∑ j, scale * coeff z j * J j z) z) :
    HasDerivAt (covariantJet J)
      (covariantCompanion scale drift coeff z (covariantJet J z)) z := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [covariantJet, covariantCompanion, covariantCompanionRows] using hlast
  · simpa [covariantJet, covariantCompanion, covariantCompanionRows, mul_add, mul_assoc]
      using hstep j

/-- The proved unit triangular change matrix sends normalized ordinary jets of an analytic
complex germ to its actual changing-weight Serre jets. Positive imaginary part identifies the
complex germ with its restriction to the upper half-plane near the evaluation point. -/
theorem covariantJet_eq_normalizedCovariantJetMatrix_mulVec {n : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    covariantJet (fun j z ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) z =
      normalizedCovariantJetMatrix k (n + 1) (UpperHalfPlane.ofComplex z) *ᵥ
        normalizedOrdinaryJet y z := by
  have he : ((fun τ : UpperHalfPlane ↦ y τ) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z] y :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz).fun_comp y
  have hf : AnalyticAt ℂ ((fun τ : UpperHalfPlane ↦ y τ) ∘ UpperHalfPlane.ofComplex)
      (UpperHalfPlane.ofComplex z : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact hy.congr he.symm
  have h := normalizedCovariantJetEquiv_apply_normalizedJet k (n + 1)
    (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z) hf
  rw [normalizedCovariantJetEquiv_apply] at h
  change (fun j : Fin (n + 1) ↦
      serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) =
    normalizedCovariantJetMatrix k (n + 1) (UpperHalfPlane.ofComplex z) *ᵥ
      (fun j : Fin (n + 1) ↦ (2 * (Real.pi : ℂ) * I)⁻¹ ^ j.val *
        iteratedDeriv j.val y z)
  funext j
  simpa only [iterate_normalizedDerivOfComplex_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz, he.iteratedDeriv_eq] using congrFun h.symm j

/-- The inverse of the proved normalized coordinate change recovers the ordinary initial jet
from actual changing-weight Serre iterates. The forward identity is derived from the analytic
germ, rather than supplied as a hypothesis. -/
theorem normalizedOrdinaryJet_eq_nonsingInv_mulVec {n : ℕ} (k : ℤ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    normalizedOrdinaryJet y z =
      (normalizedCovariantJetMatrix k (n + 1) (UpperHalfPlane.ofComplex z))⁻¹ *ᵥ
        covariantJet (fun j z ↦ serreIter k j (fun τ ↦ y τ) (UpperHalfPlane.ofComplex z)) z := by
  let T := normalizedCovariantJetMatrix k (n + 1) (UpperHalfPlane.ofComplex z)
  have hunit : IsUnit T.det := by
    dsimp [T]
    rw [normalizedCovariantJetMatrix_det]
    exact isUnit_one
  rw [covariantJet_eq_normalizedCovariantJetMatrix_mulVec k y hz hy,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

private def solutionColumnOperator {n : ℕ} (j : Fin (n + 1)) :
    (Fin (n + 1) → ℂ) →L[ℂ]
      ((Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.smulRightL ℂ ℂ ℂ _ _ (ContinuousLinearMap.proj (R := ℂ) j)

private theorem hasDerivAt_solutionColumnOperator {n : ℕ} {f : ℂ → Fin (n + 1) → ℂ}
    {f' : Fin (n + 1) → ℂ} {z : ℂ} (j : Fin (n + 1)) (hf : HasDerivAt f f' z) :
    HasDerivAt (fun x ↦ solutionColumnOperator j (f x)) (solutionColumnOperator j f') z := by
  simpa [Function.comp_def] using
    ((solutionColumnOperator j).hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt

private theorem analyticAt_of_solutionMatrix_isUnit {n : ℕ}
    {A : ℂ → (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ}
    {vF : Fin (n + 1) → ℂ → Fin (n + 1) → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hodeF : ∀ j z, z ∈ U → HasDerivAt (vF j) (A z (vF j z)) z)
    (hdet : IsUnit (Matrix.det fun i j ↦ vF j z₀ i)) : AnalyticAt ℂ A z₀ := by
  let B : ℂ → (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ := fun z ↦
    ∑ j, solutionColumnOperator j (vF j z)
  have hBode (z : ℂ) (hz : z ∈ U) : HasDerivAt B ((A z).comp (B z)) z := by
    have hsum : HasDerivAt
        (fun x ↦ ∑ j, solutionColumnOperator j (vF j x))
        (∑ j, solutionColumnOperator j (A z (vF j z))) z :=
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        hasDerivAt_solutionColumnOperator j (hodeF j z hz)
    apply hsum.congr_deriv
    ext c i
    simp [B, solutionColumnOperator, ContinuousLinearMap.comp_apply]
  have hBdiff : DifferentiableOn ℂ B U := fun z hz ↦
    (hBode z hz).differentiableAt.differentiableWithinAt
  have hBanalytic : AnalyticAt ℂ B z₀ := hBdiff.analyticAt (hU.mem_nhds hz₀)
  have hBunit : IsUnit (B z₀) := by
    let Mz : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j ↦ vF j z₀ i
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
    rw [show (B z₀).toLinearMap = Mz.mulVecLin by
      apply LinearMap.ext
      intro x
      funext i
      have h : (∑ j, x j * vF j z₀ i) = (Mz *ᵥ x) i := by
        simp [Matrix.mulVec, dotProduct, Mz, mul_comm]
      simpa [B, solutionColumnOperator] using h]
    exact Matrix.isUnit_mulVecLin_iff.2 ((Matrix.isUnit_iff_isUnit_det _).2 <| by
      simpa [Mz] using hdet)
  have hBinv : AnalyticAt ℂ (fun z ↦ Ring.inverse (B z)) z₀ :=
    (analyticAt_inverse (𝕜 := ℂ) (IsUnit.unit hBunit)).comp (f := B) (x := z₀) hBanalytic
  apply (hBanalytic.deriv.mul hBinv).congr
  filter_upwards [hU.mem_nhds hz₀,
    hBanalytic.continuousAt (Units.isOpen.mem_nhds hBunit)] with z hz hzu
  exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ hzu).2 (hBode z hz).deriv.symm).symm

/-- **Regular-point covariant-jet basis comparison.**  Suppose `n + 1` actual component
solutions and one further actual solution give vector-valued covariant jets satisfying the same
analytic first-order companion system on an open connected regular domain.  If the component jet
matrix is invertible at `z₀`, the further solution is a unique constant linear combination,
whose coefficients are determined by its initial covariant jet.

The conclusion includes the initial-jet equation: this makes coefficient uniqueness independent
of any choice of higher-derivative presentation of the scalar equality. -/
theorem existsUnique_eq_sum_of_covariantJetMatrix_isUnit {n : ℕ}
    {A : ℂ → (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ}
    {v : ℂ → Fin (n + 1) → ℂ} {vF : Fin (n + 1) → ℂ → Fin (n + 1) → ℂ}
    {y : ℂ → ℂ} {F : Fin (n + 1) → ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hode : ∀ z ∈ U, HasDerivAt v (A z (v z)) z)
    (hodeF : ∀ j z, z ∈ U → HasDerivAt (vF j) (A z (vF j z)) z)
    (hy : ∀ z, v z 0 = y z) (hF : ∀ j z, vF j z 0 = F j z)
    (hdet : IsUnit (Matrix.det fun i j ↦ vF j z₀ i)) :
    ∃! c : Fin (n + 1) → ℂ,
      (fun i j ↦ vF j z₀ i) *ᵥ c = v z₀ ∧
        ∀ z ∈ U, y z = ∑ j, c j * F j z := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j ↦ vF j z₀ i
  let c : Fin (n + 1) → ℂ := M⁻¹ *ᵥ v z₀
  let w : ℂ → Fin (n + 1) → ℂ := fun z ↦ ∑ j, c j • vF j z
  have hc : M *ᵥ c = v z₀ := by
    dsimp [c]
    calc
      M *ᵥ (M⁻¹ *ᵥ v z₀) = (M * M⁻¹) *ᵥ v z₀ := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v z₀ := by
        rw [Matrix.mul_nonsing_inv M hdet]
      _ = v z₀ := Matrix.one_mulVec _
  have hw₀ : w z₀ = v z₀ := by
    ext i
    have hi := congrFun hc i
    simpa [w, M, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm] using hi
  have hwode (z : ℂ) (hz : z ∈ U) : HasDerivAt w (A z (w z)) z := by
    have hsum : HasDerivAt (fun x ↦ ∑ j, c j • vF j x)
        (∑ j, c j • A z (vF j z)) z :=
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hodeF j z hz).const_smul (c j)
    simpa [w, map_sum, map_smul] using hsum
  have hw : DifferentiableOn ℂ w U := fun z hz ↦
    (hwode z hz).differentiableAt.differentiableWithinAt
  have hv : DifferentiableOn ℂ v U := fun z hz ↦
    (hode z hz).differentiableAt.differentiableWithinAt
  have hA : AnalyticAt ℂ A z₀ :=
    analyticAt_of_solutionMatrix_isUnit hU hz₀ hodeF hdet
  have heq : EqOn v w U :=
    eqOn_of_hasDerivAt_clm_apply_add (b := fun _ ↦ 0) hU hU_conn hz₀ hA hv hw
      (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hode z hz)
      (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hwode z hz) hw₀.symm
  refine ⟨c, ⟨by simpa [M] using hc, fun z hz ↦ ?_⟩, fun d hd ↦ ?_⟩
  · have hzero := congrFun (heq hz) (0 : Fin (n + 1))
    simpa [hy, hF, w, smul_eq_mul] using hzero
  · have hMinj : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2 <| by
        simpa [M] using hdet)
    apply hMinj
    have hdM : M *ᵥ d = v z₀ := by simpa [M] using hd.1
    exact hdM.trans hc.symm

/-- Two actual solutions of the same analytic covariant companion system that have equal initial
covariant jets agree on their connected common regular domain. -/
theorem eqOn_of_covariantJets_eq {n : ℕ}
    {A : ℂ → (Fin (n + 1) → ℂ) →L[ℂ] Fin (n + 1) → ℂ}
    {v₁ v₂ : ℂ → Fin (n + 1) → ℂ} {y₁ y₂ : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hA : AnalyticAt ℂ A z₀)
    (hode₁ : ∀ z ∈ U, HasDerivAt v₁ (A z (v₁ z)) z)
    (hode₂ : ∀ z ∈ U, HasDerivAt v₂ (A z (v₂ z)) z)
    (hy₁ : ∀ z, v₁ z 0 = y₁ z) (hy₂ : ∀ z, v₂ z 0 = y₂ z)
    (hjet : v₁ z₀ = v₂ z₀) : EqOn y₁ y₂ U := by
  have hv₁ : DifferentiableOn ℂ v₁ U := fun z hz ↦
    (hode₁ z hz).differentiableAt.differentiableWithinAt
  have hv₂ : DifferentiableOn ℂ v₂ U := fun z hz ↦
    (hode₂ z hz).differentiableAt.differentiableWithinAt
  have heq := eqOn_of_hasDerivAt_clm_apply_add (b := fun _ ↦ 0) hU hU_conn hz₀ hA hv₁ hv₂
    (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hode₁ z hz)
    (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ by simpa using hode₂ z hz) hjet
  intro z hz
  simpa [hy₁, hy₂] using congrFun (heq hz) (0 : Fin (n + 1))

end TauCeti

end
