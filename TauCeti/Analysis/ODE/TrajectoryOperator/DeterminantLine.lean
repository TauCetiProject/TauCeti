/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
public import TauCeti.LinearAlgebra.Determinant.InfSup

/-!
# The determinant line of the trajectory operator

Let `A : ℝ → End(E)` be a continuous family of operators on a finite-dimensional real inner product
space `E` whose limits `A±` at `±∞` have Lyapunov forms, and let

`D_A u = u' + A u : W^{1,2}(ℝ, E) → L²(ℝ, E)`

be its trajectory operator. Write `U⁻ = TauCeti.squareIntegrableSolutionsOn A (Iio 0)` and
`S⁺ = TauCeti.squareIntegrableSolutionsOn A (Ioi 0)` for the initial values of the solutions of
`v' + A v = 0` that decay in backward and in forward time. For the linearization of the negative
gradient flow along a trajectory from `p` to `q` these model the tangent spaces of the unstable
manifold of `p` and of the stable manifold of `q`.

This file identifies the determinant line `det (ker D_A) ⊗ (det (coker D_A))^*` of `D_A` with the
finite-dimensional line `det U⁻ ⊗ det S⁺ ⊗ (det E)^*`
(`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`). It is assembled from three
identifications:

* the kernel of `D_A` is `U⁻ ⊓ S⁺`, by evaluating solutions at time `0`
  (`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`);
* the cokernel of `D_A` is `E ⧸ (U⁻ ⊔ S⁺)` (`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`):
  the range of `D_A` is closed, so its cokernel is the orthogonal complement of the range, which
  consists of the square-integrable solutions of the adjoint equation `w' = A† w`; evaluating these
  at time `0` gives the orthogonal complement of `U⁻ ⊔ S⁺`, a copy of `E ⧸ (U⁻ ⊔ S⁺)`. The class
  of a path `v` orthogonal to the range is sent to the class of `w 0`, for the continuous
  representative `w` of `v` (`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv_mk`);
* the exact sequence `0 → U⁻ ⊓ S⁺ → U⁻ × S⁺ → E → E ⧸ (U⁻ ⊔ S⁺) → 0` identifies
  `det (U⁻ ⊓ S⁺) ⊗ (det (E ⧸ (U⁻ ⊔ S⁺)))^*` with `det U⁻ ⊗ det S⁺ ⊗ (det E)^*`
  (`Submodule.detLineInfSupEquiv`).

When `D_A` is onto, which happens exactly when `U⁻ ⊔ S⁺ = E`
(`TauCeti.WeakDerivStep.surjective_trajectoryOperator_iff_sup_eq_top`), the cokernel vanishes and
the identification reads `det (ker D_A) ⊗ det E ≃ det U⁻ ⊗ det S⁺`
(`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`). This identification needs only the
kernel, so it is stated for any finite-dimensional real normed space. In Morse theory it is the
linear algebra relating the orientation of a space of parametrized trajectories carried by the
determinant line of the linearized operator to the orientation of the transverse intersection of
the unstable and stable manifolds given by orientations of the unstable manifold, the stable
manifold and the ambient manifold. The identification of `U⁻` and `S⁺` with the tangent spaces of
these manifolds is not made here.

## Main definitions

* `TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`: `ker D_A ≃ U⁻ ⊓ S⁺`.
* `TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`: `L²(ℝ, E) ⧸ range D_A ≃ E ⧸ (U⁻ ⊔ S⁺)`.
* `TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`: `det D_A ≃ det U⁻ ⊗ det S⁺ ⊗ (det E)^*`.
* `TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`: for transverse `U⁻` and `S⁺`,
  `det (ker D_A) ⊗ det E ≃ det U⁻ ⊗ det S⁺`.

## References

* M. Schwarz, *Morse Homology*, Birkhäuser, 1993, Chapter 2 (the kernel and cokernel of the
  linearized trajectory operator as spaces of decaying solutions) and Section 3.1 (coherent
  orientations through determinant lines).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter Module TensorProduct
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.WeakDerivStep

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → F →L[ℝ] F}

/-- **The kernel of the trajectory operator is the intersection of the decaying solutions.** For
a continuous family `A` of operators on a real Banach space `F`, with `L∞` class `AL`,
evaluation at time `0` identifies the kernel of `D_A u = u' + A u` on `W^{1,2}(ℝ, F)` with the
initial values of the solutions of `v' + A v = 0` that are square integrable both on `(-∞, 0)` and
on `(0, ∞)`. -/
def kerTrajectoryOperatorInfEquiv [CompleteSpace F] (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    (trajectoryOperator (p := 2) AL).ker ≃ₗ[ℝ]
      ↥(squareIntegrableSolutionsOn A (Iio 0) ⊓ squareIntegrableSolutionsOn A (Ioi 0)) :=
  kerTrajectoryOperatorEquiv hA AL hAL ≪≫ₗ
    LinearEquiv.ofEq _ _ (squareIntegrableSolutionsOn_Iio_inf_Ioi hA).symm

/-- `TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv` evaluates at time `0` any continuous
representative of the value of a kernel element. -/
theorem coe_kerTrajectoryOperatorInfEquiv [CompleteSpace F] (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (u : (trajectoryOperator (p := 2) AL).ker) {v : ℝ → F} (hv : Continuous v)
    (huv : ⇑(prev (ContinuousLinearMap.id ℝ (Lp F 2 (volume.restrict
        ((⊤ : Opens ℝ) : Set ℝ)))) u.val)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] v) :
    (kerTrajectoryOperatorInfEquiv hA AL hAL u : F) = v 0 :=
  kerTrajectoryOperatorEquiv_apply hA AL hAL u hv huv

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- **The determinant line of the kernel of a transverse trajectory operator.** Let `A` be a
continuous family of operators on a finite-dimensional real normed space `F`, with `L∞` class `AL`,
and let `U⁻` and `S⁺` be the initial values of the solutions of `v' + A v = 0` square integrable on
`(-∞, 0)` and on `(0, ∞)`. Suppose that `U⁻ ⊔ S⁺ = F`; for limits of `A` at `±∞` with Lyapunov
forms on an inner product space this is the condition for `D_A` to be onto
(`TauCeti.WeakDerivStep.surjective_trajectoryOperator_iff_sup_eq_top`). Then
`det (ker D_A) ⊗ det F` is identified with `det U⁻ ⊗ det S⁺`, through the identification of
the kernel with `U⁻ ⊓ S⁺` (`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`) and the short
exact sequence `0 → U⁻ ⊓ S⁺ → U⁻ × S⁺ → F → 0` (`Submodule.detLineInfEquivOfSupEqTop`). -/
def detLineKerTrajectoryOperatorEquiv (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (h : squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0) = ⊤) :
    detLine ℝ (trajectoryOperator (p := 2) AL).ker ⊗[ℝ] detLine ℝ F ≃ₗ[ℝ]
      detLine ℝ (squareIntegrableSolutionsOn A (Iio 0)) ⊗[ℝ]
        detLine ℝ (squareIntegrableSolutionsOn A (Ioi 0)) :=
  haveI := finiteDimensional_ker_trajectoryOperator hA AL hAL
  LinearEquiv.rTensor _ (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL)) ≪≫ₗ
    Submodule.detLineInfEquivOfSupEqTop _ _ h

/-- `TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv` transports the kernel factor along
the identification of the kernel with `U⁻ ⊓ S⁺`, and then applies
`Submodule.detLineInfEquivOfSupEqTop`. -/
theorem detLineKerTrajectoryOperatorEquiv_tmul (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (h : squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0) = ⊤)
    (x : detLine ℝ (trajectoryOperator (p := 2) AL).ker) (y : detLine ℝ F) :
    detLineKerTrajectoryOperatorEquiv hA AL hAL h (x ⊗ₜ y) =
      Submodule.detLineInfEquivOfSupEqTop _ _ h
        (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL) x ⊗ₜ y) :=
  (rfl)

end FiniteDimensional

end Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : ℝ → E →L[ℝ] E}

section InnerProduct

variable [FiniteDimensional ℝ E]

/-- The value map of the weak-derivative graph over `L²(ℝ, E)` is injective, by
`TauCeti.WeakDerivStep.ext`. -/
private theorem prevL_injective :
    Function.Injective ((prevL (ContinuousLinearMap.id ℝ
      (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
        WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) →ₗ[ℝ]
          Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) := fun _ _ h ↦
  ext (by simpa only [ContinuousLinearMap.coe_coe, prevL_apply] using h)

/-- An `L∞` class `BL` of the pointwise adjoint of `AL`, with `-BL` an `L∞` class of
`s ↦ -A(s)†`. -/
private def adjointClass (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose

private theorem adjointClass_ae_eq
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      adjointClass AL hAL s = ContinuousLinearMap.adjoint (AL s) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose_spec.1

private theorem neg_adjointClass_ae_eq
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ⇑(-adjointClass AL hAL) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -ContinuousLinearMap.adjoint (A s) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose_spec.2

/-- A path orthogonal to the range of `D_A` is the value of a unique element of the kernel of
`D_{-A†}`. -/
private def orthogonalRangeKerEquiv
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ↥(trajectoryOperator (p := 2) AL).rangeᗮ ≃ₗ[ℝ]
      (trajectoryOperator (p := 2) (-adjointClass AL hAL)).ker :=
  LinearEquiv.ofEq _ _ (orthogonal_range_trajectoryOperator_eq_map_ker
      (adjointClass_ae_eq AL hAL)) ≪≫ₗ
    (Submodule.equivMapOfInjective _ prevL_injective _).symm

private theorem prev_orthogonalRangeKerEquiv
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (v : ↥(trajectoryOperator (p := 2) AL).rangeᗮ) :
    prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))
      (orthogonalRangeKerEquiv AL hAL v).val = v := by
  rw [← prevL_apply]
  exact congrArg Subtype.val ((Submodule.equivMapOfInjective _ prevL_injective _).apply_symm_apply
    (LinearEquiv.ofEq _ _ (orthogonal_range_trajectoryOperator_eq_map_ker
      (adjointClass_ae_eq AL hAL)) v))

/-- The orthogonal complement of the range of `D_A` is identified with the orthogonal complement
of `U⁻ ⊔ S⁺` by evaluating the solutions of the adjoint equation at time `0`. -/
private def orthogonalRangeEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ↥(trajectoryOperator (p := 2) AL).rangeᗮ ≃ₗ[ℝ]
      ↥(squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0))ᗮ :=
  orthogonalRangeKerEquiv AL hAL ≪≫ₗ
    kerTrajectoryOperatorEquiv hA.clm_adjoint.neg (-adjointClass AL hAL)
      (neg_adjointClass_ae_eq AL hAL) ≪≫ₗ
    LinearEquiv.ofEq _ _ (squareIntegrableSolutions_neg_adjoint_eq_orthogonal_sup hA hminus hplus
      hbot htop)

/-- `orthogonalRangeEquiv` sends a path orthogonal to the range of `D_A` to the value at time `0`
of its continuous representative. -/
private theorem coe_orthogonalRangeEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (v : ↥(trajectoryOperator (p := 2) AL).rangeᗮ) {w : ℝ → E} (hw : Continuous w)
    (hvw : ⇑(v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w) :
    (orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL v : E) = w 0 :=
  kerTrajectoryOperatorEquiv_apply hA.clm_adjoint.neg (-adjointClass AL hAL)
    (neg_adjointClass_ae_eq AL hAL) (orthogonalRangeKerEquiv AL hAL v) hw
    ((prev_orthogonalRangeKerEquiv AL hAL v).symm ▸ hvw)

/-- **The cokernel of the trajectory operator.** Let `A` be a continuous family of operators on a
finite-dimensional real inner product space `E` whose limits at `±∞` have Lyapunov forms, with
`L∞` class `AL`. The cokernel of `D_A u = u' + A u` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is
identified with `E ⧸ (U⁻ ⊔ S⁺)`, the failure of the initial values of the solutions of
`v' + A v = 0` square integrable on `(-∞, 0)` and on `(0, ∞)` to span `E`. The range of `D_A` is
closed, a class in the cokernel has a unique representative `v` orthogonal to the range, and this
representative is a square-integrable solution of the adjoint equation `w' = A† w`; the class is
sent to the class of `w 0` (`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv_mk`). -/
def cokerTrajectoryOperatorEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸ (trajectoryOperator (p := 2) AL).range)
      ≃ₗ[ℝ] E ⧸ (squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0)) :=
  haveI := (isClosed_range_trajectoryOperator_of_hasLyapunovForm hA hminus hplus hbot htop AL
    hAL).completeSpace_coe
  (trajectoryOperator (p := 2) AL).range.quotientEquivOrthogonal.toLinearEquiv ≪≫ₗ
    orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL ≪≫ₗ
    (squareIntegrableSolutionsOn A (Iio 0) ⊔
      squareIntegrableSolutionsOn A (Ioi 0)).quotientEquivOrthogonal.symm.toLinearEquiv

/-- **The value of `TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`.** A path `v` orthogonal to
the range of `D_A`, with continuous representative `w`, is a solution of the adjoint equation
`w' = A† w`; its class in the cokernel of `D_A` is sent to the class of `w 0` in
`E ⧸ (U⁻ ⊔ S⁺)`. Every class has such a representative, since the range is closed. -/
theorem cokerTrajectoryOperatorEquiv_mk (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (trajectoryOperator (p := 2) AL).rangeᗮ) {w : ℝ → E} (hw : Continuous w)
    (hvw : ⇑v =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w) :
    cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (w 0) := by
  have := (isClosed_range_trajectoryOperator_of_hasLyapunovForm hA hminus hplus hbot htop AL
    hAL).completeSpace_coe
  simp only [cokerTrajectoryOperatorEquiv, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, Submodule.quotientEquivOrthogonal_mk _ v hv]
  rw [LinearIsometryEquiv.symm_apply_eq, Submodule.quotientEquivOrthogonal_mk _ _
      (by rw [← coe_orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL ⟨v, hv⟩ hw hvw]
          exact Subtype.property _)]
  exact Subtype.ext (coe_orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL ⟨v, hv⟩ hw hvw)

/-- **The determinant line of the trajectory operator.** Let `A` be a continuous family of
operators on a finite-dimensional real inner product space `E` whose limits at `±∞` have Lyapunov
forms, with `L∞` class `AL`, and let `U⁻` and `S⁺` be the initial values of the solutions of
`v' + A v = 0` square integrable on `(-∞, 0)` and on `(0, ∞)`. The determinant line
`det (ker D_A) ⊗ (det (coker D_A))^*` of `D_A u = u' + A u` is identified with
`det U⁻ ⊗ det S⁺ ⊗ (det E)^*`: the kernel and cokernel of `D_A` are `U⁻ ⊓ S⁺` and
`E ⧸ (U⁻ ⊔ S⁺)` (`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`,
`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`), and the exact sequence
`0 → U⁻ ⊓ S⁺ → U⁻ × S⁺ → E → E ⧸ (U⁻ ⊔ S⁺) → 0` relates their determinant lines to those of `U⁻`,
`S⁺` and `E` (`Submodule.detLineInfSupEquiv`). -/
def detLineTrajectoryOperatorEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ((trajectoryOperator (p := 2) AL :
        WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) →ₗ[ℝ]
          Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))).detLine ≃ₗ[ℝ]
      (detLine ℝ (squareIntegrableSolutionsOn A (Iio 0)) ⊗[ℝ]
        detLine ℝ (squareIntegrableSolutionsOn A (Ioi 0))) ⊗[ℝ] Dual ℝ (detLine ℝ E) :=
  TensorProduct.congr (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL))
      (LinearEquiv.detLineCongr
        (cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL)).symm.dualMap ≪≫ₗ
    (Submodule.detLineInfSupEquiv _ _).symm

/-- `TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv` transports `x ⊗ φ` along the
identifications of the kernel and the cokernel of `D_A`, and then applies the inverse of
`Submodule.detLineInfSupEquiv`. -/
theorem detLineTrajectoryOperatorEquiv_tmul (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (x : detLine ℝ (trajectoryOperator (p := 2) AL).ker)
    (φ : Dual ℝ (detLine ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸
      (trajectoryOperator (p := 2) AL).range))) :
    detLineTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL (x ⊗ₜ φ) =
      (Submodule.detLineInfSupEquiv _ _).symm
        (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL) x ⊗ₜ
          (φ ∘ₗ (LinearEquiv.detLineCongr
            (cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL)).symm.toLinearMap)) :=
  (rfl)

end InnerProduct

end TauCeti.WeakDerivStep
