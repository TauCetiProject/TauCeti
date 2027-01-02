/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Metric.Connection
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Leibniz

/-!
# Large-parameter solutions on a `Spinᶜ` structure as solutions on its spinor bundle

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of an oriented Riemannian four-manifold,
with positive half-spinor bundle `W⁺`, and `A₀` a reference connection on its determinant circle
bundle. For `r > 0` and a real two-form `ω₀`, Taubes studies the perturbed Seiberg–Witten equations

`D_A⁺ ψ = 0`,   `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω₀ + μ`

for a connection `A` on the determinant circle bundle and a section `ψ` of `W⁺`, with a forcing `μ`.
The curvatures are here real two-forms: the curvature of `A` is `i F_A`. The predicate
`TauCeti.SpinCStructure.IsLargeParameterSolution` says that `(A, ψ)` is a smooth solution and that
`μ`, `∇μ` and `d d* μ` are bounded; it allows any fixed two-form `F₀` in place of `F_{A₀}`.

The estimates of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter` are for a Riemannian bundle of
Clifford modules with a reference connection `∇` and a complex structure `J`, and for the equations

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + μ`

for a real one-form `θ` and a spinor `χ`, where `D'` is the Dirac operator of `∇ + θ ⊗ J` and `σ_χ`
is the Clifford two-form of `χ`. This file writes the first equations in the second form, on the
spinor bundle `W⁺ ⊕ W⁻` with the orthogonal sum of the metrics of its summands and the `Spinᶜ`
connection of `A₀` (`TauCeti.SpinCStructure.metricSpinorBundle`,
`TauCeti.SpinCStructure.metricSpinorConnection`):

* two connections on a circle bundle differ by an imaginary one-form, `A = A₀ + 2 i θ` with `θ`
  real; the `Spinᶜ` connection of `A` is that of `A₀` plus `θ ⊗ i`, and `(F_A - F_{A₀}) / 2 = dθ`;
* `χ = ψ / √r`, and the Clifford two-form of a positive spinor is `σ_χ = 4 q(χ)`.

## Main definitions

* `TauCeti.SpinCStructure.IsLargeParameterSolution`: solutions with bounded forcing.

## Main results

* `TauCeti.SpinCStructure.spinorFrame_and_spinorProjection_compatible` and
  `TauCeti.SpinCStructure.metricSpinorConnection_leviCivitaConnection_compatible`: the metric spinor
  bundle, with the projection of `ω₀` and the `Spinᶜ` connection of `A₀`, satisfies the hypotheses
  of the estimates for bundles of Clifford modules.
* `TauCeti.SpinCStructure.IsLargeParameterSolution.mono`: the bound `Λ` can be enlarged.
* `TauCeti.SpinCStructure.IsLargeParameterSolution.of_selfDualPart_sub`: a change of the fixed
  two-form `F₀` is a change of the forcing.
* `TauCeti.SpinCStructure.exists_mextDerivₗ_eq_and_diracOperator_eq_zero_and_add_hodgeStar_eq`: the
  two equations in the second form.
* `TauCeti.SpinCStructure.IsLargeParameterSolution.`
  `exists_mextDerivₗ_eq_and_isLargeParameterSolution`: solutions with bounded forcing are solutions
  on the spinor bundle in the sense of `TauCeti.SeibergWitten.IsLargeParameterSolution`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(d) and Section 2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
  CovariantDerivative
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

open TauCeti.Manifold

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_largeParameterModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_largeParameter (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E).symm.trans
    finrank_euclideanSpace_fin⟩

variable (s : SpinCStructure E (fun x : M ↦ TangentSpace I x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A₀ A : SmoothForm (I.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (oX : Manifold.Orientation I M (Fin (2 + 2)))

/-- The chiral Dirac operator `D_A⁺`, over the Levi-Civita connection. -/
local notation "D⁺[" A "]" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A
  (leviCivitaConnection I M) rfl (isMetricCompatible_leviCivitaConnection I)

/-- The `Spinᶜ` connection of `A₀` on the metric spinor bundle, over the Levi-Civita connection. -/
local notation "∇⁺⁻[" A₀ "]" => SpinCStructure.metricSpinorConnection o hQ b ρ hρ s hs A₀
  (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)

/-- The two-vector representing the two-form `ω₀` at `x`. -/
local notation "Ω[" ω₀ ", " x "]" =>
  LinearEquiv.symm (alternatingFormEquiv (TangentSpace I x) 2) (Subtype.val ω₀ x)

/-! ### The metric spinor bundle as a bundle of Clifford modules -/

omit [I.Boundaryless] [SigmaCompactSpace M]
  [ContinuousFiberNorm E (fun x : M ↦ TangentSpace I x)] in
variable {s oX} in
/-- **The metric spinor bundle in frames.** Let `ω₀` be a self-dual two-form of norm `√2` and `p x`
points of the principal bundle of `s`. Read in the frames of the points `p x`, the metric spinor
bundle is the model Clifford module with complex structure `i`. The projection of `ω₀` is
self-adjoint, idempotent and complex linear, and in the frames it is the model projection of the
two-vectors `Ω'_x` of `ω₀`, which are self-dual of norm `√2`. Positive spinors are positive in the
frames. These are the hypotheses on the frames and on the projection in the estimates for bundles of
Clifford modules in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter`. -/
theorem spinorFrame_and_spinorProjection_compatible {ω₀ : SmoothForm I M ℝ 2}
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (hωsd : ω₀ ∈ SmoothForm.selfDualForms oX)
    (hω₂ : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω₀.val x) (ω₀.val x) = 2)
    (p : ∀ x, s.P x) :
    (∀ x, Orientation.map (Fin (2 + 2)) (s.vectorFrame b (p x)).toLinearEquiv
      (oX.orientationAt x) = o) ∧
    (∀ x v ψ, s.spinorFrame o hQ b ρ hρ I (p x) (s.metricCliffordMul o hQ b ρ hρ I x v ψ) =
      ρ (ι Q (s.vectorFrame b (p x) v)) (s.spinorFrame o hQ b ρ hρ I (p x) ψ)) ∧
    (∀ x ψ, s.spinorFrame o hQ b ρ hρ I (p x) (s.spinorComplexStructure o hQ b ρ hρ I x ψ) =
      Complex.I • s.spinorFrame o hQ b ρ hρ I (p x) ψ) ∧
    (∀ x u v, ⟪s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x u, v⟫_ℝ =
      ⟪u, s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x v⟫_ℝ) ∧
    (∀ x ψ, s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x
      (s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x ψ) =
        s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x ψ) ∧
    (∀ x, (s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x).comp
      (s.spinorComplexStructure o hQ b ρ hρ I x) = (s.spinorComplexStructure o hQ b ρ hρ I x).comp
        (s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x)) ∧
    (∀ x u w, ⟪exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[ω₀, x],
      exteriorPower.ιMulti ℝ 2 ![s.vectorFrame b (p x) u, s.vectorFrame b (p x) w]⟫_ℝ =
        ω₀.val x ![u, w]) ∧
    (∀ x, o.hodgeStar (Fact.out : finrank ℝ V = 4).symm
      (exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[ω₀, x]) =
        exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[ω₀, x]) ∧
    (∀ x, ‖exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[ω₀, x]‖ ^ 2 = 2) ∧
    (∀ x ψ (φ : positiveHalfSpinors o ρ), s.spinorFrame o hQ b ρ hρ I (p x) ψ = φ →
      s.spinorFrame o hQ b ρ hρ I (p x) (s.spinorProjection o hQ b ρ hρ I (fun y ↦ Ω[ω₀, y]) x ψ) =
        SeibergWitten.cliffordProjection o ρ
          (exteriorPower.map 2 (s.vectorFrame b (p x)).toLinearMap Ω[ω₀, x]) φ) ∧
    ∀ x ψ, s.spinorFrame o hQ b ρ hρ I (p x) (s.positiveSpinor o hQ b ρ hρ I x ψ) ∈
      positiveHalfSpinors o ρ := by
  have hΩ (x : M) := alternatingFormEquiv_symm_mem_selfDualForms (o := o) (b := b) (s := s) (hoX x)
    hωsd
  have hΩ₂ (x : M) : ‖Ω[ω₀, x]‖ ^ 2 = 2 := by
    rw [← ContinuousAlternatingMap.alternatingFormInner_self_eq_norm_sq, hω₂]
  exact ⟨fun x ↦ hoX x ▸ s.map_vectorFrame_fiberOrientation (p x),
    fun x ↦ s.spinorFrame_metricCliffordMul (p x),
    fun x ↦ s.spinorFrame_spinorComplexStructure (p x),
    fun x ↦ s.inner_spinorProjection_left_eq_right _,
    fun x ↦ s.spinorProjection_spinorProjection (hΩ x) (hΩ₂ x),
    s.spinorProjection_comp_spinorComplexStructure _,
    fun x ↦ s.inner_map_vectorFrame_alternatingFormEquiv_symm_ιMulti (p x) (ω₀.val x),
    fun x ↦ s.hodgeStar_map_vectorFrame_of_mem_selfDualForms (p x) (hΩ x),
    fun x ↦ (congrArg (· ^ 2) (exteriorPower.norm_map (s.vectorFrame b (p x)).toLinearIsometry
      Ω[ω₀, x])).trans (hΩ₂ x),
    fun x _ _ h ↦ s.spinorFrame_spinorProjection (p x) _ h,
    fun x ψ ↦ (s.spinorFrame_positiveSpinor (IB := I) (p x) ψ).symm ▸
      s.halfSpinorFrame_mem_positiveHalfSpinors (p x) _⟩

omit [I.Boundaryless] in
variable {s} in
/-- **The `Spinᶜ` connection over the Levi-Civita connection.** For a connection `A₀` on the
determinant circle bundle, the `Spinᶜ` connection on the metric spinor bundle is smooth, compatible
with the metric and with Clifford multiplication, and the complex structure is parallel. These are
the hypotheses on the reference connection in the estimates for bundles of Clifford modules in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter`. -/
theorem metricSpinorConnection_leviCivitaConnection_compatible (hA₀ : IsConnectionForm A₀) :
    ContMDiffCovariantDerivative ∇⁺⁻[A₀] ∞ ∧ (∇⁺⁻[A₀]).IsMetricCompatible ∧
      (∀ x, (∇⁺⁻[A₀]).IsCliffordCompatibleAt (leviCivitaConnection I M)
        (s.metricCliffordMul o hQ b ρ hρ I) x) ∧
      ∀ x, (∇⁺⁻[A₀]).hom ∇⁺⁻[A₀] (s.spinorComplexStructure o hQ b ρ hρ I) x = 0 :=
  have hLC := isMetricCompatible_leviCivitaConnection I (M := M)
  ⟨s.contMDiffCovariantDerivative_metricSpinorConnection hs _ hLC hA₀,
    s.isMetricCompatible_metricSpinorConnection hs _ hLC hA₀,
    isCliffordCompatible_iff _ _ _ |>.1 (s.isCliffordCompatible_metricSpinorConnection hs A₀ _ hLC),
    s.hom_metricSpinorConnection_spinorComplexStructure_eq_zero hs A₀ _ hLC⟩

/-! ### Solutions with bounded forcing -/

/-- **Solutions of Taubes's equations with bounded forcing.** The pair `(A, ψ)` is a smooth solution
of `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F₀⁺ - (r / 4) ω₀ + μ` for a connection `A` on the determinant circle
bundle, and `μ`, `∇μ` and `d d* μ` are bounded by `Λ`. Here `F₀` is a fixed real two-form, such as
the curvature form of a reference connection. -/
structure IsLargeParameterSolution (F₀ ω₀ : SmoothForm I M ℝ 2) (r Λ : ℝ)
    (hA : IsConnectionForm A)
    (μ : SmoothForm I M ℝ 2) (ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x) : Prop where
  /-- The spinor is smooth. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
    (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x))
  /-- The Dirac equation. -/
  halfSpinorDiracOperator_eq_zero : ∀ x, D⁺[A] ψ x = 0
  /-- The curvature equation. -/
  selfDualPart_circleCurvature_eq : ∀ x, (SmoothForm.selfDualPart oX hA.circleCurvature).val x =
    alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
      (SmoothForm.selfDualPart oX F₀ - (r / 4) • ω₀ + μ).val x
  /-- The forcing is bounded by `Λ`. -/
  abs_apply_le : ∀ x (u w : TangentSpace I x), |μ.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖
  /-- The covariant derivative of the forcing is bounded by `Λ`. -/
  abs_derivBilinearTensor_le : ∀ x (u w v : TangentSpace I x),
    |(leviCivitaConnection I M).derivBilinearTensor (SmoothBundleForm.toBilinearSection μ) x u w v|
      ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖
  /-- The form `d d* μ` is bounded by `Λ`. -/
  abs_mextDerivₗ_codifferential_le : ∀ x (u w : TangentSpace I x),
    |(mextDerivₗ I 1 (SmoothForm.codifferential oX rfl μ)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖

variable {s hs oX} in
/-- A solution with forcing bounded by `Λ` is a solution with forcing bounded by every `Λ' ≥ Λ`. -/
theorem IsLargeParameterSolution.mono {hA : IsConnectionForm A} {F₀ ω₀ μ : SmoothForm I M ℝ 2}
    {r Λ Λ' : ℝ} {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (h : s.IsLargeParameterSolution hs oX F₀ ω₀ r Λ hA μ ψ) (hΛ : Λ ≤ Λ') :
    s.IsLargeParameterSolution hs oX F₀ ω₀ r Λ' hA μ ψ where
  contMDiff := h.contMDiff
  halfSpinorDiracOperator_eq_zero := h.halfSpinorDiracOperator_eq_zero
  selfDualPart_circleCurvature_eq := h.selfDualPart_circleCurvature_eq
  abs_apply_le x u w := (h.abs_apply_le x u w).trans (by gcongr)
  abs_derivBilinearTensor_le x u w v := (h.abs_derivBilinearTensor_le x u w v).trans (by gcongr)
  abs_mextDerivₗ_codifferential_le x u w :=
    (h.abs_mextDerivₗ_codifferential_le x u w).trans (by gcongr)

variable {s hs oX} in
/-- **Changing the fixed two-form.** A solution for the two-form `F₀` and the forcing `μ` is a
solution for the two-form `F₁` and the forcing `μ + (F₀ - F₁)⁺`. -/
theorem IsLargeParameterSolution.of_selfDualPart_sub {hA : IsConnectionForm A}
    {F₀ ω₀ μ : SmoothForm I M ℝ 2} {r Λ : ℝ} {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (h : s.IsLargeParameterSolution hs oX F₀ ω₀ r Λ hA μ ψ) (F₁ : SmoothForm I M ℝ 2) {Λ' : ℝ}
    (hν : ∀ x (u w : TangentSpace I x),
      |(SmoothForm.selfDualPart oX (F₀ - F₁)).val x ![u, w]| ≤ Λ' * ‖u‖ * ‖w‖)
    (hDν : ∀ x (u w v : TangentSpace I x), |(leviCivitaConnection I M).derivBilinearTensor
      (SmoothBundleForm.toBilinearSection (SmoothForm.selfDualPart oX (F₀ - F₁))) x u w v| ≤
        Λ' * ‖u‖ * ‖w‖ * ‖v‖)
    (hdν : ∀ x (u w : TangentSpace I x), |(mextDerivₗ I 1 (SmoothForm.codifferential oX rfl
      (SmoothForm.selfDualPart oX (F₀ - F₁)))).val x ![u, w]| ≤ Λ' * ‖u‖ * ‖w‖) :
    s.IsLargeParameterSolution hs oX F₁ ω₀ r (Λ + Λ') hA
      (μ + SmoothForm.selfDualPart oX (F₀ - F₁)) ψ where
  contMDiff := h.contMDiff
  halfSpinorDiracOperator_eq_zero := h.halfSpinorDiracOperator_eq_zero
  selfDualPart_circleCurvature_eq x := by
    rw [h.selfDualPart_circleCurvature_eq x, map_sub,
      show SmoothForm.selfDualPart oX F₀ - (r / 4) • ω₀ + μ =
        SmoothForm.selfDualPart oX F₁ - (r / 4) • ω₀ +
          (μ + (SmoothForm.selfDualPart oX F₀ - SmoothForm.selfDualPart oX F₁)) by abel]
  abs_apply_le x u w := by
    rw [Submodule.coe_add, Pi.add_apply, _root_.add_apply, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.abs_apply_le x u w) (hν x u w))
  abs_derivBilinearTensor_le x u w v := by
    have hd (φ : SmoothForm I M ℝ 2) ⦃σ τ : Π y : M, TangentSpace I y⦄
        (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
        MDifferentiableAt I 𝓘(ℝ, ℝ)
          (fun y ↦ (SmoothBundleForm.toBilinearSection φ y (σ y) (τ y) : ℝ)) x :=
      ((SmoothBundleForm.toBilinearSection φ).contMDiff.mdifferentiableAt
        (by simp)).clm_bundle_apply₂_trivial hσ hτ
    rw [map_add, ContMDiffSection.coe_add]
    refine (congrArg abs ((leviCivitaConnection I M).derivBilinearTensor_add_apply (hd μ)
      (hd _) u w v)).trans_le ?_
    rw [add_mul, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.abs_derivBilinearTensor_le x u w v) (hDν x u w v))
  abs_mextDerivₗ_codifferential_le x u w := by
    rw [map_add, map_add, Submodule.coe_add, Pi.add_apply, _root_.add_apply, add_mul, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (h.abs_mextDerivₗ_codifferential_le x u w) (hdν x u w))

variable {s hs oX} in
/-- **Taubes's equations on the spinor bundle.** Let `(A, ψ)` solve the Seiberg–Witten equations
`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω₀ + μ` with `r > 0`. Then `(F_A - F_{A₀}) / 2 = dθ`
for a real one-form `θ` such that the positive spinor `χ = ψ / √r` satisfies `D' χ = 0` for the
Dirac operator of `∇ + θ ⊗ i`, where `∇` is the `Spinᶜ` connection of `A₀`, and
`dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + μ`, where `σ_χ` is the Clifford two-form of `χ`. -/
theorem exists_mextDerivₗ_eq_and_diracOperator_eq_zero_and_add_hodgeStar_eq
    (hA₀ : IsConnectionForm A₀) (hA : IsConnectionForm A) {ω₀ μ : SmoothForm I M ℝ 2} {r : ℝ}
    (hr : 0 < r) {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)))
    (hD : ∀ x, D⁺[A] ψ x = 0)
    (hF : ∀ x, (SmoothForm.selfDualPart oX hA.circleCurvature).val x =
      alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x)) +
        (SmoothForm.selfDualPart oX hA₀.circleCurvature - (r / 4) • ω₀ + μ).val x) :
    ∃ θ : SmoothForm I M ℝ 1,
      (2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature) = mextDerivₗ I 1 θ ∧
      (∀ x, ((∇⁺⁻[A₀]).addOneForm
        (smulRightOneForm θ (s.spinorComplexStructure o hQ b ρ hρ I))).diracOperator
          (s.metricCliffordMul o hQ b ρ hρ I)
          (fun y ↦ s.positiveSpinor o hQ b ρ hρ I y ((√r)⁻¹ • ψ y)) x = 0) ∧
      ∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oX rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm (s.metricCliffordMul o hQ b ρ hρ I)
            (s.spinorComplexStructure o hQ b ρ hρ I)
            (fun y ↦ s.positiveSpinor o hQ b ρ hρ I y ((√r)⁻¹ • ψ y)) x u w - ω₀.val x ![u, w]) +
              μ.val x ![u, w] := by
  obtain ⟨θ, rfl, -⟩ := hA₀.existsUnique_eq_add_mpullback_proj_mapCoeff hA
  rw [hA₀.circleCurvature_add_mpullback_proj_mapCoeff θ hA] at hF ⊢
  refine ⟨(2 : ℝ)⁻¹ • θ, by rw [add_sub_cancel_left, _root_.map_smul], fun x ↦ ?_, fun x u w ↦ ?_⟩
  · have hDx : D⁺[_] (fun y ↦ (√r)⁻¹ • ψ y) x = 0 :=
      (s.halfSpinorDiracOperator_const_smul hs _ _ rfl _ (√r)⁻¹
        ((hψ x).mdifferentiableAt (by simp))).trans (by rw [hD x, smul_zero])
    rw [← metricSpinorConnection_add_mpullback_proj_mapCoeff]
    apply metricSpinorBundle_ext <;>
      rw [spinorComponents_diracOperator_metricSpinorConnection_positiveSpinor, hDx, map_zero] <;>
        rfl
  · -- `r q(ψ / √r) = q(ψ)`, by the scaling `q(√r χ) = r q(χ)`.
    have hψr : ((√r : ℝ) : ℂ) • (√r)⁻¹ • ψ x = ψ x := by
      rw [Complex.coe_smul]
      exact smul_inv_smul₀ (Real.sqrt_pos.2 hr).ne' _
    have h := hF x
    rw [← hψr, s.quadraticTwoForm_sqrt_smul hr.le, _root_.map_smul] at h
    simp only [map_add, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h
    rw [_root_.map_smul, _root_.map_smul, ← smul_add, ← SmoothForm.selfDualPart_apply,
      eq_sub_of_add_eq' h, cliffordTwoForm_positiveSpinor]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring

variable {s hs oX} in
/-- **Taubes's solutions on a `Spinᶜ` structure are large-parameter solutions on its spinor
bundle.** Let `(A, ψ)` be a solution of `D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + F_{A₀}⁺ - (r / 4) ω₀ + μ` with
bounded forcing `μ`, for `r > 0` and a connection `A₀`. Then `(F_A - F_{A₀}) / 2 = dθ` for a real
one-form `θ` which, with the forcing `μ` and the spinor `ψ / √r`, is a solution in the sense of
`TauCeti.SeibergWitten.IsLargeParameterSolution` on the spinor bundle with the `Spinᶜ` connection of
`A₀`, read in the frames of any points `p x` of the principal bundle. -/
theorem IsLargeParameterSolution.exists_mextDerivₗ_eq_and_isLargeParameterSolution
    {hA₀ : IsConnectionForm A₀} {hA : IsConnectionForm A} {ω₀ μ : SmoothForm I M ℝ 2} {r Λ : ℝ}
    {ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x}
    (h : s.IsLargeParameterSolution hs oX hA₀.circleCurvature ω₀ r Λ hA μ ψ) (hr : 0 < r)
    (p : ∀ x, s.P x) :
    ∃ θ : SmoothForm I M ℝ 1,
      (2 : ℝ)⁻¹ • (hA.circleCurvature - hA₀.circleCurvature) = mextDerivₗ I 1 θ ∧
      SeibergWitten.IsLargeParameterSolution o ρ oX ∇⁺⁻[A₀] (s.metricCliffordMul o hQ b ρ hρ I)
        (s.spinorComplexStructure o hQ b ρ hρ I) (fun x ↦ s.spinorFrame o hQ b ρ hρ I (p x)) ω₀ r Λ
        θ μ (fun y ↦ s.positiveSpinor o hQ b ρ hρ I y ((√r)⁻¹ • ψ y)) := by
  obtain ⟨θ, hθ, hdirac, hcurv⟩ :=
    exists_mextDerivₗ_eq_and_diracOperator_eq_zero_and_add_hodgeStar_eq hA₀ hA hr h.contMDiff
      h.halfSpinorDiracOperator_eq_zero h.selfDualPart_circleCurvature_eq
  exact ⟨θ, hθ,
    { contMDiff := s.contMDiff_positiveSpinor (h.contMDiff.const_smul_section (a := (√r)⁻¹))
      mem_positiveHalfSpinors := fun x ↦ by
        rw [spinorFrame_positiveSpinor]
        exact s.halfSpinorFrame_mem_positiveHalfSpinors (p x) _
      diracOperator_eq_zero := hdirac
      add_hodgeStar_apply_eq := hcurv
      abs_apply_le := h.abs_apply_le
      abs_derivBilinearTensor_le := h.abs_derivBilinearTensor_le
      abs_mextDerivₗ_codifferential_le := h.abs_mextDerivₗ_codifferential_le }⟩

end TauCeti.SpinCStructure
