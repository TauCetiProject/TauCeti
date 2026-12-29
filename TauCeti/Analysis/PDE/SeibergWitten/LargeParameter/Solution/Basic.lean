/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm

/-!
# Large-parameter solutions of the Seiberg–Witten equations

On an oriented Riemannian four-manifold with a two-form `ω₀`, such as a symplectic form, Taubes
studies the Seiberg–Witten equations perturbed by `r ω₀`, for large `r`. Relative to a reference
connection `∇` on a bundle of Clifford modules with a complex structure `J`, a solution is a
one-form `θ` and a positive spinor `χ` with

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`,

where `D'` is the Dirac operator of `∇' = ∇ + θ ⊗ J`, `σ_χ` is the Clifford two-form of `χ`, and `η`
is a forcing. This file defines these solutions, with `η`, `∇η` and `dd*η` bounded by a constant
`Λ`. The estimates for them on a closed symplectic four-manifold are in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic`.

## Main definitions

* `TauCeti.SeibergWitten.IsLargeParameterSolution`: solutions of the equations with forcing bounded
  by `Λ`.

## Main results

* `TauCeti.SeibergWitten.IsLargeParameterSolution.mono`: the bound `Λ` can be enlarged.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Solutions of the Seiberg–Witten equations at parameter `r`, with bounded forcing.** Let `V` be
a bundle of Clifford modules over an oriented Riemannian four-manifold, with a reference connection
`∇ = cov`, a complex structure `J` and isometries `κ` of the fibres with a model Clifford module.
The spinor `χ` and the one-form `θ` solve the Dirac equation `D' χ = 0` for the connection
`∇' = ∇ + θ ⊗ J`, and the curvature equation `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`, where `σ_χ` is the
Clifford two-form of `χ` and `ω₀` is a fixed two-form, such as a symplectic form. The spinor `χ` is
smooth and positive, and the forcing `η`, its covariant derivative `∇η` and `dd*η` are bounded
by `Λ`. -/
structure IsLargeParameterSolution (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (cov : _root_.CovariantDerivative I F V) (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    (J : Π x : M, V x →L[ℝ] V x) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W) (ω₀ : SmoothForm I M ℝ 2) (r Λ : ℝ)
    (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π x : M, V x) : Prop where
  /-- The spinor is smooth. -/
  contMDiff : CMDiff ∞ (T% χ)
  /-- The spinor is positive. -/
  mem_positiveHalfSpinors : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ
  /-- The Dirac equation for the connection `∇ + θ ⊗ J`. -/
  diracOperator_eq_zero : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0
  /-- The curvature equation. -/
  add_hodgeStar_apply_eq : ∀ x (u w : TangentSpace I x),
    (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
      r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]
  /-- The forcing is bounded. -/
  abs_apply_le : ∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖
  /-- The covariant derivative of the forcing is bounded. -/
  abs_derivBilinearTensor_le : ∀ x (u w v : TangentSpace I x),
    |(leviCivitaConnection I M).derivBilinearTensor (SmoothBundleForm.toBilinearSection η) x u w v|
      ≤ Λ * ‖u‖ * ‖w‖ * ‖v‖
  /-- The form `dd*η` is bounded. -/
  abs_mextDerivₗ_codifferential_le : ∀ x (u w : TangentSpace I x),
    |(mextDerivₗ I 1 (SmoothForm.codifferential oM rfl η)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖

omit [VectorBundle ℝ F V] in
variable {o ρ} in
/-- A solution with forcing bounded by `Λ` is a solution with forcing bounded by every `Λ' ≥ Λ`. -/
theorem IsLargeParameterSolution.mono {oM : Manifold.Orientation I M (Fin (2 + 2))}
    {cov : _root_.CovariantDerivative I F V} {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x}
    {J : Π x : M, V x →L[ℝ] V x} {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} {ω₀ : SmoothForm I M ℝ 2}
    {r Λ Λ' : ℝ} {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π x : M, V x}
    (h : IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ θ η χ) (hΛ : Λ ≤ Λ') :
    IsLargeParameterSolution o ρ oM cov c J κ ω₀ r Λ' θ η χ where
  contMDiff := h.contMDiff
  mem_positiveHalfSpinors := h.mem_positiveHalfSpinors
  diracOperator_eq_zero := h.diracOperator_eq_zero
  add_hodgeStar_apply_eq := h.add_hodgeStar_apply_eq
  abs_apply_le x u w := (h.abs_apply_le x u w).trans (by gcongr)
  abs_derivBilinearTensor_le x u w v := (h.abs_derivBilinearTensor_le x u w v).trans (by gcongr)
  abs_mextDerivₗ_codifferential_le x u w :=
    (h.abs_mextDerivₗ_codifferential_le x u w).trans (by gcongr)

end TauCeti.SeibergWitten
