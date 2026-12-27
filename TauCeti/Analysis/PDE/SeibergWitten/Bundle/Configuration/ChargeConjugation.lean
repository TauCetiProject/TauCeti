/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ConjugateDeterminant
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.ChargeConjugation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.ChargeConjugation

/-!
# Charge conjugation of Seiberg–Witten solutions and solution quotients

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold, `s'` its charge conjugate, and
`j` a conjugate-linear isometry of the model Clifford modules commuting with Clifford
multiplication, such as the quaternionic structure of the spinors. Charge conjugation sends a
configuration `(A, ψ)` of `s` to the configuration `(Ā, j ψ)` of `s'`, where `Ā` is the conjugate
connection on the determinant line (`TauCeti.SpinCStructure.detConnectionChargeConjEquiv`). This
file proves that

`(A, ψ, η, u) ↦ (Ā, j ψ, -η, ū)`

is a symmetry of the Seiberg–Witten equations and of their gauge groups:

* it is a bijection of configurations, carrying the action of `u` to that of `ū = u⁻¹`;
* it carries the solutions for `s` with perturbation `η` exactly to the solutions for `s'` with
  perturbation `-η`, since `F_Ā = -F_A`, `q(j ψ) = -q(ψ)` and `D_Ā (j ψ) = j (D_A ψ)`;
* hence it descends to a bijection of the solution quotients.

## Main definitions

* `TauCeti.SpinCStructure.monopoleConfigurationChargeConjEquiv`: the bijection of configurations.
* `TauCeti.SpinCStructure.monopoleSolutionsChargeConjEquiv`: the bijection of solutions.
* `TauCeti.SpinCStructure.monopoleModuliChargeConjEquiv`: the bijection of solution quotients.

## Main results

* `TauCeti.SpinCStructure.monopoleConfigurationChargeConjEquiv_smul`: `u` goes to `ū`.
* `TauCeti.SpinCStructure.isSolution_monopoleConfigurationChargeConjEquiv_iff`: charge conjugation
  of the Seiberg–Witten equations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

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
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))

/-! ### Configurations -/

section Configuration

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]

variable (o hQ b IB) in
/-- **Charge conjugation of configurations**: the bijection `(A, ψ) ↦ (Ā, j ψ)` from the
configurations of `s` to those of its charge conjugate. -/
def monopoleConfigurationChargeConjEquiv :
    s.MonopoleConfiguration o hQ b ρ hρ IB ≃
      s.chargeConj.MonopoleConfiguration o hQ b ρ' hρ' IB where
  toFun c := ⟨s.detConnectionChargeConjEquiv c.connection,
    s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) c.spinor⟩
  invFun c := ⟨s.detConnectionChargeConjEquiv.symm c.connection,
    (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _)).symm c.spinor⟩
  left_inv c := by simp
  right_inv c := by simp

/-- The connection of the conjugate configuration is the conjugate connection. -/
@[simp]
theorem connection_monopoleConfigurationChargeConjEquiv
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB c).connection =
      s.detConnectionChargeConjEquiv c.connection :=
  (rfl)

/-- The spinor of the conjugate configuration is `j ψ`. -/
@[simp]
theorem spinor_monopoleConfigurationChargeConjEquiv
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB c).spinor =
      s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) c.spinor :=
  (rfl)

/-- The connection of the configuration with conjugate `c` is the inverse conjugate of the
connection of `c`. -/
@[simp]
theorem connection_monopoleConfigurationChargeConjEquiv_symm
    (c : s.chargeConj.MonopoleConfiguration o hQ b ρ' hρ' IB) :
    ((s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB).symm c).connection =
      s.detConnectionChargeConjEquiv.symm c.connection :=
  (rfl)

/-- The spinor of the configuration with conjugate `c` is `j⁻¹` applied to the spinor of `c`. -/
@[simp]
theorem spinor_monopoleConfigurationChargeConjEquiv_symm
    (c : s.chargeConj.MonopoleConfiguration o hQ b ρ' hρ' IB) :
    ((s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB).symm c).spinor =
      (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _)).symm c.spinor :=
  (rfl)

/-- **Charge conjugation inverts gauge transformations**: `conj (u • c) = ū • conj c`. -/
theorem monopoleConfigurationChargeConjEquiv_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB (u • c) =
      u⁻¹ • s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB c := by
  ext1
  · -- The gauge transform of the connection is its translate by `π^* (i (-2 λ_u))`.
    have hA : (u • c).connection = ⟨_, mem_connectionForms_iff.2
        (c.connection.isConnectionForm.add_mpullback_proj _)⟩ :=
      Subtype.ext (MonopoleConfiguration.coe_connection_smul u c)
    refine Subtype.ext ?_
    rw [connection_monopoleConfigurationChargeConjEquiv, hA,
      coe_detConnectionChargeConjEquiv_add_mpullback_proj,
      MonopoleConfiguration.coe_connection_smul, connection_monopoleConfigurationChargeConjEquiv,
      ContMDiffMap.circleLogDeriv_inv, smul_neg]
    simp only [map_neg]
  · refine ContMDiffSection.ext fun x ↦ ?_
    rw [MonopoleConfiguration.spinor_smul_apply]
    simp only [spinor_monopoleConfigurationChargeConjEquiv,
      halfSpinorSectionChargeConjEquiv_apply, MonopoleConfiguration.spinor_smul_apply]
    rw [map_smulₛₗ, ContMDiffMap.coe_inv, Pi.inv_apply, Circle.coe_inv_eq_conj]

end Configuration

/-! ### Solutions and their gauge quotients -/

section Solutions

/- The base model space is a type in the lowest universe: `s` is a `Spinᶜ` structure on the tangent
bundle, whose fibres are `EB`, and charge conjugation is defined for bundles of such types. -/
variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]

variable [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
  (η : SmoothForm IB B ℝ 2)

/-- **Charge conjugation of the Seiberg–Witten equations**: `(Ā, j ψ)` solves the equations of the
charge conjugate with perturbation `-η` if and only if `(A, ψ)` solves those of `s` with
perturbation `η`. -/
theorem isSolution_monopoleConfigurationChargeConjEquiv_iff
    {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    (s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB c).IsSolution
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) hcov (-η) ↔
      c.IsSolution hs hcov η := by
  rw [MonopoleConfiguration.isSolution_iff, MonopoleConfiguration.isSolution_iff]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun x ↦ ?_)
  · rw [← s.selfDualPartForm_chargeConj_neg_eq_quadraticTwoFormSelfDual_iff (hρ' := hρ')
      (hj := hj)]
    simp only [connection_monopoleConfigurationChargeConjEquiv,
      spinor_monopoleConfigurationChargeConjEquiv, halfSpinorSectionChargeConjEquiv_apply,
      circleCurvature_detConnectionChargeConjEquiv, Submodule.coe_neg, Pi.neg_apply]
    rw [neg_sub_neg, ← neg_sub]
  · have h := s.halfSpinorDiracOperator_chargeConj_halfSpinorBundleChargeConjEquiv (hρ' := hρ')
      (hj := hj) hs (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) c.connection.val
      (s.detConnectionChargeConjEquiv c.connection).val cov (map_one _) rfl rfl hcov
      c.connection.isConnectionForm (s.detConnectionChargeConjEquiv c.connection).isConnectionForm
      (s.mpullback_detConnectionChargeConjEquiv c.connection)
      ((c.spinor.contMDiff x).mdifferentiableAt (by simp))
    have hψ : ⇑(s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) c.spinor) =
        fun y ↦ s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) y (c.spinor y) :=
      funext (s.halfSpinorSectionChargeConjEquiv_apply _ c.spinor)
    rw [connection_monopoleConfigurationChargeConjEquiv,
      spinor_monopoleConfigurationChargeConjEquiv, hψ]
    exact (Eq.congr_left h).trans (map_eq_zero_iff _ (LinearIsometryEquiv.injective _))

/-- **Charge conjugation of solutions**: the bijection `(A, ψ) ↦ (Ā, j ψ)` from the solutions for
`s` with perturbation `η` to the solutions for the charge conjugate with perturbation `-η`. -/
def monopoleSolutionsChargeConjEquiv :
    monopoleSolutions o hQ b ρ hρ hs hcov η ≃
      monopoleSolutions o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) hcov
        (-η) :=
  (s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB).subtypeEquiv fun _ ↦ by
    rw [mem_monopoleSolutions, mem_monopoleSolutions,
      isSolution_monopoleConfigurationChargeConjEquiv_iff]

/-- Charge conjugation of solutions is that of the underlying configurations. -/
@[simp]
theorem coe_monopoleSolutionsChargeConjEquiv (c : monopoleSolutions o hQ b ρ hρ hs hcov η) :
    (monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η c :
        s.chargeConj.MonopoleConfiguration o hQ b ρ' hρ' IB) =
      s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB c :=
  (rfl)

/-- The inverse of charge conjugation of solutions is that of the underlying configurations. -/
@[simp]
theorem coe_monopoleSolutionsChargeConjEquiv_symm
    (c : monopoleSolutions o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) hcov
      (-η)) :
    ((monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η).symm c :
        s.MonopoleConfiguration o hQ b ρ hρ IB) =
      (s.monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' j hj IB).symm c :=
  (rfl)

/-- Charge conjugation of solutions inverts gauge transformations. -/
theorem monopoleSolutionsChargeConjEquiv_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : monopoleSolutions o hQ b ρ hρ hs hcov η) :
    monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η (u • c) =
      u⁻¹ • monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η c :=
  Subtype.ext (s.monopoleConfigurationChargeConjEquiv_smul hρ hρ' j hj u c.val)

/-- **Charge conjugation of the solution quotients**: the bijection `[A, ψ] ↦ [Ā, j ψ]` from the
solutions modulo gauge for `s` with perturbation `η` to those for the charge conjugate with
perturbation `-η`. -/
def monopoleModuliChargeConjEquiv :
    MonopoleModuli o hQ b ρ hρ hs hcov η ≃
      MonopoleModuli o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) hcov
        (-η) :=
  MulAction.orbitRelQuotientCongr (MulEquiv.inv _)
    (monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η)
    (monopoleSolutionsChargeConjEquiv_smul hρ hρ' j hj hs hcov η)

/-- Charge conjugation of the class of a solution is the class of its charge conjugate. -/
@[simp]
theorem monopoleModuliChargeConjEquiv_mk (c : monopoleSolutions o hQ b ρ hρ hs hcov η) :
    monopoleModuliChargeConjEquiv hρ hρ' j hj hs hcov η (Quotient.mk _ c) =
      Quotient.mk _ (monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η c) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ c

/-- The inverse of charge conjugation of the solution quotients sends the class of a solution to
the class of the solution with that conjugate. -/
@[simp]
theorem monopoleModuliChargeConjEquiv_symm_mk
    (c : monopoleSolutions o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) hcov
      (-η)) :
    (monopoleModuliChargeConjEquiv hρ hρ' j hj hs hcov η).symm (Quotient.mk _ c) =
      Quotient.mk _ ((monopoleSolutionsChargeConjEquiv hρ hρ' j hj hs hcov η).symm c) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ c

end Solutions

end TauCeti.SpinCStructure
