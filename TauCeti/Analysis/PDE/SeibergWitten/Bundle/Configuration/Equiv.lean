/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Equiv
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.Equiv
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Equiv

/-!
# Seiberg–Witten solutions of equivalent `Spinᶜ` structures

Let `φ : s ≃ t` be a smooth equivalence of `Spinᶜ` structures of rank four. It carries a
configuration `(A, ψ)` of `s` to the configuration `(φ_* A, Φ ψ)` of `t`, where `φ_* A` is the
transported connection on the determinant line and `Φ [p, ψ] = [φ p, ψ]`. This is a bijection of
configurations which commutes with gauge transformations.

On the tangent bundle of a Riemannian four-manifold, `(φ_* A, Φ ψ)` solves the Seiberg–Witten
equations `(F_A - η)⁺ = q(ψ)`, `D_A ψ = 0` of `t` if and only if `(A, ψ)` solves those of `s`, for
the same metric connection and the same perturbation `η`. So `φ` induces a bijection of the solution
quotients.

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.monopoleConfigurationEquiv`: the bijection
  `(A, ψ) ↦ (φ_* A, Φ ψ)` of configurations.
* `TauCeti.OrthonormalFrameLift.Equiv.monopoleSolutionsEquiv`: its restriction to solutions.
* `TauCeti.OrthonormalFrameLift.Equiv.monopoleModuliEquiv`: the bijection of solutions modulo gauge.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.monopoleConfigurationEquiv_smul`: equivariance for the gauge
  action.
* `TauCeti.OrthonormalFrameLift.Equiv.isSolution_monopoleConfigurationEquiv_iff`: naturality of the
  Seiberg–Witten equations.
* The lemmas `monopoleConfigurationEquiv_refl`, `monopoleConfigurationEquiv_symm`,
  `monopoleConfigurationEquiv_trans` and their analogues for `monopoleSolutionsEquiv` and
  `monopoleModuliEquiv`: functoriality in `φ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 4 and 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameLift.Equiv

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

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1

/-! ### Configurations -/

section Configuration

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s t : SpinCStructure F E 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC]
  (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))

variable (o hQ b ρ hρ) in
/-- **The bijection of configurations induced by a smooth equivalence of `Spinᶜ` structures**,
`(A, ψ) ↦ (φ_* A, Φ ψ)`. -/
def monopoleConfigurationEquiv :
    s.MonopoleConfiguration o hQ b ρ hρ IB ≃ t.MonopoleConfiguration o hQ b ρ hρ IB where
  toFun c := ⟨φ.detConnectionEquiv hφ c.connection, φ.associatedSectionEquiv S⁺ hφ c.spinor⟩
  invFun c := ⟨(φ.detConnectionEquiv hφ).symm c.connection,
    (φ.associatedSectionEquiv S⁺ hφ).symm c.spinor⟩
  left_inv c := by simp
  right_inv c := by simp

/-- The connection of the transported configuration is the transported connection. -/
@[simp]
theorem connection_monopoleConfigurationEquiv (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c).connection =
      φ.detConnectionEquiv hφ c.connection :=
  (rfl)

/-- The spinor of the transported configuration is `Φ ψ`. -/
@[simp]
theorem spinor_monopoleConfigurationEquiv (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c).spinor =
      φ.associatedSectionEquiv S⁺ hφ c.spinor :=
  (rfl)

/-- The connection of the configuration carried to `c` is the inverse transport of that of `c`. -/
@[simp]
theorem connection_monopoleConfigurationEquiv_symm (c : t.MonopoleConfiguration o hQ b ρ hρ IB) :
    ((φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).symm c).connection =
      (φ.detConnectionEquiv hφ).symm c.connection :=
  (rfl)

/-- The spinor of the configuration carried to `c` is `Φ⁻¹` applied to that of `c`. -/
@[simp]
theorem spinor_monopoleConfigurationEquiv_symm (c : t.MonopoleConfiguration o hQ b ρ hρ IB) :
    ((φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).symm c).spinor =
      (φ.associatedSectionEquiv S⁺ hφ).symm c.spinor :=
  (rfl)

/-- The bijection of configurations induced by the identity equivalence is the identity. -/
@[simp]
theorem monopoleConfigurationEquiv_refl :
    (Equiv.refl s).monopoleConfigurationEquiv (IB := IB) o hQ b ρ hρ contMDiff_fiberwiseMap_refl =
      _root_.Equiv.refl _ := by
  ext1 c
  ext1
  · simp
  · ext x : 1
    simp

/-- The bijection of configurations induced by the inverse equivalence is the inverse bijection. -/
theorem monopoleConfigurationEquiv_symm :
    φ.symm.monopoleConfigurationEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_symm hφ) =
      (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).symm := by
  ext1 c
  ext1
  · simp [φ.detConnectionEquiv_symm hφ]
  · ext x : 1
    simp

/-- The bijection of configurations induced by a composite equivalence is the composite of the
bijections. -/
theorem monopoleConfigurationEquiv_trans {u : SpinCStructure F E 4}
    [ContMDiffFiberBundle ∞ SpinC u.P IB IC] (ψ : t.Equiv u)
    (hψ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ ψ.toEquiv x)) :
    (φ.trans ψ).monopoleConfigurationEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ) =
      (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).trans
        (ψ.monopoleConfigurationEquiv o hQ b ρ hρ hψ) := by
  ext1 c
  ext1
  · simp [φ.detConnectionEquiv_trans hφ ψ hψ]
  · ext x : 1
    simp

/-- **The bijection of configurations commutes with gauge transformations.** -/
theorem monopoleConfigurationEquiv_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ (u • c) =
      u • φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c := by
  ext1
  · -- Both gauge transforms are translates by `π^* (i (-2 λ_u))`.
    refine Subtype.ext ?_
    rw [SpinCStructure.MonopoleConfiguration.coe_connection_smul]
    exact φ.coe_detConnectionEquiv_eq_add hφ
      (SpinCStructure.MonopoleConfiguration.coe_connection_smul u c)
  · refine ContMDiffSection.ext fun x ↦ ?_
    rw [SpinCStructure.MonopoleConfiguration.spinor_smul_apply]
    simp only [spinor_monopoleConfigurationEquiv,
      PrincipalBundle.Equiv.associatedSectionEquiv_apply,
      SpinCStructure.MonopoleConfiguration.spinor_smul_apply,
      PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ, _root_.map_smul]

end Configuration

/-! ### Solutions and their gauge quotients -/

section Solutions

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s t : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC]
  (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (ht : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))
  {cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
  (η : SmoothForm IB B ℝ 2)

/-- **Naturality of the Seiberg–Witten equations**: `(φ_* A, Φ ψ)` solves the equations of `t` with
perturbation `η` if and only if `(A, ψ)` solves those of `s` with perturbation `η`. -/
theorem isSolution_monopoleConfigurationEquiv_iff
    {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c).IsSolution ht hcov η ↔
      c.IsSolution hs hcov η := by
  rw [SpinCStructure.MonopoleConfiguration.isSolution_iff,
    SpinCStructure.MonopoleConfiguration.isSolution_iff]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun x ↦ ?_)
  · rw [connection_monopoleConfigurationEquiv, spinor_monopoleConfigurationEquiv,
      PrincipalBundle.Equiv.associatedSectionEquiv_apply,
      φ.circleCurvature_detConnectionEquiv hφ c.connection,
      φ.selfDualPartForm_eq_associatedContinuousLinearEquiv,
      φ.quadraticTwoFormSelfDual_associatedContinuousLinearEquiv, EmbeddingLike.apply_eq_iff_eq]
  · have h := φ.halfSpinorDiracOperator_associatedContinuousLinearEquiv (hρ := hρ) hφ hs ht
      c.connection cov (rfl : (-1 : ℂ) = -1) hcov
      ((c.spinor.contMDiff x).mdifferentiableAt (by simp))
    rw [connection_monopoleConfigurationEquiv, spinor_monopoleConfigurationEquiv,
      funext (φ.associatedSectionEquiv_apply hφ c.spinor)]
    exact (Eq.congr_left h).trans (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _))

variable (o hQ b ρ hρ) in
/-- **The bijection of solutions induced by a smooth equivalence of `Spinᶜ` structures**,
`(A, ψ) ↦ (φ_* A, Φ ψ)`, for a fixed perturbation. -/
def monopoleSolutionsEquiv :
    SpinCStructure.monopoleSolutions o hQ b ρ hρ hs hcov η ≃
      SpinCStructure.monopoleSolutions o hQ b ρ hρ ht hcov η :=
  (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).subtypeEquiv fun _ ↦ by
    rw [SpinCStructure.mem_monopoleSolutions, SpinCStructure.mem_monopoleSolutions,
      φ.isSolution_monopoleConfigurationEquiv_iff hφ hs ht]

/-- The bijection of solutions is that of the underlying configurations. -/
@[simp]
theorem coe_monopoleSolutionsEquiv (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ hs hcov η) :
    (φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η c :
        t.MonopoleConfiguration o hQ b ρ hρ IB) =
      φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ c :=
  (rfl)

/-- The inverse of the bijection of solutions is that of the underlying configurations. -/
@[simp]
theorem coe_monopoleSolutionsEquiv_symm
    (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ ht hcov η) :
    ((φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η).symm c :
        s.MonopoleConfiguration o hQ b ρ hρ IB) =
      (φ.monopoleConfigurationEquiv o hQ b ρ hρ hφ).symm c :=
  (rfl)

/-- The bijection of solutions induced by the identity equivalence is the identity. -/
@[simp]
theorem monopoleSolutionsEquiv_refl :
    (Equiv.refl s).monopoleSolutionsEquiv o hQ b ρ hρ contMDiff_fiberwiseMap_refl hs hs hcov η =
      _root_.Equiv.refl _ := by
  ext1 c
  exact Subtype.ext (by simp)

/-- The bijection of solutions induced by the inverse equivalence is the inverse bijection. -/
theorem monopoleSolutionsEquiv_symm :
    φ.symm.monopoleSolutionsEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_symm hφ) ht hs hcov η =
      (φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η).symm := by
  ext1 c
  exact Subtype.ext (by simp [φ.monopoleConfigurationEquiv_symm hφ])

/-- The bijection of solutions induced by a composite equivalence is the composite of the
bijections. -/
theorem monopoleSolutionsEquiv_trans
    {u : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
    [ContMDiffFiberBundle ∞ SpinC u.P IB IC] (ψ : t.Equiv u)
    (hψ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ ψ.toEquiv x))
    (hu : ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) u.frameFiber)) :
    (φ.trans ψ).monopoleSolutionsEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ)
        hs hu hcov η =
      (φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η).trans
        (ψ.monopoleSolutionsEquiv o hQ b ρ hρ hψ ht hu hcov η) := by
  ext1 c
  exact Subtype.ext (by simp [φ.monopoleConfigurationEquiv_trans hφ ψ hψ])

/-- The bijection of solutions commutes with gauge transformations. -/
theorem monopoleSolutionsEquiv_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ hs hcov η) :
    φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η (u • c) =
      u • φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η c :=
  Subtype.ext (φ.monopoleConfigurationEquiv_smul hφ u c.val)

variable (o hQ b ρ hρ) in
/-- **The bijection of solution quotients induced by a smooth equivalence of `Spinᶜ` structures**,
`[A, ψ] ↦ [φ_* A, Φ ψ]`, for a fixed perturbation. -/
def monopoleModuliEquiv :
    SpinCStructure.MonopoleModuli o hQ b ρ hρ hs hcov η ≃
      SpinCStructure.MonopoleModuli o hQ b ρ hρ ht hcov η :=
  MulAction.orbitRelQuotientCongr (MulEquiv.refl _)
    (φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η)
    (φ.monopoleSolutionsEquiv_smul hφ hs ht hcov η)

/-- The bijection of solution quotients sends the class of a solution to the class of its image. -/
@[simp]
theorem monopoleModuliEquiv_mk (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ hs hcov η) :
    φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht hcov η (Quotient.mk _ c) =
      Quotient.mk _ (φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η c) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ c

/-- The inverse bijection of solution quotients sends the class of a solution to the class of its
preimage. -/
@[simp]
theorem monopoleModuliEquiv_symm_mk
    (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ ht hcov η) :
    (φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht hcov η).symm (Quotient.mk _ c) =
      Quotient.mk _ ((φ.monopoleSolutionsEquiv o hQ b ρ hρ hφ hs ht hcov η).symm c) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ c

/-- The bijection of solution quotients induced by the identity equivalence is the identity. -/
@[simp]
theorem monopoleModuliEquiv_refl :
    (Equiv.refl s).monopoleModuliEquiv o hQ b ρ hρ contMDiff_fiberwiseMap_refl hs hs hcov η =
      _root_.Equiv.refl _ := by
  ext1 m
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [monopoleModuliEquiv_mk, monopoleSolutionsEquiv_refl]
  rfl

/-- The bijection of solution quotients induced by the inverse equivalence is the inverse
bijection. -/
theorem monopoleModuliEquiv_symm :
    φ.symm.monopoleModuliEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_symm hφ) ht hs hcov η =
      (φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht hcov η).symm := by
  ext1 m
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [monopoleModuliEquiv_mk, monopoleModuliEquiv_symm_mk, φ.monopoleSolutionsEquiv_symm hφ]

/-- The bijection of solution quotients induced by a composite equivalence is the composite of the
bijections. -/
theorem monopoleModuliEquiv_trans
    {u : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
    [ContMDiffFiberBundle ∞ SpinC u.P IB IC] (ψ : t.Equiv u)
    (hψ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ ψ.toEquiv x))
    (hu : ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) u.frameFiber)) :
    (φ.trans ψ).monopoleModuliEquiv o hQ b ρ hρ (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ)
        hs hu hcov η =
      (φ.monopoleModuliEquiv o hQ b ρ hρ hφ hs ht hcov η).trans
        (ψ.monopoleModuliEquiv o hQ b ρ hρ hψ ht hu hcov η) := by
  ext1 m
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [_root_.Equiv.trans_apply, monopoleModuliEquiv_mk, monopoleModuliEquiv_mk,
    monopoleModuliEquiv_mk, φ.monopoleSolutionsEquiv_trans hφ hs ht hcov η ψ hψ hu,
    _root_.Equiv.trans_apply]

end Solutions

end TauCeti.OrthonormalFrameLift.Equiv
