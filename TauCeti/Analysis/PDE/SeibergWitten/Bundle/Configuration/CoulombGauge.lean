/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.CoulombGauge
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Energy
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle

/-!
# Seiberg–Witten solutions in global Coulomb gauge

Let `s` be a `Spinᶜ` structure of rank four over a closed connected oriented Riemannian manifold
`B`, and fix a connection `A₀` on its determinant line. Every connection on the determinant line is
`A₀ + i θ` for a real one-form `θ`, and a gauge transformation `u : B → U(1)` replaces `θ` by
`θ - 2 λ_u`, `λ_u = -i dlog u`. So every configuration `(A, ψ)` is gauge equivalent to one with

`A = A₀ + i θ`,   `d*θ = 0`,   harmonic periods of `θ` in `[0, 4π)`

(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico`).
The period `4π`, and not `2π`, comes from the action of `u` on the determinant line by `u²`.

On a closed four-manifold the solutions of the Seiberg–Witten equations with perturbation `η` have
curvature bounded in `L²` by a constant that depends only on a bound for `|η⁺|`
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_forall_isSolution_norm_toL2Form_circleCurvature_le`). In the gauge above
the one-form `θ` is then bounded in `L²` by such a constant too
(`TauCeti.SpinCStructure.MonopoleConfiguration.`
`exists_forall_isSolution_exists_smul_codifferential_eq_zero_and_norm_toL2Form_le`). This
bound, uniform over all solutions and over bounded families of perturbations, is the starting point
of the bootstrap that proves that the space of solutions modulo gauge is compact.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico`:
  every configuration has a representative in Coulomb gauge with bounded harmonic periods.
* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_forall_isSolution_norm_toL2Form_circleCurvature_le`:
  the uniform `L²` bound for the curvature of solutions.
* `TauCeti.SpinCStructure.MonopoleConfiguration.`
  `exists_forall_isSolution_exists_smul_codifferential_eq_zero_and_norm_toL2Form_le`:
  the uniform `L²` bound for solutions in this gauge.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, §4.1, p. 10.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
-/

public section

noncomputable section

open Bundle Manifold Module Set CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.compactlySupportedForms (toL2Form ofCompactSpace)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace Real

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

namespace MonopoleConfiguration

/-! ### The curvature of solutions -/

section Curvature

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B] [ConnectedSpace B] [ChartedSpace EB B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

/-- The Riemannian volume, the `L²` metric and the Levi-Civita connection need only a continuous
metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceMonopoleCoulombGauge :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The Levi-Civita connection is compatible with a metric of class `C¹`. -/
local instance instIsContMDiffRiemannianBundleOneTangentSpaceMonopoleCoulombGauge :
    IsContMDiffRiemannianBundle IB 1 EB (fun x : B ↦ TangentSpace IB x) :=
  .of_le (n := ∞) (by norm_num)

/-- The tangent spaces have the dimension of the model space. -/
local instance fact_finrank_tangentSpace_monopoleCoulombGauge (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The `L²` class of a smooth form on the compact manifold `B`. -/
local notation "⟦" α "⟧₂" => toL2Form IB B _ (ofCompactSpace IB B _ α)

include hs in
/-- **The curvature of solutions is bounded in `L²`**, uniformly over all solutions and over all
perturbations `η` with `|η⁺| ≤ N`. By `TauCeti.SpinCStructure.norm_selfDualPartForm_le` it suffices
that `|η| ≤ N`. -/
theorem exists_forall_isSolution_norm_toL2Form_circleCurvature_le
    (om : Manifold.Orientation IB B (Fin (2 + 2)))
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (N : ℝ) :
    ∃ R, ∀ η : SmoothForm IB B ℝ 2,
      (∀ x, ‖s.selfDualPartForm o hQ b x (η.val x)‖ ≤ N) →
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ IB,
        c.IsSolution hs (isMetricCompatible_leviCivitaConnection IB) η →
          ‖⟦c.connection.isConnectionForm.circleCurvature⟧₂‖ ≤ R := by
  obtain ⟨K, -, hK⟩ := (leviCivitaConnection IB B).exists_nonneg_forall_neg_le_scalarCurvature
  -- The energy bound; its right side does not involve the solution or the perturbation.
  have key (η : SmoothForm IB B ℝ 2)
      (hη : ∀ x, ‖s.selfDualPartForm o hQ b x (η.val x)‖ ≤ N)
      (c : s.MonopoleConfiguration o hQ b ρ hρ IB)
      (hc : c.IsSolution hs (isMetricCompatible_leviCivitaConnection IB) η) :=
    s.integral_inner_circleCurvature_self_le_of_halfSpinorDiracOperator_eq_zero hs om hom h₂
      c.connection.isConnectionForm c.spinor.contMDiff
      (η := fun x ↦ s.selfDualTwoVector o hQ b x (s.selfDualPartForm o hQ b x (η.val x)))
      (isSolution_iff.1 hc).2 (fun x ↦ by
        have h := congrArg (s.selfDualTwoVector o hQ b x) (sub_eq_iff_eq_add.1
          ((map_sub (s.selfDualPartForm o hQ b x) _ _).symm.trans ((isSolution_iff.1 hc).1 x)))
        rwa [map_add, selfDualTwoVector_selfDualPartForm, selfDualTwoVector_apply s
          (s.quadraticTwoFormSelfDual o hQ b ρ hρ (c.spinor x)),
          selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
          LinearEquiv.symm_apply_apply] at h)
      (C := 2 * √2 * N + K) (N := N) (fun x ↦ by
        rw [LinearIsometry.norm_map]
        have h := mul_le_mul_of_nonneg_left (hη x) (show 0 ≤ 2 * √2 by positivity)
        linarith [hK x])
      fun x ↦ (LinearIsometry.norm_map _ _).trans_le (hη x)
  have hnorm (α : SmoothForm IB B ℝ 2) :=
    (real_inner_self_eq_norm_sq ⟦α⟧₂).symm.trans
      (compactlySupportedForms.inner_toL2Form_ofCompactSpace α α)
  exact ⟨√_, fun η hη c hc ↦ Real.le_sqrt_of_sq_le ((hnorm _).trans_le (key η hη c hc))⟩

end Curvature

variable {n : ℕ} {B : Type} [TopologicalSpace B] [ChartedSpace (CoordinateSpace n) B]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [T2Space B] [CompactSpace B]
  [PathConnectedSpace B]

/-! ### The Coulomb gauge of a configuration -/

section Gauge

variable {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s : SpinCStructure F E 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  {m l : ℕ} (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin m))
  (hkl : 0 + 1 + 1 + l = m) (hkl' : 0 + 1 + (l + 1) = m)

/-- **The global Coulomb gauge of a Seiberg–Witten configuration.** Let `A₀` be a connection on the
determinant line of a `Spinᶜ` structure of rank four over a closed connected oriented Riemannian
manifold of dimension at least two. Every configuration `(A, ψ)` has a gauge transform whose
connection is `A₀ + i θ` for a real one-form `θ` with `d*θ = 0` and harmonic periods in
`[0, 4π)`. -/
theorem exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico
    (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n))
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n)) :
    ∃ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), B; 𝓡 1, Circle⟯)
      (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 1),
      (u • c).connection.val = A₀.val + SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ 𝓘(ℝ, CoordinateSpace n) (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ) ∧
        SmoothForm.codifferential om hkl' θ = 0 ∧
        ∀ j, harmonicPeriods om hkl hkl' θ j ∈ Ico 0 (4 * π) := by
  obtain ⟨θ₀, hθ₀, -⟩ := A₀.isConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff
    c.connection.isConnectionForm
  beta_reduce at hθ₀
  -- Normalize `θ₀ / 2`, since `u` changes `θ₀` by `-2 λ_u`.
  obtain ⟨u, hu, hper⟩ :=
    exists_codifferential_sub_circleLogDeriv_eq_zero_and_harmonicPeriods_mem_Ico om hkl hkl'
      ((2⁻¹ : ℝ) • θ₀)
  refine ⟨u, (2 : ℝ) • ((2⁻¹ : ℝ) • θ₀ - u.circleLogDeriv), ?_,
    by rw [_root_.map_smul, hu, smul_zero], fun j ↦ ?_⟩
  · rw [coe_connection_smul, hθ₀, add_assoc, ← map_add, ← map_add]
    congr 3
    rw [smul_sub, smul_inv_smul₀ two_ne_zero, sub_eq_add_neg, ← neg_smul]
  · obtain ⟨h₀, h₁⟩ := hper j
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith, by linarith⟩

end Gauge

/-! ### The uniform bound for solutions -/

section Solutions

variable [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

attribute [local instance] instIsContinuousRiemannianBundleTangentSpaceMonopoleCoulombGauge
  instIsContMDiffRiemannianBundleOneTangentSpaceMonopoleCoulombGauge
  fact_finrank_tangentSpace_monopoleCoulombGauge

/-- The `L²` class of a smooth form on the compact manifold `B`. -/
local notation "⟦" α "⟧₂" =>
  toL2Form 𝓘(ℝ, CoordinateSpace n) B _ (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) B _ α)

include hs in
/-- **Seiberg–Witten solutions are bounded in `L²` in global Coulomb gauge.** Let `A₀` be a
connection on the determinant line of a smooth `Spinᶜ` structure on a closed connected Riemannian
four-manifold, oriented by `om` compatibly with it, and let `N` be a real number. There is a
constant `R` such that every solution `(A, ψ)` of the Seiberg–Witten equations for the Levi-Civita
connection and a perturbation `η` with `|η⁺| ≤ N` has a gauge transform whose connection is
`A₀ + i θ` with `d*θ = 0`, harmonic periods of `θ` in `[0, 4π)` and `‖θ‖ ≤ R` in `L²`. -/
theorem exists_forall_isSolution_exists_smul_codifferential_eq_zero_and_norm_toL2Form_le
    (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin (2 + 2)))
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (A₀ : s.DetConnection 𝓘(ℝ, CoordinateSpace n)) (N : ℝ) :
    ∃ R, ∀ η : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2,
      (∀ x, ‖s.selfDualPartForm o hQ b x (η.val x)‖ ≤ N) →
      ∀ c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n),
        c.IsSolution hs (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, CoordinateSpace n)) η →
        ∃ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), B; 𝓡 1, Circle⟯)
          (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 1),
          (u • c).connection.val = A₀.val + SmoothForm.mpullback _
              (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ 𝓘(ℝ, CoordinateSpace n) (𝓡 1))
              (SmoothForm.mapCoeff realToCircleLieAlgebra θ) ∧
            SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ∧
            (∀ j, harmonicPeriods om (show 0 + 1 + 1 + 2 = 2 + 2 from rfl)
              (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) θ j ∈ Ico 0 (4 * π)) ∧
            ‖⟦θ⟧₂‖ ≤ R := by
  obtain ⟨C, hC, hest⟩ := exists_norm_toL2Form_le_mul_add_norm_harmonicPeriods om
    (show 0 + 1 + 1 + 2 = 2 + 2 from rfl) (show 0 + 1 + (2 + 1) = 2 + 2 from rfl)
  obtain ⟨R, hR⟩ :=
    exists_forall_isSolution_norm_toL2Form_circleCurvature_le (hρ := hρ) hs om hom h₂ N
  refine ⟨C * (R + ‖⟦A₀.isConnectionForm.circleCurvature⟧₂‖ + 4 * π), fun η hη c hc ↦ ?_⟩
  obtain ⟨u, θ, hθ, hδ, hper⟩ :=
    exists_smul_connection_eq_add_and_codifferential_eq_zero_and_harmonicPeriods_mem_Ico om
      (show 0 + 1 + 1 + 2 = 2 + 2 from rfl) (show 0 + 1 + (2 + 1) = 2 + 2 from rfl) A₀ c
  have h := hest θ
  rw [hδ, map_zero, map_zero, norm_zero, add_zero] at h
  refine ⟨u, θ, hθ, hδ, hper, h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)⟩
  · -- `dθ = F_A - F_{A₀}`, and the curvature is gauge invariant.
    have hcurv {A : SmoothForm _ _ _ 1} (hA : IsConnectionForm A) (h : A = A₀.val +
        SmoothForm.mpullback _
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ 𝓘(ℝ, CoordinateSpace n) (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) :
        hA.circleCurvature = A₀.isConnectionForm.circleCurvature +
          mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 1 θ := by
      subst h
      exact A₀.isConnectionForm.circleCurvature_add_mpullback_proj_mapCoeff θ hA
    have h := hcurv (u • c).connection.isConnectionForm hθ
    rw [circleCurvature_connection_smul] at h
    rw [eq_sub_of_add_eq' h.symm, compactlySupportedForms.toL2Form_ofCompactSpace_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left (hR η hη c hc) _)
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
      rw [Real.norm_of_nonneg (hper j).1]
      exact (hper j).2.le

end Solutions

end MonopoleConfiguration

end TauCeti.SpinCStructure
