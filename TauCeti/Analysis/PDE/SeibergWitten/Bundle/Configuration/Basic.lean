/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Commutative
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule

/-!
# Smooth Seiberg–Witten configurations, the gauge action and the solution quotient

Let `s` be a smooth `Spinᶜ` structure of rank four over `B`. A *configuration* is a pair `(A, ψ)` of
a connection form `A` on the determinant circle bundle and a smooth section `ψ` of `W⁺`. The gauge
group `C^∞(B, U(1))` acts on configurations by

`u • (A, ψ) = (A - 2 u⁻¹ du, u ψ)`.

The connection is on the determinant line, on which `u` acts by `u²`; this is the reason for the
factor two. So `u` acts on `A` as the gauge transformation `u²` of the determinant circle bundle,
through the gauge action on its connection forms (`TauCeti.PrincipalBundle.connectionForms`). With
`u⁻¹ du = i λ_u` for the real one-form `λ_u` (`ContMDiffMap.circleLogDeriv`), the translated
connection is `A + π^* (i (-2 λ_u))`.

For a Riemannian four-manifold `B`, a metric connection on `TB` and a real two-form `η`, a
configuration is a *solution* when the Seiberg–Witten map
(`TauCeti.SpinCStructure.monopoleMap`) with perturbation `η⁺` vanishes, that is

`(F_A - η)⁺ = q(ψ)` and `D_A ψ = 0`.

The perturbation is a two-form on `B`, not a section of the bundle `Λ⁺_s`, so that the same `η` can
be used for different `Spinᶜ` structures. As for `q`, a real form `η` stands for `i η`. Solutions
are preserved by gauge transformations, and the *solution quotient* is the set of gauge orbits of
solutions. These are spaces of smooth objects, considered here as sets with a group action. Their
topologies and Sobolev completions are not constructed.

## Main definitions

* `TauCeti.SpinCStructure.MonopoleConfiguration`: smooth configurations `(A, ψ)`, with the action of
  the gauge group.
* `TauCeti.SpinCStructure.MonopoleConfiguration.IsSolution`: the Seiberg–Witten equations.
* `TauCeti.SpinCStructure.monopoleSolutions`: the gauge-invariant set of solutions.
* `TauCeti.SpinCStructure.MonopoleModuli`: the solutions modulo gauge.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.circleCurvature_connection_smul`: gauge
  transformations preserve the curvature.
* `TauCeti.SpinCStructure.MonopoleConfiguration.coe_connection_smul`: the gauge transform of the
  connection is `A - 2 u⁻¹ du`.
* `TauCeti.SpinCStructure.MonopoleConfiguration.isSolution_iff`: the equations
  `(F_A - η)⁺ = q(ψ)`, `D_A ψ = 0`.
* `TauCeti.SpinCStructure.MonopoleConfiguration.isSolution_smul_iff`: gauge transformations preserve
  solutions.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-! ### Configurations and the gauge action -/

section Configuration

variable {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]

variable (IB o hQ b ρ hρ) in
/-- **Smooth Seiberg–Witten configurations** `(A, ψ)` of a smooth `Spinᶜ` structure `s` of rank
four: a connection form `A` on the determinant circle bundle and a smooth section `ψ` of `W⁺`. -/
@[ext]
structure MonopoleConfiguration where
  /-- The connection form `A` on the determinant circle bundle. -/
  connection : s.DetConnection IB
  /-- The positive spinor `ψ`. -/
  spinor : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ 1, s.halfSpinorBundle o hQ b ρ hρ 1⟯

namespace MonopoleConfiguration

variable {s} [IB.Boundaryless]

/-- A gauge transformation `u : B → U(1)` acts by `u • (A, ψ) = (A - 2 u⁻¹ du, u ψ)`: on the
connection as the gauge transformation `u²` of the determinant circle bundle. -/
instance : SMul C^∞⟮IB, B; 𝓡 1, Circle⟯ (s.MonopoleConfiguration o hQ b ρ hρ IB) where
  smul u c :=
    { connection :=
        (gaugeGroupEquivContMDiffMap Circle (spinCDetCircleBundle 4 hpos s.P) IB (𝓡 1)).symm
          (u ^ 2) • c.connection
      spinor := ⟨fun x ↦ (u x : ℂ) • c.spinor x,
        u.contMDiff_coe_circle.smul_totalSpace c.spinor.contMDiff⟩ }

/-- A gauge transformation `u` acts on the connection as the gauge transformation `u²` of the
determinant circle bundle. -/
theorem connection_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (u • c).connection =
      (gaugeGroupEquivContMDiffMap Circle (spinCDetCircleBundle 4 hpos s.P) IB (𝓡 1)).symm
        (u ^ 2) • c.connection :=
  (rfl)

/-- The gauge transform of the connection is `A - 2 u⁻¹ du = A + i (-2 λ_u)`. -/
theorem coe_connection_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (u • c).connection.val = c.connection.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv)) := by
  -- `realToCircleLieAlgebra` is the inverse of the coordinate `circleGroupLieAlgebraEquiv`.
  have hξ : realToCircleLieAlgebra =
      (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    ContinuousLinearMap.ext fun t ↦
      (realToCircleLieAlgebra_apply t).trans (circleGroupLieAlgebraEquiv_symm_apply t).symm
  rw [connection_smul, SubMulAction.val_smul,
    c.connection.isConnectionForm.gaugeGroup_smul_eq_add_mpullback_proj,
    ContMDiffMap.mpullback_leftMaurerCartanForm_circle, map_inv, MulEquiv.apply_symm_apply,
    ContMDiffMap.circleLogDeriv_inv, pow_two, ContMDiffMap.circleLogDeriv_mul, hξ]
  -- It remains that `λ_{(u²)⁻¹} = -(λ_u + λ_u)` is `(-2) • λ_u`.
  congr 3
  rw [← two_smul ℝ, ← neg_smul]

/-- The gauge transform of the spinor is `u ψ`. -/
@[simp]
theorem spinor_smul_apply (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) (x : B) :
    (u • c).spinor x = (u x : ℂ) • c.spinor x :=
  (rfl)

/-- The constant gauge transformation `1` acts trivially. -/
private theorem one_smul_aux (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (1 : C^∞⟮IB, B; 𝓡 1, Circle⟯) • c = c :=
  MonopoleConfiguration.ext (by rw [connection_smul, one_pow, map_one, one_smul])
    (ContMDiffSection.ext fun x ↦ by
      rw [spinor_smul_apply, ContMDiffMap.coe_one, Pi.one_apply, Circle.coe_one, one_smul])

/-- The gauge action is compatible with products. -/
private theorem mul_smul_aux (u v : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) : (u * v) • c = u • v • c :=
  MonopoleConfiguration.ext
    (by rw [connection_smul, connection_smul, connection_smul, mul_pow, map_mul, mul_smul])
    (ContMDiffSection.ext fun x ↦ by
      rw [spinor_smul_apply, spinor_smul_apply, spinor_smul_apply, ContMDiffMap.coe_mul,
        Pi.mul_apply, Circle.coe_mul, mul_smul])

/-- **The gauge action** of `C^∞(B, U(1))` on configurations, `u • (A, ψ) = (A - 2 u⁻¹ du, u ψ)`. -/
instance : MulAction C^∞⟮IB, B; 𝓡 1, Circle⟯ (s.MonopoleConfiguration o hQ b ρ hρ IB) where
  one_smul c := by exact one_smul_aux c
  mul_smul u v c := by exact mul_smul_aux u v c

/-- Gauge transformations preserve the reducible configurations, those with zero spinor. -/
@[simp]
theorem spinor_smul_eq_zero_iff (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) : (u • c).spinor = 0 ↔ c.spinor = 0 := by
  simp [DFunLike.ext_iff]

/-- **Gauge transformations preserve the curvature**, since `u⁻¹ du` is closed. -/
theorem circleCurvature_connection_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    (u • c).connection.isConnectionForm.circleCurvature =
      c.connection.isConnectionForm.circleCurvature := by
  have hu : mextDerivₗ IB 1 u.circleLogDeriv = 0 :=
    Subtype.ext <| by rw [mextDerivₗ_apply, u.mextDeriv_circleLogDeriv, Submodule.coe_zero]
  -- The curvature of a translate `A + π^* (i θ)` is `F_A + dθ`, here with `dθ = 0`.
  have key : ∀ A' (hA' : IsConnectionForm A'), A' = c.connection.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv)) →
      hA'.circleCurvature = c.connection.isConnectionForm.circleCurvature := by
    rintro _ hA' rfl
    rw [c.connection.isConnectionForm.circleCurvature_add_mpullback_proj_mapCoeff _ hA',
      _root_.map_smul, hu, smul_zero, add_zero]
  exact key _ _ (coe_connection_smul u c)

end MonopoleConfiguration

end Configuration

/-! ### Solutions of the Seiberg–Witten equations -/

section Solutions

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [IB.Boundaryless]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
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

/-- **Solutions of the perturbed Seiberg–Witten equations**: the configurations `(A, ψ)` at which
the Seiberg–Witten map with perturbation `η⁺` vanishes, for a real two-form `η` on the base. In
unfolded form the equations are `(F_A - η)⁺ = q(ψ)` and `D_A ψ = 0`
(`TauCeti.SpinCStructure.MonopoleConfiguration.isSolution_iff`). -/
def MonopoleConfiguration.IsSolution (c : s.MonopoleConfiguration o hQ b ρ hρ IB) : Prop :=
  s.monopoleMap o hQ b ρ hρ hs cov rfl hcov c.connection.isConnectionForm c.spinor
    (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η)) = 0

variable {hs hcov η}

/-- `(A, ψ)` is a solution exactly when the Seiberg–Witten map with perturbation `η⁺` vanishes at
it. -/
theorem MonopoleConfiguration.isSolution_def {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    c.IsSolution hs hcov η ↔
      s.monopoleMap o hQ b ρ hρ hs cov rfl hcov c.connection.isConnectionForm c.spinor
        (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η)) = 0 :=
  Iff.rfl

/-- `(A, ψ)` is a solution exactly when `(F_A - η)⁺ = q(ψ)` and `D_A ψ = 0`. -/
theorem MonopoleConfiguration.isSolution_iff {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    c.IsSolution hs hcov η ↔
      (∀ x, s.selfDualPartForm o hQ b x
          (c.connection.isConnectionForm.circleCurvature.val x - η.val x) =
        s.quadraticTwoFormSelfDual o hQ b ρ hρ (c.spinor x)) ∧
      ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs c.connection.val cov
        (rfl : (-1 : ℂ) = -1) hcov c.spinor x = 0 := by
  rw [isSolution_def, monopoleMap_eq_zero_iff]
  simp only [selfDualCurvatureSection_apply, selfDualPartSection_apply,
    SmoothBundleForm.toContMDiffSection_apply, map_sub, sub_eq_iff_eq_add]

/-- **Gauge transformations preserve the solutions.** -/
@[simp]
theorem MonopoleConfiguration.isSolution_smul_iff (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    (u • c).IsSolution hs hcov η ↔ c.IsSolution hs hcov η := by
  have hψ : ⇑(u • c).spinor = fun x ↦ (u x : ℂ) • c.spinor x := funext (spinor_smul_apply u c)
  rw [isSolution_iff, isSolution_iff, circleCurvature_connection_smul, coe_connection_smul, hψ]
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun x ↦ ?_)
  · rw [quadraticTwoFormSelfDual_smul_of_norm_eq_one _ (Circle.norm_coe (u x))]
  · rw [halfSpinorDiracOperator_add_mpullback_proj_circleLogDeriv_smul s hs _ cov rfl hcov
      c.connection.isConnectionForm u ((c.spinor.contMDiff x).mdifferentiableAt (by simp)),
      smul_eq_zero_iff_right (Circle.coe_ne_zero (u x))]

variable (o hQ b ρ hρ hs hcov η) in
/-- **The space of solutions**, as a gauge-invariant subset of the configurations. -/
def monopoleSolutions :
    SubMulAction C^∞⟮IB, B; 𝓡 1, Circle⟯ (s.MonopoleConfiguration o hQ b ρ hρ IB) where
  carrier := {c | c.IsSolution hs hcov η}
  smul_mem' u _ hc := (MonopoleConfiguration.isSolution_smul_iff u).2 hc

/-- Membership in the set of solutions is the Seiberg–Witten equations. -/
@[simp]
theorem mem_monopoleSolutions {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    c ∈ monopoleSolutions o hQ b ρ hρ hs hcov η ↔ c.IsSolution hs hcov η :=
  Iff.rfl

variable (o hQ b ρ hρ hs hcov η) in
/-- **The solution quotient**: the smooth solutions of the Seiberg–Witten equations with
perturbation `η`, modulo the smooth gauge group, as a set. -/
abbrev MonopoleModuli : Type _ :=
  MulAction.orbitRel.Quotient C^∞⟮IB, B; 𝓡 1, Circle⟯ (monopoleSolutions o hQ b ρ hρ hs hcov η)

end Solutions

end TauCeti.SpinCStructure
