/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.WithFiberMetric
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# The `Spinᶜ` connection and the Dirac operator on the spinor bundle with its metric

Let `s` be a smooth `Spinᶜ` structure of rank four on a Riemannian bundle `E → B`, and let `∇` be a
metric connection on `E` and `A` a connection form on the determinant circle bundle of `s`. They
induce the `Spinᶜ` connection `∇_A` on the spinor bundle `W = W⁺ ⊕ W⁻`
(`TauCeti.SpinCStructure.spinorCovariantDerivative`). This file regards `∇_A` as a connection on `W`
with the orthogonal-sum metric on its fibres (`TauCeti.SpinCStructure.metricSpinorConnection`, on
`TauCeti.SpinCStructure.metricSpinorBundle`) and proves that `(W, c, i, ∇_A)` is a Riemannian bundle
of Clifford modules in the sense used by the Weitzenböck formula:

* `∇_A` is smooth and compatible with the metric;
* it is compatible with Clifford multiplication `c` and the connection `∇` on `E`;
* the smooth complex structure `i` is parallel.

**Translation of the connection.** Replacing `A` by `A + i θ`, for a real one-form `θ` on `B`,
replaces `∇_A` by `∇_A + (θ / 2) ⊗ i`
(`TauCeti.SpinCStructure.metricSpinorConnection_add_mpullback_proj_mapCoeff`).

**The tangent bundle.** For `E = TB`, a positive spinor `ψ` is a section `(ψ, 0)` of `W`. Its Dirac
operator is `(0, D_A⁺ ψ)`
(`TauCeti.SpinCStructure.spinorComponents_diracOperator_metricSpinorConnection_positiveSpinor`),
and its Clifford two-form `(u, w) ↦ ⟪ψ, c(u) c(w) i ψ⟫` is `4 q(ψ)`, for the quadratic map `q` of
the Seiberg–Witten equations (`TauCeti.SpinCStructure.cliffordTwoForm_positiveSpinor`). The Clifford
projection of a smooth two-form is a smooth field of endomorphisms of `W`
(`TauCeti.SpinCStructure.contMDiff_spinorProjection`).

## Main definitions

* `TauCeti.SpinCStructure.metricSpinorConnection`: the `Spinᶜ` connection on the spinor bundle with
  its metric.

## Main results

* `TauCeti.SpinCStructure.isMetricCompatible_metricSpinorConnection`,
  `TauCeti.SpinCStructure.isCliffordCompatible_metricSpinorConnection`,
  `TauCeti.SpinCStructure.hom_metricSpinorConnection_spinorComplexStructure_eq_zero`: the
  connection preserves the metric, Clifford multiplication and the complex structure.
* `TauCeti.SpinCStructure.spinorComponents_diracOperator_metricSpinorConnection`,
  `TauCeti.SpinCStructure.spinorComponents_diracOperator_metricSpinorConnection_positiveSpinor`: its
  Dirac operator is the `Spinᶜ` Dirac operator, which on positive spinors is `D_A⁺`.
* `TauCeti.SpinCStructure.cliffordTwoForm_positiveSpinor`: the Clifford two-form of a positive
  spinor is `4 q(ψ)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles) and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
  CovariantDerivative
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelMetricConnection {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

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

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]

/-- The two half-spinor models. -/
local notation "S⁺⁻" => o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))

section Connection

variable [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : _root_.CovariantDerivative IB F E) [ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ) in
/-- **The `Spinᶜ` connection on the spinor bundle with its metric**: the connection
`TauCeti.SpinCStructure.spinorCovariantDerivative` of a metric connection on `E` and a connection
form `A'` on the determinant circle bundle, on the sections of
`TauCeti.SpinCStructure.metricSpinorBundle`. -/
def metricSpinorConnection (hcov : cov.IsMetricCompatible) :
    _root_.CovariantDerivative IB S⁺⁻ (s.metricSpinorBundle o hQ b ρ hρ IB) :=
  (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).withFiberMetric _

/-- The `Spinᶜ` connection on the spinor bundle with its metric is the connection of `W⁺ ⊕ W⁻`,
regarded as a connection on the copy carrying the metric `TauCeti.SpinCStructure.spinorMetric`. -/
theorem metricSpinorConnection_def (hcov : cov.IsMetricCompatible) :
    s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov =
      (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).withFiberMetric
        (s.spinorMetric o hQ b ρ hρ IB).toContinuousRiemannianMetric :=
  (rfl)

/-- The `Spinᶜ` connection does not depend on the metric of the fibres: in components it is the
connection of `W⁺ ⊕ W⁻`. -/
@[simp]
theorem spinorComponents_metricSpinorConnection (hcov : cov.IsMetricCompatible)
    (ψ : Π y, s.metricSpinorBundle o hQ b ρ hρ IB y) (x : B) (v : TangentSpace IB x) :
    s.spinorComponents o hQ b ρ hρ IB x
        (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov ψ x v) =
      s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov
        (fun y ↦ s.spinorComponents o hQ b ρ hρ IB y (ψ y)) x v := by
  simp only [spinorComponents_apply]
  exact (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).withFiberMetric_apply _ ψ x v

variable {A'} in
/-- The `Spinᶜ` connection on the spinor bundle is smooth. -/
theorem contMDiffCovariantDerivative_metricSpinorConnection (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') :
    ContMDiffCovariantDerivative (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov) ∞ := by
  have := s.contMDiffCovariantDerivative_spinorCovariantDerivative (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs A' cov hcov hA'
  rw [metricSpinorConnection_def]
  exact contMDiffCovariantDerivative_withFiberMetric _ _

variable {A'} in
/-- **The `Spinᶜ` connection is compatible with the metric** of the spinor bundle. -/
theorem isMetricCompatible_metricSpinorConnection (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') :
    (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).IsMetricCompatible := by
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
  have h := (AssociatedBundle.isMetricCompatible_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ 1) hω).prod
      (AssociatedBundle.isMetricCompatible_covariantDerivative
        (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) hω)
  -- `h` is compatibility with the orthogonal sum of the two half-spinor metrics. Unfolded through
  -- the product rule of `isMetricCompatible_withFiberMetric_iff`, that sum is the metric
  -- `spinorMetric` of the spinor bundle and the connection is the `Spinᶜ` connection; folding back
  -- gives compatibility of the connection on the copy carrying `spinorMetric`.
  rw [isMetricCompatible_withFiberMetric_iff _ (by simp), ← s.spinorMetric_def,
    ← spinorCovariantDerivative_def, ← isMetricCompatible_withFiberMetric_iff _ (by simp)] at h
  rw [metricSpinorConnection_def]
  exact h

/-- **The `Spinᶜ` connection is compatible with Clifford multiplication**:
`∇_X (c(Y) ψ) = c(∇_X Y) ψ + c(Y) ∇_X ψ`. -/
theorem isCliffordCompatible_metricSpinorConnection (hcov : cov.IsMetricCompatible) :
    (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).IsCliffordCompatible cov
      (s.metricCliffordMul o hQ b ρ hρ IB) :=
  (isCliffordCompatible_withFiberMetric_iff _ _ _ _).2 (by
    rw [metricCliffordMul_def]
    exact s.isCliffordCompatible_spinorCovariantDerivative hs A' cov hcov)

/-- **The complex structure of the spinor bundle is parallel** for the `Spinᶜ` connection. -/
theorem hom_metricSpinorConnection_spinorComplexStructure_eq_zero (hcov : cov.IsMetricCompatible)
    (x : B) :
    (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).hom
      (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov)
        (s.spinorComplexStructure o hQ b ρ hρ IB) x = 0 := by
  rw [spinorComplexStructure_def]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun ψ ↦ ?_
  refine ((s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).hom_withFiberMetric_apply _ _ x v
    ψ).trans ?_
  rw [s.hom_spinorCovariantDerivative_smulIEquiv_eq_zero hs A' cov hcov x]
  -- Both sides are the value at `ψ` of the zero map; the fibres of the copy are those of `W`.
  rfl

/-- **Translation of the determinant connection**: replacing `A` by `A + i θ` adds `(θ / 2) ⊗ i` to
the `Spinᶜ` connection. -/
theorem metricSpinorConnection_add_mpullback_proj_mapCoeff (hcov : cov.IsMetricCompatible)
    (θ : SmoothForm IB B ℝ 1) :
    s.metricSpinorConnection o hQ b ρ hρ hs
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) cov hcov =
      (s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).addOneForm
        (smulRightOneForm ((2 : ℝ)⁻¹ • θ) (s.spinorComplexStructure o hQ b ρ hρ IB)) := by
  have h {x : B} (v : TangentSpace IB x) (ε : ℂ) (φ : Π y, s.halfSpinorBundle o hQ b ρ hρ ε y) :=
    (covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle s hs
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov) A' θ φ v).trans
        (congrArg (_ + ·) (show ((θ.val x ![v] : ℂ) / 2 * Complex.I) • φ x =
          ((2 : ℝ)⁻¹ • θ).val x ![v] • Complex.I • φ x by
            simp [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, div_eq_inv_mul]))
  -- `ext` also splits the value at `x` into its two components (`metricSpinorBundle_ext`).
  ext ψ x v <;>
    simp only [addOneForm_smulRightOneForm_apply, map_add, _root_.map_smul,
      spinorComponents_metricSpinorConnection, spinorCovariantDerivative_apply,
      spinorComponents_spinorComplexStructure, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd]
  · exact h v 1 _
  · exact h v (-(1 : ℂ)) _

end Connection

section Dirac

variable [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : _root_.CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [ContMDiffCovariantDerivative cov ∞]

include hs in
/-- **The Clifford projection of a smooth two-form is smooth**, as a field of endomorphisms of the
spinor bundle. -/
theorem contMDiff_spinorProjection (η : SmoothForm IB B ℝ 2) :
    ContMDiff IB (IB.prod 𝓘(ℝ, S⁺⁻ →L[ℝ] S⁺⁻)) ∞
      (fun x ↦ TotalSpace.mk' (S⁺⁻ →L[ℝ] S⁺⁻)
        (E := fun y ↦ s.metricSpinorBundle o hQ b ρ hρ IB y →L[ℝ]
          s.metricSpinorBundle o hQ b ρ hρ IB y) x
        (s.spinorProjection o hQ b ρ hρ IB
          (fun y ↦ (alternatingFormEquiv (TangentSpace IB y) 2).symm (η.val y)) x)) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun ψ hψ ↦ ?_
  have hψ' := fun x ↦ s.contMDiffAt_section_metricSpinorBundle_iff.1 (hψ x)
  have h := s.contMDiff_cliffordRestriction_alternatingFormEquiv_symm (o := o) (hQ := hQ) (b := b)
    (ρ := ρ) (hρ := hρ) hs η
    (ψ := fun y ↦ (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).1) fun x ↦ (hψ' x).1
  have h' : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y
        (s.cliffordProjection o hQ b ρ hρ y
          ((alternatingFormEquiv (TangentSpace IB y) 2).symm (η.val y))
          (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).1)) := by
    refine (((ContMDiff.add_section (fun x ↦ (hψ' x).1)
      (h.const_smul_section (a := (2 : ℝ)⁻¹))).const_smul_section (a := (2 : ℝ)⁻¹))).congr
        fun y ↦ ?_
    rw [cliffordProjection_eq_smul]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine fun x ↦ s.contMDiffAt_section_metricSpinorBundle_iff.2 ?_
  simp only [spinorComponents_spinorProjection]
  exact ⟨h' x, (contMDiff_zeroSection ℝ (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)))) x⟩

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_metricSpinorConnectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance fact_finrank_tangentSpace_metricSpinorConnection (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)] in
/-- **The Clifford two-form of a positive spinor is `4 q(ψ)`**: `⟪ψ, c(u) c(w) i ψ⟫ = 4 q(ψ)(u, w)`
for tangent vectors `u` and `w`, where the two-vector `q(ψ)` is read as an alternating form. -/
theorem cliffordTwoForm_positiveSpinor (ψ : ∀ x, s.halfSpinorBundle o hQ b ρ hρ 1 x) {x : B}
    (u w : TangentSpace IB x) :
    cliffordTwoForm (s.metricCliffordMul o hQ b ρ hρ IB) (s.spinorComplexStructure o hQ b ρ hρ IB)
        (fun y ↦ s.positiveSpinor o hQ b ρ hρ IB y (ψ y)) x u w =
      4 * alternatingFormEquiv (TangentSpace IB x) 2 (s.quadraticTwoForm o hQ b ρ hρ x (ψ x))
        ![u, w] := by
  obtain ⟨p, φ, hφ⟩ := AssociatedBundle.exists_mk (ψ x)
  have hκ : s.spinorFrame o hQ b ρ hρ IB p (s.positiveSpinor o hQ b ρ hρ IB x (ψ x)) =
      Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ φ := by
    rw [spinorFrame_positiveSpinor, ← hφ, halfSpinorFrame_mk,
      Orientation.HalfSpinModel.coe_toPositiveHalfSpinors]
  rw [cliffordTwoForm_apply]
  refine (SeibergWitten.inner_apply_apply_eq_four_mul_inner_quadraticTwoForm hQ
    (Fact.out : finrank ℝ V = 4).symm (τ := s.vectorFrame b p)
    (κ := (s.spinorFrame o hQ b ρ hρ IB p).toLinearIsometry)
    (s.spinorFrame_metricCliffordMul p) (s.spinorFrame_spinorComplexStructure p) hκ u w).trans ?_
  rw [← hφ, quadraticTwoForm_mk, alternatingFormEquiv_apply,
    ← inner_map_vectorFrame_map_vectorFrame s (b := b) p, exteriorPower.map_apply_ιMulti,
    ← LinearMap.comp_apply, ← exteriorPower.map_comp]
  simp [Matrix.comp_vec2]

variable [SigmaCompactSpace B]

/-- **The Dirac operator of the spinor bundle with its metric** is, in components, the `Spinᶜ` Dirac
operator. -/
@[simp]
theorem spinorComponents_diracOperator_metricSpinorConnection
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : Π y, s.metricSpinorBundle o hQ b ρ hρ IB y) (x : B) :
    s.spinorComponents o hQ b ρ hρ IB x
        ((s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).diracOperator
          (s.metricCliffordMul o hQ b ρ hρ IB) ψ x) =
      s.spinorDiracOperator o hQ b ρ hρ hs A' cov hcov
        (fun y ↦ s.spinorComponents o hQ b ρ hρ IB y (ψ y)) x := by
  have e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  rw [CovariantDerivative.diracOperator_eq_sum _ _ _ x e, map_sum,
    s.spinorDiracOperator_eq_sum hs A' cov hcov _ x e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spinorComponents_metricCliffordMul, spinorComponents_metricSpinorConnection,
    spinorCliffordMul_apply]

/-- **The Dirac operator on positive spinors**: `D_A (ψ, 0) = (0, D_A⁺ ψ)`. -/
theorem spinorComponents_diracOperator_metricSpinorConnection_positiveSpinor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (ψ : Π y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (x : B) :
    s.spinorComponents o hQ b ρ hρ IB x
        ((s.metricSpinorConnection o hQ b ρ hρ hs A' cov hcov).diracOperator
          (s.metricCliffordMul o hQ b ρ hρ IB)
          (fun y ↦ s.positiveSpinor o hQ b ρ hρ IB y (ψ y)) x) =
      (0, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov (ε := 1) rfl hcov ψ x) := by
  rw [spinorComponents_diracOperator_metricSpinorConnection, spinorDiracOperator_apply]
  simp only [spinorComponents_positiveSpinor]
  refine congrArg (Prod.mk · _) ?_
  rw [halfSpinorDiracOperator_def]
  exact CovariantDerivative.diracOperator_zero _ _ x

end Dirac

end TauCeti.SpinCStructure
