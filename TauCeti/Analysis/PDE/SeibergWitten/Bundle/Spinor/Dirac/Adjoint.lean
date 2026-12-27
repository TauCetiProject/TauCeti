/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The chiral `Spinᶜ` Dirac operators are formal adjoints of each other

Let `B` be a Riemannian four-manifold without boundary, with its Levi-Civita connection and
Riemannian volume, `s` a smooth `Spinᶜ` structure on its tangent bundle with half-spinor bundles
`W⁺ = W^1` and `W⁻ = W^{-1}`, and `A'` a connection form on the determinant circle bundle of `s`.
They give the chiral `Spinᶜ` Dirac operators `D_A^ε : Γ(W^ε) → Γ(W^{-ε})`
(`TauCeti.SpinCStructure.halfSpinorDiracOperator`). This file proves that `D_A⁻` is the formal
`L²` adjoint of `D_A⁺`, and conversely: for smooth sections `ψ` of `W^ε` and `φ` of `W^{-ε}`, one of
which has compact support,

`∫ Re⟪D_A^ε ψ, φ⟫ dV = ∫ Re⟪ψ, D_A^{-ε} φ⟫ dV`

(`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`
and its variant `integral_re_inner_halfSpinorDiracOperator_left_eq_right` for compactly supported
`φ`). The real part of the Hermitian metric of the half-spinor bundles is the real inner product of
their underlying real bundles, so this is the integration by parts
`CovariantDerivative.IsMetricCompatible.integral_inner_diracOperator_left_eq_right_of_isCompact_left`
of the Dirac operators of two Clifford multiplications `c(v) : W^ε → W^{-ε}` and
`c'(v) : W^{-ε} → W^ε` with `c'(v)` minus the adjoint of `c(v)`. Its hypotheses are:

* the `Spinᶜ` connection on each half-spinor bundle is compatible with the Hermitian metric
  (`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`);
* Clifford multiplication is skew-adjoint (`TauCeti.SpinCStructure.inner_cliffordMul_left`) and a
  smooth section of `Hom(TB, Hom(W^ε, W^{-ε}))` (`TauCeti.SpinCStructure.contMDiff_cliffordMulL`);
* the `Spinᶜ` connection is compatible with Clifford multiplication and the Levi-Civita connection
  (`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`).

For a compactly supported smooth `ψ`, taking `φ = D_A^ε ψ` gives the **energy identity**

`∫ Re⟪D_A^{-ε} D_A^ε ψ, ψ⟫ dV = ∫ ‖D_A^ε ψ‖² dV`

(`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self`),
through which a Weitzenböck formula for `D_A⁻ D_A⁺` becomes an integral identity for a solution of
the Dirac equation `D_A⁺ ψ = 0`.

On a closed manifold every smooth section has compact support, so the adjointness holds for all
smooth sections
(`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace`),
and both sides are integrals of integrable functions
(`TauCeti.SpinCStructure.integrable_re_inner_halfSpinorDiracOperator_left`,
`TauCeti.SpinCStructure.integrable_re_inner_halfSpinorDiracOperator_right`).

## Main results

* The chiral Dirac operators `D_A^ε` and `D_A^{-ε}` are formal adjoints of each other:
  `TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
  `TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right`.
* `TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self`:
  `∫ Re⟪D_A^{-ε} D_A^ε ψ, ψ⟫ dV = ∫ ‖D_A^ε ψ‖² dV`.
* `TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace`:
  the adjointness for all smooth sections on a closed manifold.
* `TauCeti.SpinCStructure.integrable_re_inner_halfSpinorDiracOperator_left`,
  `TauCeti.SpinCStructure.integrable_re_inner_halfSpinorDiracOperator_right`: on a closed manifold,
  `Re⟪D_A^ε ψ, φ⟫` and `Re⟪ψ, D_A^{-ε} φ⟫` are integrable for smooth `ψ` and `φ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §5.1.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Proposition 5.3: Dirac operators of Dirac bundles are formally self-adjoint).
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceDiracAdjoint :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- **The chiral `Spinᶜ` Dirac operators are formal adjoints of each other**, when the first
section has compact support. Let `B` be a Riemannian four-manifold without boundary with its
Levi-Civita connection and Riemannian volume, `s` a smooth `Spinᶜ` structure on `TB` and `A'` a
connection form on its determinant circle bundle. For smooth sections `ψ` of `W^ε` and `φ` of
`W^{ε'}`, `ε' = -ε`, with `ψ` compactly supported,

`∫ Re⟪D_A^ε ψ, φ⟫ dV = ∫ Re⟪ψ, D_A^{ε'} φ⟫ dV`.

For `ε = 1` this says that `D_A⁻ : Γ(W⁻) → Γ(W⁺)` is the formal adjoint of
`D_A⁺ : Γ(W⁺) → Γ(W⁻)`. -/
theorem integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re ∂riemannianVolume IB B =
      ∫ x, (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re
        ∂riemannianVolume IB B := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  set LC := leviCivitaConnection IB B
  have hε' : ε = -ε' := neg_eq_iff_eq_neg.mp hε.symm
  -- The real inner products of the model half-spinors, and so of the half-spinor bundles, are the
  -- real parts of their Hermitian inner products.
  let (δ : ℂ) : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ δ) :=
    InnerProductSpace.complexToReal
  have hre {δ : ℂ} {x : B} (u v : s.halfSpinorBundle o hQ b ρ hρ δ x) :
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := inner_real_eq_re_inner ℂ u v
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (LC.isConnectionForm_orthonormalFrameConnectionForm hLC) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) hω ⊤
  simp only [← hre]
  rw [funext (halfSpinorDiracOperator_def s hs A' LC hε hLC ψ),
    funext (halfSpinorDiracOperator_def s hs A' LC hε' hLC φ)]
  refine (AssociatedBundle.isMetricCompatible_covariantDerivative hω
    ).integral_inner_diracOperator_left_eq_right_of_isCompact_left
    (s.contMDiff_cliffordMulL hs hε') (fun x v u w ↦ ?_) (fun Y τ hY hτ x X ↦ ?_) hψ hφ hψc
  · -- Clifford multiplication is skew-adjoint.
    rw [hre, hre, cliffordMulL_apply_apply, cliffordMulL_apply_apply, inner_cliffordMul_left,
      Complex.neg_re]
  · -- The `Spinᶜ` connection is compatible with Clifford multiplication.
    simp only [cliffordMulL_apply_apply]
    exact covariantDerivative_cliffordMul_connectionForm s hs A' LC hLC hA' hε'
      (hY.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) X

/-- **The chiral `Spinᶜ` Dirac operators are formal adjoints of each other**, when the second
section has compact support. With `B`, `s` and `A'` as in
`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
for smooth sections `ψ` of `W^ε` and `φ` of `W^{ε'}`, `ε' = -ε`, with `φ` compactly supported,

`∫ Re⟪D_A^ε ψ, φ⟫ dV = ∫ Re⟪ψ, D_A^{ε'} φ⟫ dV`. -/
theorem integral_re_inner_halfSpinorDiracOperator_left_eq_right
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y)))
    (hφc : IsCompact (closure {x | φ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re ∂riemannianVolume IB B =
      ∫ x, (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re
        ∂riemannianVolume IB B := by
  -- Exchange the roles of `ψ` and `φ`, and the two sides of the Hermitian metric.
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    ((integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left s hs A'
      (neg_eq_iff_eq_neg.mp hε.symm) hA' hφ hψ hφc).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ ?_))) <;>
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- **The energy identity of the chiral `Spinᶜ` Dirac operator.** With `B`, `s` and `A'` as in
`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
for a compactly supported smooth section `ψ` of `W^ε` and `ε' = -ε`,

`∫ Re⟪D_A^{ε'} D_A^ε ψ, ψ⟫ dV = ∫ ‖D_A^ε ψ‖² dV`.

For `ε = 1` this is the form `∫ Re⟪D_A⁻ D_A⁺ ψ, ψ⟫ dV = ∫ ‖D_A⁺ ψ‖² dV` in which a Weitzenböck
formula for `D_A⁻ D_A⁺` is integrated. -/
theorem integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self
    (hε : ε' = -ε) (hA' : IsConnectionForm A') {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB)
          (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
            (isMetricCompatible_leviCivitaConnection IB) ψ) x, ψ x⟫_ℂ).re
        ∂riemannianVolume IB B =
      ∫ x, ‖s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x‖ ^ 2 ∂riemannianVolume IB B := by
  -- `Re⟪D' D ψ, ψ⟫ = Re⟪ψ, D' D ψ⟫`, then integrate by parts against `φ = D ψ`.
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    ((integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left s hs A' hε hA' hψ
      (s.contMDiff_halfSpinorDiracOperator hs A' (leviCivitaConnection IB B) hε
        (isMetricCompatible_leviCivitaConnection IB) hA' hψ) hψc).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ ?_)))
  · exact inner_re_symm (𝕜 := ℂ) _ _
  · exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-! ### Closed manifolds -/

variable [CompactSpace B]

/-- **The chiral `Spinᶜ` Dirac operators are formal adjoints of each other on a closed manifold.**
With `B`, `s` and `A'` as in
`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
and `B` compact, for all smooth sections `ψ` of `W^ε` and `φ` of `W^{ε'}`, `ε' = -ε`,

`∫ Re⟪D_A^ε ψ, φ⟫ dV = ∫ Re⟪ψ, D_A^{ε'} φ⟫ dV`. -/
theorem integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_compactSpace
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y))) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re ∂riemannianVolume IB B =
      ∫ x, (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re
        ∂riemannianVolume IB B :=
  integral_re_inner_halfSpinorDiracOperator_left_eq_right s hs A' hε hA' hψ hφ
    isClosed_closure.isCompact

omit [IB.Boundaryless] in
/-- On a closed manifold, `Re⟪D_A^ε ψ, φ⟫` is integrable for smooth sections `ψ` of `W^ε` and `φ`
of `W^{ε'}`, `ε' = -ε`. -/
theorem integrable_re_inner_halfSpinorDiracOperator_left
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y))) :
    Integrable (fun x ↦ (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
      hε (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re) (riemannianVolume IB B) :=
  (s.continuous_re_inner_halfSpinorBundle (s.contMDiff_halfSpinorDiracOperator hs A'
    (leviCivitaConnection IB B) hε (isMetricCompatible_leviCivitaConnection IB) hA' hψ)
      hφ).integrable_of_compactSpace

omit [IB.Boundaryless] in
/-- On a closed manifold, `Re⟪ψ, D_A^{ε'} φ⟫` is integrable for smooth sections `ψ` of `W^ε` and
`φ` of `W^{ε'}`, `ε = -ε'`. -/
theorem integrable_re_inner_halfSpinorDiracOperator_right
    (hε : ε = -ε') (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y))) :
    Integrable (fun x ↦ (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A'
      (leviCivitaConnection IB B) hε (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re)
      (riemannianVolume IB B) :=
  (s.continuous_re_inner_halfSpinorBundle hψ (s.contMDiff_halfSpinorDiracOperator hs A'
    (leviCivitaConnection IB B) hε (isMetricCompatible_leviCivitaConnection IB) hA'
      hφ)).integrable_of_compactSpace

end TauCeti.SpinCStructure
