/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.CartanInvolution
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Killing
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Curvature and distance of the Killing metric

Let `θ` be a Cartan involution of a real Lie group `G` with semisimple Lie algebra, `K` its fixed
subgroup and `𝔭 = ker (dθ + 1)`, and give `G ⧸ K` the Killing metric
(`TauCeti.Lie.CartanInvolution.killingMetric`), which is the Killing form `B` on `𝔭 = T_o(G ⧸ K)`.

* The plane spanned by orthonormal `X, Y ∈ 𝔭` has sectional curvature `B(⁅X, Y⁆, ⁅X, Y⁆) ≤ 0`,
  which vanishes exactly when `X` and `Y` commute. All sectional curvatures of `G ⧸ K` are
  nonpositive.
* The metric is Einstein, with `Ric = -1/2` times the metric.
* The distance between the cosets of `g` and `g'` is `B(Y, Y)^(1/2)` if `g⁻¹ * g' = exp Y * k` with
  `Y ∈ 𝔭` and `k ∈ K`.

Since `G ⧸ K` is contractible (`TauCeti.Lie.CartanInvolution.instContractibleSpaceQuotient`) and the
metric is complete (`TauCeti.Lie.CartanInvolution.completeSpace_killingMetric`), `G ⧸ K` is a
Hadamard manifold.

## Main results

* `TauCeti.Lie.CartanInvolution.sectionalCurvature_killingMetric_of_orthonormal`,
  `TauCeti.Lie.CartanInvolution.sectionalCurvature_killingMetric_eq_zero_iff` and
  `TauCeti.Lie.CartanInvolution.sectionalCurvature_killingMetric_nonpos`: the sectional curvature.
* `TauCeti.Lie.CartanInvolution.ricciTensor_killingMetric`: the Einstein equation.
* `TauCeti.Lie.CartanInvolution.riemannianEDist_killingMetric_mk_mk`: the distance formula.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter IV, §§3–4 and
  Chapter V, §3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.CartanInvolution

attribute [local instance high] IsContMDiffRiemannianBundle.toOneTangentOfInfty
  IsContMDiffRiemannianBundle.toTwoTangentOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
  (D : CartanInvolution I G)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K[" I ", " D "]" =>
  𝓘(ℝ, Subgroup.QuotientModelSpace I (CartanInvolution.fixedSubgroup D))

/-- **The sectional curvature of the Killing metric**: orthonormal `X, Y ∈ 𝔭` span a plane of
sectional curvature `B(⁅X, Y⁆, ⁅X, Y⁆)`. -/
theorem sectionalCurvature_killingMetric_of_orthonormal {X Y : D.differential.cartanP} :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.killingMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    Orthonormal ℝ ![D.isSymmetricPair.tangentEquiv X, D.isSymmetricPair.tangentEquiv Y] →
      (leviCivitaConnection 𝓘K[I, D] (G ⧸ D.fixedSubgroup)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘K[I, D]) ((1 : G) : G ⧸ D.fixedSubgroup)
          (D.isSymmetricPair.tangentEquiv X) (D.isSymmetricPair.tangentEquiv Y) =
        killingForm ℝ (LeftInvariantDerivation I G)
          ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆
          ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  exact D.isSymmetricPair.sectionalCurvature_tangentEquiv_of_orthonormal
    (LieModule.traceForm_lieInvariant ℝ _ _) X Y D.killingMetric_inner_mfderiv_smul
    D.killingMetric_inner_tangentEquiv

/-- **Flat planes of the Killing metric**: `X, Y ∈ 𝔭` have sectional curvature `0` exactly when they
commute. If `X` and `Y` are linearly dependent, both sides hold. -/
theorem sectionalCurvature_killingMetric_eq_zero_iff (X Y : D.differential.cartanP) :
    letI : RiemannianBundle
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.killingMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    (leviCivitaConnection 𝓘K[I, D] (G ⧸ D.fixedSubgroup)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘K[I, D])
        ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
        (D.isSymmetricPair.tangentEquiv Y) = 0 ↔
      ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ = 0 := by
  let _ : RiemannianBundle
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  exact D.isSymmetricPair.sectionalCurvature_tangentEquiv_eq_zero_iff
    (LieModule.traceForm_lieInvariant ℝ _ _)
    (fun _ hA hA0 ↦
      D.isCartanInvolution_differential.killingForm_apply_self_neg_of_mem_fixedSubalgebra hA hA0)
    X Y D.killingMetric_inner_mfderiv_smul D.killingMetric_inner_tangentEquiv

/-- **The Killing metric has nonpositive sectional curvature.** -/
theorem sectionalCurvature_killingMetric_nonpos :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.killingMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    ∀ (x : G ⧸ D.fixedSubgroup) (u v : TangentSpace 𝓘K[I, D] x),
      (leviCivitaConnection 𝓘K[I, D] (G ⧸ D.fixedSubgroup)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘K[I, D]) x u v ≤ 0 := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  refine D.isSymmetricPair.sectionalCurvature_nonpos (LieModule.traceForm_lieInvariant ℝ _ _)
    (fun A hA ↦ ?_) D.killingMetric_inner_mfderiv_smul D.killingMetric_inner_tangentEquiv
  obtain rfl | hA0 := eq_or_ne A 0
  · simp
  · exact (D.isCartanInvolution_differential.killingForm_apply_self_neg_of_mem_fixedSubalgebra
      hA hA0).le

/-- **The Killing metric is Einstein with constant `-1/2`**: its Ricci tensor is `-1/2` times the
metric. -/
theorem ricciTensor_killingMetric :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.killingMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    ∀ (x : G ⧸ D.fixedSubgroup) (u v : TangentSpace 𝓘K[I, D] x),
      (leviCivitaConnection 𝓘K[I, D] (G ⧸ D.fixedSubgroup)).ricciTensor x u v =
        -(inner ℝ u v / 2) := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  intro x u v
  have := Subgroup.contMDiffConstSMul_quotientOfIsClosed (I := I) D.isSymmetricPair.isClosed
  obtain ⟨g, rfl⟩ : ∃ g : G, g • ((1 : G) : G ⧸ D.fixedSubgroup) = x :=
    MulAction.exists_smul_eq G _ x
  have hm (x : G ⧸ D.fixedSubgroup) (v w : TangentSpace 𝓘K[I, D] x) :
      inner ℝ (mfderiv 𝓘K[I, D] 𝓘K[I, D] (g • ·) x v) (mfderiv 𝓘K[I, D] 𝓘K[I, D] (g • ·) x w) =
        inner ℝ v w := D.killingMetric_inner_mfderiv_smul g x v w
  have hg := (RiemannianIsometry.constSMul (I := 𝓘K[I, D]) (M := G ⧸ D.fixedSubgroup) g
    hm).isLocalRiemannianIsometry
  rw [RiemannianIsometry.coe_constSMul] at hg
  obtain ⟨u, rfl⟩ := hg.mfderiv_surjective _ u
  obtain ⟨v, rfl⟩ := hg.mfderiv_surjective _ v
  rw [hg.ricciTensor_mfderiv, hg.inner_mfderiv]
  obtain ⟨X, rfl⟩ := D.isSymmetricPair.tangentEquiv.surjective u
  obtain ⟨Y, rfl⟩ := D.isSymmetricPair.tangentEquiv.surjective v
  rw [D.isSymmetricPair.ricciTensor_tangentEquiv X Y D.killingMetric_inner_mfderiv_smul]
  exact congrArg (fun r ↦ -(r / 2)) (D.killingMetric_inner_tangentEquiv X Y).symm

/-- **The distance on `G ⧸ K` for the Killing metric**: if `g⁻¹ * g' = exp Y * k` with `Y ∈ 𝔭` and
`k ∈ K`, then the distance between the cosets of `g` and `g'` is `B(Y, Y)^(1/2)`. -/
theorem riemannianEDist_killingMetric_mk_mk {g g' k : G} (hk : k ∈ D.fixedSubgroup)
    {Y : D.differential.cartanP}
    (hY : g⁻¹ * g' = lieExp (Y : LeftInvariantDerivation I G) * k) :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    riemannianEDist 𝓘K[I, D] (g : G ⧸ D.fixedSubgroup) (g' : G ⧸ D.fixedSubgroup) =
      ENNReal.ofReal √(killingForm ℝ (LeftInvariantDerivation I G) Y Y) := by
  let _ : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    ⟨D.killingMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.killingMetric
  have := D.isSymmetricPair.t2Space_quotient
  rw [D.riemannianEDist_mk_mk D.killingMetric_inner_mfderiv_smul hk hY, ← ofReal_norm,
    norm_eq_sqrt_real_inner]
  exact congrArg (fun r ↦ ENNReal.ofReal √r) (D.killingMetric_inner_tangentEquiv Y Y)

end TauCeti.Lie.CartanInvolution
