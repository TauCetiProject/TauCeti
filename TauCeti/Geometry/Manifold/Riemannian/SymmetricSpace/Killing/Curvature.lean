/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.CartanInvolution
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Killing
import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.ReductiveCartanDatum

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

attribute [local instance high] IsContMDiffRiemannianBundle.one_of_infty
  IsContMDiffRiemannianBundle.two_of_infty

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

omit [I.Boundaryless] [T2Space G] in
/-- The Cartan involution datum `D` with the Killing form is a reductive Cartan datum. -/
private theorem exists_reductiveCartanDatum :
    ∃ D' : ReductiveCartanDatum I G, D'.toCartanInvolution = D ∧
      D'.form = killingForm ℝ (LeftInvariantDerivation I G) :=
  ⟨.ofKillingForm D, ReductiveCartanDatum.toCartanInvolution_ofKillingForm D,
    ReductiveCartanDatum.form_ofKillingForm D⟩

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
  obtain ⟨D, rfl, hB⟩ := D.exists_reductiveCartanDatum
  rw [← D.invariantMetric_eq_killingMetric hB, ← hB]
  exact D.sectionalCurvature_invariantMetric_of_orthonormal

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
  obtain ⟨D, rfl, hB⟩ := D.exists_reductiveCartanDatum
  rw [← D.invariantMetric_eq_killingMetric hB]
  exact D.sectionalCurvature_invariantMetric_eq_zero_iff X Y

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
  obtain ⟨D, rfl, hB⟩ := D.exists_reductiveCartanDatum
  rw [← D.invariantMetric_eq_killingMetric hB]
  exact D.sectionalCurvature_invariantMetric_nonpos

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
  have h := D.isSymmetricPair.mul_ricciTensor_eq_neg_inner_div_two (c := 1)
    (fun g x v w ↦ (D.killingMetric.inner_riemannianBundle _ _ _).trans
      ((D.killingMetric_inner_mfderiv_smul g x v w).trans
        (D.killingMetric.inner_riemannianBundle _ _ _).symm))
    (fun X Y ↦ (D.killingMetric.inner_riemannianBundle _ _ _).trans
      ((D.killingMetric_inner_tangentEquiv X Y).trans (one_mul _).symm)) x u v
  rwa [one_mul] at h

/-- **The distance on `G ⧸ K` for the Killing metric**: if `g⁻¹ * g' = exp Y * k` with `Y ∈ 𝔭` and
`k ∈ K`, then the distance between the cosets of `g` and `g'` is `B(Y, Y)^(1/2)`. -/
theorem riemannianEDist_killingMetric_mk_mk {g g' k : G} (hk : k ∈ D.fixedSubgroup)
    {Y : D.differential.cartanP}
    (hY : g⁻¹ * g' = lieExp (Y : LeftInvariantDerivation I G) * k) :
    letI : RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x) :=
      ⟨D.killingMetric.toRiemannianMetric⟩
    riemannianEDist 𝓘K[I, D] (g : G ⧸ D.fixedSubgroup) (g' : G ⧸ D.fixedSubgroup) =
      ENNReal.ofReal √(killingForm ℝ (LeftInvariantDerivation I G) Y Y) := by
  obtain ⟨D, rfl, hB⟩ := D.exists_reductiveCartanDatum
  rw [← D.invariantMetric_eq_killingMetric hB, ← hB]
  exact D.riemannianEDist_invariantMetric_mk_mk hk hY

end TauCeti.Lie.CartanInvolution
