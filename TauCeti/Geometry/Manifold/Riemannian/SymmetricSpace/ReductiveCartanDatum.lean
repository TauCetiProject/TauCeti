/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.CartanInvolution
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair

/-!
# The metric on `G ⧸ K` of a reductive Cartan datum

Let `D` be a reductive Cartan datum of a real Lie group `G` (`TauCeti.Lie.ReductiveCartanDatum`): a
Cartan involution `θ` with a compatible bilinear form `B` on the Lie algebra. Then `B` is an
`Ad(K)`-invariant inner product on `𝔭 = ker (dθ + 1)`, where `K` is the fixed subgroup of `θ`, and
gives a `G`-invariant Riemannian metric on `G ⧸ K`
(`TauCeti.Lie.ReductiveCartanDatum.invariantMetric`). It has nonpositive sectional curvature,
because `B` is invariant under `ad` and negative definite on `𝔨`. The distance from the base
point to the coset of `exp Y` is `B(Y, Y)^(1/2)`, for `Y ∈ 𝔭`.

Every Cartan involution has a compatible form (`TauCeti.Lie.CartanInvolution.reductiveCartanDatum`),
so `G ⧸ K` has a complete `G`-invariant metric of nonpositive curvature for every real reductive
group `G`. If the Lie algebra is semisimple, the Killing form is compatible, and its metric is
`TauCeti.Lie.CartanInvolution.killingMetric`.

## Main definitions

* `TauCeti.Lie.ReductiveCartanDatum.invariantMetric`: the `G`-invariant metric on `G ⧸ K` which is
  `B` on `𝔭`.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.sectionalCurvature_invariantMetric_nonpos`: the sectional
  curvature is nonpositive.
* `TauCeti.Lie.ReductiveCartanDatum.sectionalCurvature_invariantMetric_eq_zero_iff`: the flat planes
  at the base point are those spanned by commuting vectors.
* `TauCeti.Lie.ReductiveCartanDatum.riemannianEDist_invariantMetric_mk_mk`: the distance formula.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter IV, §3 and
  Chapter V, §3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.ReductiveCartanDatum

attribute [local instance high] IsContMDiffRiemannianBundle.toOneTangentOfInfty
  IsContMDiffRiemannianBundle.toTwoTangentOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  (D : ReductiveCartanDatum I G)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K[" I ", " D "]" =>
  𝓘(ℝ, Subgroup.QuotientModelSpace I (CartanInvolution.fixedSubgroup D))

/-- **The metric on `G ⧸ K` of a reductive Cartan datum**: the `G`-invariant Riemannian metric which
is the form of the datum on `𝔭 = T_o(G ⧸ K)`. -/
def invariantMetric :
    ContMDiffRiemannianMetric 𝓘K[I, D.toCartanInvolution] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
  D.isSymmetricPair.invariantMetric D.form (fun X _ Y _ ↦ D.isSymm_form.eq X Y)
    (fun _ hX hX0 ↦ D.form_apply_self_pos_of_mem_cartanP hX hX0)
    (fun k _ X _ Y _ ↦ D.form_Ad k X Y)

/-- At the base point the metric of a reductive Cartan datum is its form on `𝔭`. -/
@[simp]
theorem invariantMetric_inner_tangentEquiv (X Y : D.differential.cartanP) :
    D.invariantMetric.inner ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
      (D.isSymmetricPair.tangentEquiv Y) = D.form X Y :=
  D.isSymmetricPair.invariantMetric_inner_tangentEquiv X Y

/-- `G` acts on `G ⧸ K` by isometries of the metric of a reductive Cartan datum. -/
theorem invariantMetric_inner_mfderiv_smul (g : G) (x : G ⧸ D.fixedSubgroup)
    (v w : TangentSpace 𝓘K[I, D.toCartanInvolution] x) :
    D.invariantMetric.inner (g • x)
        (mfderiv 𝓘K[I, D.toCartanInvolution] 𝓘K[I, D.toCartanInvolution]
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x v)
        (mfderiv 𝓘K[I, D.toCartanInvolution] 𝓘K[I, D.toCartanInvolution]
          (fun y : G ⧸ D.fixedSubgroup ↦ g • y) x w) =
      D.invariantMetric.inner x v w :=
  D.isSymmetricPair.invariantMetric_inner_mfderiv_smul g x v w

/-- **The metric of a reductive Cartan datum has nonpositive sectional curvature.** -/
theorem sectionalCurvature_invariantMetric_nonpos :
    letI : RiemannianBundle
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
      ⟨D.invariantMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D.toCartanInvolution] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.invariantMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    ∀ (x : G ⧸ D.fixedSubgroup) (u v : TangentSpace 𝓘K[I, D.toCartanInvolution] x),
      (leviCivitaConnection 𝓘K[I, D.toCartanInvolution] (G ⧸ D.fixedSubgroup)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘K[I, D.toCartanInvolution]) x u v ≤ 0 := by
  let _ : RiemannianBundle
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    ⟨D.invariantMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D.toCartanInvolution] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.invariantMetric
  have := D.isSymmetricPair.t2Space_quotient
  refine D.isSymmetricPair.sectionalCurvature_nonpos D.lieInvariant_form (fun A hA ↦ ?_)
    D.invariantMetric_inner_mfderiv_smul D.invariantMetric_inner_tangentEquiv
  obtain rfl | hA0 := eq_or_ne A 0
  · simp
  · exact (D.form_apply_self_neg_of_mem_fixedSubalgebra hA hA0).le

/-- **Flat planes of the metric of a reductive Cartan datum**: `X, Y ∈ 𝔭` have sectional curvature
`0` exactly when they commute. If `X` and `Y` are linearly dependent, both sides hold. -/
theorem sectionalCurvature_invariantMetric_eq_zero_iff (X Y : D.differential.cartanP) :
    letI : RiemannianBundle
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
      ⟨D.invariantMetric.toRiemannianMetric⟩
    haveI : IsContMDiffRiemannianBundle 𝓘K[I, D.toCartanInvolution] ∞
        (Subgroup.QuotientModelSpace I D.fixedSubgroup)
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
      Bundle.instIsContMDiffRiemannianBundle D.invariantMetric
    haveI := D.isSymmetricPair.t2Space_quotient
    (leviCivitaConnection 𝓘K[I, D.toCartanInvolution] (G ⧸ D.fixedSubgroup)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘K[I, D.toCartanInvolution])
        ((1 : G) : G ⧸ D.fixedSubgroup) (D.isSymmetricPair.tangentEquiv X)
        (D.isSymmetricPair.tangentEquiv Y) = 0 ↔
      ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ = 0 := by
  let _ : RiemannianBundle
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    ⟨D.invariantMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D.toCartanInvolution] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.invariantMetric
  have := D.isSymmetricPair.t2Space_quotient
  exact D.isSymmetricPair.sectionalCurvature_tangentEquiv_eq_zero_iff
    D.lieInvariant_form
    (fun _ hA hA0 ↦ D.form_apply_self_neg_of_mem_fixedSubalgebra hA hA0)
    X Y D.invariantMetric_inner_mfderiv_smul D.invariantMetric_inner_tangentEquiv

/-- **The distance on `G ⧸ K` for the metric of a reductive Cartan datum**: if
`g⁻¹ * g' = exp Y * k` with `Y ∈ 𝔭` and `k ∈ K`, then the distance between the cosets of `g` and
`g'` is `B(Y, Y)^(1/2)`. -/
theorem riemannianEDist_invariantMetric_mk_mk {g g' k : G} (hk : k ∈ D.fixedSubgroup)
    {Y : D.differential.cartanP}
    (hY : g⁻¹ * g' = lieExp (Y : LeftInvariantDerivation I G) * k) :
    letI : RiemannianBundle
        (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
      ⟨D.invariantMetric.toRiemannianMetric⟩
    riemannianEDist 𝓘K[I, D.toCartanInvolution] (g : G ⧸ D.fixedSubgroup)
      (g' : G ⧸ D.fixedSubgroup) = ENNReal.ofReal √(D.form Y Y) := by
  let _ : RiemannianBundle
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    ⟨D.invariantMetric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘K[I, D.toCartanInvolution] ∞
      (Subgroup.QuotientModelSpace I D.fixedSubgroup)
      (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D.toCartanInvolution] x) :=
    Bundle.instIsContMDiffRiemannianBundle D.invariantMetric
  have := D.isSymmetricPair.t2Space_quotient
  rw [D.riemannianEDist_mk_mk D.invariantMetric_inner_mfderiv_smul hk hY, ← ofReal_norm,
    norm_eq_sqrt_real_inner]
  exact congrArg (fun r ↦ ENNReal.ofReal √r) (D.invariantMetric_inner_tangentEquiv Y Y)

end TauCeti.Lie.ReductiveCartanDatum
