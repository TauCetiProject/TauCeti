/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.HomogeneousSpace

/-!
# The distance on `G ⧸ K` for a Cartan involution

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`), `K` its
fixed subgroup and `𝔭 = ker (dθ + 1)`. By the Cartan decomposition, `Y ↦ exp Y · o` is a
diffeomorphism `𝔭 ≃ G ⧸ K`, where `o` is the base point. For a smooth `G`-invariant Riemannian
metric on `G ⧸ K`, this diffeomorphism is the Riemannian exponential at `o`, so the exponential at
every point is bijective. The metric is complete, so every point is joined to `o` by a minimizing
geodesic, and the distance from `o` to `exp Y · o` is the length of `Y ∈ 𝔭 = T_o(G ⧸ K)`.

No curvature hypothesis is needed. If the metric is on `𝔭` a compatible form, as for the Killing
metric, then `G ⧸ K` also has nonpositive sectional curvature
(`TauCeti.Lie.IsSymmetricPair.sectionalCurvature_nonpos`).

## Main results

* `TauCeti.Lie.CartanInvolution.bijective_riemannianExp`: the exponential map at every point is
  bijective.
* `TauCeti.Lie.CartanInvolution.riemannianEDist_mk_one_mk_lieExp`: the distance from `o` to
  `exp Y · o` is the norm of `Y`.
* `TauCeti.Lie.CartanInvolution.riemannianEDist_mk_mk`: the distance between the cosets of `g` and
  `g'` is the norm of the `𝔭`-coordinate `Y` of `g⁻¹ * g' = exp Y * k`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter IV, §3.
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
  (D : CartanInvolution I G)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K[" I ", " D "]" =>
  𝓘(ℝ, Subgroup.QuotientModelSpace I (CartanInvolution.fixedSubgroup D))

variable [RiemannianBundle (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x)]
  [IsContMDiffRiemannianBundle 𝓘K[I, D] ∞ (Subgroup.QuotientModelSpace I D.fixedSubgroup)
    (fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x)]
  (hm : ∀ (g : G) (x : G ⧸ D.fixedSubgroup) (v w : TangentSpace 𝓘K[I, D] x),
    inner ℝ (mfderiv 𝓘K[I, D] 𝓘K[I, D] (g • ·) x v) (mfderiv 𝓘K[I, D] 𝓘K[I, D] (g • ·) x w) =
      inner ℝ v w)

include hm

/-- **The Riemannian exponential at the base point is the Lie exponential of `𝔭`**, for every
`G`-invariant metric on `G ⧸ K`. -/
theorem riemannianExp_tangentEquiv (Y : D.differential.cartanP) :
    riemannianExp 𝓘K[I, D] (G ⧸ D.fixedSubgroup) ((1 : G) : G ⧸ D.fixedSubgroup)
        (D.isSymmetricPair.tangentEquiv Y) =
      ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup) :=
  D.isSymmetricPair.riemannianExp_tangentEquiv Y hm

/-- **The exponential map of `G ⧸ K` at every point is bijective**, for every `G`-invariant
metric. -/
theorem bijective_riemannianExp (x : G ⧸ D.fixedSubgroup) :
    Bijective (riemannianExp 𝓘K[I, D] (G ⧸ D.fixedSubgroup) x) := by
  have := D.isSymmetricPair.t2Space_quotient
  have := Subgroup.contMDiffConstSMul_quotientOfIsClosed (I := I) D.isSymmetricPair.isClosed
  -- At the base point, the exponential is the diffeomorphism `𝔭 ≃ G ⧸ K`.
  have ho : Bijective
      (riemannianExp 𝓘K[I, D] (G ⧸ D.fixedSubgroup) ((1 : G) : G ⧸ D.fixedSubgroup)) := by
    refine (D.isSymmetricPair.tangentEquiv.bijective.of_comp_iff _).1 ?_
    convert D.expDiffeomorph.bijective using 1
    funext Y
    rw [comp_apply, D.riemannianExp_tangentEquiv hm]
    exact (D.expDiffeomorph_apply Y).symm
  obtain ⟨g, rfl⟩ : ∃ g : G, g • ((1 : G) : G ⧸ D.fixedSubgroup) = x :=
    MulAction.exists_smul_eq G _ x
  -- Translation by `g` carries the exponential at the base point to that at `x`.
  let Φ := RiemannianIsometry.constSMul (I := 𝓘K[I, D]) (M := G ⧸ D.fixedSubgroup) g (hm g)
  have hΦ := Φ.isLocalRiemannianIsometry
  rw [RiemannianIsometry.coe_constSMul] at hΦ
  have hd : Bijective (mfderiv 𝓘K[I, D] 𝓘K[I, D] (fun y : G ⧸ D.fixedSubgroup ↦ g • y)
      ((1 : G) : G ⧸ D.fixedSubgroup)) :=
    ⟨hΦ.mfderiv_injective _, hΦ.mfderiv_surjective _⟩
  refine (hd.of_comp_iff _).1 ?_
  convert (MulAction.bijective g).comp ho using 1
  funext v
  rw [comp_apply, riemannianExp_mfderiv_smul (hm g), comp_apply]

/-- **Distances from the base point**: for every `G`-invariant metric on `G ⧸ K` and `Y ∈ 𝔭`, the
distance from `o` to `exp Y · o` is the norm of `Y` as a tangent vector at `o`. -/
theorem riemannianEDist_mk_one_mk_lieExp (Y : D.differential.cartanP) :
    riemannianEDist 𝓘K[I, D] ((1 : G) : G ⧸ D.fixedSubgroup)
        ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup) =
      ‖D.isSymmetricPair.tangentEquiv Y‖ₑ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (D.fixedSubgroup : Set G) := D.isClosed_fixedSubgroup
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘K[I, D]) (n := ∞)
    (F := Subgroup.QuotientModelSpace I D.fixedSubgroup)
    (V := fun x : G ⧸ D.fixedSubgroup ↦ TangentSpace 𝓘K[I, D] x)
  -- The Riemannian distance is finite, so it makes `G ⧸ K` a metric space, which is complete.
  let _ : EMetricSpace (G ⧸ D.fixedSubgroup) :=
    EMetricSpace.ofRiemannianMetric 𝓘K[I, D] (G ⧸ D.fixedSubgroup)
  have : IsRiemannianManifold 𝓘K[I, D] (G ⧸ D.fixedSubgroup) := ⟨fun _ _ ↦ rfl⟩
  have : CompleteSpace (G ⧸ D.fixedSubgroup) :=
    Subgroup.completeSpace_ofRiemannianMetric_of_inner_mfderiv_smul
      D.isSymmetricPair.isClosed hm
  let _ : MetricSpace (G ⧸ D.fixedSubgroup) := EMetricSpace.toMetricSpace fun x y ↦
    (IsRiemannianManifold.out (I := 𝓘K[I, D]) x y).symm ▸ riemannianEDist_ne_top 𝓘K[I, D] x y
  obtain ⟨w, hw, hwd⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := 𝓘K[I, D])
    (expDomain_eq_univ_of_completeSpace ((1 : G) : G ⧸ D.fixedSubgroup))
    ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup)
  rw [← D.riemannianExp_tangentEquiv hm] at hw
  rw [← (D.bijective_riemannianExp hm _).injective hw, ← ofReal_norm, hwd, ← edist_dist,
    IsRiemannianManifold.out (I := 𝓘K[I, D])]

/-- **The distance on `G ⧸ K`**: for every `G`-invariant metric, if `g⁻¹ * g' = exp Y * k` with
`Y ∈ 𝔭` and `k ∈ K`, then the distance between the cosets of `g` and `g'` is the norm of `Y` as a
tangent vector at the base point. -/
theorem riemannianEDist_mk_mk {g g' k : G} (hk : k ∈ D.fixedSubgroup)
    {Y : D.differential.cartanP}
    (hY : g⁻¹ * g' = lieExp (Y : LeftInvariantDerivation I G) * k) :
    riemannianEDist 𝓘K[I, D] (g : G ⧸ D.fixedSubgroup) (g' : G ⧸ D.fixedSubgroup) =
      ‖D.isSymmetricPair.tangentEquiv Y‖ₑ := by
  have := Subgroup.contMDiffConstSMul_quotientOfIsClosed (I := I) D.isSymmetricPair.isClosed
  have hg : (g : G ⧸ D.fixedSubgroup) = g • ((1 : G) : G ⧸ D.fixedSubgroup) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  have hg' : (g' : G ⧸ D.fixedSubgroup) =
      g • ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_inv_rev,
      mul_assoc, hY, inv_mul_cancel_left]
    exact hk
  rw [hg, hg', ← D.riemannianEDist_mk_one_mk_lieExp hm Y]
  simpa only [RiemannianIsometry.constSMul_apply] using
    (RiemannianIsometry.constSMul (I := 𝓘K[I, D]) (M := G ⧸ D.fixedSubgroup) g
      (hm g)).riemannianEDist_eq
      ((1 : G) : G ⧸ D.fixedSubgroup)
      ((lieExp (Y : LeftInvariantDerivation I G) : G) : G ⧸ D.fixedSubgroup)

end TauCeti.Lie.CartanInvolution
