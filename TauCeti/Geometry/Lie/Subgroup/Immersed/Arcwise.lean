/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Immersed.Correspondence
public import TauCeti.Geometry.Manifold.PiecewisePath
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Algebra.Lie.Subalgebra.LieSpan
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.CurveProduct
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.Foliation.Horizontal
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Subgroups connected by piecewise `C¹` arcs are immersed Lie subgroups

Let `K` be a subgroup of a second-countable finite-dimensional real Lie group `G`, not assumed
closed. If every element of `K` is joined to `1` by a piecewise `C¹` arc of `G` which stays in `K`,
then `K` is a connected immersed Lie subgroup of `G`
(`TauCeti.Lie.isImmersedLieSubgroup_of_forall_exists_isPiecewiseContMDiffOn`). Conversely the
elements of a connected immersed Lie subgroup are joined to `1` by such arcs, even by `C¹` curves
defined on all of `ℝ`. The arcs are arcs of the manifold `G`: nothing is assumed about a topology
on `K`.

The proof studies the set `V` of the initial velocities of the `C¹` curves through `1` in `K`.

* **The linear span of `V` is a Lie subalgebra.** Conjugation by an element of `K` preserves `V`.
  So if `c` is a curve in `K` with initial velocity `ξ` and `ζ ∈ V`, the curve `t ↦ Ad (c t) ζ`
  stays in `V`, and its derivative `⁅ξ, ζ⁆` at `0` lies in the span of `V`, which is closed.
* **Curves in `K` stay in the integral leaf subgroup `L` of the span.** Translating a curve in `K`
  back to `1` shows that it is tangent to the left-invariant foliation of the span.
* **`L` is contained in `K`.** Curves in `K` through `1` therefore lift to `C¹` curves in the Lie
  group `L`, since `L` is weakly embedded, and their velocities span the Lie algebra of `L`. By the
  inverse function theorem the subgroup `K ∩ L` is all of `L`
  (`Subgroup.eq_top_of_span_velocity_eq_top`).

It follows that the span of `V` is the Lie algebra `TauCeti.Lie.lieSubalgebraOfSubgroup K`, and even
that `V` is this Lie algebra: a tangent vector at `1` is the initial velocity of a `C¹` curve in `K`
exactly when its one-parameter subgroup lies in `K`.

## Main results

* `TauCeti.Lie.mem_lieSubalgebraOfSubgroup_iff_exists_contMDiff`: the Lie algebra of an arbitrary
  subgroup `K` consists of the initial velocities of the `C¹` curves through `1` in `K`.
* `TauCeti.Lie.mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_contMDiff`: a `C¹` curve through
  `1` in `K` stays in the largest connected immersed Lie subgroup contained in `K`; the version for
  piecewise `C¹` arcs is
  `TauCeti.Lie.inv_mul_mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_isPiecewiseContMDiffOn`.
* `TauCeti.Lie.isImmersedLieSubgroup_of_forall_exists_isPiecewiseContMDiffOn`: a subgroup connected
  by piecewise `C¹` arcs is a connected immersed Lie subgroup.
* `TauCeti.Lie.isImmersedLieSubgroup_iff_forall_exists_contMDiff`: the connected immersed Lie
  subgroups are exactly the subgroups whose elements are joined to `1` by `C¹` curves in the
  subgroup.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Appendix 4.
* H. Yamabe, *On an arcwise connected subgroup of a Lie group*, Osaka Math. J. 2 (1950), 13–14, for
  the stronger theorem in which the arcs are only continuous.
-/

public section

noncomputable section

open Set Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

/-! ### Velocities of curves -/

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The chain rule for the velocity of the image of a curve, with the base point given by an
equation. -/
private theorem hasMFDerivAt_comp_curve
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {F : M → N} {c : ℝ → M} {t : ℝ} {x : M}
    (hx : c t = x) {v : TangentSpace I x} (hF : MDifferentiableAt I J F x)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (F ∘ c) t ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I J F x v)) := by
  subst hx
  exact (hF.hasMFDerivAt.comp t hc).congr_mfderiv
    (ContinuousLinearMap.comp_toSpanSingleton (mfderiv I J F (c t)) v)

end Velocity

/-! ### The span of the velocities is a Lie subalgebra -/

section VelocitySet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

/-- The initial velocities of the `C¹` curves through `1` with values in `K`. -/
private def velocitySet (K : Subgroup G) : Set (GroupLieAlgebra I G) :=
  {ξ | ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I 1 c ∧ (∀ t, c t ∈ K) ∧ c 0 = 1 ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ξ)}

/-- The adjoint action of an element of `K` preserves the velocities of curves in `K`. -/
private theorem tangentAd_mem_velocitySet {k : G} (hk : k ∈ K) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ velocitySet (I := I) K) : tangentAd (I := I) k ξ ∈ velocitySet (I := I) K := by
  obtain ⟨c, hc, hcK, hc₀, hξ⟩ := hξ
  refine ⟨conjDiffeomorph (I := I) (n := 1) k ∘ c,
    (conjDiffeomorph (I := I) (n := 1) k).contMDiff.comp hc, fun t ↦ ?_, ?_, ?_⟩
  · rw [Function.comp_apply, conjDiffeomorph_apply]
    exact K.mul_mem (K.mul_mem hk (hcK t)) (K.inv_mem hk)
  · rw [Function.comp_apply, conjDiffeomorph_apply, hc₀, mul_one, mul_inv_cancel]
  · rw [tangentAd_apply, adjointContinuousLinearMap_apply]
    -- The velocity of the image curve lies in the tangent space at `k * 1 * k⁻¹`, and the adjoint
    -- action in the one at `1`; both are the model space `E`.
    exact hasMFDerivAt_comp_curve hc₀
      ((conjDiffeomorph (I := I) (n := 1) k).mdifferentiable one_ne_zero 1) hξ

/-- The derivative of `g ↦ Ad g ζ` at the identity, with the base point given by an equation. -/
private theorem mvfderiv_tangentAd_apply_of_eq_one {x : G} (hx : x = 1)
    (ξ ζ : GroupLieAlgebra I G) :
    mvfderiv I (fun g : G ↦ show E from tangentAd (I := I) g ζ) x
      (show TangentSpace I x from ξ) = (show E from (⁅ξ, ζ⁆ : GroupLieAlgebra I G)) := by
  subst hx
  exact Eq.trans (mvfderiv_tangentAd_apply_one ξ ζ)
    (LieAlgebra.ad_apply (R := ℝ) (L := GroupLieAlgebra I G) ξ ζ)

/-- The bracket of two velocities of curves in `K` lies in the linear span of these velocities: it
is the derivative at `0` of the curve `t ↦ Ad (c t) ζ`, which stays in the set of velocities. -/
private theorem lie_mem_span_velocitySet {ξ ζ : GroupLieAlgebra I G}
    (hξ : ξ ∈ velocitySet (I := I) K) (hζ : ζ ∈ velocitySet (I := I) K) :
    (⁅ξ, ζ⁆ : GroupLieAlgebra I G) ∈ Submodule.span ℝ (velocitySet (I := I) K) := by
  obtain ⟨c, -, hcK, hc₀, hcξ⟩ := hξ
  -- The span, as a subspace of the model space `E`, to which `GroupLieAlgebra I G` reduces.
  let S : Submodule ℝ E := Submodule.span ℝ (velocitySet (I := I) K)
  let T : G → E := fun g ↦ show E from tangentAd (I := I) g ζ
  have hT : MDifferentiableAt I 𝓘(ℝ, E) T (c 0) :=
    (contMDiff_tangentAd_apply_const (I := I) (G := G) (show E from ζ)).mdifferentiableAt (by simp)
  have hderiv : HasDerivAt (T ∘ c) (show E from (⁅ξ, ζ⁆ : GroupLieAlgebra I G)) 0 :=
    (hasDerivAt_comp_curve (w := (show TangentSpace I (c 0) from ξ)) hT hcξ).congr_deriv
      (mvfderiv_tangentAd_apply_of_eq_one hc₀ ξ ζ)
  have hTS (t : ℝ) : (T ∘ c) t ∈ S := Submodule.subset_span (tangentAd_mem_velocitySet (hcK t) hζ)
  have hmem : (show E from (⁅ξ, ζ⁆ : GroupLieAlgebra I G)) ∈ S := by
    refine S.isClosed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope.mp hderiv) (Eventually.of_forall fun t ↦ ?_)
    rw [slope_def_module]
    exact S.smul_mem _ (S.sub_mem (hTS t) (hTS 0))
  exact hmem

/-- The linear span of the velocities of `C¹` curves in `K`, as a Lie subalgebra of the Lie algebra
of left-invariant derivations. -/
private def velocityAlgebra (K : Subgroup G) : LieSubalgebra ℝ (LeftInvariantDerivation I G) :=
  (LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G) (velocitySet (I := I) K)).comap
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : G))).toLieHom

/-- Evaluation at the identity carries `velocityAlgebra K` onto the span of the velocities. -/
private theorem map_velocityAlgebra (K : Subgroup G) :
    ((velocityAlgebra (I := I) K).map (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
      (G := G) (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : G))).toLieHom).toSubmodule =
      Submodule.span ℝ (velocitySet (I := I) K) := by
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : G))
  have hspan := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_mem_span
    (R := ℝ) (s := velocitySet (I := I) K) fun ξ hξ ζ hζ ↦ lie_mem_span_velocitySet hξ hζ
  rw [← hspan]
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (LieSubalgebra.mem_comap _ _).mp hX
  · intro hξ
    have he : e.toLieHom (e.symm ξ) = ξ := e.apply_symm_apply ξ
    have hmem : e.toLieHom (e.symm ξ) ∈
        LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G) (velocitySet (I := I) K) := by
      rw [he]
      exact hξ
    exact ⟨e.symm ξ, (LieSubalgebra.mem_comap _ _).mpr hmem, he⟩

/-- A derivation whose tangent vector is the velocity of a curve in `K` lies in
`velocityAlgebra K`. -/
private theorem mem_velocityAlgebra {X : LeftInvariantDerivation I G}
    (hX : leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : G)) X ∈ velocitySet (I := I) K) :
    X ∈ velocityAlgebra (I := I) K :=
  (LieSubalgebra.mem_comap _ _).mpr (LieSubalgebra.subset_lieSpan hX)

/-! ### Curves in the subgroup are tangent to the foliation -/

omit [FiniteDimensional ℝ E] in
/-- The velocity at any time of a `C¹` curve in `K`, translated back to the identity, is the initial
velocity of a curve through `1` in `K`. -/
private theorem mfderiv_inv_mul_curveVelocity_mem {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c)
    (hcK : ∀ t, c t ∈ K) (t : ℝ) :
    mfderiv I I ((c t)⁻¹ * ·) (c t) (curveVelocity I c t) ∈ velocitySet (I := I) K := by
  have hadd : ContDiff ℝ 1 fun s : ℝ ↦ s + t := by fun_prop
  have hshift : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s ↦ c (s + t)) := hc.comp hadd.contMDiff
  have hshift₀ : (fun s ↦ c (s + t)) 0 = c t := congrArg c (zero_add t)
  refine ⟨((c t)⁻¹ * ·) ∘ fun s ↦ c (s + t), contMDiff_mul_left.comp hshift,
    fun s ↦ K.mul_mem (K.inv_mem (hcK t)) (hcK (s + t)), ?_, ?_⟩
  · exact (congrArg ((c t)⁻¹ * ·) hshift₀).trans (inv_mul_cancel _)
  · -- The velocity of the shifted curve at `0` is the velocity of `c` at `t`. The two lie in the
    -- tangent spaces at `c (0 + t)` and `c t`, so they are compared in the model space `E`.
    have h₀ : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ c (s + t)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I (fun s ↦ c (s + t)) 0)) :=
      hasMFDerivAt_curveVelocity (hshift.mdifferentiableAt one_ne_zero)
    have h₁ : (curveVelocity I (fun s ↦ c (s + t)) 0 : E) = (curveVelocity I c t : E) :=
      Eq.trans (curveVelocity_comp_add_right (I := I) c 0 t)
        (congrArg (fun s ↦ (curveVelocity I c s : E)) (zero_add t))
    exact hasMFDerivAt_comp_curve (c := fun s ↦ c (s + t)) (t := 0) (v := curveVelocity I c t)
      hshift₀ mdifferentiableAt_mul_left
      (h₀.congr_mfderiv (congrArg (fun v : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight v) h₁))

-- `S.mulInvariantFoliation` is a `Foliation I 1 G`, whose type takes an `IsManifold I (1 + 1) G`
-- instance. Instance search does not identify `1 + 1` with the `2` of the `IsManifold I 2 G`
-- instance coming from `LieGroup I ∞ G`, so it is provided here, as in the file defining
-- `LieSubalgebra.mulInvariantFoliation`.
local instance : IsManifold I (1 + 1) G := inferInstanceAs (IsManifold I 2 G)

/-- A `C¹` curve through `1` in `K` stays in the integral leaf subgroup of `velocityAlgebra K`. -/
private theorem mem_integralLeafSubgroup_velocityAlgebra {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) (hcK : ∀ t, c t ∈ K) (hc₀ : c 0 = 1) (t : ℝ) :
    c t ∈ (velocityAlgebra (I := I) K).integralLeafSubgroup (I := I) := by
  set S := velocityAlgebra (I := I) K
  have hhor : IsHorizontalMap 𝓘(ℝ, ℝ) (S.mulInvariantFoliation (I := I)).distribution c := by
    refine isHorizontalMap_iff.2 fun s r ↦ ?_
    have hv : curveVelocity I c s ∈ (S.mulInvariantFoliation (I := I)).distribution (c s) := by
      rw [LieSubalgebra.mulInvariantFoliation_distribution, mem_mulInvariantDistribution_iff]
      exact (map_velocityAlgebra (I := I) K).ge
        (Submodule.subset_span (mfderiv_inv_mul_curveVelocity_mem hc hcK s))
    exact (congrArg (· ∈ (S.mulInvariantFoliation (I := I)).distribution (c s))
      (mfderiv_apply_eq_smul_curveVelocity (I := I) (γ := c) (t := s) r)).mpr
      (Submodule.smul_mem _ _ hv)
  have h := (S.mulInvariantFoliation (I := I)).range_subset_leaf_of_isHorizontalMap hhor hc 0
    (mem_range_self t)
  rw [hc₀] at h
  exact (S.mem_integralLeafSubgroup (c t)).mpr (Foliation.mem_leaf.mp h)

end VelocitySet

/-! ### The leaf lies in the subgroup -/

universe w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G] {K : Subgroup G}

section Leaf

attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace

/-- Let `d` present a connected immersed Lie subgroup `L`. A `C¹` curve in `K ∩ L` through `1` with
velocity `ξ` lifts to the source of `d`, so `ξ` is the image under the differential of `d` of the
velocity of a curve in the preimage of `K`. -/
private theorem exists_mem_velocitySet_comap {L : Subgroup G} (d : ImmersedLieSubgroupData I L)
    {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) (hcK : ∀ t, c t ∈ K) (hcL : ∀ t, c t ∈ L)
    (hc₀ : c 0 = 1) {ξ : GroupLieAlgebra I G}
    (hξ : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ξ)) :
    ∃ η ∈ velocitySet (I := d.I') (K.comap d.toHom), mfderiv d.I' I d.toHom 1 η = ξ := by
  have hrange (t : ℝ) : ∃ x : d.X, d.toHom x = c t := by
    have h := hcL t
    rwa [← d.range_eq, MonoidHom.mem_range] at h
  choose f hf using hrange
  have hfc : d.toHom ∘ f = c := funext hf
  have hf₁ : ContMDiff 𝓘(ℝ, ℝ) d.I' 1 f :=
    d.contMDiff_of_toHom_comp (by simp) (by rw [hfc]; exact hc)
  have hf₀ : f 0 = 1 := d.injective ((hf 0).trans (hc₀.trans (map_one d.toHom).symm))
  -- The velocity of the lift, read in the tangent space at the identity.
  let η : GroupLieAlgebra d.I' d.X := curveVelocity d.I' f 0
  have hη : HasMFDerivAt 𝓘(ℝ, ℝ) d.I' f 0 ((1 : ℝ →L[ℝ] ℝ).smulRight η) :=
    hasMFDerivAt_curveVelocity (hf₁.mdifferentiableAt one_ne_zero)
  refine ⟨η, ⟨f, hf₁, fun t ↦ Subgroup.mem_comap.mpr (by rw [hf]; exact hcK t), hf₀, hη⟩, ?_⟩
  have h := hasMFDerivAt_comp_curve hf₀
    (d.contMDiff_toHom.mdifferentiableAt (x := 1) (by simp)) hη
  rw [hfc] at h
  -- Both velocities are read in the tangent space at `c 0`, which is `E` by definition.
  exact (curveVelocityWithin_eq_of_hasMFDerivWithinAt (I := I) (γ := c) (t := 0) (s := univ)
    h.hasMFDerivWithinAt uniqueDiffWithinAt_univ).symm.trans
    (curveVelocityWithin_eq_of_hasMFDerivWithinAt (I := I) (γ := c) (t := 0) (s := univ)
      hξ.hasMFDerivWithinAt uniqueDiffWithinAt_univ)

/-- **The integral leaf subgroup of the span of the velocities lies in `K`.** The velocities of the
curves in the preimage of `K` in the leaf span the Lie algebra of the leaf, so this preimage is the
whole leaf. -/
private theorem integralLeafSubgroup_velocityAlgebra_le (K : Subgroup G) :
    (velocityAlgebra (I := I) K).integralLeafSubgroup (I := I) ≤ K := by
  set S := velocityAlgebra (I := I) K
  set d := S.integralLeafSubgroupData (I := I)
  let D : GroupLieAlgebra d.I' d.X →ₗ[ℝ] GroupLieAlgebra I G :=
    (mfderiv d.I' I d.toHom 1).toLinearMap
  have hDinj : Function.Injective D := d.injective_mfderiv_toHom 1
  -- The range of the differential is the span of the velocities of curves in `K`.
  have hDrange : LinearMap.range D = Submodule.span ℝ (velocitySet (I := I) K) := by
    refine d.range_mfderiv_toHom_one.trans ?_
    rw [S.range_lieMapToHom_integralLeafSubgroupData]
    exact map_velocityAlgebra K
  have hspan : Submodule.span ℝ (velocitySet (I := d.I') (K.comap d.toHom)) = ⊤ := by
    refine Submodule.map_injective_of_injective hDinj ?_
    rw [Submodule.map_top, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨η, -, rfl⟩
      exact LinearMap.mem_range_self D η
    rw [hDrange]
    refine Submodule.span_mono ?_
    rintro ξ ⟨c, hc, hcK, hc₀, hξ⟩
    obtain ⟨η, hη, hηξ⟩ := exists_mem_velocitySet_comap d hc hcK
      (mem_integralLeafSubgroup_velocityAlgebra hc hcK hc₀) hc₀ hξ
    exact ⟨η, hη, hηξ⟩
  have htop : K.comap d.toHom = ⊤ :=
    Subgroup.eq_top_of_span_velocity_eq_top (I := d.I') hspan fun _ h ↦ h
  intro g hg
  rw [← d.range_eq] at hg
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
  exact Subgroup.mem_comap.mp (htop ▸ Subgroup.mem_top x)

end Leaf

/-! ### The Lie algebra of a subgroup through curves -/

variable [T2Space G]

/-- The Lie algebra of `K` is the span of the velocities of the `C¹` curves in `K`. -/
private theorem velocityAlgebra_eq (K : Subgroup G) :
    velocityAlgebra (I := I) K = lieSubalgebraOfSubgroup (I := I) K := by
  refine le_antisymm ((gc_integralLeafSubgroup_lieSubalgebraOfSubgroup _ _).mp
    (integralLeafSubgroup_velocityAlgebra_le K)) fun X hX ↦ mem_velocityAlgebra ?_
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  exact ⟨fun t ↦ lieExp (t • X), (contMDiff_lieExp_smul X).of_le (by simp),
    (mem_lieSubalgebraOfSubgroup_iff K).mp hX, by simp, hasMFDerivAt_lieExp_smul_zero X⟩

/-- **Curves in a subgroup stay in a Lie subgroup.** A `C¹` curve through `1` with values in a
subgroup `K`, closed or not, has values in the integral leaf subgroup of the Lie algebra of `K`,
which is the largest connected immersed Lie subgroup contained in `K`
(`TauCeti.Lie.isGreatest_integralLeafSubgroup_lieSubalgebraOfSubgroup`). -/
theorem mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_contMDiff {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) (hcK : ∀ t, c t ∈ K) (hc₀ : c 0 = 1) (t : ℝ) :
    c t ∈ (lieSubalgebraOfSubgroup (I := I) K).integralLeafSubgroup (I := I) := by
  rw [← velocityAlgebra_eq]
  exact mem_integralLeafSubgroup_velocityAlgebra hc hcK hc₀ t

/-- **The Lie algebra of a subgroup through curves.** For every subgroup `K` of a second-countable
Lie group, closed or not, a derivation `X` lies in the Lie algebra of `K` exactly when its tangent
vector at `1` is the initial velocity of a `C¹` curve through `1` with values in `K`. -/
theorem mem_lieSubalgebraOfSubgroup_iff_exists_contMDiff {X : LeftInvariantDerivation I G} :
    X ∈ lieSubalgebraOfSubgroup (I := I) K ↔
      ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I 1 c ∧ (∀ t, c t ∈ K) ∧ c 0 = 1 ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
          (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) := by
  refine ⟨fun hX ↦ ⟨fun t ↦ lieExp (t • X), (contMDiff_lieExp_smul X).of_le (by simp),
    (mem_lieSubalgebraOfSubgroup_iff K).mp hX, by simp, hasMFDerivAt_lieExp_smul_zero X⟩,
    fun h ↦ ?_⟩
  rw [← velocityAlgebra_eq]
  refine mem_velocityAlgebra ?_
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  exact h

/-! ### Subgroups connected by arcs -/

/-- The quotient of the ends of a `C¹` arc in `K` lies in the integral leaf subgroup of the Lie
algebra of `K`. -/
private theorem inv_mul_mem_of_contMDiffOn {c : ℝ → G} {a b : ℝ} (hab : a < b)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc a b)) (hcK : MapsTo c (Icc a b) K) :
    (c a)⁻¹ * c b ∈ (lieSubalgebraOfSubgroup (I := I) K).integralLeafSubgroup (I := I) := by
  -- Reparametrize the arc to a curve on `ℝ`, and translate its starting point to `1`.
  let φ : ℝ → ℝ := fun t ↦ a + Real.smoothTransition t * (b - a)
  have hφ : ContDiff ℝ 1 φ :=
    contDiff_const.add ((Real.smoothTransition.contDiff (n := 1)).mul contDiff_const)
  have hφ_mem (t : ℝ) : φ t ∈ Icc a b := by
    have h₀ := mul_nonneg (Real.smoothTransition.nonneg t) (sub_nonneg.2 hab.le)
    have h₁ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) (sub_nonneg.2 hab.le)
    exact ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
  have hφ₀ : φ 0 = a := by simp [φ, Real.smoothTransition.zero]
  have hφ₁ : φ 1 = b := by simp [φ, Real.smoothTransition.one]
  have hcφ : ContMDiff 𝓘(ℝ, ℝ) I 1 (c ∘ φ) := hc.comp_contMDiff hφ.contMDiff hφ_mem
  have h := mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_contMDiff (K := K)
    (c := ((c a)⁻¹ * ·) ∘ c ∘ φ) (contMDiff_mul_left.comp hcφ)
    (fun t ↦ K.mul_mem (K.inv_mem (hcK (left_mem_Icc.2 hab.le))) (hcK (hφ_mem t)))
    ((congrArg (fun s ↦ (c a)⁻¹ * c s) hφ₀).trans (inv_mul_cancel _)) 1
  have h' : (c a)⁻¹ * c (φ 1) ∈
      (lieSubalgebraOfSubgroup (I := I) K).integralLeafSubgroup (I := I) := h
  rwa [hφ₁] at h'

/-- **Piecewise `C¹` arcs in a subgroup stay in a Lie subgroup.** If `c` is a piecewise `C¹` arc on
`[a, b]` with values in a subgroup `K`, closed or not, then `(c a)⁻¹ * c b` lies in the largest
connected immersed Lie subgroup contained in `K`, the integral leaf subgroup of the Lie algebra of
`K`. -/
theorem inv_mul_mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_isPiecewiseContMDiffOn
    {c : ℝ → G} {a b : ℝ} (hc : IsPiecewiseContMDiffOn I 1 c a b) (hcK : MapsTo c (Icc a b) K) :
    (c a)⁻¹ * c b ∈ (lieSubalgebraOfSubgroup (I := I) K).integralLeafSubgroup (I := I) :=
  hc.induction_on
    (P := fun u v ↦ MapsTo c (Icc u v) K →
      (c u)⁻¹ * c v ∈ (lieSubalgebraOfSubgroup (I := I) K).integralLeafSubgroup (I := I))
    (fun _ _ huv hc hcK ↦ inv_mul_mem_of_contMDiffOn huv hc hcK)
    (fun u v w huv hvw ih₁ ih₂ hcK ↦ by
      have h := mul_mem (ih₁ (hcK.mono_left (Icc_subset_Icc le_rfl hvw.le)))
        (ih₂ (hcK.mono_left (Icc_subset_Icc huv.le le_rfl)))
      rwa [mul_assoc, mul_inv_cancel_left] at h)
    hcK

omit [T2Space G] in
/-- **Subgroups connected by piecewise `C¹` arcs are Lie subgroups.** Let `K` be a subgroup of a
second-countable finite-dimensional real Lie group `G`, not assumed closed. If every element of `K`
is joined to `1` by a piecewise `C¹` arc of `G` with values in `K`, then `K` is a connected immersed
Lie subgroup of `G`. -/
theorem isImmersedLieSubgroup_of_forall_exists_isPiecewiseContMDiffOn
    (hK : ∀ k ∈ K, ∃ (c : ℝ → G) (a b : ℝ), IsPiecewiseContMDiffOn I 1 c a b ∧
      MapsTo c (Icc a b) K ∧ c a = 1 ∧ c b = k) :
    IsImmersedLieSubgroup (I := I) K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine integralLeafSubgroup_lieSubalgebraOfSubgroup_eq_iff.mp
    (le_antisymm (integralLeafSubgroup_lieSubalgebraOfSubgroup_le K) fun k hk ↦ ?_)
  obtain ⟨c, a, b, hc, hcK, hca, rfl⟩ := hK k hk
  have h := inv_mul_mem_integralLeafSubgroup_lieSubalgebraOfSubgroup_of_isPiecewiseContMDiffOn
    hc hcK
  rwa [hca, inv_one, one_mul] at h

omit [T2Space G] in
/-- **Connected immersed Lie subgroups through curves.** A subgroup `K` of a second-countable
finite-dimensional real Lie group is a connected immersed Lie subgroup exactly when every element of
`K` is joined to `1` by a `C¹` curve of `G` with values in `K`. By
`TauCeti.Lie.isImmersedLieSubgroup_of_forall_exists_isPiecewiseContMDiffOn`, piecewise `C¹` arcs
suffice for the converse direction. -/
theorem isImmersedLieSubgroup_iff_forall_exists_contMDiff :
    IsImmersedLieSubgroup (I := I) K ↔
      ∀ k ∈ K, ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I 1 c ∧ (∀ t, c t ∈ K) ∧ c 0 = 1 ∧ c 1 = k := by
  constructor
  · intro h k hk
    obtain ⟨d⟩ := isImmersedLieSubgroup_iff.mp h
    let _ := d.group
    let _ := d.topologicalSpace
    let _ := d.normedAddCommGroup
    let _ := d.normedSpace
    let _ := d.modelTopology
    let _ := d.chartedSpace
    let _ := d.lieGroup
    let _ := d.connectedSpace
    have : IsManifold d.I' 1 d.X := IsManifold.of_le (n := ∞) (by simp)
    rw [← d.range_eq] at hk
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hk
    obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := exists_contMDiff_curve (I := d.I') (n := 1) (1 : d.X) x
    refine ⟨d.toHom ∘ γ, (d.contMDiff_toHom.of_le (by simp)).comp hγ, fun t ↦ ?_, ?_, ?_⟩
    · exact d.range_eq.le (MonoidHom.mem_range.mpr ⟨γ t, rfl⟩)
    · rw [Function.comp_apply, hγ₀ 0 le_rfl, map_one]
    · rw [Function.comp_apply, hγ₁ 1 le_rfl]
  · intro h
    refine isImmersedLieSubgroup_of_forall_exists_isPiecewiseContMDiffOn fun k hk ↦ ?_
    obtain ⟨c, hc, hcK, hc₀, hc₁⟩ := h k hk
    exact ⟨c, 0, 1, .of_contMDiffOn zero_lt_one hc.contMDiffOn, fun t _ ↦ hcK t, hc₀, hc₁⟩

end TauCeti.Lie
