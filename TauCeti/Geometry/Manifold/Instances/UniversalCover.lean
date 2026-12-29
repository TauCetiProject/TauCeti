/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.FundamentalGroup.OfCurve
public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Geometry.Manifold.Instances.Comap.MDifferentiable
public import TauCeti.AlgebraicTopology.UniversalCover.Countable
public import TauCeti.Geometry.Manifold.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.AlgebraicTopology.UniversalCover.Compact
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.Topology.Path.Basic

/-!
# Universal covers of Lie groups and subgroup covers of manifolds

Let `X` be a charted space that is locally path-connected and semilocally simply connected. The
endpoint projection `UniversalCover.proj : UniversalCover x₀ → X` is a covering map, hence a local
homeomorphism, and pulling the charts of `X` back along it makes the universal cover a charted space
over the same model. When `X` is a `C^n` manifold, so is its universal cover, and the projection is
a `C^n` local diffeomorphism. A map into the universal cover is `C^n` exactly when it is continuous
and its composite with the projection is `C^n`. The same pulled-back atlas makes every
subgroup cover a `C^n` manifold, with a `C^n` local diffeomorphism to the base.
Universal covers and subgroup covers of boundaryless manifolds are boundaryless. The deck
transformations of the universal cover, given by the action of the fundamental group, are `C^n`.

`TauCeti.Manifold.exists_universalCover` packages the universal cover of a connected, Hausdorff,
second-countable manifold as a simply connected, Hausdorff, second-countable covering manifold.
It includes the compact-cover finiteness consequence imported from
`TauCeti.AlgebraicTopology.UniversalCover.Compact`: closed points of the base suffice to make
compactness of the universal cover imply finiteness of the fundamental group.

For a Lie group `G`, the universal cover `UniversalCover (1 : G)` based at the identity is a group
under pointwise multiplication of paths, and its multiplication and inversion lie over those of
`G`. The criterion above therefore makes them `C^n`, so the universal cover is a Lie group, and the
covering homomorphism `UniversalCover.projHom`, whose underlying map is the projection, is a `C^n`
local diffeomorphism. This is the smooth half of the simply connected covering group of a connected
Lie group.

## Main results

* `TauCeti.UniversalCover.instChartedSpace`, `TauCeti.UniversalCover.instIsManifold`: the universal
  cover of a space charted over a real normed space carries the pulled-back charts, and the cover
  of a `C^n` manifold modelled on `𝓘(𝕜, E)` is a `C^n` manifold over the same model, for any
  normed field `𝕜` and real normed space `E`. Complex normed spaces are included by restriction of
  scalars.
* `TauCeti.UniversalCover.instChartedSpaceOfLocallyPathConnected`,
  `TauCeti.UniversalCover.instIsManifoldOfLocallyPathConnected`: the topology-hypothesis versions
  for arbitrary models `H`, used when the base topology is supplied directly.
* `TauCeti.UniversalCover.mdifferentiable_proj`, `mdifferentiableAt_iff`, `mdifferentiable_iff`,
  `existsUnique_mdifferentiable_lifts`: the projection is differentiable for the pulled-back charts
  and maps into the cover are differentiable iff continuous with differentiable composite;
  differentiable maps lift uniquely. These are generic statements for `MDifferentiable` over
  arbitrary models (holomorphic when the models are complex).
* `TauCeti.UniversalCover.isLocalDiffeomorph_proj`: the projection is a `C^n` local
  diffeomorphism.
* `TauCeti.UniversalCover.isInvertible_mfderiv_proj`: the differential of the projection is
  invertible at every point.
* `TauCeti.Manifold.exists_universalCover`: a connected, Hausdorff, second-countable manifold
  has a simply connected, Hausdorff, second-countable covering manifold.
* `TauCeti.UniversalCover.instChartedSpaceSubgroupQuotient`,
  `TauCeti.UniversalCover.instIsManifoldSubgroupQuotient`: the analogous atlas and manifold
  structure for an arbitrary subgroup cover.
* `TauCeti.UniversalCover.isLocalDiffeomorph_subgroupQuotientProj`: every subgroup-cover
  projection is a `C^n` local diffeomorphism.
* `TauCeti.UniversalCover.contMDiff_iff`: a map into the universal cover is `C^n` if and only if it
  is continuous and its composite with the projection is `C^n`.
* `TauCeti.UniversalCover.instLieGroup`: the universal cover of a Lie group is a Lie group.
* `TauCeti.UniversalCover.instContMDiffConstSMul`: the deck transformations are `C^n`.
* `TauCeti.UniversalCover.exists_contMDiff_lift_ofCurve`: the `C^n` lift of a `C^n` curve through
  the base point, whose value at a later return to the base point is the translate of the constant
  path by the inverse of the loop class of the curve.
* `TauCeti.UniversalCover.exists_contMDiff_smul_eq_apply`: for an action `φ` of the fundamental
  group of a path-connected σ-compact manifold on a normed space `F` by affine maps, a smooth map
  `f` from the universal cover to `F` with `f (g • p) = φ g (f p)`. It is the sum
  `∑ᶠ z, ρ_z (proj p) • φ (g_z(p)) 0` over a smooth partition of unity `ρ_z` subordinate to local
  sections `s_z` of the projection, where `g_z(p) • s_z (proj p) = p`
  (`TauCeti.UniversalCover.fiberShift`).
* `TauCeti.UniversalCover.exists_contMDiff_smul_eq_add`: the case of translations of `ℝ`. For a real
  homomorphism `P` of the fundamental group, there is a smooth function `F` on the universal cover
  with `F (g • p) = F p + P g`.
* `Path.exists_homotopic_contMDiff_extend` and `FundamentalGroup.exists_contMDiff_ofCurve_eq`:
  every path class on a real `C^n` manifold has a `C^n` representative, including loop classes.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 4, "Smooth Covering Maps", and Chapter 7,
  "Covering Groups", Proposition 4.40 and Corollary 4.43.
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

namespace TauCeti.UniversalCover

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x₀ : X)

/-- The universal cover of a charted space carries the charts of the base pulled back along the
covering projection. -/
noncomputable instance instChartedSpaceOfLocallyPathConnected :
    ChartedSpace H (UniversalCover x₀) :=
  (isCoveringMap x₀).isLocalHomeomorph.chartedSpaceComap

/-- The universal cover of a `C^n` manifold is a `C^n` manifold. -/
instance instIsManifoldOfLocallyPathConnected [IsManifold I n X] :
    IsManifold I n (UniversalCover x₀) :=
  (isCoveringMap x₀).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The covering projection of the universal cover is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph I I n (proj : UniversalCover x₀ → X) :=
  (isCoveringMap x₀).isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap

/-- The universal cover of a boundaryless manifold is boundaryless. -/
instance instBoundarylessManifold [BoundarylessManifold I X] :
    BoundarylessManifold I (UniversalCover x₀) :=
  (isLocalDiffeomorph_proj (I := I) (n := 1) x₀).boundarylessManifold one_ne_zero

/-- The covering projection of the universal cover is `C^n`. -/
theorem contMDiff_proj : ContMDiff I I n (proj : UniversalCover x₀ → X) :=
  (isCoveringMap x₀).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- The covering projection of the universal cover is differentiable for the pulled-back charts
(holomorphic for complex models). -/
theorem mdifferentiable_proj : MDifferentiable I I (proj : UniversalCover x₀ → X) :=
  (isLocalDiffeomorph_proj (I := I) (n := ∞) x₀).mdifferentiable (by simp)

/-- The differential of the projection of the universal cover is invertible at every point. -/
theorem isInvertible_mfderiv_proj {x₀ : X} (z : UniversalCover x₀) :
    (mfderiv I I (proj : UniversalCover x₀ → X) z).IsInvertible :=
  (isLocalDiffeomorph_proj (I := I) (n := ∞) x₀).isInvertible_mfderiv (by simp) z

variable {x₀} {f : N → UniversalCover x₀} {s : Set N} {z : N}

/-- A map into the universal cover is `C^n` within `s` at `z` if and only if it is continuous
within `s` at `z` and its composite with the projection is `C^n` within `s` at `z`. -/
theorem contMDiffWithinAt_iff :
    ContMDiffWithinAt I' I n f s z ↔ ContinuousWithinAt f s z ∧
      ContMDiffWithinAt I' I n (proj ∘ f) s z :=
  (isCoveringMap x₀).isLocalHomeomorph.contMDiffWithinAt_chartedSpaceComap_iff

/-- A map into the universal cover is `C^n` at `z` if and only if it is continuous at `z` and its
composite with the projection is `C^n` at `z`. -/
theorem contMDiffAt_iff :
    ContMDiffAt I' I n f z ↔ ContinuousAt f z ∧ ContMDiffAt I' I n (proj ∘ f) z :=
  (isCoveringMap x₀).isLocalHomeomorph.contMDiffAt_chartedSpaceComap_iff

/-- A map into the universal cover is `C^n` on `s` if and only if it is continuous on `s` and its
composite with the projection is `C^n` on `s`. -/
theorem contMDiffOn_iff :
    ContMDiffOn I' I n f s ↔ ContinuousOn f s ∧ ContMDiffOn I' I n (proj ∘ f) s :=
  (isCoveringMap x₀).isLocalHomeomorph.contMDiffOn_chartedSpaceComap_iff

/-- A map into the universal cover is `C^n` if and only if it is continuous and its composite with
the projection is `C^n`. -/
theorem contMDiff_iff :
    ContMDiff I' I n f ↔ Continuous f ∧ ContMDiff I' I n (proj ∘ f) :=
  (isCoveringMap x₀).isLocalHomeomorph.contMDiff_chartedSpaceComap_iff

/-- A map into the universal cover is differentiable at a point for the pulled-back charts
(holomorphic for complex models) exactly when it is continuous there and its composite with the
projection is differentiable. -/
theorem mdifferentiableAt_iff :
    MDifferentiableAt I' I f z ↔ ContinuousAt f z ∧ MDifferentiableAt I' I (proj ∘ f) z :=
  (isCoveringMap x₀).isLocalHomeomorph.mdifferentiableAt_chartedSpaceComap_iff

/-- A map into the universal cover is differentiable for the pulled-back charts (holomorphic for
complex models) exactly when it is continuous and its composite with the projection is
differentiable. -/
theorem mdifferentiable_iff :
    MDifferentiable I' I f ↔ Continuous f ∧ MDifferentiable I' I (proj ∘ f) :=
  (isCoveringMap x₀).isLocalHomeomorph.mdifferentiable_chartedSpaceComap_iff

/-- A differentiable map from a simply connected, locally path-connected charted space lifts
uniquely through the universal cover after prescribing the lift of one point (holomorphically for
complex models). -/
theorem existsUnique_mdifferentiable_lifts [SimplyConnectedSpace N]
    [LocallyPathConnectedSpace N] {f : N → X} (hf : MDifferentiable I' I f) (a₀ : N)
    (e₀ : UniversalCover x₀) (he : proj e₀ = f a₀) :
    ∃! F : N → UniversalCover x₀,
      MDifferentiable I' I F ∧ F a₀ = e₀ ∧ proj ∘ F = f :=
  (isCoveringMap x₀).existsUnique_mdifferentiable_lifts hf a₀ e₀ he

/-- Deck transformations of the universal cover are `C^n`. -/
instance instContMDiffConstSMul :
    ContMDiffConstSMul I n (FundamentalGroup X x₀) (UniversalCover x₀) where
  contMDiff_const_smul g := contMDiff_iff.mpr ⟨continuous_const_smul g, contMDiff_proj x₀⟩

end Manifold

section NormedCover

/-- The universal cover of a space charted over a real normed space carries the pulled-back charts.
The topology hypotheses are derived from the real model `𝓘(ℝ, E)`; a complex normed space is
covered by restriction of scalars. -/
noncomputable instance (priority := 1100) instChartedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (x₀ : X) :
    ChartedSpace E (UniversalCover x₀) := by
  letI : LocallyPathConnectedSpace X :=
    (𝓘(ℝ, E)).locallyPathConnectedSpace_of_chartedSpace X
  letI : TauCeti.SemilocallySimplyConnectedSpace X :=
    (𝓘(ℝ, E)).semilocallySimplyConnectedSpace X
  exact (isCoveringMap x₀).isLocalHomeomorph.chartedSpaceComap

/-- The universal cover of a `C^n` manifold modelled on `𝓘(𝕜, E)`, with `E` also a real normed
space, is a `C^n` manifold over the same model. The topology hypotheses are derived from
`𝓘(ℝ, E)`; complex analytic manifolds are the case `𝕜 = ℂ`. -/
instance (priority := 1100) instIsManifold
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {n : ℕ∞ω}
    [IsManifold 𝓘(𝕜, E) n X] (x₀ : X) :
    IsManifold 𝓘(𝕜, E) n (UniversalCover x₀) := by
  let : LocallyPathConnectedSpace X :=
    (𝓘(ℝ, E)).locallyPathConnectedSpace_of_chartedSpace X
  let : TauCeti.SemilocallySimplyConnectedSpace X :=
    (𝓘(ℝ, E)).semilocallySimplyConnectedSpace X
  exact (isCoveringMap x₀).isLocalHomeomorph.isManifold_chartedSpaceComap

end NormedCover

section SubgroupQuotient

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x₀ : X) (K : Subgroup (FundamentalGroup X x₀))

/-- A subgroup cover carries the atlas pulled back from the base along its projection. -/
noncomputable instance instChartedSpaceSubgroupQuotient : ChartedSpace H (SubgroupQuotient x₀ K) :=
  (isCoveringMap_subgroupQuotientProj x₀ K).isLocalHomeomorph.chartedSpaceComap

/-- A subgroup cover of a `C^n` manifold is a `C^n` manifold. -/
instance instIsManifoldSubgroupQuotient [IsManifold I n X] :
    IsManifold I n (SubgroupQuotient x₀ K) :=
  (isCoveringMap_subgroupQuotientProj x₀ K).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The subgroup-cover projection is a `C^n` local diffeomorphism for the lifted atlas. -/
theorem isLocalDiffeomorph_subgroupQuotientProj :
    IsLocalDiffeomorph I I n (subgroupQuotientProj x₀ K) :=
  (isCoveringMap_subgroupQuotientProj x₀ K).isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap

/-- A subgroup cover of a boundaryless manifold is boundaryless. -/
instance instBoundarylessManifoldSubgroupQuotient [BoundarylessManifold I X] :
    BoundarylessManifold I (SubgroupQuotient x₀ K) :=
  (isLocalDiffeomorph_subgroupQuotientProj (I := I) (n := 1) x₀ K).boundarylessManifold one_ne_zero

end SubgroupQuotient

section LieGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace H G]
  [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G] [LieGroup I n G]

/-- The universal cover of a Lie group, based at the identity, is a Lie group: its multiplication
and inversion are continuous and lie over the `C^n` multiplication and inversion of `G`. -/
instance instLieGroup : LieGroup I n (UniversalCover (1 : G)) :=
  (isCoveringMap (1 : G)).isLocalHomeomorph.lieGroup_chartedSpaceComap proj_mul

end LieGroup

/-! ### Lifts of curves -/

section Curve

open Function

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] {x₀ : X}

/-- **Lifts of curves to the universal cover.** A `C^n` curve `c` through `x₀` at the times `s` and
`t` has a `C^n` lift to the universal cover which is the constant path at time `s`. At time `t` the
lift is the translate of the constant path by the inverse of the loop class of `c`
(`TauCeti.FundamentalGroup.ofCurve`). -/
theorem exists_contMDiff_lift_ofCurve {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ, ℝ) I n c) {s t : ℝ}
    (hs : c s = x₀) (ht : c t = x₀) :
    ∃ C : ℝ → UniversalCover x₀, ContMDiff 𝓘(ℝ, ℝ) I n C ∧ proj ∘ C = c ∧
      C s = basepointLift x₀ ∧
      C t = (FundamentalGroup.ofCurve hc.continuous hs ht)⁻¹ •
        (basepointLift x₀ : UniversalCover x₀) := by
  obtain ⟨C, ⟨hCs, hC⟩, -⟩ := (isCoveringMap x₀).existsUnique_continuousMap_lifts
    ⟨c, hc.continuous⟩ s (basepointLift x₀) ((proj_basepointLift x₀).trans hs.symm)
  refine ⟨C, contMDiff_iff.2 ⟨C.continuous, hC.symm ▸ hc⟩, hC, hCs, ?_⟩
  -- The affine reparametrization of `C` lifts that of `c`, so its end is the monodromy.
  let Γ : C(unitInterval, UniversalCover x₀) := ⟨fun τ ↦ C (s + τ * (t - s)), by fun_prop⟩
  have hΓ (γ : Path x₀ x₀) (hγ : ∀ τ : unitInterval, γ τ = c (s + τ * (t - s))) :
      ((isCoveringMap x₀).monodromy (.mk γ) (basepointLift x₀) : UniversalCover x₀) = Γ 1 :=
    (isCoveringMap x₀).monodromy_eq_apply_one
      (funext fun τ ↦ (congrFun hC _).trans (hγ τ).symm) (by simp [Γ, hCs])
  rw [← monodromy_basepointLift, FundamentalGroup.ofCurve_eq_fromPath]
  exact (show C t = Γ 1 by simp [Γ]).trans (hΓ _ fun _ ↦ rfl).symm

end Curve

/-! ### Equivariant functions -/

section Equivariant

open Set Function

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [PathConnectedSpace M] [T2Space M] [SigmaCompactSpace M] {x₀ : M}

/-- **Smooth equivariant maps into an affine representation.** Let the fundamental group of a
path-connected σ-compact manifold act on a normed space `F` by affine maps, through a homomorphism
`φ`. There is a smooth map `f` from the universal cover to `F` with `f (g • p) = φ g (f p)` for
every deck transformation `g`. -/
theorem exists_contMDiff_smul_eq_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : FundamentalGroup M x₀ →* (F →ᵃ[ℝ] F)) :
    ∃ f : UniversalCover x₀ → F, ContMDiff I 𝓘(ℝ, F) ∞ f ∧
      ∀ (g : FundamentalGroup M x₀) (p : UniversalCover x₀), f (g • p) = φ g (f p) := by
  -- Local sections `σ z` of the projection: local inverses at points `p₀ z` over each `z`.
  choose p₀ hp₀ using proj_surjective (x₀ := x₀)
  have hproj := (isCoveringMap x₀).isLocalHomeomorph
  set σ : M → OpenPartialHomeomorph M (UniversalCover x₀) := fun z ↦ hproj.localInverseAt (p₀ z)
  set U : M → Set M := fun z ↦ (σ z).source
  have hUo (z : M) : IsOpen (U z) := (σ z).open_source
  have hzU (z : M) : z ∈ U z := by
    simpa only [hp₀] using hproj.apply_self_mem_localInverseAt_source (x := p₀ z)
  have hσp (z y : M) (hy : y ∈ U z) : (σ z y).proj = y := hproj.apply_localInverseAt_of_mem hy
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo
    fun z _ ↦ mem_iUnion.mpr ⟨z, hzU z⟩
  -- Over `U z`, the map sending `g • σ z y` to `φ g 0` is equivariant and locally constant.
  set c : M → UniversalCover x₀ → F := fun z p ↦
    (fiberShift (MonoidHom.toAdditive φ) p (σ z p.proj)).toMul 0
  have hc (g : FundamentalGroup M x₀) {z : M} {p : UniversalCover x₀} (hp : p.proj ∈ U z) :
      c z (g • p) = φ g (c z p) := by
    simp only [c, proj_smul, fiberShift_smul_left _ g (hσp z _ hp).symm]
    -- The operation of `Additive (F →ᵃ[ℝ] F)` is the composition of affine maps.
    rfl
  have hmem {z : M} {y : M} (hy : ρ z y ≠ 0) : y ∈ U z := hρ z (subset_tsupport _ hy)
  refine ⟨fun p ↦ ∑ᶠ z, ρ z p.proj • c z p, contMDiff_finsum (fun z p ↦ ?_) ?_, fun g p ↦ ?_⟩
  · by_cases hp : p.proj ∈ U z
    · have hσ : ContinuousAt (fun p : UniversalCover x₀ ↦ σ z p.proj) p :=
        ((σ z).continuousOn.continuousAt ((hUo z).mem_nhds hp)).comp
          (continuous_proj x₀).continuousAt
      have hloc := eventually_fiberShift_eq (MonoidHom.toAdditive φ) continuousAt_id hσ
        (((hUo z).preimage (continuous_proj x₀)).eventually_mem hp |>.mono
          fun p' hp' ↦ (hσp z _ hp').symm)
      refine (((ρ z).contMDiff.comp (contMDiff_proj (I := I) x₀)).contMDiffAt.smul
        (contMDiffAt_const (c := c z p))).congr_of_eventuallyEq ?_
      filter_upwards [hloc] with p' hp'
      exact congrArg (fun a : Additive (F →ᵃ[ℝ] F) ↦ ρ z p'.proj • a.toMul 0) hp'
    · -- Off `U z` the partition function vanishes near `p`.
      have hzero := (continuous_proj x₀).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hp (hρ z h))
      refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with p' hp'
      simp [hp']
  · exact (ρ.locallyFinite.preimage_continuous (continuous_proj x₀)).subset
      fun z ↦ support_smul_subset_left _ _
  · -- The affine map `φ g` commutes with the affine combination, as the `ρ z` sum to one.
    have hsum (f : M → F) : ∑ᶠ z, ρ z p.proj • f z = ∑ z ∈ ρ.finsupport p.proj, ρ z p.proj • f z :=
      (ρ.sum_finsupport_smul_eq_finsum p.proj fun z _ ↦ f z).symm
    simp only [proj_smul, hsum,
      (φ g).map_sum_smul_of_sum_eq_one _ _ (ρ.sum_finsupport p.proj (mem_univ _))]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [hc g (hmem ((ρ.mem_finsupport p.proj).1 hz))]

/-- **Equivariant functions on the universal cover.** For every homomorphism `P` from the
fundamental group of a path-connected σ-compact manifold to `ℝ`, there is a smooth function `F` on
the universal cover with `F (g • p) = F p + P g` for every deck transformation `g`. -/
theorem exists_contMDiff_smul_eq_add (P : Additive (FundamentalGroup M x₀) →+ ℝ) :
    ∃ F : UniversalCover x₀ → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      ∀ (g : FundamentalGroup M x₀) (p : UniversalCover x₀),
        F (g • p) = F p + P (Additive.ofMul g) := by
  obtain ⟨F, hF, hFg⟩ := exists_contMDiff_smul_eq_apply (I := I) (x₀ := x₀)
    { toFun g := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (P (Additive.ofMul g))
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [add_comm, add_left_comm] }
  exact ⟨F, hF, fun g p ↦ by simpa using hFg g p⟩

end Equivariant

end TauCeti.UniversalCover

/-! ### Representatives of path and loop classes -/

section Representatives

open TauCeti TauCeti.UniversalCover

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] {x y : M}

/-- Every path in a real `C^n` manifold, possibly with corners, is homotopic relative to its
endpoints to a path whose extension to `ℝ`, constant before `0` and after `1`, is `C^n`.

Join the constant path to the given path class by a `C^n` curve in the universal cover, then
project to the base. -/
theorem Path.exists_homotopic_contMDiff_extend (n : ℕ∞) [IsManifold J n M] (γ : Path x y) :
    ∃ γ' : Path x y, γ.Homotopic γ' ∧ ContMDiff 𝓘(ℝ, ℝ) J n γ'.extend := by
  have := J.locallyPathConnectedSpace_of_chartedSpace M
  have := J.semilocallySimplyConnectedSpace M
  obtain ⟨C, hC, h₀, h₁⟩ := exists_contMDiff_curve (I := J) (n := n)
    (ofBasedPath x (BasedPath.refl x)) (UniversalCover.mk y (.mk γ))
  let c : ℝ → M := proj ∘ C
  have hc : ContMDiff 𝓘(ℝ, ℝ) J n c := (contMDiff_proj x).comp hC
  have hc₀ (t : ℝ) (ht : t ≤ 0) : c t = x := by simp [c, h₀ t ht]
  have hc₁ (t : ℝ) (ht : 1 ≤ t) : c t = y := by simp [c, h₁ t ht]
  let γ' := Path.ofLine hc.continuous.continuousOn (hc₀ 0 le_rfl) (hc₁ 1 le_rfl)
  refine ⟨γ', ?_, ?_⟩
  · -- The endpoint of the lift recovers the original path class.
    have h := apply_one_eq_ofBasedPath (g := fun t ↦ C t)
      (hC.continuous.comp continuous_subtypeVal) (BasedPath.ofPath γ')
      (fun _ ↦ by simp only [BasedPath.ofPath_apply, γ', Path.ofLine_apply, c, Function.comp_apply])
      (by rw [Set.Icc.coe_zero]; exact h₀ 0 le_rfl)
    rw [Set.Icc.coe_one, ofBasedPath_ofPath, h₁ 1 le_rfl] at h
    exact Path.Homotopic.Quotient.exact (eq_of_heq (UniversalCover.mk.inj h).2)
  · -- By definition, `Path.extend` applies `Set.IccExtend` to the restriction of `c`.
    have hext : γ'.extend = c :=
      Set.IccExtend_eq_self zero_le_one c
        (fun t ht ↦ (hc₀ t ht.le).trans (hc₀ 0 le_rfl).symm)
        (fun t ht ↦ (hc₁ t ht.le).trans (hc₁ 1 le_rfl).symm)
    rwa [hext]

variable (J) in
/-- Every element of the fundamental group of a real `C^n` manifold, possibly with corners, is the
class of the restriction to `[0, 1]` of a `C^n` curve. -/
theorem FundamentalGroup.exists_contMDiff_ofCurve_eq (n : ℕ∞) [IsManifold J n M]
    (c : FundamentalGroup M x) :
    ∃ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J n γ) (h₀ : γ 0 = x) (h₁ : γ 1 = x),
      FundamentalGroup.ofCurve hγ.continuous h₀ h₁ = c := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.toPath
  obtain ⟨p', h, hp'⟩ := p.exists_homotopic_contMDiff_extend (J := J) n
  refine ⟨p'.extend, hp', p'.extend_zero, p'.extend_one, ?_⟩
  rw [FundamentalGroup.ofCurve_eq_fromPath]
  refine congrArg FundamentalGroup.fromPath (Eq.trans ?_ hp)
  rw [Path.Homotopic.Quotient.eq.2 h]
  congr 1
  simpa only [sub_zero, mul_one, zero_add] using Path.ofLine_extend p'

end Representatives

section UniversalCoverExistence

open Topology

universe u

variable [NormedSpace ℝ E] (I) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **The universal covering manifold.** Let `M` be a connected, Hausdorff, second-countable
`C^n` manifold and `x₀ ∈ M`. There is a simply connected, Hausdorff, second-countable `C^n`
manifold `Y` over the same model and a surjective covering map `p : Y → M` which is a `C^n` local
diffeomorphism, whose fibre over `x₀` is in bijection with the homotopy classes of loops at `x₀`,
and such that if `Y` is compact then the fundamental group of `M` is finite. The based-path
universal cover `TauCeti.UniversalCover x₀`, with the atlas pulled back along its projection, is
such a manifold. -/
theorem TauCeti.Manifold.exists_universalCover {n : WithTop ℕ∞} [IsManifold I n M] [T2Space M]
    [SecondCountableTopology M] [PreconnectedSpace M] (x₀ : M) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace H Y) (p : Y → M),
      IsManifold I n Y ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        IsLocalDiffeomorph I I n p ∧ T2Space Y ∧ SecondCountableTopology Y ∧
          SimplyConnectedSpace Y ∧ Nonempty (p ⁻¹' {x₀} ≃ FundamentalGroup M x₀) ∧
            (CompactSpace Y → Finite (FundamentalGroup M x₀)) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := I.semilocallySimplyConnectedSpace M
  exact ⟨TauCeti.UniversalCover x₀, inferInstance, inferInstance, TauCeti.UniversalCover.proj,
    inferInstance, TauCeti.UniversalCover.isCoveringMap x₀,
    TauCeti.UniversalCover.proj_surjective_of_preconnectedSpace x₀,
    TauCeti.UniversalCover.isLocalDiffeomorph_proj x₀, inferInstance, inferInstance,
    inferInstance, ⟨TauCeti.UniversalCover.fiberEquivFundamentalGroup x₀⟩,
    fun _ ↦ TauCeti.UniversalCover.finite_fundamentalGroup_of_compactSpace x₀⟩

end UniversalCoverExistence
