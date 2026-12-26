/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Algebra.Subgroup
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Covering.Quotient
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Module.ZLattice.Ker
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.Topology.Algebra.Module.DiscretePreimage

/-!
# Smooth quotients by discrete subgroups and submodules

## Discrete subgroups of Lie groups

For a discrete subgroup `N` of a Lie group `G`, the coset space `G ⧸ N` is a manifold
with the same model as `G`, and the projection is a local diffeomorphism
(`Subgroup.isLocalDiffeomorph_quotientMk`). Neither normality nor local compactness is needed.
If `N` is normal, the quotient is a Lie group, and smooth homomorphisms trivial on `N`
descend smoothly (`Subgroup.contMDiff_quotientGroup_lift`). These results apply to discrete
normal subgroups, including finite central kernels of representations.

The covering input is Mathlib's `Subgroup.isQuotientCoveringMap`. The charts and local
diffeomorphism use `IsLocalHomeomorph.isManifold_of_rightInverse` and
`IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse`, with the transition condition
`MulAction.contMDiffTransitions_quotientMk` for the action of `N.op` on `G` by right
multiplication, whose orbit space is `G ⧸ N`. The Lie group structure
and smooth descent criterion use `IsLocalDiffeomorph.lieGroup` and
`IsLocalDiffeomorph.contMDiff_comp_iff`, respectively.

## Discrete subgroups of normed spaces

For a discrete subgroup `N` of a normed space `E`, the projection `E → E ⧸ N` read in any chart of
the quotient is locally a translation by an element of `N`
(`AddSubgroup.exists_eventuallyEq_sub_of_mem_atlas`), so its differential is the identity of `E`
(`AddSubgroup.hasMFDerivAt_quotientMk`). The same holds for the orbit projection by a discrete
submodule below. Both follow from two general facts: a map `f : E → Q` whose fibres are the cosets
of an additive subgroup is locally a translation in every partial homeomorphism `Q → E` whose
inverse is `f` on its target (`TauCeti.exists_eventuallyEq_sub_of_symm_eq`), and a map that is
locally a translation in charts has differential the identity
(`TauCeti.hasMFDerivAt_of_eventuallyEq_sub`).

An additive equivalence `e : E ≃+ E'`, `C^n` in both directions, carrying a discrete subgroup `N`
onto a discrete subgroup `N'` induces a `C^n` diffeomorphism `E ⧸ N → E' ⧸ N'`
(`AddSubgroup.quotientDiffeomorph`), whose underlying equivalence is Mathlib's
`QuotientAddGroup.congr`: both directions are smooth because their composites with the quotient
projections are. For discrete subgroups `Λ'` and `Λ` of `ℂ` and `a ≠ 0` with `a Λ' = Λ`,
multiplication by `a` thus induces a diffeomorphism `ℂ ⧸ Λ' → ℂ ⧸ Λ` (`TauCeti.torusDilation`).
Together with the translations, these dilations are the changes of uniformization of a complex
torus.

## Discrete submodules of normed spaces

Let `L` be a discrete submodule of a locally compact normed space `E` over a nontrivially normed
field `𝕜`. The translation action of `L` on `E` is free and properly discontinuous
(`Submodule.properlyDiscontinuousVAdd_of_discreteTopology`) and acts by `C^n` maps
(`SetLike.contMDiffConstVAdd`), so its standard orbit space `AddAction.orbitRel.Quotient L E` is a
`C^n` manifold (`AddAction.instIsManifoldQuotient`) and the orbit projection
`E → AddAction.orbitRel.Quotient L E` is a `C^n` local diffeomorphism
(`TauCeti.isLocalDiffeomorph_addQuotientMk`). This file proves that the quotient, with the
additive group structure of `E ⧸ L` (`Submodule.orbitRelQuotientAddEquiv`), is a `C^n` additive
Lie group. Addition and negation are smooth because near each point of the quotient they are read
through smooth local sections of the orbit projection, namely its local inverses
(`IsLocalDiffeomorph.lieAddGroup`).

For a discrete subgroup `L : Submodule ℤ E` of a finite-dimensional complex vector space `E` and
`n = ω`, this makes `E / L` a complex Lie group. When `L` is moreover a full lattice,
`IsZLattice ℝ L`, the quotient is the complex torus `E / L`; it is compact
(`Submodule.instCompactSpaceOrbitRelQuotient`), Hausdorff
(`t2Space_of_properlyDiscontinuousVAdd_of_t2Space`), connected (`Quotient.instConnectedSpace`)
and second countable (`Submodule.instSecondCountableTopologyOrbitRelQuotient`).

A `C^n` semilinear map `f : E → E'` carrying `L` into a discrete submodule `L'` of `E'` induces the
additive map `Submodule.orbitRelQuotientMap` of quotients, and this map is `C^n`, because its
composite with the orbit projection of `E` is the composite of `f` with the orbit projection of
`E'`. For complex tori this is the holomorphic homomorphism `E / L → E' / L'` induced by a complex
linear map `f` with `f(L) ⊆ L'`: take `n = ω` and the restriction of scalars of `f` to `ℤ`, which
is smooth since a linear map out of a finite-dimensional space is continuous. Likewise a
continuous linear equivalence carrying `L` onto `L'` induces a biholomorphic isomorphism of complex
tori.

For discrete submodules `L` of `E` and `L'` of `E'`, the quotient of `E × E'` by the product
`L.prod L'` is `C^n` diffeomorphic to the product of the quotients of `E` by `L` and of `E'` by
`L'`, by the additive equivalence `Submodule.orbitRelQuotientProdAddEquiv`. For full lattices this
identifies the complex torus of the product lattice, a full lattice by
`Submodule.instIsZLatticeProd`, with the product of the two complex tori.

Immersions descend in the same way: a map of quotients induced by a `C^n` immersion of the
ambient spaces is a `C^n` immersion, because the orbit projections are local diffeomorphisms. For
a subspace `V` of `E` with a closed complement, the inclusion of `V` is an immersion, so the map
`V / (L ∩ V) → E / L` it induces is an immersion. When moreover `V / (L ∩ V)` is compact, for
instance when `L ∩ V` is a full lattice in `V`, this map is a `C^n` embedding. For a complex
linear map `f : E → E'` carrying a full lattice `L` into a discrete subgroup `L'`, this embeds the
complex torus `ker f / (L ∩ ker f)` holomorphically into `E / L`, with image the identity
component of the kernel `f⁻¹(L') / L` of the induced homomorphism of complex Lie groups
(`Submodule.range_orbitRelQuotientMap_ker_subtype`).

That identity component is an open subgroup of the kernel, so the kernel is a union of
translates of the torus `ker f / (L ∩ ker f)`. Translating the charts of this torus makes the
kernel a `C^n` Lie group modelled on `ker f`
(`AddSubgroup.lieAddGroup_chartedSpaceOfIsOpenEmbedding`) whose inclusion into `E / L` is a `C^n`
embedding. For complex `f` the kernel is thus a closed
complex Lie subgroup of `E / L`, and the torus `ker f / (L ∩ ker f)` is biholomorphic onto its
identity component.

## Main results

### Discrete subgroups

Each of the following results also has an additive counterpart in the `AddSubgroup` namespace.

* `Subgroup.isLocalDiffeomorph_quotientMk`: the coset projection by a discrete subgroup is a
  local diffeomorphism.
* `Subgroup.isLocalDiffeomorph_quotientMapOfLE`: so is the projection `G ⧸ N → G ⧸ N'` for
  discrete subgroups `N ≤ N'`, such as a finite covering map of complex tori.
* `Subgroup.instLieGroupDiscreteQuotient`: the quotient by a discrete normal subgroup is a
  Lie group.
* `Subgroup.contMDiff_quotient_iff`: smoothness on the coset space is equivalent to smoothness
  after composition with the projection.
* `Subgroup.mdifferentiable_quotient_iff`: likewise for differentiability.
* `Subgroup.contMDiff_quotientGroup_lift`: a smooth homomorphism killing a discrete normal
  subgroup descends smoothly to the quotient group.

### Discrete subgroups of normed spaces

* `TauCeti.exists_eventuallyEq_sub_of_symm_eq`, `TauCeti.hasMFDerivAt_of_eventuallyEq_sub`: a map
  whose fibres are the cosets of an additive subgroup is locally a translation in charts inverse to
  it, and then its differential is the identity.
* `AddSubgroup.exists_eventuallyEq_sub_of_mem_atlas`: the projection `E → E ⧸ N` read in a
  quotient chart is locally a translation by an element of `N`.
* `AddSubgroup.hasMFDerivAt_quotientMk`, `AddSubgroup.mfderiv_quotientMk`: the differential of
  the projection is the identity in quotient coordinates.
* `AddSubgroup.quotientDiffeomorph`: an additive equivalence of normed spaces, `C^n` in both
  directions, carrying `N` onto `N'` induces a `C^n` diffeomorphism `E ⧸ N → E' ⧸ N'`.
* `TauCeti.torusDilation`: for `a ≠ 0` with `a Λ' = Λ`, multiplication by `a` induces a
  diffeomorphism of tori `ℂ ⧸ Λ' → ℂ ⧸ Λ`; `TauCeti.torusDilationLatticeEquiv` is the induced
  isomorphism of lattices `Λ' ≃+ Λ`.
* `TauCeti.mfderiv_add_torusDilation_apply`: the differential of the affine map `x ↦ b + a x` of
  tori is multiplication by `a`.

### Discrete submodules

* `Submodule.instLieAddGroupOrbitRelQuotient`: the quotient of a locally compact normed space by a
  discrete submodule is a `C^n` additive Lie group; for `𝕜 = ℂ` and `n = ω` it is a complex Lie
  group.
* `Submodule.exists_eventuallyEq_sub_of_mem_atlas_orbitRelQuotient`: the orbit projection
  read in a quotient chart is locally a translation by a submodule element.
* `Submodule.hasMFDerivAt_orbitRelQuotient_mk`, `Submodule.mfderiv_orbitRelQuotient_mk`: the
  differential of the orbit projection is the identity in quotient coordinates.
* `Submodule.mfderiv_orbitRelQuotient_mk_eq`: the derivative of the orbit projection is the same
  at every representative of a class.
* `Submodule.contMDiff_orbitRelQuotient_of_comp_mk`: a map of quotients by discrete submodules
  induced by a `C^n` map of the ambient spaces is `C^n`.
* `Submodule.contMDiff_orbitRelQuotientMap`: a `C^n` semilinear map carrying `L` into `L'` induces
  a `C^n` map of quotients.
* `Submodule.isImmersion_orbitRelQuotient_of_comp_mk`: a map of quotients by discrete submodules
  induced by a `C^n` immersion of the ambient spaces is a `C^n` immersion.
* `Submodule.orbitRelQuotientDiffeomorph`: a semilinear equivalence carrying `L` onto `L'` which is
  `C^n` in both directions induces a `C^n` diffeomorphism of quotients, which is additive.
* `Submodule.orbitRelQuotientDiffeomorphQuotient`: the orbit space of translation by `L` is `C^n`
  diffeomorphic to the coset space `E ⧸ L.toAddSubgroup`, by an additive equivalence.
* `Submodule.orbitRelQuotientProdDiffeomorph`: the quotient of `E × E'` by `L.prod L'` is `C^n`
  diffeomorphic to the product of the quotients by `L` and by `L'`, by an additive equivalence.
* `Submodule.isImmersion_orbitRelQuotientMap_subtype`: for a subspace `V` with a closed
  complement, the map `V / (L ∩ V) → E / L` induced by the inclusion is a `C^n` immersion.
* `Submodule.isSmoothEmbedding_orbitRelQuotientMap_subtype`: if moreover `V / (L ∩ V)` is
  compact, this map is a `C^n` embedding.
* `Submodule.isSmoothEmbedding_orbitRelQuotientMap_ker_subtype`: for a real or complex linear map
  `f` carrying a full lattice `L` into a discrete subgroup, the torus `ker f / (L ∩ ker f)` embeds
  into `E / L`; for complex `f` the embedding is holomorphic.
* `Submodule.instLieAddGroupKerOrbitRelQuotientMap`: the kernel `f⁻¹(L') / L` of the induced map
  `E / L → E' / L'` is a `C^n` additive Lie group modelled on `ker f`; for complex `f` it is a
  complex Lie group.
* `Submodule.isSmoothEmbedding_subtypeVal_ker_orbitRelQuotientMap`: the inclusion of that kernel
  into `E / L` is a `C^n` embedding.
* `Submodule.isOpenEmbedding_orbitRelQuotientToKerOrbitRelQuotientMap`,
  `Submodule.isLocalDiffeomorph_orbitRelQuotientToKerOrbitRelQuotientMap`: the torus
  `ker f / (L ∩ ker f)` is an open subgroup of the kernel, included by a `C^n` local
  diffeomorphism.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 21.
* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Sections 1.1
  and 1.2.
-/

public section

open scoped Manifold ContDiff

noncomputable section

open Topology

namespace Subgroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace H G]
  (N : Subgroup G) [DiscreteTopology N]

/-- The charts on the native coset space are pushed forward from the Lie group along the
covering projection. -/
@[to_additive /-- The charts on the native additive coset space are pushed forward from the
additive Lie group along the covering projection. -/]
instance instChartedSpaceDiscreteQuotient : ChartedSpace H (G ⧸ N) :=
  N.isLocalHomeomorph_quotientMk.chartedSpace QuotientGroup.mk_surjective

variable [LieGroup I n G]

/-- A discrete subgroup's native coset space is a manifold, with the same model as the group. -/
@[to_additive /-- A discrete additive subgroup's native coset space is a manifold, with the same
model as the additive group. -/]
instance instIsManifoldDiscreteQuotient : IsManifold I n (G ⧸ N) :=
  (isLocalHomeomorph_quotientMk N).isManifold_of_rightInverse
    QuotientGroup.mk_surjective.hasRightInverse.choose_spec
      (MulAction.contMDiffTransitions_quotientMk (G := N.op) (M := G))

/-- The native coset projection is a local diffeomorphism for the pushed-forward charts. -/
@[to_additive /-- The native additive coset projection is a local diffeomorphism for the
pushed-forward charts. -/]
theorem isLocalDiffeomorph_quotientMk :
    IsLocalDiffeomorph I I n (QuotientGroup.mk (s := N)) :=
  (isLocalHomeomorph_quotientMk N).isLocalDiffeomorph_chartedSpaceOfRightInverse (I := I) (n := n)
    QuotientGroup.mk_surjective.hasRightInverse.choose_spec
      (MulAction.contMDiffTransitions_quotientMk (G := N.op) (M := G))

/-- **The projection between quotients by nested discrete subgroups is a local diffeomorphism.**
For discrete subgroups `N ≤ N'`, the projection `G ⧸ N → G ⧸ N'` is a `C^n` local diffeomorphism:
its composite with the projection of `G` onto `G ⧸ N` is the projection onto `G ⧸ N'`. -/
@[to_additive /-- **The projection between quotients by nested discrete additive subgroups is a
local diffeomorphism.** For discrete additive subgroups `N ≤ N'`, the projection `G ⧸ N → G ⧸ N'`
is a `C^n` local diffeomorphism. For a full lattice `Λ` of `ℂ` and a sublattice `Λ'` of `Λ` this is
the finite covering map `ℂ ⧸ Λ' → ℂ ⧸ Λ` of complex tori. -/]
theorem isLocalDiffeomorph_quotientMapOfLE {N' : Subgroup G} [DiscreteTopology N'] (h : N ≤ N') :
    IsLocalDiffeomorph I I n (quotientMapOfLE h) := by
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
  have hcomp : quotientMapOfLE h ∘ QuotientGroup.mk (s := N) = QuotientGroup.mk :=
    funext (quotientMapOfLE_apply_mk h)
  have hfe : IsLocalDiffeomorphAt I I n (quotientMapOfLE h ∘ QuotientGroup.mk (s := N)) z := by
    rw [hcomp]
    exact isLocalDiffeomorph_quotientMk N' z
  exact hfe.of_comp_right (isLocalDiffeomorph_quotientMk N z)

/-- Quotients by discrete normal subgroups are Lie groups for their native group structure
and the covering charts. -/
@[to_additive /-- Quotients by discrete normal additive subgroups are additive Lie groups for
their native additive group structure and the covering charts. -/]
instance instLieGroupDiscreteQuotient [N.Normal] : LieGroup I n (G ⧸ N) :=
  (isLocalDiffeomorph_quotientMk (I := I) (n := n) N).lieGroup
    (QuotientGroup.mk' N) QuotientGroup.mk_surjective

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map out of the native coset space is smooth if and only if it is smooth on the covering
group, for any differentiability order `m ≤ n`, where `n` is the regularity of the group. -/
@[to_additive /-- A map out of the native additive coset space is smooth if and only if it is
smooth on the covering additive group, for any differentiability order `m ≤ n`, where `n` is the
regularity of the additive group. -/]
theorem contMDiff_quotient_iff {m : ℕ∞ω} (hm : m ≤ n) (f : G ⧸ N → M) :
    ContMDiff I I' m f ↔ ContMDiff I I' m (f ∘ QuotientGroup.mk (s := N)) :=
  ((isLocalDiffeomorph_quotientMk (I := I) (n := n) N).contMDiff_comp_iff
    QuotientGroup.mk_surjective hm).symm

/-- A map out of the native coset space is differentiable if and only if it is differentiable on
the covering group, when the group is at least `C¹`. -/
@[to_additive /-- A map out of the native additive coset space is differentiable if and only if it
is differentiable on the covering additive group, when the additive group is at least `C¹`. -/]
theorem mdifferentiable_quotient_iff (hn : n ≠ 0) (f : G ⧸ N → M) :
    MDifferentiable I I' f ↔ MDifferentiable I I' (f ∘ QuotientGroup.mk (s := N)) := by
  refine ⟨fun h z ↦ ((isLocalDiffeomorph_quotientMk (I := I) N z).mdifferentiableAt_comp_iff
    hn).2 (h z), fun h x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x
  exact ((isLocalDiffeomorph_quotientMk (I := I) N z).mdifferentiableAt_comp_iff hn).1 (h z)

/-- A smooth homomorphism killing a discrete normal subgroup descends smoothly to the native
quotient group. The target need only be a charted monoid, such as an endomorphism monoid;
its operations need not be smooth. -/
@[to_additive /-- A smooth additive homomorphism killing a discrete normal additive subgroup
descends smoothly to the native quotient additive group. The target need only be a charted
additive monoid; its operations need not be smooth. -/]
theorem contMDiff_quotientGroup_lift [N.Normal] [Monoid M] (f : G →* M) (hN : N ≤ f.ker)
    {m : ℕ∞ω} (hm : m ≤ n) (hf : ContMDiff I I' m f) :
    ContMDiff I I' m (QuotientGroup.lift N f hN) := by
  apply (N.contMDiff_quotient_iff (I := I) hm _).mpr
  simpa only [Function.comp_def, QuotientGroup.lift_mk] using hf

end Subgroup

/-! ### Projections that are locally translations in charts -/

namespace TauCeti

open Filter

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {Q : Type*} [TopologicalSpace Q]

/-- Let `f : E → Q` identify two points of `E` exactly when their difference lies in an additive
subgroup `N`. If a partial homeomorphism `c : Q → E` has inverse `f` on its target, then near each
point `x` with `f x` in its source, `c ∘ f` is a translation by an element of `N`. -/
theorem exists_eventuallyEq_sub_of_symm_eq {f : E → Q} {N : AddSubgroup E}
    (hf : ∀ y y', f y = f y' ↔ y - y' ∈ N) {c : OpenPartialHomeomorph Q E}
    (hc : ∀ y ∈ c.target, c.symm y = f y) {x : E} (hx : f x ∈ c.source) :
    ∃ l ∈ N, c ∘ f =ᶠ[𝓝 x] fun y ↦ y - l := by
  have hmem : c (f x) ∈ c.target := c.map_source hx
  have hrep : f (c (f x)) = f x := by rw [← hc _ hmem, c.left_inv hx]
  set l := x - c (f x)
  have hl : l ∈ N := (hf _ _).1 hrep.symm
  have htend : Tendsto (fun y : E ↦ y - l) (𝓝 x) (𝓝 (c (f x))) := by
    have h : Tendsto (fun y : E ↦ y - l) (𝓝 x) (𝓝 (x - l)) :=
      (continuous_id.sub continuous_const).tendsto x
    simpa only [l, sub_sub_cancel] using h
  refine ⟨l, hl, ?_⟩
  filter_upwards [htend (c.open_target.mem_nhds hmem)] with y hy
  have hy' : f (y - l) = f y := by
    rw [hf, sub_sub_cancel_left]
    exact neg_mem hl
  rw [Function.comp_apply, ← hy', ← hc _ hy]
  exact c.right_inv hy

/-- **A map that is locally a translation in charts has differential the identity.** If a map
`f : E → Q` to a manifold modelled on `E`, continuous at `x`, read in the chart at `f x` is near `x`
a translation, then its differential at `x` is the identity of `E`. -/
theorem hasMFDerivAt_of_eventuallyEq_sub [ChartedSpace E Q] {f : E → Q} {x : E}
    (hf : ContinuousAt f x) {l : E} (hl : chartAt E (f x) ∘ f =ᶠ[𝓝 x] fun y ↦ y - l) :
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E) f x (ContinuousLinearMap.id 𝕜 E) := by
  refine ⟨hf, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    Set.range_id, hasFDerivWithinAt_univ, extChartAt_coe, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_id, id_eq]
  exact ((hasFDerivAt_id x).sub_const l).congr_of_eventuallyEq hl

end TauCeti

/-! ### Quotients of a normed space by a discrete subgroup -/

namespace AddSubgroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (N : AddSubgroup E) [DiscreteTopology N]

/-- In a chart of the quotient of a normed space by a discrete subgroup `N`, the projection is
locally a translation by an element of `N`. -/
theorem exists_eventuallyEq_sub_of_mem_atlas {c : OpenPartialHomeomorph (E ⧸ N) E}
    (hc : c ∈ atlas E (E ⧸ N)) {x : E} (hx : (x : E ⧸ N) ∈ c.source) :
    ∃ l ∈ N, c ∘ QuotientAddGroup.mk =ᶠ[𝓝 x] fun y ↦ y - l := by
  have hf := N.isLocalHomeomorph_quotientMk
  rw [hf.atlas_chartedSpaceOfRightInverse
    QuotientAddGroup.mk_surjective.hasRightInverse.choose_spec] at hc
  obtain ⟨p, rfl⟩ := hc
  -- the chart is a local inverse of the projection followed by the identity chart of `E`
  simp only [chartAt_self_eq, OpenPartialHomeomorph.trans_refl] at hx ⊢
  refine TauCeti.exists_eventuallyEq_sub_of_symm_eq (fun _ _ ↦ QuotientAddGroup.eq_iff_sub_mem)
    (fun y _ ↦ ?_) hx
  rw [hf.localInverseAt_symm]

/-- **The differential of the projection onto a quotient of a normed space is the identity.** For
a discrete subgroup `N` of a normed space `E`, read in the charts of `E ⧸ N`, the projection is
locally a translation by an element of `N`, so its differential is the identity of `E`. -/
theorem hasMFDerivAt_quotientMk (x : E) :
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E) (QuotientAddGroup.mk : E → E ⧸ N) x
      (ContinuousLinearMap.id 𝕜 E) := by
  obtain ⟨l, -, hc⟩ :=
    N.exists_eventuallyEq_sub_of_mem_atlas (chart_mem_atlas E (x : E ⧸ N)) (mem_chart_source _ _)
  exact TauCeti.hasMFDerivAt_of_eventuallyEq_sub continuous_quotient_mk'.continuousAt hc

/-- The manifold derivative of the projection onto a quotient of a normed space by a discrete
subgroup is the identity. -/
@[simp]
theorem mfderiv_quotientMk (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (QuotientAddGroup.mk : E → E ⧸ N) x = ContinuousLinearMap.id 𝕜 E :=
  (N.hasMFDerivAt_quotientMk x).mfderiv

/-- The differential of the projection onto a quotient of a normed space by a discrete subgroup
fixes every tangent vector, the tangent spaces of `E` and of `E ⧸ N` both being `E` by definition.
In particular the projection relates the lift `z ↦ V (π z)` of a vector field `V` on `E ⧸ N` to
`V`. -/
theorem mfderiv_quotientMk_apply (x v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (QuotientAddGroup.mk : E → E ⧸ N) x v = v := by
  rw [N.mfderiv_quotientMk]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (N' : AddSubgroup E')
  [DiscreteTopology N'] {n : ℕ∞ω}

/-- **An additive equivalence carrying one discrete subgroup onto another induces a diffeomorphism
of the quotients.** If `e : E ≃+ E'` is `C^n` in both directions and carries `N` onto `N'`, the
additive equivalence `QuotientAddGroup.congr` of `E ⧸ N` with `E' ⧸ N'` induced by `e` is a `C^n`
diffeomorphism. For `E = E' = ℂ` and multiplication by `a ≠ 0` this is the dilation of tori
`TauCeti.torusDilation`. -/
def quotientDiffeomorph (e : E ≃+ E') (he : N.map (e : E →+ E') = N') (hf : ContDiff 𝕜 n e)
    (hg : ContDiff 𝕜 n e.symm) :
    Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') (E ⧸ N) (E' ⧸ N') n where
  toEquiv := (QuotientAddGroup.congr N N' e he).toEquiv
  -- On representatives, `QuotientAddGroup.congr` sends the class of `x` to the class of `e x`,
  -- and its inverse is `QuotientAddGroup.congr` for `e.symm`, both by definition (as in
  -- `QuotientAddGroup.congr_mk`), so the smoothness of both directions is read on `E` and `E'`
  -- through the quotient projections.
  contMDiff_toFun := (N.contMDiff_quotient_iff (I := 𝓘(𝕜, E)) (n := n) le_rfl _).2
    ((N'.isLocalDiffeomorph_quotientMk (I := 𝓘(𝕜, E')) (n := n)).contMDiff.comp hf.contMDiff)
  contMDiff_invFun := (N'.contMDiff_quotient_iff (I := 𝓘(𝕜, E')) (n := n) le_rfl _).2
    ((N.isLocalDiffeomorph_quotientMk (I := 𝓘(𝕜, E)) (n := n)).contMDiff.comp hg.contMDiff)

@[simp]
theorem quotientDiffeomorph_mk (e : E ≃+ E') (he : N.map (e : E →+ E') = N')
    (hf : ContDiff 𝕜 n e) (hg : ContDiff 𝕜 n e.symm) (x : E) :
    N.quotientDiffeomorph N' e he hf hg x = (e x : E' ⧸ N') :=
  QuotientAddGroup.congr_mk N N' e he x

@[simp]
theorem quotientDiffeomorph_symm_mk (e : E ≃+ E') (he : N.map (e : E →+ E') = N')
    (hf : ContDiff 𝕜 n e) (hg : ContDiff 𝕜 n e.symm) (x : E') :
    (N.quotientDiffeomorph N' e he hf hg).symm x = (e.symm x : E ⧸ N) :=
  -- The inverse of `QuotientAddGroup.congr` is `QuotientAddGroup.congr` for the inverse
  -- equivalence, by definition (as in `QuotientGroup.congr_symm`).
  QuotientAddGroup.congr_mk N' N e.symm ((AddSubgroup.map_symm_eq_iff_map_eq _).2 he) x

end AddSubgroup

/-! ### Dilations of quotients of `ℂ` -/

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} {a : ℂ}

variable (Λ Λ') in
/-- **The dilation of lattices** `Λ' ≃+ Λ`, `g ↦ a g`, for `a ≠ 0` with `a Λ' = Λ`: the map on the
first homology induced by the dilation of tori `TauCeti.torusDilation`. -/
def torusDilationLatticeEquiv (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') : Λ' ≃+ Λ :=
  ((DistribMulAction.toAddEquiv₀ ℂ a ha).addSubgroupMap Λ').trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.map_equiv_eq_of_forall_mem_iff _ h))

@[simp]
theorem coe_torusDilationLatticeEquiv_apply {ha : a ≠ 0} {h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ'}
    (g : Λ') :
    (torusDilationLatticeEquiv Λ Λ' ha h g : ℂ) = a * g :=
  (rfl)

variable [DiscreteTopology Λ] [DiscreteTopology Λ']

variable (Λ Λ') in
/-- **The dilation of tori** `ℂ ⧸ Λ' → ℂ ⧸ Λ` induced by `z ↦ a z`, for `a ≠ 0` with `a Λ' = Λ`,
as a diffeomorphism, with inverse induced by `z ↦ a⁻¹ z`. It is `AddSubgroup.quotientDiffeomorph`
for multiplication by `a` as the additive equivalence `DistribMulAction.toAddEquiv₀`, which carries
`Λ'` onto `Λ` (`AddSubgroup.map_equiv_eq_of_forall_mem_iff`). Together with the translations, these
are the changes of uniformization of a torus. -/
def torusDilation (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') :
    (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ) :=
  Λ'.quotientDiffeomorph Λ (DistribMulAction.toAddEquiv₀ ℂ a ha)
    (AddSubgroup.map_equiv_eq_of_forall_mem_iff _ h) (contDiff_const_smul a)
    (contDiff_const_smul a⁻¹)

variable {ha : a ≠ 0} {h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ'}

@[simp]
theorem torusDilation_mk (z : ℂ) : torusDilation Λ Λ' ha h z = ((a * z : ℂ) : ℂ ⧸ Λ) :=
  AddSubgroup.quotientDiffeomorph_mk _ _ _ _ _ _ z

@[simp]
theorem torusDilation_symm_mk (z : ℂ) :
    (torusDilation Λ Λ' ha h).symm z = ((a⁻¹ * z : ℂ) : ℂ ⧸ Λ') :=
  AddSubgroup.quotientDiffeomorph_symm_mk _ _ _ _ _ _ z

variable (ha h) in
/-- The differential of the affine map `x ↦ b + a x` of tori `ℂ ⧸ Λ' → ℂ ⧸ Λ` is multiplication by
`a`, the tangent spaces of both tori being read as `ℂ`. -/
theorem mfderiv_add_torusDilation_apply (b : ℂ ⧸ Λ) (x : ℂ ⧸ Λ') (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y ↦ b + torusDilation Λ Λ' ha h y) x v = a * v := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ ↦ b + a * w) z
      (ContinuousLinearMap.mul ℝ ℂ a) :=
    ((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt.const_add b).hasMFDerivAt
  have h₂ := (Λ.hasMFDerivAt_quotientMk (𝕜 := ℝ) (b + a * z)).comp z h₁
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y ↦ (b : ℂ ⧸ Λ) + torusDilation Λ Λ' ha h y) (z : ℂ ⧸ Λ') :=
    ((contMDiff_const.add (torusDilation Λ Λ' ha h).contMDiff).mdifferentiable (by simp)) _
  have h₃ := hd.hasMFDerivAt.comp z (Λ'.hasMFDerivAt_quotientMk (𝕜 := ℝ) z)
  have hc : (fun y ↦ (b : ℂ ⧸ Λ) + torusDilation Λ Λ' ha h y) ∘ QuotientAddGroup.mk =
      (QuotientAddGroup.mk : ℂ → ℂ ⧸ Λ) ∘ fun w : ℂ ↦ b + a * w :=
    funext fun w ↦ by simp
  rw [hc] at h₃
  exact congr($(hasMFDerivAt_unique h₃ h₂) v)

end TauCeti

end

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [LocallyCompactSpace E] {R : Type*} [Ring R] [Module R E] (L : Submodule R E)
  [DiscreteTopology L] {n : ℕ∞ω}

/-- The quotient of a locally compact normed space `E` over `𝕜` by a discrete submodule `L` is a
`C^n` additive Lie group, for its quotient manifold structure and the additive group structure of
`E ⧸ L`. For a discrete subgroup `L : Submodule ℤ E` of a finite-dimensional complex vector space
`E` and `n = ω` it is a complex Lie group. -/
instance Submodule.instLieAddGroupOrbitRelQuotient :
    LieAddGroup 𝓘(𝕜, E) n (AddAction.orbitRel.Quotient L E) :=
  IsLocalDiffeomorph.lieAddGroup
    (AddMonoidHom.mk' (_root_.Quotient.mk (AddAction.orbitRel L E)) L.orbitRelQuotient_mk_add)
    TauCeti.isLocalDiffeomorph_addQuotientMk _root_.Quotient.mk_surjective

/-- **The orbit space of a discrete submodule is the coset space**, as a manifold. The additive
equivalence `Submodule.orbitRelQuotientAddEquiv`, sending the orbit of `x` to the coset of `x`, is a
`C^n` diffeomorphism from the orbit space of translation by `L` onto the coset space of the discrete
subgroup `L.toAddSubgroup`. For a lattice `L` in `ℂ` and `n = ω` it identifies the two forms of the
complex torus of `L` biholomorphically. -/
def Submodule.orbitRelQuotientDiffeomorphQuotient (n : ℕ∞ω) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ (E ⧸ L.toAddSubgroup) :=
  haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  -- `orbitRelQuotientAddEquiv` lands in the quotient module `E ⧸ L`, which is by definition the
  -- coset space `E ⧸ L.toAddSubgroup` with the same topology; `Submodule.Quotient.mk x` is the
  -- coset of `x`.
  { toEquiv := L.orbitRelQuotientAddEquiv.toEquiv
    contMDiff_toFun :=
      ((TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (I := 𝓘(𝕜, E))
        (n := n)).contMDiff_comp_iff _root_.Quotient.mk_surjective le_rfl).1 <|
      (L.toAddSubgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(𝕜, E)) (n := n)).contMDiff.congr
        L.orbitRelQuotientAddEquiv_mk
    contMDiff_invFun :=
      (L.toAddSubgroup.contMDiff_quotient_iff (I := 𝓘(𝕜, E)) (n := n) le_rfl _).2 <|
      (TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) (I := 𝓘(𝕜, E)) (n := n)).contMDiff.congr
        L.orbitRelQuotientAddEquiv_symm_mk }

/-- As a map, the diffeomorphism `Submodule.orbitRelQuotientDiffeomorphQuotient` is the additive
equivalence `Submodule.orbitRelQuotientAddEquiv`, whose target `E ⧸ L` is by definition the coset
space `E ⧸ L.toAddSubgroup`. This is not a `simp` lemma: `simp` evaluates the diffeomorphism on
orbits, as a coset of `L.toAddSubgroup`, by `Submodule.orbitRelQuotientDiffeomorphQuotient_mk`. -/
theorem Submodule.coe_orbitRelQuotientDiffeomorphQuotient (n : ℕ∞ω) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    ⇑(L.orbitRelQuotientDiffeomorphQuotient (𝕜 := 𝕜) n) = L.orbitRelQuotientAddEquiv :=
  (rfl)

/-- As a map, the inverse of `Submodule.orbitRelQuotientDiffeomorphQuotient` is the inverse of the
additive equivalence `Submodule.orbitRelQuotientAddEquiv`. As for
`Submodule.coe_orbitRelQuotientDiffeomorphQuotient`, this is not a `simp` lemma. -/
theorem Submodule.coe_orbitRelQuotientDiffeomorphQuotient_symm (n : ℕ∞ω) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    ⇑(L.orbitRelQuotientDiffeomorphQuotient (𝕜 := 𝕜) n).symm = L.orbitRelQuotientAddEquiv.symm :=
  (rfl)

@[simp]
theorem Submodule.orbitRelQuotientDiffeomorphQuotient_mk (n : ℕ∞ω) (x : E) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    L.orbitRelQuotientDiffeomorphQuotient (𝕜 := 𝕜) n
      (_root_.Quotient.mk (AddAction.orbitRel L E) x) = (x : E ⧸ L.toAddSubgroup) :=
  -- The coset `(x : E ⧸ L.toAddSubgroup)` is `Submodule.Quotient.mk x` by definition.
  L.orbitRelQuotientAddEquiv_mk x

@[simp]
theorem Submodule.orbitRelQuotientDiffeomorphQuotient_symm_mk (n : ℕ∞ω) (x : E) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    (L.orbitRelQuotientDiffeomorphQuotient (𝕜 := 𝕜) n).symm (x : E ⧸ L.toAddSubgroup) =
      _root_.Quotient.mk (AddAction.orbitRel L E) x :=
  -- The coset `(x : E ⧸ L.toAddSubgroup)` is `Submodule.Quotient.mk x` by definition.
  L.orbitRelQuotientAddEquiv_symm_mk x

section Differential

open Filter Function Set Topology

/-- In a chart of a quotient by a discrete submodule, the orbit projection is locally a
translation by a submodule element. -/
theorem Submodule.exists_eventuallyEq_sub_of_mem_atlas_orbitRelQuotient
    {c : OpenPartialHomeomorph (AddAction.orbitRel.Quotient L E) E}
    (hc : c ∈ atlas E (AddAction.orbitRel.Quotient L E)) {x : E}
    (hx : _root_.Quotient.mk (AddAction.orbitRel L E) x ∈ c.source) :
    ∃ l ∈ L, (c ∘ _root_.Quotient.mk (AddAction.orbitRel L E)) =ᶠ[𝓝 x] fun y ↦ y - l :=
  TauCeti.exists_eventuallyEq_sub_of_symm_eq (N := L.toAddSubgroup)
    (fun _ _ ↦ L.orbitRelQuotient_mk_eq_mk_iff)
    (fun _ hy ↦ TauCeti.symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc hy) hx

/-- The differential of the orbit projection by a discrete submodule is the identity,
with tangent spaces read in the quotient charts. -/
theorem Submodule.hasMFDerivAt_orbitRelQuotient_mk (x : E) :
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E) (_root_.Quotient.mk (AddAction.orbitRel L E)) x
      (ContinuousLinearMap.id 𝕜 E) := by
  obtain ⟨l, -, hc⟩ := L.exists_eventuallyEq_sub_of_mem_atlas_orbitRelQuotient
    (chart_mem_atlas E (_root_.Quotient.mk (AddAction.orbitRel L E) x)) (mem_chart_source _ _)
  exact TauCeti.hasMFDerivAt_of_eventuallyEq_sub continuous_quotient_mk'.continuousAt hc

/-- The manifold derivative of the orbit projection by a discrete submodule is the identity. -/
@[simp]
theorem Submodule.mfderiv_orbitRelQuotient_mk (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (_root_.Quotient.mk (AddAction.orbitRel L E)) x =
      ContinuousLinearMap.id 𝕜 E :=
  (L.hasMFDerivAt_orbitRelQuotient_mk x).mfderiv

end Differential

variable {L} in
/-- The derivative of the orbit projection `E → E ⧸ L` is the same at every representative of a
class: translations by `L` have derivative the identity. -/
theorem Submodule.mfderiv_orbitRelQuotient_mk_eq {z w : E}
    (h : _root_.Quotient.mk (AddAction.orbitRel L E) z =
      _root_.Quotient.mk (AddAction.orbitRel L E) w) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (_root_.Quotient.mk (AddAction.orbitRel L E)) z v =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (_root_.Quotient.mk (AddAction.orbitRel L E)) w v := by
  obtain ⟨l, rfl⟩ := _root_.Quotient.exact h.symm
  have hd := TauCeti.mfderiv_addQuotientMk_vadd_apply (I := 𝓘(𝕜, E)) (n := 1) one_ne_zero
    ((TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(𝕜, E)) (n := 1)
      (l +ᵥ z)).mdifferentiableAt one_ne_zero) v
  rw [← hd]
  congr 1
  have ht : (fun u : E ↦ l +ᵥ u) = fun u ↦ (l : E) + u :=
    funext fun u ↦ by rw [Submodule.vadd_def, vadd_eq_add]
  rw [ht, mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
  rw [ContinuousLinearMap.id_comp]
  -- `fromTangentSpace z` is the identity of `E`, read as the tangent space at `z`.
  exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := 𝕜) ((l : E) + z) v

variable {L} in
/-- A map `g` of quotients by discrete submodules that is induced by a `C^n` map `f` of the ambient
spaces, in the sense that `g` sends the class of `x` to the class of `f x`, is `C^n`. -/
theorem Submodule.contMDiff_orbitRelQuotient_of_comp_mk {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [LocallyCompactSpace F] {S : Type*} [Ring S] [Module S F]
    {P : Submodule S F} [DiscreteTopology P]
    {g : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient P F} {f : E → F}
    (hf : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n f)
    (hg : g ∘ _root_.Quotient.mk (AddAction.orbitRel L E) =
      _root_.Quotient.mk (AddAction.orbitRel P F) ∘ f) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n g := by
  rw [← (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(𝕜, E)) (n := n)).contMDiff_comp_iff
    _root_.Quotient.mk_surjective le_rfl, hg]
  exact TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff.comp hf

variable {L} in
/-- A map `g` of quotients by discrete submodules that is induced by a `C^n` immersion `f` of the
ambient spaces, in the sense that `g` sends the class of `x` to the class of `f x`, is a `C^n`
immersion: near the class of `x`, `g` is `f` read through the orbit projections, which are local
diffeomorphisms. -/
theorem Submodule.isImmersion_orbitRelQuotient_of_comp_mk {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [LocallyCompactSpace F] {S : Type*} [Ring S] [Module S F]
    {P : Submodule S F} [DiscreteTopology P]
    {g : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient P F} {f : E → F}
    (hf : Manifold.IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, F) n f)
    (hg : g ∘ _root_.Quotient.mk (AddAction.orbitRel L E) =
      _root_.Quotient.mk (AddAction.orbitRel P F) ∘ f) :
    Manifold.IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, F) n g := by
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement) fun y ↦ ?_
  induction y using _root_.Quotient.inductionOn with | h x => ?_
  have h := TauCeti.isImmersionAtOfComplement_isLocalDiffeomorphAt_comp
    (TauCeti.isLocalDiffeomorph_addQuotientMk (G := P) (f x))
    (hf.isImmersionOfComplement_complement x)
  rw [← hg] at h
  exact (TauCeti.isImmersionAtOfComplement_comp_isLocalDiffeomorphAt_iff
    (TauCeti.isLocalDiffeomorph_addQuotientMk (G := L) x)).1 h

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [LocallyCompactSpace E']
  {R' : Type*} [Ring R'] [Module R' E'] (L' : Submodule R' E') [DiscreteTopology L']

/-- A semilinear map `f : E → E'` carrying `L` into `L'` which is `C^n` induces a `C^n` map from
the quotient of `E` by `L` to the quotient of `E'` by `L'`. For a complex linear map `f` between
finite-dimensional complex vector spaces with `f(L) ⊆ L'` for lattices `L` and `L'`, applied to
`n = ω` and the restriction of scalars of `f` to `ℤ`, this is the holomorphic homomorphism of
complex tori `E / L → E' / L'` induced by `f`. -/
theorem Submodule.contMDiff_orbitRelQuotientMap {τ : R →+* R'} (f : E →ₛₗ[τ] E')
    (h : L ≤ L'.comap f) (hf : ContDiff 𝕜 n f) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n (L.orbitRelQuotientMap L' f h) :=
  Submodule.contMDiff_orbitRelQuotient_of_comp_mk hf.contMDiff <|
    funext <| L.orbitRelQuotientMap_mk L' f h

variable {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A semilinear equivalence `e : E ≃ E'` carrying `L` onto `L'` which is `C^n` in both directions
induces a `C^n` diffeomorphism from the quotient of `E` by `L` to the quotient of `E'` by `L'`; as
a map it is the additive equivalence `Submodule.orbitRelQuotientCongr`. For a continuous complex
linear equivalence carrying a lattice `L` onto a lattice `L'`, applied to `n = ω` and the
restriction of scalars to `ℤ`, this is the biholomorphic isomorphism of complex tori
`E / L ≃ E' / L'` induced by `e`. -/
def Submodule.orbitRelQuotientDiffeomorph (e : E ≃ₛₗ[σ] E') (he : L.map (e : E →ₛₗ[σ] E') = L')
    (hf : ContDiff 𝕜 n e) (hg : ContDiff 𝕜 n e.symm) :
    Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') (AddAction.orbitRel.Quotient L E)
      (AddAction.orbitRel.Quotient L' E') n where
  toEquiv := (L.orbitRelQuotientCongr L' e he).toEquiv
  contMDiff_toFun := by
    have h := L.contMDiff_orbitRelQuotientMap L' (e : E →ₛₗ[σ] E')
      (Submodule.map_le_iff_le_comap.1 he.le) hf
    rwa [← L.coe_orbitRelQuotientCongr L' e he, AddMonoidHom.coe_ofClass] at h
  contMDiff_invFun := by
    have he' := (Submodule.map_symm_eq_iff e).2 he
    have h := L'.contMDiff_orbitRelQuotientMap L (e.symm : E' →ₛₗ[σ'] E)
      (Submodule.map_le_iff_le_comap.1 he'.le) hg
    rwa [← L'.coe_orbitRelQuotientCongr L e.symm he', AddMonoidHom.coe_ofClass,
      ← L.orbitRelQuotientCongr_symm L' e he] at h

/-- As a map, the diffeomorphism of quotients induced by `e` is the additive equivalence
`Submodule.orbitRelQuotientCongr` induced by `e`. -/
@[simp]
theorem Submodule.coe_orbitRelQuotientDiffeomorph (e : E ≃ₛₗ[σ] E')
    (he : L.map (e : E →ₛₗ[σ] E') = L') (hf : ContDiff 𝕜 n e) (hg : ContDiff 𝕜 n e.symm) :
    ⇑(L.orbitRelQuotientDiffeomorph L' e he hf hg) = L.orbitRelQuotientCongr L' e he :=
  (rfl)

/-- The inverse of the diffeomorphism of quotients induced by `e` is the diffeomorphism induced
by `e.symm`. -/
@[simp]
theorem Submodule.orbitRelQuotientDiffeomorph_symm (e : E ≃ₛₗ[σ] E')
    (he : L.map (e : E →ₛₗ[σ] E') = L') (hf : ContDiff 𝕜 n e) (hg : ContDiff 𝕜 n e.symm) :
    (L.orbitRelQuotientDiffeomorph L' e he hf hg).symm =
      L'.orbitRelQuotientDiffeomorph L e.symm ((Submodule.map_symm_eq_iff e).2 he) hg hf := by
  ext x
  rw [← Diffeomorph.toEquiv_coe_symm]
  exact DFunLike.congr_fun (L.orbitRelQuotientCongr_symm L' e he) x

end Map

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [LocallyCompactSpace E']
  [Module R E'] (L' : Submodule R E') [DiscreteTopology L']

/-- The quotient of `E × E'` by the product `L.prod L'` of discrete submodules is `C^n`
diffeomorphic to the product of the quotients of `E` by `L` and of `E'` by `L'`; as a map it is
the additive equivalence `Submodule.orbitRelQuotientProdAddEquiv`. For lattices `L` and `L'` in
finite-dimensional complex vector spaces and `n = ω`, this is the biholomorphic isomorphism of
complex Lie groups between the complex torus `(E × E') / (L × L')` and the product of the complex
tori `E / L` and `E' / L'`. -/
def Submodule.orbitRelQuotientProdDiffeomorph :
    Diffeomorph 𝓘(𝕜, E × E') (𝓘(𝕜, E).prod 𝓘(𝕜, E'))
      (AddAction.orbitRel.Quotient (L.prod L') (E × E'))
      (AddAction.orbitRel.Quotient L E × AddAction.orbitRel.Quotient L' E') n where
  toEquiv := L.orbitRelQuotientProdAddEquiv L'
  contMDiff_toFun := by
    have hL : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) n (_root_.Quotient.mk (AddAction.orbitRel L E)) :=
      TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff
    have hL' : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E') n (_root_.Quotient.mk (AddAction.orbitRel L' E')) :=
      TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff
    have hcomp : L.orbitRelQuotientProdAddEquiv L' ∘
        _root_.Quotient.mk (AddAction.orbitRel (L.prod L') (E × E')) =
          fun x ↦ (_root_.Quotient.mk _ x.1, _root_.Quotient.mk _ x.2) :=
      funext <| L.orbitRelQuotientProdAddEquiv_mk L'
    rw [AddEquiv.coe_toEquiv,
      ← (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(𝕜, E × E')) (n := n)).contMDiff_comp_iff
        _root_.Quotient.mk_surjective le_rfl, hcomp]
    exact (hL.comp contDiff_fst.contMDiff).prodMk (hL'.comp contDiff_snd.contMDiff)
  contMDiff_invFun := by
    -- The inverse sends `(a, b)` to `e.symm (a, 0) + e.symm (0, b)`. Each summand is descended
    -- from an inclusion of a factor into `E × E'`, and addition on the quotient is smooth.
    set e := L.orbitRelQuotientProdAddEquiv L'
    have h₁ : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E × E') n fun a ↦ e.symm (a, 0) :=
      Submodule.contMDiff_orbitRelQuotient_of_comp_mk (f := fun x ↦ (x, 0))
        (contDiff_id.prodMk contDiff_const).contMDiff <| funext fun x ↦ by
          simp only [Function.comp_apply]
          rw [← L'.orbitRelQuotient_mk_zero, L.orbitRelQuotientProdAddEquiv_symm_mk]
    have h₂ : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E × E') n fun b ↦ e.symm (0, b) :=
      Submodule.contMDiff_orbitRelQuotient_of_comp_mk (f := fun y ↦ (0, y))
        (contDiff_const.prodMk contDiff_id).contMDiff <| funext fun y ↦ by
          simp only [Function.comp_apply]
          rw [← L.orbitRelQuotient_mk_zero, L.orbitRelQuotientProdAddEquiv_symm_mk]
    have h : ⇑e.symm = fun z ↦ e.symm (z.1, 0) + e.symm (0, z.2) :=
      funext fun z ↦ by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [AddEquiv.coe_toEquiv_symm, h]
    exact (h₁.comp contMDiff_fst).add (h₂.comp contMDiff_snd)

/-- As a map, the diffeomorphism `Submodule.orbitRelQuotientProdDiffeomorph` is the additive
equivalence `Submodule.orbitRelQuotientProdAddEquiv`. -/
@[simp]
theorem Submodule.coe_orbitRelQuotientProdDiffeomorph :
    ⇑(L.orbitRelQuotientProdDiffeomorph L' (𝕜 := 𝕜) (n := n)) =
      L.orbitRelQuotientProdAddEquiv L' :=
  (rfl)

/-- As a map, the inverse of `Submodule.orbitRelQuotientProdDiffeomorph` is the inverse of the
additive equivalence `Submodule.orbitRelQuotientProdAddEquiv`. -/
@[simp]
theorem Submodule.coe_orbitRelQuotientProdDiffeomorph_symm :
    ⇑(L.orbitRelQuotientProdDiffeomorph L' (𝕜 := 𝕜) (n := n)).symm =
      (L.orbitRelQuotientProdAddEquiv L').symm :=
  (rfl)

end Prod

section Subtorus

/-- For a subspace `V` of `E` with a closed complement and a discrete subgroup `L` of `E`, the map
`V / (L ∩ V) → E / L` induced by the inclusion of `V` is a `C^n` immersion. It need not be an
embedding: a line of irrational slope in `ℝ²` meets `ℤ²` only in `0`, and its image in `ℝ² / ℤ²` is
dense. -/
theorem Submodule.isImmersion_orbitRelQuotientMap_subtype (L : Submodule ℤ E) [DiscreteTopology L]
    (V : Submodule 𝕜 E) [LocallyCompactSpace V] (hV : V.ClosedComplemented) :
    Manifold.IsImmersion 𝓘(𝕜, V) 𝓘(𝕜, E) n
      ((ZLattice.comap 𝕜 L V.subtype).orbitRelQuotientMap L (V.subtype.restrictScalars ℤ)
        le_rfl) := by
  obtain ⟨p, hp⟩ := hV
  have hι : V.subtypeL.HasLeftInverse := ⟨p, fun x ↦ hp x⟩
  exact Submodule.isImmersion_orbitRelQuotient_of_comp_mk hι.isImmersion <|
    funext <| (ZLattice.comap 𝕜 L V.subtype).orbitRelQuotientMap_mk L _ le_rfl

/-- For a subspace `V` of `E` with a closed complement and a discrete subgroup `L` of `E` such that
`V / (L ∩ V)` is compact, the map `V / (L ∩ V) → E / L` induced by the inclusion of `V` is a `C^n`
embedding, with closed image. Compactness holds when `L ∩ V` is a full lattice in a
finite-dimensional real space `V`; for complex `V` and `n = ω`, this is a holomorphic embedding of
the complex torus `V / (L ∩ V)` into `E / L`. -/
theorem Submodule.isSmoothEmbedding_orbitRelQuotientMap_subtype (L : Submodule ℤ E)
    [DiscreteTopology L] (V : Submodule 𝕜 E) [LocallyCompactSpace V]
    [CompactSpace (AddAction.orbitRel.Quotient (ZLattice.comap 𝕜 L V.subtype) V)]
    (hV : V.ClosedComplemented) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, V) 𝓘(𝕜, E) n
      ((ZLattice.comap 𝕜 L V.subtype).orbitRelQuotientMap L (V.subtype.restrictScalars ℤ)
        le_rfl) := by
  refine ⟨L.isImmersion_orbitRelQuotientMap_subtype V hV, ?_⟩
  -- A continuous injection of a compact space into a Hausdorff space is an embedding.
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact Submodule.continuous_orbitRelQuotientMap _ _ _ continuous_subtypeVal
  · exact (Submodule.orbitRelQuotientMap_injective_iff _ _ _ _).2 le_rfl

/-- Let a linear map `f : E → E'` over `𝕜 = ℝ` or `ℂ` carry a full lattice `L` into a discrete
subgroup `L'`. Then the map of quotients `ker f / (L ∩ ker f) → E / L` induced by the inclusion of
`ker f` is a `C^n` embedding of the torus `ker f / (L ∩ ker f)`, whose full lattice is
`ZLattice.isZLattice_comap_ker_subtype`. Its image is the identity component of the kernel
`f⁻¹(L') / L` of the map `E / L → E' / L'` induced by `f`
(`Submodule.range_orbitRelQuotientMap_ker_subtype`). For `𝕜 = ℂ` and `n = ω`, this is a
holomorphic embedding of complex tori. -/
theorem Submodule.isSmoothEmbedding_orbitRelQuotientMap_ker_subtype {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {L' : Submodule ℤ E'}
    [DiscreteTopology L'] (f : E →ₗ[𝕜] E') (hf : L.map (f.restrictScalars ℤ) ≤ L') :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, LinearMap.ker f) 𝓘(𝕜, E) n
      ((ZLattice.comap 𝕜 L (LinearMap.ker f).subtype).orbitRelQuotientMap L
        ((LinearMap.ker f).subtype.restrictScalars ℤ) le_rfl) := by
  -- `ZLattice.isZLattice_comap_ker_subtype` counts ranks over `ℝ`; give `E'` the real structure
  -- obtained by restricting scalars.
  let : NormedSpace ℝ E' := NormedSpace.restrictScalars ℝ 𝕜 E'
  have : IsScalarTower ℝ 𝕜 E' := Real.isScalarTower
  have := ZLattice.isZLattice_comap_ker_subtype L f hf
  have : FiniteDimensional ℝ (LinearMap.ker f) :=
    .of_injective ((LinearMap.ker f).subtype.restrictScalars ℝ) (LinearMap.ker f).injective_subtype
  have : FiniteDimensional 𝕜 (LinearMap.ker f) := .of_restrictScalars_finite ℝ 𝕜 _
  exact L.isSmoothEmbedding_orbitRelQuotientMap_subtype _ (.of_finiteDimensional _)

end Subtorus

section Kernel

open Topology

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional ℝ E] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (L : Submodule ℤ E) [DiscreteTopology L]
  [IsZLattice ℝ L] {L' : Submodule ℤ E'} [DiscreteTopology L'] (f : E →ₗ[𝕜] E')
  (h : L ≤ L'.comap (f.restrictScalars ℤ))

/-- The torus `ker f / (L ∩ ker f)` is an open subgroup of the kernel `f⁻¹(L') / L` of the map
`E / L → E' / L'` induced by `f`. -/
theorem Submodule.isOpenEmbedding_orbitRelQuotientToKerOrbitRelQuotientMap :
    IsOpenEmbedding (L.orbitRelQuotientToKerOrbitRelQuotientMap f h) := by
  set j := (ZLattice.comap 𝕜 L (LinearMap.ker f).subtype).orbitRelQuotientMap L
    ((LinearMap.ker f).subtype.restrictScalars ℤ) le_rfl
  have hemb := (Submodule.isSmoothEmbedding_orbitRelQuotientMap_ker_subtype (n := 0) L f
    (Submodule.map_le_iff_le_comap.2 h)).isEmbedding
  have hcoe : Subtype.val ∘ L.orbitRelQuotientToKerOrbitRelQuotientMap f h = j :=
    funext (L.coe_orbitRelQuotientToKerOrbitRelQuotientMap f h)
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 (hcoe ▸ hemb), ?_⟩
  have : FiniteDimensional 𝕜 E := .of_restrictScalars_finite ℝ 𝕜 E
  obtain ⟨U, hU, hUK⟩ := Submodule.exists_isOpen_inter_orbitRelQuotient_mk_image_preimage L f
    (LinearMap.continuous_of_finiteDimensional f) (Submodule.map_le_iff_le_comap.2 h)
  have hK : ((L.orbitRelQuotientMap L' (f.restrictScalars ℤ) h).ker :
      Set (AddAction.orbitRel.Quotient L E)) =
        _root_.Quotient.mk (AddAction.orbitRel L E) '' (f ⁻¹' L') := by
    simp [Submodule.ker_orbitRelQuotientMap]
  have hj : Set.range j = _root_.Quotient.mk (AddAction.orbitRel L E) '' (LinearMap.ker f) :=
    (Submodule.range_orbitRelQuotientMap _ _ _ _).trans <| congrArg _ <| by ext; simp
  -- The range is the trace of `U` on the kernel.
  convert hU.preimage continuous_subtypeVal using 1
  ext ⟨z, hz⟩
  have hzK : z ∈ _root_.Quotient.mk (AddAction.orbitRel L E) '' (f ⁻¹' L') := hK ▸ hz
  have hzU : z ∈ U ↔ z ∈ Set.range j := by
    rw [hj, ← hUK, Set.mem_inter_iff, and_iff_left hzK]
  rw [Set.mem_preimage, hzU]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (congrFun hcoe t).symm.trans (congrArg Subtype.val ht)⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ((congrFun hcoe t).trans ht)⟩⟩

/-- The kernel `f⁻¹(L') / L` of the homomorphism `E / L → E' / L'` induced by `f` is charted on
`ker f`: near each of its points it is a translate of the torus `ker f / (L ∩ ker f)`, which is an
open subgroup of the kernel. -/
noncomputable instance Submodule.instChartedSpaceKerOrbitRelQuotientMap :
    ChartedSpace (LinearMap.ker f) (L.orbitRelQuotientMap L' (f.restrictScalars ℤ) h).ker :=
  AddSubgroup.chartedSpaceOfIsOpenEmbedding _ (L.orbitRelQuotientToKerOrbitRelQuotientMap f h)
    (Submodule.isOpenEmbedding_orbitRelQuotientToKerOrbitRelQuotientMap L f h)

/-- For the charts `Submodule.instChartedSpaceKerOrbitRelQuotientMap`, the inclusion of the torus
`ker f / (L ∩ ker f)` into the kernel `f⁻¹(L') / L` is a `C^n` local diffeomorphism. Since it is
also an open embedding (`Submodule.isOpenEmbedding_orbitRelQuotientToKerOrbitRelQuotientMap`), it
identifies the torus with the identity component of the kernel; for `𝕜 = ℂ` and `n = ω` this
identification is biholomorphic. -/
theorem Submodule.isLocalDiffeomorph_orbitRelQuotientToKerOrbitRelQuotientMap :
    IsLocalDiffeomorph 𝓘(𝕜, LinearMap.ker f) 𝓘(𝕜, LinearMap.ker f) n
      (L.orbitRelQuotientToKerOrbitRelQuotientMap f h) :=
  AddSubgroup.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _

private theorem isImmersion_coe_orbitRelQuotientToKerOrbitRelQuotientMap :
    Manifold.IsImmersion 𝓘(𝕜, LinearMap.ker f) 𝓘(𝕜, E) n fun t ↦
      (L.orbitRelQuotientToKerOrbitRelQuotientMap f h t : AddAction.orbitRel.Quotient L E) := by
  -- Followed by the inclusion of the kernel, the codomain restriction is the map of quotients
  -- induced by the inclusion of `ker f`.
  simpa only [Submodule.coe_orbitRelQuotientToKerOrbitRelQuotientMap] using
    (Submodule.isSmoothEmbedding_orbitRelQuotientMap_ker_subtype L f
      (Submodule.map_le_iff_le_comap.2 h)).isImmersion

/-- **The kernel of an induced homomorphism of tori is a Lie group.** Let a linear map
`f : E → E'` over `𝕜 = ℝ` or `ℂ` carry a full lattice `L` into a discrete subgroup `L'`. The kernel
`f⁻¹(L') / L` of the map `E / L → E' / L'` induced by `f`, with the charts
`Submodule.instChartedSpaceKerOrbitRelQuotientMap` modelled on `ker f`, is a `C^n` additive Lie
group. For `𝕜 = ℂ` and `n = ω` it is a complex Lie group. -/
instance Submodule.instLieAddGroupKerOrbitRelQuotientMap :
    LieAddGroup 𝓘(𝕜, LinearMap.ker f) n (L.orbitRelQuotientMap L' (f.restrictScalars ℤ) h).ker :=
  AddSubgroup.lieAddGroup_chartedSpaceOfIsOpenEmbedding _
    (isImmersion_coe_orbitRelQuotientToKerOrbitRelQuotientMap L f h)

/-- **The kernel of an induced homomorphism of tori is an embedded Lie subgroup.** Let a linear
map `f : E → E'` over `𝕜 = ℝ` or `ℂ` carry a full lattice `L` into a discrete subgroup `L'`. The
inclusion into `E / L` of the kernel `f⁻¹(L') / L` of the induced map `E / L → E' / L'` is a `C^n`
embedding. For `𝕜 = ℂ` and `n = ω` this makes the kernel a closed complex Lie subgroup of the
complex torus `E / L`; it is closed by `Submodule.isClosed_orbitRelQuotient_mk_image_preimage`. -/
theorem Submodule.isSmoothEmbedding_subtypeVal_ker_orbitRelQuotientMap :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, LinearMap.ker f) 𝓘(𝕜, E) n
      (Subtype.val : (L.orbitRelQuotientMap L' (f.restrictScalars ℤ) h).ker →
        AddAction.orbitRel.Quotient L E) :=
  AddSubgroup.isSmoothEmbedding_subtypeVal_chartedSpaceOfIsOpenEmbedding _
    (isImmersion_coe_orbitRelQuotientToKerOrbitRelQuotientMap L f h)

end Kernel
