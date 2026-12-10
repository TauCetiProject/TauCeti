/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Cutting out a closed set and regluing

Let `M` be a manifold containing a manifold `Y` through a map `ι : Y → M`, a local diffeomorphism
injective on an open subset `U` of `Y`, and let `C ⊆ M` be a closed set which `ι` maps `U` away
from; typically `ι` is an open embedding and `C` is the image of `Y \ U`. Let `Q` be a manifold
containing an open subset `V` diffeomorphic to `U` by `G : V ≃ U`. *Regluing* `Q` into `M` along
`G` means removing `C` from `M` and gluing in `Q` by identifying each `q ∈ V` with `ι (G q)`. This
is the gluing of `M \ C` and `Q` along the partial diffeomorphism
`TauCeti.regluingPartialDiffeomorph`, `q ↦ ι (G q)` with source `V`
(`TauCeti.regluingPartialDiffeomorph_source`, `TauCeti.coe_regluingPartialDiffeomorph_apply`).
By `PartialDiffeomorph.isManifold_glueData` the glued space is a `C^n` manifold for the glued
atlas, and the canonical maps of `M \ C` and of `Q` into it are `C^n` local diffeomorphisms; for
`𝕜 = ℂ` and `n = ω` it is a complex manifold. The logarithmic transforms of Kodaira are of this
kind: `C` is a fibre of a family of tori in `M`, and `Q` a cyclic quotient with the same punctured
neighbourhood.

The glued space need not be Hausdorff, even when `M` and `Q` are: a point of `Q \ V` and a point
of `M \ C` must not be limits of the same identified pairs. A radius function rules this out
(`TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`, `TauCeti.t2Space_regluing`). Suppose
`p : Y → B` and `p_Q : Q → B` are continuous maps to a metric space with `p ∘ G = p_Q`, that `p_Q`
takes the value `b₀` off `V`, that `ι` sends the zeros `p⁻¹(b₀)` into `C`, and that some closed
sublevel `{dist (p y) b₀ ≤ ε}` is compact, with `ι` injective on it. Then points of `Q` near
`Q \ V` are identified only with points of `M` near the compact set `ι(p⁻¹(b₀)) ⊆ C`, which lies
outside `M \ C`, and the glued space is Hausdorff when `M` and `Q` are. For a family of tori over
a disc, `p` is the projection to the disc, `b₀ = 0`, and the compactness of the sublevels is the
properness of the projection.

## Main definitions

* `TauCeti.regluingPartialDiffeomorph`: the partial diffeomorphism `q ↦ ι (G q)` from `Q` to
  `M \ C`, with source `V`; its glue data glue `Q` into `M \ C`.

## Main results

* `TauCeti.regluingPartialDiffeomorph_source`, `TauCeti.regluingPartialDiffeomorph_target`,
  `TauCeti.coe_regluingPartialDiffeomorph_apply`: its source `V`, its target `ι(U)` and its
  values.
* `TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`: its graph is closed, under a radius
  function with a compact sublevel.
* `TauCeti.t2Space_regluing`: the reglued manifold is then Hausdorff.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*, for the regluing
  of a cyclic quotient along a punctured neighbourhood of a fibre.
-/

public section

open Set Function TopologicalSpace Metric Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M Q : Type u} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Q] [ChartedSpace H Q]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {ι : Y → M} {U : Opens Y} {V : Opens Q} [Nonempty V]

/-- **Regluing a manifold `Q` into `M \ C`.** Let `ι : Y → M` be a `C^n` local diffeomorphism
injective on the open subset `U` of `Y`, let `C` be a closed subset of `M` missed by `ι(U)`, and
let `G : V ≃ U` be a `C^n` diffeomorphism from a nonempty open subset `V` of `Q`. This is the
partial diffeomorphism `q ↦ ι (G q)` from `Q` to `M \ C`, with source `V` and target `ι(U)`.
Gluing along it (`OpenPartialHomeomorph.glueData` of its underlying open partial homeomorphism)
removes `C` from `M` and glues in `Q`, each `q ∈ V` identified with `ι (G q)`. -/
noncomputable def regluingPartialDiffeomorph (hι : IsLocalDiffeomorphOn I I n ι U)
    (hιinj : InjOn ι U) (G : V ≃ₘ^n⟮I, I⟯ U) (C : Closeds M) (hUC : ∀ y ∈ U, ι y ∉ C) :
    PartialDiffeomorph I I Q C.compl n :=
  haveI : Nonempty U := ⟨G (Classical.arbitrary V)⟩
  haveI : Nonempty Y := ⟨(Classical.arbitrary U : Y)⟩
  haveI : Nonempty C.compl :=
    ⟨⟨ι (Classical.arbitrary U), hUC _ (Classical.arbitrary U).property⟩⟩
  (PartialDiffeomorph.subtypeVal I n V inferInstance).symm.trans <|
    G.toPartialDiffeomorph.trans <| (PartialDiffeomorph.subtypeVal I n U inferInstance).trans <|
      (hι.partialDiffeomorphOfInjOn U.isOpen hιinj).trans
        (PartialDiffeomorph.subtypeVal I n C.compl inferInstance).symm

variable (hι : IsLocalDiffeomorphOn I I n ι U) (hιinj : InjOn ι U) (G : V ≃ₘ^n⟮I, I⟯ U)
  (C : Closeds M) (hUC : ∀ y ∈ U, ι y ∉ C)

/-- The regluing map sends a point `q` of `V` to `ι (G q)`. -/
@[simp]
theorem coe_regluingPartialDiffeomorph_apply (q : V) :
    (regluingPartialDiffeomorph hι hιinj G C hUC q : M) = ι (G q) := by
  have : Nonempty Y := ⟨(G q : Y)⟩
  have hmem : ι (G q) ∈ C.compl := hUC _ (G q).property
  simp only [regluingPartialDiffeomorph, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.coe_subtypeVal, PartialDiffeomorph.symm_toPartialEquiv,
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn, Diffeomorph.coe_toPartialDiffeomorph]
  rw [show (PartialDiffeomorph.subtypeVal I n V _).toPartialEquiv.symm (q : Q) = q from
    PartialDiffeomorph.subtypeVal_symm_apply_coe V _ q]
  exact congrArg Subtype.val (PartialDiffeomorph.subtypeVal_symm_apply C.compl _ hmem)

/-- The regluing map is defined exactly on `V`. -/
@[simp]
theorem regluingPartialDiffeomorph_source :
    (regluingPartialDiffeomorph hι hιinj G C hUC).source = V := by
  ext q
  simp only [regluingPartialDiffeomorph, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
    PartialDiffeomorph.subtypeVal_target, PartialDiffeomorph.subtypeVal_source,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
    Diffeomorph.toPartialDiffeomorph_toPartialEquiv, Equiv.toPartialEquiv_source, mem_inter_iff,
    mem_preimage, SetLike.mem_coe]
  refine ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, ?_⟩⟩
  have : Nonempty Y := ⟨(G ⟨q, hq⟩ : Y)⟩
  -- The source conditions are stated through the coercions of the underlying partial
  -- equivalences, which are those of the partial diffeomorphisms.
  rw [PartialDiffeomorph.subtypeVal_symm_apply V _ hq,
    show ⇑(PartialDiffeomorph.subtypeVal I n U _).toPartialEquiv = Subtype.val from
      PartialDiffeomorph.coe_subtypeVal U _,
    show ⇑(hι.partialDiffeomorphOfInjOn U.isOpen hιinj).toPartialEquiv = ι from
      hι.coe_partialDiffeomorphOfInjOn U.isOpen hιinj]
  exact ⟨trivial, trivial, (G ⟨q, hq⟩).property, hUC _ (G ⟨q, hq⟩).property⟩

/-- The regluing map takes values exactly in `ι(U)`. -/
@[simp]
theorem regluingPartialDiffeomorph_target :
    (regluingPartialDiffeomorph hι hιinj G C hUC).target = Subtype.val ⁻¹' (ι '' U) := by
  rw [← (regluingPartialDiffeomorph hι hιinj G C hUC).toPartialEquiv.image_source_eq_target]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [regluingPartialDiffeomorph_source] at hq
    exact ⟨G ⟨q, hq⟩, (G ⟨q, hq⟩).property,
      (coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC ⟨q, hq⟩).symm⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨G.symm ⟨y, hy⟩, by simp, Subtype.ext ?_⟩
    rw [← hyx]
    exact (coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC _).trans (by simp)

omit [TopologicalSpace Y] in
/-- Off a neighbourhood of the zeros of a radius function, the regluing map stays away from every
point outside `C`: if the closed sublevels `{dist (p y) b₀ ≤ δ}` are compact for small `δ` and `ι`
is continuous and injective on them, sending the zeros of `p` into `C`, then every `x ∉ C` has a
`δ > 0` with `x ∉ ι {dist (p y) b₀ ≤ δ}`. -/
private theorem exists_notMem_image_closedBall {B : Type*} [MetricSpace B] {b₀ : B} {p : Y → B}
    (hYC : ∀ y, p y = b₀ → ι y ∈ C) {ε : ℝ} (hε : 0 < ε)
    (hιK : InjOn ι (p ⁻¹' closedBall b₀ ε)) {x : M} (hx : x ∉ C) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ x ∉ ι '' (p ⁻¹' closedBall b₀ δ) := by
  by_contra! h
  -- `x = ι y₀` with `y₀` in the `ε`-sublevel; injectivity puts `y₀` in every smaller sublevel.
  obtain ⟨y₀, hy₀, rfl⟩ := h ε hε le_rfl
  refine hx (hYC y₀ (dist_le_zero.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)))
  obtain ⟨y, hy, hyx⟩ := h (min δ ε) (lt_min hδ hε) (min_le_right _ _)
  have hyε : y ∈ p ⁻¹' closedBall b₀ ε :=
    closedBall_subset_closedBall (min_le_right _ _) hy
  rw [← hιK hyε hy₀ hyx, zero_add]
  exact (mem_closedBall.1 hy).trans (min_le_left _ _)

/-- **The regluing map has closed graph.** Let `p : Y → B` and `p_Q : Q → B` be continuous maps to
a metric space with `p (G q) = p_Q q` on `V`, such that `p_Q` takes the value `b₀` off `V` and `ι`
sends the zeros of `p` into `C`. If `M` is Hausdorff, `ι` is continuous, and some closed sublevel
`{dist (p y) b₀ ≤ ε}`, `ε > 0`, is compact with `ι` injective on it, then the graph of the regluing
map on its source `V` is closed in `Q × (M \ C)`. -/
theorem isClosed_graphOn_regluingPartialDiffeomorph [T2Space M] (hιc : Continuous ι)
    {B : Type*} [MetricSpace B] {b₀ : B} {p : Y → B} (hp : Continuous p) {pQ : Q → B}
    (hpQ : Continuous pQ) (hV : ∀ q ∉ V, pQ q = b₀) (hG : ∀ q : V, p (G q) = pQ q)
    (hYC : ∀ y, p y = b₀ → ι y ∈ C) {ε : ℝ} (hε : 0 < ε)
    (hK : IsCompact (p ⁻¹' closedBall b₀ ε)) (hιK : InjOn ι (p ⁻¹' closedBall b₀ ε)) :
    IsClosed ((regluingPartialDiffeomorph hι hιinj G C hUC).source.graphOn
      (regluingPartialDiffeomorph hι hιinj G C hUC)) := by
  set e := regluingPartialDiffeomorph hι hιinj G C hUC
  have hsrc : e.source = V := regluingPartialDiffeomorph_source hι hιinj G C hUC
  have he : ∀ q (hq : q ∈ V), (e q : M) = ι (G ⟨q, hq⟩) := fun q hq ↦
    coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC ⟨q, hq⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨q, x⟩ hqx
  simp only [mem_compl_iff, mem_graphOn, hsrc, SetLike.mem_coe, not_and] at hqx
  by_cases hq : q ∈ V
  · -- Over `V`, separate `x` from `e q` and use the continuity of `e` on its open source.
    obtain ⟨W₁, W₂, hW₁, hW₂, hqW₁, hxW₂, hW⟩ := t2_separation (hqx hq)
    have hcont : ContinuousAt e q := e.contMDiffOn.continuousOn.continuousAt
      (e.open_source.mem_nhds (by rwa [hsrc]))
    filter_upwards [prod_mem_nhds (hcont.preimage_mem_nhds (hW₁.mem_nhds hqW₁))
      (hW₂.mem_nhds hxW₂)]
    rintro ⟨q', x'⟩ ⟨hq'W₁, hx'W₂⟩ hgraph
    rw [mem_graphOn] at hgraph
    exact disjoint_left.1 hW (hgraph.2 ▸ hq'W₁) hx'W₂
  · -- Off `V`, `p_Q q = b₀`. Near `q` the identified points of `M` lie in the image of a small
    -- compact sublevel of `p`, which is closed and misses `x`.
    obtain ⟨δ, hδ, hδε, hxδ⟩ := exists_notMem_image_closedBall C hYC hε hιK x.property
    have hKδ : IsClosed (ι '' (p ⁻¹' closedBall b₀ δ)) :=
      ((hK.of_isClosed_subset (isClosed_closedBall.preimage hp)
        (preimage_mono (closedBall_subset_closedBall hδε))).image hιc).isClosed
    have hqδ : pQ q ∈ ball b₀ δ := by rw [hV q hq]; exact mem_ball_self hδ
    filter_upwards [prod_mem_nhds ((isOpen_ball.preimage hpQ).mem_nhds hqδ)
      ((hKδ.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hxδ)]
    rintro ⟨q', x'⟩ ⟨hq', hx'⟩ hgraph
    rw [mem_graphOn, hsrc] at hgraph
    obtain ⟨hq'V, hex⟩ := hgraph
    refine hx' ⟨G ⟨q', hq'V⟩, ?_, by rw [← he q' hq'V, ← hex]⟩
    rw [mem_preimage, mem_closedBall, hG]
    exact (mem_ball.1 hq').le

/-- **The reglued manifold is Hausdorff.** Under the hypotheses of
`TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`, if moreover `Q` is Hausdorff, then gluing
`Q` into `M \ C` along the regluing map gives a Hausdorff space. -/
theorem t2Space_regluing [T2Space M] [T2Space Q] (hιc : Continuous ι)
    {B : Type*} [MetricSpace B] {b₀ : B} {p : Y → B} (hp : Continuous p) {pQ : Q → B}
    (hpQ : Continuous pQ) (hV : ∀ q ∉ V, pQ q = b₀) (hG : ∀ q : V, p (G q) = pQ q)
    (hYC : ∀ y, p y = b₀ → ι y ∈ C) {ε : ℝ} (hε : 0 < ε)
    (hK : IsCompact (p ⁻¹' closedBall b₀ ε)) (hιK : InjOn ι (p ⁻¹' closedBall b₀ ε)) :
    T2Space (regluingPartialDiffeomorph hι hιinj G C hUC
      |>.toOpenPartialHomeomorph.glueData.toGlueData.glued) :=
  OpenPartialHomeomorph.t2Space_glueData
    (isClosed_graphOn_regluingPartialDiffeomorph hι hιinj G C hUC hιc hp hpQ hV hG hYC hε hK hιK)

end TauCeti
