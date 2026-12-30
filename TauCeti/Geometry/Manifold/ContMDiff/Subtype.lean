/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Analysis.Convex.Segment.Basic
public import TauCeti.Data.Set.Restrict
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Logic.Function.Extend

/-!
# Smoothness of maps into an open submanifold

A map into an open submanifold `U ⊆ M` is `C^n` exactly when its composition with the inclusion
`U → M` is `C^n`: the charts of `U` are restrictions of the charts of `M`, so smoothness is
insensitive to whether the codomain is read in the submanifold or in the ambient manifold.

Mathlib records this through `ContMDiffWithinAt.subtypeVal_comp_iff` within a set and through
`ContMDiffAt.subtypeVal_comp_iff` at a point, both at regularity `∞`. Since smoothness into a
manifold is a local invariant property at *every* regularity, the same characterizations hold for
arbitrary `n`; this file supplies them. In a convex open subset of a normed real space, these
characterizations show that the clamped affine segment is `C^n` on `[0, 1]` at every regularity.
In the other direction, a map out of an open submanifold that is `C^n` at a point stays `C^n`
there after extension to the whole manifold, as for Mathlib's `ContMDiff.extend_one`. For the same
reason a chart of the maximal atlas of `U`, extended along the inclusion, is a chart of the maximal
atlas of `M`, so data given in every chart of `M`, such as a density, can be read in the charts of
`U`.

## Main results

* `TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff`, `TauCeti.ContMDiffAt.subtypeVal_comp_iff`,
  `TauCeti.ContMDiffOn.subtypeVal_comp_iff`, and `TauCeti.ContMDiff.subtypeVal_comp_iff`: a map
  into an open submanifold is `C^n` (within a set, at a point, on a set, globally) iff its
  composition with the inclusion is.
* `ContMDiffOn.restrict_of_val_eq`, `ContMDiff.restrict_of_val_eq`: a map `U → V` of open subsets
  is `C^n` when it agrees after the inclusions with a map `f` of class `C^n` on `U`.
* `ContMDiff.restrictPreimage`: the restriction `f⁻¹(U) → U` of a `C^n` map to the preimage
  of an open subset is `C^n`.
* `ContinuousMap.contMDiff_restrictSection`: a local `C^n` section over an open subset of the
  base gives a `C^n` section of the restricted projection.
* `ContMDiffAt.extend_subtypeVal`, `TauCeti.contMDiffAt_extend_subtypeVal_iff`,
  `ContDiffOn.contMDiff_comp_subtypeVal`, and `ContMDiff.exists_contDiffOn_extend`: an extension
  to `M` of a map on an open submanifold is `C^n` at a point of the submanifold exactly when the
  map is, a `ContDiffOn` map on an open subset of a normed space restricts to a `ContMDiff` map
  on the submanifold, and conversely a `ContMDiff` map on an open subset of a normed space has
  an ambient representative `ContDiffOn` on that subset.
* `ContMDiff.extend_one_of_mulTSupport_subset`, `ContMDiff.extend_zero_of_tsupport_subset`,
  `ContMDiff.extend_prodMap_subtypeVal_one`, and `ContMDiff.extend_prodMap_subtypeVal_zero`: global
  `C^n` extension by `1` (or `0`) of a `C^n` map on an open submanifold whose topological support
  lies in the submanifold, and of a `C^n` family `U × N → M'` trivial outside a closed subset of
  `U` in the first factor.
* `OpenPartialHomeomorph.liftOpenEmbedding_mem_maximalAtlas`: a chart of the maximal `C^n` atlas
  of an open submanifold `U ⊆ M`, extended along the inclusion, lies in the maximal `C^n` atlas of
  `M`.
* `TopologicalSpace.Opens.contMDiffAt_retraction`: the retraction of `M` onto an open subset `U`,
  the identity on `U` and constant off `U`, is `C^n` near every point of `U`.
* `TopologicalSpace.Opens.contMDiffOn_convexSegment`: the affine segment in a convex open subset
  of a normed real space is smooth on `[0, 1]` at every regularity.

## References

* Used to lift ambient curves (e.g. straight segments) to `C¹` curves in open submanifolds;
  see `TauCeti.Geometry.Manifold.Riemannian.Convex`.
-/

public section

open ChartedSpace Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω}

/-- A map into an open submanifold is `C^n` within a set at a point iff its composition with the
inclusion is, at every regularity: smoothness is a local invariant property and the charts agree. -/
@[simp]
theorem ContMDiffWithinAt.subtypeVal_comp_iff (U : Opens M') (f : M → U) (s : Set M)
    (x : M) :
    ContMDiffWithinAt I I' n (Subtype.val ∘ f) s x ↔ ContMDiffWithinAt I I' n f s x :=
  liftPropWithinAt_subtypeVal_comp_iff ..

/-- A map into an open submanifold is `C^n` at a point iff its composition with the inclusion
is, at every regularity. -/
@[simp]
theorem ContMDiffAt.subtypeVal_comp_iff (U : Opens M') (f : M → U) (x : M) :
    ContMDiffAt I I' n (Subtype.val ∘ f) x ↔ ContMDiffAt I I' n f x :=
  ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ x

/-- A map into an open submanifold is `C^n` on a set iff its composition with the inclusion is,
at every regularity. -/
@[simp]
theorem ContMDiffOn.subtypeVal_comp_iff (U : Opens M') (f : M → U) (s : Set M) :
    ContMDiffOn I I' n (Subtype.val ∘ f) s ↔ ContMDiffOn I I' n f s :=
  ⟨fun h a ha => (ContMDiffWithinAt.subtypeVal_comp_iff U f s a).mp (h a ha),
   fun h a ha => (ContMDiffWithinAt.subtypeVal_comp_iff U f s a).mpr (h a ha)⟩

/-- A map into an open submanifold is `C^n` iff its composition with the inclusion is, at every
regularity. -/
@[simp]
theorem ContMDiff.subtypeVal_comp_iff (U : Opens M') (f : M → U) :
    ContMDiff I I' n (Subtype.val ∘ f) ↔ ContMDiff I I' n f :=
  ⟨fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mp (h _),
   fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mpr (h _)⟩

end TauCeti

section Extend

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω}

/-- A map `g : U → V` of open subsets that agrees with `f : M → M'` after the inclusions is
`C^n` if `f` is `C^n` on `U`. -/
theorem ContMDiffOn.restrict_of_val_eq {U : Opens M} {V : Opens M'} {f : M → M'} {g : U → V}
    (hf : ContMDiffOn I I' n f U) (hfg : ∀ x, (g x : M') = f x) : ContMDiff I I' n g :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff V g).1
    ((hf.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property).congr hfg)

/-- The restriction `f⁻¹(U) → U` of a `C^n` map `f` to the preimage of an open subset `U` of its
target is `C^n`, at every regularity. -/
theorem ContMDiff.restrictPreimage {f : M → M'} (hf : ContMDiff I I' n f) (U : Opens M') :
    ContMDiff (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) (M' := U) I I' n
      ((U : Set M').restrictPreimage f) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff
    (M := (⟨f ⁻¹' U, U.isOpen.preimage hf.continuous⟩ : Opens M)) U
    ((U : Set M').restrictPreimage f)).1 (hf.comp contMDiff_subtypeVal)

/-- A section of a continuous projection `p`, of class `C^n` on an open subset `V` of the base,
gives a `C^n` section of the restriction of `p` to the preimage of `V`. -/
theorem ContinuousMap.contMDiff_restrictSection (p : C(M, M')) {V : Opens M'} {s : M' → M}
    (hsm : ContMDiffOn I' I n s V) (hs : ∀ b ∈ V, p (s b) = b) :
    ContMDiff (M := V) (M' := V.comap p) I' I n (Set.restrictSection p hs) :=
  hsm.restrict_of_val_eq (V := V.comap p) (Set.val_restrictSection_apply p hs)

/-- A map `g : U → V` of open subsets that restricts a `C^n` map `f : M → M'` (that is,
`(g x : M') = f x`) is `C^n`, at every regularity. -/
theorem ContMDiff.restrict_of_val_eq {U : Opens M} {V : Opens M'} {f : M → M'} {g : U → V}
    (hf : ContMDiff I I' n f) (hfg : ∀ x, (g x : M') = f x) : ContMDiff I I' n g :=
  hf.contMDiffOn.restrict_of_val_eq hfg

/-- **Extending a map from an open submanifold.** If `g : U → M'` is `C^n` at a point `x` of the
open set `U`, then any extension of `g` to all of `M`, for instance by zero, is `C^n` at `x`: it
agrees with `g` on the neighbourhood `U` of `x`. -/
theorem ContMDiffAt.extend_subtypeVal {U : Opens M} {g : U → M'} {x : U}
    (hg : ContMDiffAt I I' n g x) (e : M → M') :
    ContMDiffAt I I' n (Subtype.val.extend g e) x := by
  rw [← contMDiffAt_subtype_iff]
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  exact Subtype.val_injective.extend_apply g e z

/-- A map on an open submanifold `U` is `C^n` at a point of `U` exactly when any of its extensions
to all of `M` is. -/
theorem TauCeti.contMDiffAt_extend_subtypeVal_iff {U : Opens M} {g : U → M'} {x : U} (e : M → M') :
    ContMDiffAt I I' n (Subtype.val.extend g e) x ↔ ContMDiffAt I I' n g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.extend_subtypeVal e⟩
  rw [← contMDiffAt_subtype_iff] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    (Subtype.val_injective.extend_apply g e z).symm)

/-- If `g : E → E'` is `C^n` on an open subset `U` of a normed space `E`, then its restriction
`g ∘ Subtype.val : U → E'` to the open submanifold `U` is `C^n`. -/
theorem ContDiffOn.contMDiff_comp_subtypeVal {U : Opens E} {g : E → E'}
    (hg : ContDiffOn 𝕜 n g (U : Set E)) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n (g ∘ (Subtype.val : U → E)) :=
  (contMDiffOn_iff_contDiffOn.2 hg).comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property

/-- A `C^n` map `g : U → E'` on an open subset `U` of a normed space `E` has an ambient
representative `g' : E → E'` that is `C^n` on `U` and agrees with `g` on `U`. -/
theorem ContMDiff.exists_contDiffOn_extend {U : Opens E} {g : U → E'}
    (hg : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n g) :
    ∃ g' : E → E', ContDiffOn 𝕜 n g' (U : Set E) ∧ ∀ z : U, g' z = g z :=
  ⟨Subtype.val.extend g 0,
    fun x hx ↦ (contMDiffAt_iff_contDiffAt.1 ((hg ⟨x, hx⟩).extend_subtypeVal 0)).contDiffWithinAt,
    fun z ↦ Subtype.val_injective.extend_apply g 0 z⟩

/-- If the topological multiplicative support of `Subtype.val.extend g 1` is contained in the open
set `U` and `g : U → M'` is `C^n`, then `Subtype.val.extend g 1` is `C^n` on all of `M`. -/
@[to_additive /-- If the topological support of `Subtype.val.extend g 0` is contained in the open
set `U` and `g : U → M'` is `C^n`, then `Subtype.val.extend g 0` is `C^n` on all of `M`. -/]
theorem ContMDiff.extend_one_of_mulTSupport_subset [One M'] {U : Opens M} {g : U → M'}
    (hg : ContMDiff I I' n g) (hsupp : mulTSupport (Subtype.val.extend g 1) ⊆ (U : Set M)) :
    ContMDiff I I' n (Subtype.val.extend g 1) :=
  contMDiff_of_mulTSupport fun x hx ↦ (hg ⟨x, hsupp hx⟩).extend_subtypeVal 1

/-- **Gluing a map along an open submanifold.** If `f : M → M'` is `C^n` on an open set `U` and
constant off a closed subset `K ⊆ U`, then `f` is `C^n`. -/
theorem ContMDiff.of_comp_subtypeVal_of_eqOn_compl {U : Opens M} {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) {f : M → M'} (hf : ContMDiff I I' n fun x : U ↦ f x) {a : M'}
    (ha : EqOn f (fun _ ↦ a) Kᶜ) : ContMDiff I I' n f :=
  contMDiff_of_contMDiffOn_union_of_isOpen
    (fun x hx ↦ (contMDiffAt_subtype_iff.1 (hf ⟨x, hx⟩)).contMDiffWithinAt)
    (contMDiffOn_const.congr ha)
    (eq_univ_of_forall fun x ↦ (em (x ∈ K)).imp (fun h ↦ hKU h) id) U.isOpen hK.isOpen_compl

/-- **Extending a smooth family from an open submanifold.** If `g : U × N → M'` is `C^n` on the
product of an open subset `U ⊆ M` with a manifold `N` and equals `1` outside `s ×ˢ univ` for a
closed set `s ⊆ U`, then extending `g` by `1` outside `U ×ˢ univ` yields a `C^n` map on `M × N`. -/
@[to_additive ContMDiff.extend_prodMap_subtypeVal_zero
/-- **Extending a smooth family by zero from an open submanifold.** If `g : U × N → M'` is `C^n` on
the product of an open subset `U ⊆ M` with a manifold `N` and vanishes outside `s ×ˢ univ` for a
closed set `s ⊆ U`, then extending `g` by `0` outside `U ×ˢ univ` yields a `C^n` map on
`M × N`. -/]
theorem ContMDiff.extend_prodMap_subtypeVal_one
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] [One M']
    {U : Opens M} {s : Set M} (hs : IsClosed s) (hsU : s ⊆ U) {g : U × N → M'}
    (hg : ContMDiff (I.prod I'') I' n g)
    (hsupp : ∀ x : U, (x : M) ∉ s → ∀ y : N, g (x, y) = 1) :
    ContMDiff (I.prod I'') I' n ((Prod.map (Subtype.val : U → M) id).extend g 1) := by
  let V : Opens (M × N) := ⟨(U : Set M) ×ˢ univ, U.isOpen.prod isOpen_univ⟩
  let g' : V → M' := fun v ↦ g (⟨v.val.1, v.property.1⟩, v.val.2)
  have hπ₁ : ContMDiff (I.prod I'') I n (fun v : V ↦ (⟨v.val.1, v.property.1⟩ : U)) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 (contMDiff_fst.comp contMDiff_subtypeVal)
  have hg' : ContMDiff (I.prod I'') I' n g' :=
    hg.comp (hπ₁.prodMk (contMDiff_snd.comp contMDiff_subtypeVal))
  have hext : (Prod.map (Subtype.val : U → M) id).extend g 1 = Subtype.val.extend g' 1 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ U
    · exact ((Subtype.val_injective.prodMap Function.injective_id).extend_apply g 1
        (⟨x, hx⟩, y)).trans (Subtype.val_injective.extend_apply g' 1 ⟨(x, y), hx, trivial⟩).symm
    · rw [Function.extend_prodMap_subtypeVal_eq g 1 y fun hxU ↦ (hx hxU).elim,
        Function.extend_subtypeVal_eq g' 1 fun hxy ↦ (hx hxy.1).elim]
  rw [hext]
  refine hg'.extend_one_of_mulTSupport_subset (Subset.trans (b := s ×ˢ univ)
    (closure_minimal (fun ⟨x, y⟩ hr ↦ ⟨?_, trivial⟩) (hs.prod isClosed_univ))
    (prod_mono hsU Subset.rfl))
  by_contra hxs
  exact hr (hext ▸ Function.extend_prodMap_subtypeVal_eq g 1 y fun hxU ↦ hsupp ⟨x, hxU⟩ hxs y)

end Extend

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- **Charts of an open submanifold are charts of the manifold.** A chart `e` of the maximal `C^n`
atlas of an open subset `U ⊆ M`, extended along the inclusion `U → M`
(`OpenPartialHomeomorph.liftOpenEmbedding`), lies in the maximal `C^n` atlas of `M`. -/
theorem OpenPartialHomeomorph.liftOpenEmbedding_mem_maximalAtlas [IsManifold I n M]
    {U : Opens M} {e : OpenPartialHomeomorph U H} (he : e ∈ IsManifold.maximalAtlas I n U) :
    e.liftOpenEmbedding U.isOpenEmbedding' ∈ IsManifold.maximalAtlas I n M := by
  refine e.liftOpenEmbedding U.isOpenEmbedding' |>.mem_maximalAtlas_of_contMDiffOn ?_
    (contMDiff_subtypeVal.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  -- On `U` the extended chart is `e`, which is `C^n` on its source.
  rintro _ ⟨x, hx, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [← contMDiffAt_subtype_iff]
  exact (contMDiffAt_of_mem_maximalAtlas he hx).congr_of_eventuallyEq
    (.of_forall fun z ↦ e.liftOpenEmbedding_apply U.isOpenEmbedding')

end Chart

namespace TopologicalSpace.Opens

section Retraction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- **The retraction onto an open submanifold.** Near a point of an open subset `U`, the map of `M`
onto `U` which is the identity on `U` and sends the rest of `M` to a point `x₀` is `C^n`, at every
regularity: near the point it is the identity of `M` read in `U`. -/
theorem contMDiffAt_retraction (U : Opens M) [DecidablePred (· ∈ U)] (x₀ : U) {y : M}
    (hy : y ∈ U) : ContMDiffAt I I n (fun z ↦ if hz : z ∈ U then (⟨z, hz⟩ : U) else x₀) y := by
  refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff U _ y).mp ?_
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds hy] with y' (hy' : y' ∈ U)
  simp [hy']

end Retraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (U : Opens F) {n : ℕ∞ω}

/-- The clamped affine segment in a convex open subset is `C^n` on `[0, 1]` for every `n`. -/
theorem contMDiffOn_convexSegment (hU : Convex ℝ (U : Set F)) (x y : U) :
    ContMDiffOn (M' := U) 𝓘(ℝ, ℝ) 𝓘(ℝ, F) n
      ((U : Set F).convexSegment hU x y) (Icc 0 1) := by
  apply (TauCeti.ContMDiffOn.subtypeVal_comp_iff U _ (Icc 0 1)).mp
  apply ContMDiffOn.congr _ ((U : Set F).convexSegment_val_eqOn hU x y)
  exact contMDiffOn_iff_contDiffOn.mpr (AffineMap.contDiff_lineMap _ _).contDiffOn

end TopologicalSpace.Opens
