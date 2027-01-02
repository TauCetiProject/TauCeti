/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Instances.Real.IcoScale
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Global collar data

This file records the global object supplied by a collar theorem.  Local collar charts are useful
for proving the theorem, but gluing constructions need one map on the whole boundary.  The
definition is deliberately topological and independent of a choice of manifold model; smooth and
PL collar theorems can add the corresponding regularity to the same data.

The parameter is the half-open interval `[0,1)`.  Thus a collar is an open embedding of
`N × Ico 0 1` whose zero slice is the given embedding.  The small API below is the part consumed by
gluing: restriction along an open subset of the boundary, shrinking a collar until its part
above a point lies in a given neighbourhood (`TauCeti.IsCollar.exists_isCollar_forall_mem`), and
the injectivity and zero-slice consequences, and the density of the complement of the boundary
(`TauCeti.IsCollared.dense_compl_range`).  Separately, `TauCeti.IsCollared.subtypeVal_range`
collars the inclusion of the image of a collared map, so that the boundary can be collared as a
subset, as for the boundary fundamental class; `TauCeti.IsCollared.subtypeVal_compl_range` says the
same of the complement of the interior, and `TauCeti.IsCollared.of_homeomorph` transports
the collar of a subset along a homeomorphism. Locally, `IsOpen.exists_isCollar_of_homeomorph`
pulls a collar of a subset of a model back along a chart, as a local collar in Brown's sense.

The collar-neighborhood formulation follows J. Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Theorem 9.25; this declaration is its topological abstraction.  The API adapts the existing
`TauCeti.Geometry.Manifold.LocallyFlat.Bicollar` formalization by replacing `ℝ` with `Ico 0 1`.

The file also defines M. Brown's local notion, `TauCeti.IsLocallyCollared`: every point has an
open neighbourhood on which the map is collared, by a collar meeting the image of the map only in
its zero slice (`TauCeti.IsLocallyCollaredAt`, the condition at one point). A local collar of a
subset can be read through an open embedding of the ambient space
(`TauCeti.IsLocallyCollaredAt.subtypeVal_of_preimage`), and the inclusion of a subset `T` is
locally collared at a point exactly when a part of `T` around it is collared as a subset, by a
collar meeting `T` only in its zero slice (`TauCeti.isLocallyCollaredAt_subtypeVal_iff`); such a
part is open in `T` (`TauCeti.IsCollar.isOpen_preimage_range_of_forall`).  Brown's
theorem that
local collars assemble into a global one is in `TauCeti.Geometry.Manifold.Boundary.Collar.Brown`.
-/

public section

namespace TauCeti

open Set Topology

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {f : N → M} {c : N × Ico (0 : ℝ) 1 → M}

/-- A global collar of `f` is an open embedding of the boundary times `[0,1)` whose zero slice is
`f`.  The parameter is a subtype, so the endpoint `1` is excluded by construction. -/
structure IsCollar (f : N → M) (c : N × Ico (0 : ℝ) 1 → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  apply_zero : ∀ x, c (x, ⟨0, by norm_num⟩) = f x

/-- A map admits a global collar. -/
def IsCollared (f : N → M) : Prop := ∃ c, IsCollar f c

/-- The end point `0` of `[0, 1)` is collared in `[0, 1)`, by the projection
`{0} × [0, 1) → [0, 1)`. -/
theorem isCollared_subtypeVal_singleton_zero :
    IsCollared (Subtype.val : ({⟨0, by norm_num⟩} : Set (Ico (0 : ℝ) 1)) → Ico (0 : ℝ) 1) :=
  ⟨Homeomorph.uniqueProd _ _, (Homeomorph.uniqueProd _ _).isOpenEmbedding,
    fun z ↦ (mem_singleton_iff.1 z.property).symm⟩

/-- The identity map on the product is the canonical collar of its zero slice. -/
theorem isCollar_prodMkLeft :
    IsCollar ((fun x : N => (x, ⟨0, by norm_num⟩)) : N → N × Ico (0 : ℝ) 1)
      (id : N × Ico (0 : ℝ) 1 → N × Ico (0 : ℝ) 1) :=
  ⟨.id, fun _ => rfl⟩

/-- The canonical product zero slice admits a collar. -/
theorem isCollared_prodMkLeft :
    IsCollared ((fun x : N => (x, ⟨0, by norm_num⟩)) : N → N × Ico (0 : ℝ) 1) :=
  ⟨_, isCollar_prodMkLeft⟩

/-- An existential collar is precisely a map together with collar data. -/
theorem isCollared_iff : IsCollared f ↔ ∃ c, IsCollar f c := Iff.rfl

/-- A map out of an empty space, such as the inclusion of an empty boundary, is collared by the
empty map. -/
theorem isCollared_of_isEmpty [IsEmpty N] (f : N → M) : IsCollared f :=
  ⟨fun p ↦ isEmptyElim p.1, IsOpenEmbedding.of_isEmpty _, fun x ↦ isEmptyElim x⟩

namespace IsCollar

variable (h : IsCollar f c)
include h

/-- A collar witness implies that its boundary map admits a collar. -/
theorem isCollared : IsCollared f := ⟨c, h⟩

/-- The boundary map of a global collar is an embedding. -/
theorem isEmbedding : IsEmbedding f :=
  funext h.apply_zero ▸ h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)

/-- The boundary map of a global collar is injective. -/
theorem injective : Function.Injective f := h.isEmbedding.injective

/-- The boundary map of a global collar is continuous. -/
theorem continuous : Continuous f := h.isEmbedding.continuous

/-- The boundary image lies in the image of the collar map. -/
theorem range_subset_range : range f ⊆ range c := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, ⟨0, by norm_num⟩), h.apply_zero x⟩

/-- The zero slice of a collar has exactly the boundary image as its range. -/
theorem image_prod_singleton_zero :
    c '' (univ ×ˢ ({⟨0, by norm_num⟩} : Set (Ico (0 : ℝ) 1))) = range f := by
  rw [Set.prod_singleton, Set.image_image, Set.image_univ]
  exact congrArg Set.range (funext h.apply_zero)

/-- The collar map's preimage of the boundary is exactly its zero slice. -/
@[simp] theorem preimage_range :
    c ⁻¹' range f = univ ×ˢ ({⟨0, by norm_num⟩} : Set (Ico (0 : ℝ) 1)) := by
  rw [← h.image_prod_singleton_zero, h.isOpenEmbedding.injective.preimage_image]

/-- A point `c p` of the collar lies on the boundary `f(N)` exactly when its depth is `0`. -/
theorem apply_mem_range_iff {p : N × Ico (0 : ℝ) 1} : c p ∈ range f ↔ (p.2 : ℝ) = 0 :=
  -- `c p ∈ range f` is `p ∈ c ⁻¹' range f` by definition of the preimage.
  (Set.ext_iff.1 h.preimage_range p).trans ⟨fun hp ↦ congrArg Subtype.val hp.2,
    fun hp ↦ ⟨trivial, Subtype.ext hp⟩⟩

/-- If a collar `c` of `f` meets a set `T` only in its zero slice, then `T` meets the open range of
`c` exactly in the range of `f`, so the range of `f` is open in `T`. -/
theorem isOpen_preimage_range_of_forall {T : Set M} (hT : ∀ q, c q ∈ T → (q.2 : ℝ) = 0) :
    IsOpen ((↑) ⁻¹' range f : Set T) := by
  convert h.isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal using 1
  ext w
  refine ⟨fun hw ↦ h.range_subset_range hw, ?_⟩
  rintro ⟨q, hq⟩
  rw [mem_preimage, ← hq]
  exact h.apply_mem_range_iff.2 (hT q (hq ▸ w.property))

/-- **The complement of a collared image is dense.** Every point `f z` is the limit of the points
`c (z, t)` of the collar as `t → 0`, which lie off `f(N)` for `t > 0`. So the interior of a
manifold with collared boundary is dense in it. -/
theorem dense_compl_range : Dense (range f)ᶜ := by
  open Filter in
  intro x
  by_cases hx : x ∈ range f
  swap
  · exact subset_closure hx
  obtain ⟨z, rfl⟩ := hx
  -- The points `c (z, 1 / (k + 2))` of the collar lie off `range f` and tend to `c (z, 0) = f z`.
  have ht (k : ℕ) : 1 / ((k : ℝ) + 2) ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  have hlim : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 2), ht k⟩ : Ico (0 : ℝ) 1)) atTop
      (𝓝 ⟨0, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  rw [← h.apply_zero z]
  refine mem_closure_of_tendsto
    ((h.isOpenEmbedding.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hlim))
    (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, mem_compl_iff, h.apply_mem_range_iff]
  positivity

/-- **The collar of depth at most `t < 1` is compact** when the boundary parameter space is. -/
theorem isCompact_image_le [CompactSpace N] {t : ℝ} (ht : t < 1) :
    IsCompact (c '' {p | (p.2 : ℝ) ≤ t}) := by
  have hI : IsCompact (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc 0 t) :=
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun s hs ↦
      ⟨⟨s, hs.1, hs.2.trans_lt ht⟩, rfl⟩
  have : {p : N × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ t} =
      univ ×ˢ (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc 0 t) :=
    ext fun p ↦ by simp [p.2.property.1]
  rw [this]
  exact (isCompact_univ.prod hI).image h.isOpenEmbedding.continuous

/-- Pulling back the boundary parameter along an open embedding preserves collar data. -/
theorem comp_isOpenEmbedding {e : P → N} (he : IsOpenEmbedding e) :
    IsCollar (f ∘ e) (c ∘ Prod.map e id) :=
  ⟨h.isOpenEmbedding.comp (he.prodMap .id), fun x => h.apply_zero (e x)⟩

/-- A collar restricted along a map of base spaces meets the original boundary in the image of
the restricted base. -/
theorem range_comp_prodMap_inter_range {A : Type*} (e : A → N) :
    range (c ∘ Prod.map e id) ∩ range f = range (f ∘ e) := by
  ext x
  constructor
  · rintro ⟨⟨⟨a, t⟩, rfl⟩, hx⟩
    have ht : t = ⟨0, by norm_num⟩ := Subtype.ext (h.apply_mem_range_iff.mp hx)
    subst t
    exact ⟨a, (h.apply_zero (e a)).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨(a, ⟨0, by norm_num⟩), h.apply_zero (e a)⟩, mem_range_self _⟩

/-- Restrictions of the same collar along maps with disjoint base images have disjoint
images. -/
theorem disjoint_range_comp_prodMap {A B : Type*} {e : A → N} {e' : B → N}
    (he : Disjoint (range e) (range e')) :
    Disjoint (range (c ∘ Prod.map e id)) (range (c ∘ Prod.map e' id)) := by
  simp only [range_comp, range_prodMap, range_id]
  exact (Set.disjoint_image_iff h.isOpenEmbedding.injective).mpr (disjoint_prod.mpr (Or.inl he))

/-- Reparametrizing the depth coordinate by an open embedding that fixes zero preserves a
collar. -/
theorem reparam_isOpenEmbedding {e : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1}
    (he : IsOpenEmbedding e) (he_zero : e ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩) :
    IsCollar f (c ∘ Prod.map id e) :=
  ⟨h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap he), fun x => by
    simp [he_zero, h.apply_zero]⟩

/-- Shrinking the depth of a collar by a factor in `(0,1]` preserves collar data. -/
theorem scale (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsCollar f (c ∘ Prod.map id fun t : Ico (0 : ℝ) 1 =>
      ⟨r * t, mul_nonneg hr.1.le t.property.1,
        (mul_le_of_le_one_left t.property.1 hr.2).trans_lt t.property.2⟩) := by
  -- `t ↦ r * t` is the scaling `[0, 1) ≃ₜ [0, r)` followed by the inclusion of the open set
  -- `[0, r)` of depths below `r`.
  have hincl :
      IsOpenEmbedding (inclusion (Ico_subset_Ico_right hr.2 : Ico (0 : ℝ) r ⊆ Ico 0 1)) := by
    refine ⟨.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (isOpen_Iio (a := r)).preimage continuous_subtypeVal using 1
    ext y
    exact and_iff_right y.property.1
  refine h.reparam_isOpenEmbedding ?_ (Subtype.ext (mul_zero r))
  convert hincl.comp (icoScale hr.1).isOpenEmbedding with t
  exact (coe_icoScale hr.1 t).symm

/-- A collar can be shrunk (`TauCeti.IsCollar.scale`) so that the collar above a given point `z`
lies in a prescribed open neighbourhood `V` of `f z`. -/
theorem exists_isCollar_forall_mem {V : Set M} (hV : IsOpen V) {z : N} (hz : f z ∈ V) :
    ∃ c' : N × Ico (0 : ℝ) 1 → M, IsCollar f c' ∧ ∀ t, c' (z, t) ∈ V := by
  obtain ⟨r, hr, hr₁, hrV⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ t : Ico (0 : ℝ) 1, (t : ℝ) < r → c (z, t) ∈ V := by
    have hcont : Continuous fun t : Ico (0 : ℝ) 1 ↦ c (z, t) :=
      h.isOpenEmbedding.continuous.comp (by fun_prop)
    have h0 : c (z, ⟨0, by norm_num⟩) ∈ V := by rw [h.apply_zero]; exact hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds h0))
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun t ht ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    exact ht.trans_le (min_le_left _ _)
  -- Scaling the depth by `r` keeps the collar above `z` below depth `r`.
  exact ⟨_, h.scale r ⟨hr, hr₁⟩, fun t ↦ hrV _ ((mul_lt_iff_lt_one_right hr).2 t.property.2)⟩

/-- Reparametrizing the boundary of a collar by a homeomorphism preserves it. -/
theorem comp_homeomorph (e : P ≃ₜ N) :
    IsCollar (f ∘ e) (c ∘ Prod.map e id) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding

/-- Open embeddings of the ambient space carry collars to collars. -/
theorem isOpenEmbedding_comp {g : M → P} (hg : IsOpenEmbedding g) :
    IsCollar (g ∘ f) (g ∘ c) :=
  ⟨hg.comp h.isOpenEmbedding, fun x => congrArg g (h.apply_zero x)⟩

/-- An open partial homeomorphism `e` carries a collar inside its source to a collar: `e ∘ c` is a
collar of `e ∘ f`. Applied to `e.symm`, this moves a collar inside the target of a chart of a
manifold into the manifold. -/
theorem openPartialHomeomorph_comp (e : OpenPartialHomeomorph M P) (hc : range c ⊆ e.source) :
    IsCollar (e ∘ f) (e ∘ c) :=
  ⟨e.isOpenEmbedding_comp h.isOpenEmbedding hc, fun x ↦ congrArg e (h.apply_zero x)⟩

/-- Restricting a collar along an open subset of its base preserves collar data. -/
theorem restrict {U : Set N} (hU : IsOpen U) :
    IsCollar (f ∘ ((↑) : U → N))
      (c ∘ Prod.map ((↑) : U → N) id) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

end IsCollar

namespace IsCollared

/-- A map admitting a collar is an embedding. -/
theorem isEmbedding (h : IsCollared f) : IsEmbedding f :=
  let ⟨_, hc⟩ := h; hc.isEmbedding

/-- The complement of the image of a collared map is dense
(`TauCeti.IsCollar.dense_compl_range`). -/
theorem dense_compl_range (h : IsCollared f) : Dense (range f)ᶜ :=
  let ⟨_, hc⟩ := h; hc.dense_compl_range

/-- Precomposing a collared map with an open embedding preserves the existence of a collar. -/
theorem comp_isOpenEmbedding (h : IsCollared f) {e : P → N} (he : IsOpenEmbedding e) :
    IsCollared (f ∘ e) :=
  let ⟨_, hc⟩ := h; (hc.comp_isOpenEmbedding he).isCollared

/-- A collared map remains collared on every open subset of its domain. -/
theorem restrict (h : IsCollared f) {U : Set N} (hU : IsOpen U) :
    IsCollared (f ∘ ((↑) : U → N)) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- Open embeddings of the ambient space preserve the existence of a collar. -/
theorem isOpenEmbedding_comp {g : M → P} (h : IsCollared f) (hg : IsOpenEmbedding g) :
    IsCollared (g ∘ f) :=
  let ⟨_, hc⟩ := h; (hc.isOpenEmbedding_comp hg).isCollared

/-- Reparametrizing the domain by a homeomorphism preserves the existence of a collar. -/
theorem comp_homeomorph (h : IsCollared f) (e : P ≃ₜ N) : IsCollared (f ∘ e) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding

/-- If `f` is collared, so is the inclusion of its image: a collared map is an embedding, so it
identifies its domain with its image. -/
theorem subtypeVal_range (h : IsCollared f) : IsCollared (Subtype.val : range f → M) := by
  have hf : f ∘ h.isEmbedding.toHomeomorph.symm = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val (h.isEmbedding.toHomeomorph.apply_symm_apply y)
  exact hf ▸ h.comp_homeomorph h.isEmbedding.toHomeomorph.symm

/-- If the range of `ι` is the complement of the range of a collared map, then the inclusion of
the complement of the range of `ι` is collared. -/
theorem subtypeVal_compl_range {X : Type*} {ι : X → M} (h : IsCollared f)
    (hι : range ι = (range f)ᶜ) : IsCollared (Subtype.val : ↥((range ι)ᶜ : Set M) → M) := by
  rw [hι, compl_compl]
  exact h.subtypeVal_range

/-- **A collar of a subset transports along a homeomorphism.** If `Ψ : P ≃ₜ M` carries a subset
`A` of `P` onto a subset `B` of `M` and the inclusion of `B` is collared, so is the inclusion of
`A`. -/
theorem of_homeomorph {A : Set P} {B : Set M} (Ψ : P ≃ₜ M) (hAB : ∀ x, x ∈ A ↔ Ψ x ∈ B)
    (h : IsCollared (Subtype.val : B → M)) : IsCollared (Subtype.val : A → P) := by
  convert (h.comp_homeomorph (Ψ.subtype hAB)).isOpenEmbedding_comp Ψ.symm.isOpenEmbedding using 1
  funext w
  simp only [Function.comp_apply, Homeomorph.subtype_apply_coe, Homeomorph.symm_apply_apply]

end IsCollared

/-- A map `f : N → M` is **locally collared at** a point `x` of `N` if `x` has an open
neighbourhood `U` such that the restriction of `f` to `U` admits a collar `c : U × [0, 1) → M` whose
points of positive depth avoid the image of `f`. This is the condition at one point in M. Brown's
definition of a locally collared map, `TauCeti.IsLocallyCollared`. -/
def IsLocallyCollaredAt (f : N → M) (x : N) : Prop :=
  ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → M,
    IsCollar (f ∘ ((↑) : U → N)) c ∧ ∀ p, c p ∈ range f → (p.2 : ℝ) = 0

/-- A map is locally collared at `x` exactly when `x` has an open neighbourhood `U` on which the
restriction of the map has a collar whose only points in the image of the map are those of depth
zero. -/
theorem isLocallyCollaredAt_iff {x : N} : IsLocallyCollaredAt f x ↔
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → M,
      IsCollar (f ∘ ((↑) : U → N)) c ∧ ∀ p, c p ∈ range f → (p.2 : ℝ) = 0 :=
  Iff.rfl

/-- A map `f : N → M` is **locally collared** if every point of `N` has an open neighbourhood `U`
such that the restriction of `f` to `U` admits a collar `c : U × [0, 1) → M` whose points of
positive depth avoid the image of `f`, so that the collar takes values in `(M \ f(N)) ∪ f(U)`.
This is M. Brown's definition of a locally collared subset: `f(U)` is collared in
`(M \ f(N)) ∪ f(U)`. -/
def IsLocallyCollared (f : N → M) : Prop :=
  ∀ x, IsLocallyCollaredAt f x

/-- A map is locally collared exactly when every point has an open neighbourhood `U` on which the
restriction of the map has a collar whose only points in the image of the map are those of depth
zero. -/
theorem isLocallyCollared_iff : IsLocallyCollared f ↔
    ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → M,
      IsCollar (f ∘ ((↑) : U → N)) c ∧ ∀ p, c p ∈ range f → (p.2 : ℝ) = 0 :=
  Iff.rfl

/-- A locally collared map is locally collared at every point. -/
theorem IsLocallyCollared.isLocallyCollaredAt (h : IsLocallyCollared f) (x : N) :
    IsLocallyCollaredAt f x :=
  h x

/-- A collared map is locally collared: the global collar serves as a local collar everywhere. -/
theorem IsCollared.isLocallyCollared (h : IsCollared f) : IsLocallyCollared f := by
  obtain ⟨c, hc⟩ := h
  exact fun x => ⟨univ, isOpen_univ, mem_univ x, _, hc.restrict isOpen_univ,
    fun p hp => congrArg Subtype.val (hc.preimage_range.subset hp).2⟩

/-- **A local collar from a chart onto a collared model.** Let `χ` be a homeomorphism from an open
set `O` of `M` onto a space `P`, carrying the points of `B` in `O` onto a subset `A` of `P`, and
let `c` be a collar of `A` in `P`. Then the points of `B` in `O` have a collar in `M` whose points
of positive depth lie outside `B`. -/
theorem _root_.IsOpen.exists_isCollar_of_homeomorph {B O : Set M} (hO : IsOpen O) (χ : O ≃ₜ P)
    {A : Set P} (hB : ∀ ρ : O, (ρ : M) ∈ B ↔ χ ρ ∈ A)
    {c : A × Ico (0 : ℝ) 1 → P} (hc : IsCollar (Subtype.val : A → P) c) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → M,
      IsCollar ((Subtype.val : B → M) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → M) → (q.2 : ℝ) = 0 := by
  -- Inside `O`, the points of `B` are collared: pull `c` back along `χ`.
  obtain ⟨c', hc'⟩ := IsCollared.of_homeomorph (A := {ρ : O | (ρ : M) ∈ B}) χ hB ⟨c, hc⟩
  -- The points of `B` in `O`, read as a subset of `O` rather than of `B`.
  let e : (Subtype.val ⁻¹' O : Set B) ≃ₜ {ρ : O | (ρ : M) ∈ B} :=
    Homeomorph.Set.preimageValComm B O
  have hcol := (hc'.isOpenEmbedding_comp hO.isOpenEmbedding_subtypeVal).comp_homeomorph e
  -- `e` only repackages subtype proofs, so both inclusions of `B ∩ O` into `M` agree.
  have hincl : (Subtype.val ∘ Subtype.val) ∘ e =
      (Subtype.val : B → M) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B) :=
    funext fun u ↦ congrArg (fun ρ ↦ (ρ.val : M)) (Homeomorph.Set.preimageValComm_apply B O u)
  refine ⟨_, hincl ▸ hcol, fun q ⟨b, hb⟩ ↦
    (hc'.apply_mem_range_iff (p := Prod.map e id q)).1 ⟨⟨_, ?_⟩, rfl⟩⟩
  -- A point of the collar on `B` lies in `B` inside `O`, so it has depth `0`.
  simp only [Function.comp_apply] at hb
  rw [mem_ofPred_eq, ← hb]
  exact b.property

/-- A locally collared map is continuous. -/
theorem IsLocallyCollared.continuous (h : IsLocallyCollared f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, hU, hxU, c, hc, -⟩ := h x
  exact (continuousOn_iff_continuous_domRestrict.2 hc.continuous).continuousAt (hU.mem_nhds hxU)

/-- **A local collar at one point survives precomposition with an open embedding.** Let
`e : P → N` be an open embedding. If `f` is locally collared at `e x`, then `f ∘ e` is locally
collared at `x`. -/
theorem IsLocallyCollaredAt.comp_isOpenEmbedding {e : P → N} {x : P}
    (h : IsLocallyCollaredAt f (e x)) (he : IsOpenEmbedding e) : IsLocallyCollaredAt (f ∘ e) x := by
  obtain ⟨U, hU, hxU, c, hc, hc0⟩ := h
  -- The image of `f ∘ e` lies in the image of `f`, so the old local collar condition applies.
  exact ⟨e ⁻¹' U, hU.preimage he.continuous, hxU, _,
    hc.comp_isOpenEmbedding (U.restrictPreimage_isOpenEmbedding he),
    fun p ⟨y, hy⟩ => hc0 _ ⟨e y, hy⟩⟩

/-- **A local collar at one point is carried along by an open embedding of the ambient space.**
Let `g : M → P` be an open embedding. If `f` is locally collared at `x`, then so is `g ∘ f`, by the
image of the local collar under `g`. -/
theorem IsLocallyCollaredAt.isOpenEmbedding_comp {g : M → P} {x : N}
    (h : IsLocallyCollaredAt f x) (hg : IsOpenEmbedding g) : IsLocallyCollaredAt (g ∘ f) x := by
  obtain ⟨U, hU, hxU, c, hc, hc0⟩ := h
  -- `g` is injective, so `g (c p) = g (f y)` forces `c p = f y`.
  exact ⟨U, hU, hxU, g ∘ c, hc.isOpenEmbedding_comp hg,
    fun p ⟨y, hy⟩ => hc0 p ⟨y, hg.injective hy⟩⟩

/-- **A local collar of a subset read through an open embedding.** Let `g : P → M` be an open
embedding, `A ⊆ M`, and `D = g⁻¹(A)`. If the inclusion of `D` into `P` is locally collared at `p`,
then the inclusion of `A` into `M` is locally collared at `q = g p`: the image under `g` of a local
collar of `D` is a local collar of `A`, whose points of positive depth avoid `A` since they lie
in the image of `g`. The preimage and the image point are given through the equations `hD` and
`hq`, so that the lemma applies to whatever form of `D` and `q` the caller has at hand. -/
theorem IsLocallyCollaredAt.subtypeVal_of_preimage {g : P → M} {A : Set M} {D : Set P}
    (hD : g ⁻¹' A = D) {p : D} {q : A} (hq : g p = q)
    (h : IsLocallyCollaredAt (Subtype.val : D → P) p) (hg : IsOpenEmbedding g) :
    IsLocallyCollaredAt (Subtype.val : A → M) q := by
  subst hD
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hqA⟩ := q
  dsimp only at hq
  subst hq
  obtain ⟨U, hU, hpU, c, hc, hc0⟩ := h
  have he := A.restrictPreimage_isOpenEmbedding hg
  -- The neighbourhood `U` of `p` in `g⁻¹(A)`, carried into `A`.
  let φ := he.isEmbedding.homeomorphImage U
  -- `homeomorphImage` is `IsEmbedding.toHomeomorph` of the restriction of `g` followed by
  -- `Homeomorph.setCongr`, and both leave the underlying points unchanged, so this holds by
  -- definition.
  have hφ (u : U) : ((φ u : A) : M) = g u := (rfl)
  have hincl : g ∘ ((Subtype.val ∘ ((↑) : U → g ⁻¹' A)) ∘ φ.symm) =
      Subtype.val ∘ ((↑) : A.restrictPreimage g '' U → A) := funext fun u ↦ by
    simp only [Function.comp_apply, ← hφ, Homeomorph.apply_symm_apply]
  refine ⟨_, he.isOpenMap U hU, ⟨⟨p, hp⟩, hpU, rfl⟩, g ∘ c ∘ Prod.map φ.symm id,
    hincl ▸ (hc.comp_homeomorph φ.symm).isOpenEmbedding_comp hg, fun q ⟨a, ha⟩ ↦ ?_⟩
  -- A point of the collar in `A` comes from a point of the old collar in `g⁻¹(A)`.
  refine hc0 (Prod.map φ.symm id q) ⟨⟨_, ?_⟩, rfl⟩
  simp only [Function.comp_apply] at ha
  rw [mem_preimage, ← ha]
  exact a.property

/-- **Local collars of a subset as collars of its parts.** The inclusion of a subset `T` of `M` is
locally collared at `z` exactly when some part `D` of `T` containing `z` is collared in `M`, as a
subset, by a collar whose points of positive depth lie outside `T`. Such a `D` is open in `T`
(`TauCeti.IsCollar.isOpen_preimage_range_of_forall`). -/
theorem isLocallyCollaredAt_subtypeVal_iff {T : Set M} {z : T} :
    IsLocallyCollaredAt (Subtype.val : T → M) z ↔
      ∃ D ⊆ T, (z : M) ∈ D ∧ ∃ c : D × Ico (0 : ℝ) 1 → M,
        IsCollar (Subtype.val : D → M) c ∧ ∀ q, c q ∈ T → (q.2 : ℝ) = 0 := by
  constructor
  · rintro ⟨U, -, hzU, c, hc, hc0⟩
    -- The open set `U` of `T`, carried into `M`.
    let φ := IsEmbedding.subtypeVal.homeomorphImage U
    refine ⟨Subtype.val '' U, image_subset_iff.2 fun w _ ↦ w.property, ⟨z, hzU, rfl⟩,
      c ∘ Prod.map φ.symm id, ?_, fun q hq ↦ hc0 _ ⟨⟨_, hq⟩, rfl⟩⟩
    convert hc.comp_homeomorph φ.symm using 1
    funext d
    rw [Function.comp_apply, Function.comp_apply,
      ← IsEmbedding.subtypeVal.homeomorphImage_apply_coe U, Homeomorph.apply_symm_apply]
  · rintro ⟨D, hDT, hzD, c, hc, hc0⟩
    have hDo : IsOpen ((↑) ⁻¹' D : Set T) := by
      simpa using hc.isOpen_preimage_range_of_forall hc0
    -- The open set `D` of `M`, read as an open subset of `T`.
    let ψ := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by rwa [Subtype.range_coe] : D ⊆ range (Subtype.val : T → M))
    refine ⟨((↑) : T → M) ⁻¹' D, hDo, hzD, c ∘ Prod.map ψ id, ?_,
      fun p ⟨y, hy⟩ ↦ hc0 _ (hy ▸ y.property)⟩
    convert hc.comp_homeomorph ψ using 1
    funext u
    exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange_apply_coe _ u).symm

namespace IsLocallyCollared

/-- Precomposing a locally collared map with an open embedding keeps it locally collared. -/
theorem comp_isOpenEmbedding (h : IsLocallyCollared f) {e : P → N} (he : IsOpenEmbedding e) :
    IsLocallyCollared (f ∘ e) :=
  fun x => (h (e x)).comp_isOpenEmbedding he

/-- Local collaring is inherited by the restriction to an open subset of the domain. -/
theorem restrict (h : IsLocallyCollared f) {U : Set N} (hU : IsOpen U) :
    IsLocallyCollared (f ∘ ((↑) : U → N)) :=
  h.comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- Local collaring is invariant under homeomorphisms of the domain. -/
theorem comp_homeomorph (h : IsLocallyCollared f) (e : P ≃ₜ N) :
    IsLocallyCollared (f ∘ e) :=
  h.comp_isOpenEmbedding e.isOpenEmbedding

/-- Local collars are carried along by open embeddings of the ambient space. -/
theorem isOpenEmbedding_comp {g : M → P} (h : IsLocallyCollared f) (hg : IsOpenEmbedding g) :
    IsLocallyCollared (g ∘ f) :=
  fun x => (h x).isOpenEmbedding_comp hg

end IsLocallyCollared

end TauCeti
