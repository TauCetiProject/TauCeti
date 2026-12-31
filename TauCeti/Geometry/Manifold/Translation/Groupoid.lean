/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.SMulGroupoid.Basic
public import TauCeti.Topology.Algebra.ConstMulAction.TypeTags
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# The translation groupoid

The *translation groupoid* of a normed space `E` is the structure groupoid of the open partial
homeomorphisms of `E` that agree near each point of their source with a translation `x ↦ c + x`. It
is the groupoid `TauCeti.smulGroupoid (Multiplicative E) E` of the action of `E` on itself by
translations. For `E = ℂ` it is the groupoid of the charts of a translation surface, such as the
charts obtained by integrating an Abelian differential away from its zeros.

A member need not be a translation, only a translation on each connected component of its source,
if `E` is locally connected. For a real or complex normed space `E`, equivalently, its derivative is
the identity at every point of the source; for `E = ℂ` this says that its complex derivative
is `1`.

## Main definitions

* `TauCeti.translationGroupoid E`: the translation groupoid of `E`.

## Main results

* `TauCeti.mem_translationGroupoid_iff_hasFDerivAt`,
  `TauCeti.mem_translationGroupoid_iff_hasDerivAt`: membership by the derivative, over `ℝ` or
  `ℂ`.
* `TauCeti.mem_translationGroupoid_iff_connectedComponentIn`: membership on the connected
  components of the source; `TauCeti.mem_translationGroupoid_iff_of_isPreconnected`: on a connected
  source the members are the translations.
* `TauCeti.mem_maximalAtlas_translationGroupoid_iff`: the charts of the maximal translation atlas
  are the open partial homeomorphisms that near each point differ from a chart by a constant.
* `TauCeti.translationGroupoid_le_contDiffGroupoid`: members of the translation groupoid are `C^n`,
  for every `n` including `ω`.
* `TauCeti.isManifold_of_hasGroupoid_translationGroupoid`: a space with a translation atlas is a
  `C^n` manifold.
* `TauCeti.tangentCoordChange_eq_id_of_hasGroupoid_translationGroupoid`: the coordinate changes
  of its tangent bundle are the identity, so a vector of `E` defines a direction at every point.
* `TauCeti.hasGroupoid_translationGroupoid_quotient`: the quotient of `E` by a discrete group of
  translations has a translation atlas. This is an instance for subgroups and lattices of `E`.
* `TauCeti.localInverseAt_mem_maximalAtlas_translationGroupoid`: every local inverse of the
  projection of `E` to such a quotient is a chart of the maximal translation atlas.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 2 (translation charts of an
  Abelian differential).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Locally given translations -/

section Topological

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousConstVAdd E E]

variable (E) in
/-- The translation groupoid of `E`: the open partial homeomorphisms of `E` that agree near each
point of their source with a translation `x ↦ c + x`. -/
abbrev translationGroupoid : StructureGroupoid E :=
  smulGroupoid (Multiplicative E) E

/-- An open partial homeomorphism lies in the translation groupoid iff it agrees with a translation
near each point of its source. -/
theorem mem_translationGroupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ translationGroupoid E ↔ ∀ x ∈ e.source, ∃ c : E, e =ᶠ[𝓝 x] (c + ·) := by
  simp only [mem_smulGroupoid_iff, Multiplicative.exists, ofAdd_smul, vadd_eq_add]

/-- Every translation of `E` lies in the translation groupoid. -/
theorem vadd_mem_translationGroupoid (c : E) :
    (Homeomorph.vadd c : E ≃ₜ E).toOpenPartialHomeomorph ∈ translationGroupoid E :=
  mem_translationGroupoid_iff.2 fun _ _ ↦ ⟨c, .rfl⟩

/-- On a preconnected subset of its source, a member of the translation groupoid is a
translation. -/
theorem exists_eqOn_add_of_mem_translationGroupoid {e : OpenPartialHomeomorph E E}
    (he : e ∈ translationGroupoid E) {s : Set E} (hs : IsPreconnected s) (hse : s ⊆ e.source) :
    ∃ c : E, EqOn e (c + ·) s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, eqOn_empty _ _⟩
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  -- The difference of `e` and the identity is locally constant on `s`.
  have hf : IsLocallyConstant fun y : s ↦ e y - y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
      obtain ⟨c, hc⟩ := mem_translationGroupoid_iff.1 he y (hse y.property)
      filter_upwards [continuousAt_subtypeVal.eventually hc] with z hz
      simp only [hz, hc.self_of_nhds, add_sub_cancel_right]
  exact ⟨e x - x, fun y hy ↦
    sub_eq_iff_eq_add.1 (hf.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩)⟩

/-- An open partial homeomorphism lies in the translation groupoid iff it is a translation on each
connected component of its source. -/
theorem mem_translationGroupoid_iff_connectedComponentIn [LocallyConnectedSpace E]
    {e : OpenPartialHomeomorph E E} :
    e ∈ translationGroupoid E ↔
      ∀ x ∈ e.source, ∃ c : E, EqOn e (c + ·) (connectedComponentIn e.source x) := by
  refine ⟨fun he x _ ↦ exists_eqOn_add_of_mem_translationGroupoid he
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _),
    fun h ↦ mem_translationGroupoid_iff.2 fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨c, hc.eventuallyEq_of_mem
    (e.open_source.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))⟩

/-- An open partial homeomorphism with preconnected source lies in the translation groupoid iff it
is a translation on its source. -/
theorem mem_translationGroupoid_iff_of_isPreconnected {e : OpenPartialHomeomorph E E}
    (hs : IsPreconnected e.source) :
    e ∈ translationGroupoid E ↔ ∃ c : E, EqOn e (c + ·) e.source :=
  ⟨fun he ↦ exists_eqOn_add_of_mem_translationGroupoid he hs Subset.rfl,
    fun ⟨c, hc⟩ ↦ mem_translationGroupoid_iff.2 fun _ hx ↦
      ⟨c, hc.eventuallyEq_of_mem (e.open_source.mem_nhds hx)⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [HasGroupoid M (translationGroupoid E)]

/-- Near a point `y` of its source, every chart of a translation atlas differs from the preferred
chart at `y` by a constant. -/
theorem exists_add_eventuallyEq_chartAt {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : M}
    (hy : y ∈ e.source) : ∃ c : E, e =ᶠ[𝓝 y] fun z ↦ c + chartAt E y z := by
  simpa only [Multiplicative.exists, ofAdd_smul, vadd_eq_add] using
    exists_smul_eventuallyEq_chartAt (G := Multiplicative E) he hy

/-- If near a point of the source of a chart `e'` of a translation atlas an open partial
homeomorphism `e` differs from the preferred chart there by a constant, then near the image of the
point the transition map from `e'` to `e` is a translation. -/
theorem exists_symm_trans_eventuallyEq_add {e e' : OpenPartialHomeomorph M E}
    (he' : e' ∈ atlas E M) {x : E} (hx : x ∈ e'.target)
    (h : ∃ c : E, e =ᶠ[𝓝 (e'.symm x)] fun z ↦ c + chartAt E (e'.symm x) z) :
    ∃ c : E, e'.symm ≫ₕ e =ᶠ[𝓝 x] (c + ·) := by
  simpa only [Multiplicative.exists, ofAdd_smul, vadd_eq_add] using
    exists_symm_trans_eventuallyEq_smul (G := Multiplicative E) he' hx
      (by simpa only [Multiplicative.exists, ofAdd_smul, vadd_eq_add] using h)

/-- An open partial homeomorphism is a chart of the maximal translation atlas iff, near each point
`y` of its source, it differs from the preferred chart at `y` by a constant. -/
theorem mem_maximalAtlas_translationGroupoid_iff {e : OpenPartialHomeomorph M E} :
    e ∈ (translationGroupoid E).maximalAtlas M ↔
      ∀ y ∈ e.source, ∃ c : E, e =ᶠ[𝓝 y] fun z ↦ c + chartAt E y z := by
  simp only [mem_maximalAtlas_smulGroupoid_iff, Multiplicative.exists, ofAdd_smul, vadd_eq_add]

/-- If `f` differs from the preferred chart at `q` by a constant near `q`, then on some
neighbourhood of `q` inside a given one it is a chart of the maximal translation atlas. -/
theorem exists_mem_maximalAtlas_of_eventuallyEq_add_chartAt {f : M → E} {q : M} {c : E}
    (h : f =ᶠ[𝓝 q] fun y ↦ c + chartAt E q y) {s : Set M} (hs : s ∈ 𝓝 q) :
    ∃ e ∈ (translationGroupoid E).maximalAtlas M, q ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ s ∧ e y = f y :=
  exists_mem_maximalAtlas_of_eventuallyEq_smul_chartAt (g := Multiplicative.ofAdd c)
    (by simpa only [ofAdd_smul, vadd_eq_add] using h) hs

end Topological

/-! ### The derivative -/

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {e : OpenPartialHomeomorph E E}

/-- A member of the translation groupoid has the identity as derivative on its source. -/
theorem hasFDerivAt_of_mem_translationGroupoid (he : e ∈ translationGroupoid E) {x : E}
    (hx : x ∈ e.source) : HasFDerivAt e (ContinuousLinearMap.id 𝕜 E) x := by
  obtain ⟨c, hc⟩ := mem_translationGroupoid_iff.1 he x hx
  exact ((hasFDerivAt_id x).const_add c).congr_of_eventuallyEq hc

/-- On a preconnected open set, a map whose derivative is the identity is a translation. -/
theorem exists_eqOn_add_of_hasFDerivAt_id [IsRCLikeNormedField 𝕜] {f : E → E} {s : Set E}
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (h : ∀ x ∈ s, HasFDerivAt f (ContinuousLinearMap.id 𝕜 E) x) : ∃ c : E, EqOn f (c + ·) s := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨c, hc⟩ := hs.exists_eq_add_of_fderiv_eq (𝕜 := 𝕜) (g := id) hs'
    (fun y hy ↦ (h y hy).differentiableAt.differentiableWithinAt)
    differentiableOn_id fun y hy ↦ by rw [(h y hy).fderiv, fderiv_id]
  exact ⟨c, fun y hy ↦ (hc hy).trans (add_comm _ _)⟩

/-- An open partial homeomorphism lies in the translation groupoid iff its derivative is the
identity at every point of its source. -/
theorem mem_translationGroupoid_iff_hasFDerivAt [IsRCLikeNormedField 𝕜] :
    e ∈ translationGroupoid E ↔ ∀ x ∈ e.source, HasFDerivAt e (ContinuousLinearMap.id 𝕜 E) x := by
  refine ⟨fun he x ↦ hasFDerivAt_of_mem_translationGroupoid he, fun h ↦
    mem_translationGroupoid_iff.2 fun x hx ↦ ?_⟩
  -- Apply the previous lemma on a ball inside the source.
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_source x hx
  obtain ⟨c, hc⟩ := exists_eqOn_add_of_hasFDerivAt_id (𝕜 := 𝕜) Metric.isOpen_ball
    (convex_ball x r).isPreconnected fun y hy ↦ h y (hball hy)
  exact ⟨c, hc.eventuallyEq_of_mem (Metric.ball_mem_nhds x hr)⟩

/-- An open partial homeomorphism of `𝕜 = ℝ` or `ℂ` lies in the translation groupoid iff it has
derivative `1` at every point of its source. -/
theorem mem_translationGroupoid_iff_hasDerivAt [IsRCLikeNormedField 𝕜]
    {e : OpenPartialHomeomorph 𝕜 𝕜} :
    e ∈ translationGroupoid 𝕜 ↔ ∀ x ∈ e.source, HasDerivAt e 1 x := by
  rw [mem_translationGroupoid_iff_hasFDerivAt (𝕜 := 𝕜)]
  exact forall₂_congr fun x _ ↦
    ⟨fun h ↦ by simpa using h.hasDerivAt, fun h ↦ h.hasFDerivAt.congr_fderiv (by ext; simp)⟩

end Derivative

/-! ### Manifolds with a translation atlas -/

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : ℕ∞ω}

variable (𝕜 n E) in
/-- The translation groupoid is contained in the groupoid of `C^n` local diffeomorphisms. -/
theorem translationGroupoid_le_contDiffGroupoid :
    translationGroupoid E ≤ contDiffGroupoid n 𝓘(𝕜, E) := fun _ he ↦
  mem_contDiffGroupoid_iff_contDiffOn.2
    ⟨(contMDiffOn_of_mem_smulGroupoid (G := Multiplicative E) he).contDiffOn,
      (contMDiffOn_of_mem_smulGroupoid (G := Multiplicative E)
        ((translationGroupoid E).symm he)).contDiffOn⟩

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [HasGroupoid M (translationGroupoid E)]

variable (𝕜 E n) in
/-- A space whose transition maps are locally translations is a `C^n` manifold, for every `n`
including `ω`. -/
instance isManifold_of_hasGroupoid_translationGroupoid : IsManifold 𝓘(𝕜, E) n M where
  __ := hasGroupoid_of_le ‹HasGroupoid M (translationGroupoid E)›
    (translationGroupoid_le_contDiffGroupoid 𝕜 E n)

variable {M} in
/-- The coordinate changes of the tangent bundle of a manifold with a translation atlas are the
identity: a vector of the model space defines the same tangent vector in every chart. -/
theorem tangentCoordChange_eq_id_of_hasGroupoid_translationGroupoid
    {x y z : M} (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source) :
    tangentCoordChange 𝓘(𝕜, E) x y z = ContinuousLinearMap.id 𝕜 E := by
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(𝕜, E)) (x := x) (y := y) (z := z)
    (by simpa using ⟨hx, hy⟩)
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  refine h.unique ?_
  have he := HasGroupoid.compatible (G := translationGroupoid E) (chart_mem_atlas E x)
    (chart_mem_atlas E y)
  exact hasFDerivAt_of_mem_translationGroupoid he (by simp [hx, hy])

end Manifold

/-! ### Quotients by translations -/

section DeckTransformation

variable {E : Type*} [AddGroup E] [TopologicalSpace E] {Γ : Type*} [AddGroup Γ] [AddAction Γ E]

/-- If `Γ` acts on `E` by translations, then two points with the same image in the orbit space
differ by a translation that preserves every orbit. This is the condition on deck transformations
in `IsLocalHomeomorph.hasGroupoid_smulGroupoid_chartedSpaceOfRightInverse`. -/
private theorem exists_smul_eq_of_quotientMk_eq (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x)
    (z w : E) (hzw : Quotient.mk (AddAction.orbitRel Γ E) z = Quotient.mk _ w) :
    ∃ g : Multiplicative E, g • z = w ∧
      Quotient.mk (AddAction.orbitRel Γ E) ∘ (g • ·) =ᶠ[𝓝 z] Quotient.mk _ := by
  obtain ⟨γ, hγ⟩ := AddAction.mem_orbit_iff.1 (AddAction.orbitRel_apply.1 (Quotient.exact hzw.symm))
  obtain ⟨c, hc⟩ := h γ
  have hsmul (x : E) : Multiplicative.ofAdd c • x = γ +ᵥ x := by
    rw [ofAdd_smul, vadd_eq_add, hc]
  refine ⟨.ofAdd c, (hsmul z).trans hγ, .of_forall fun y ↦ ?_⟩
  rw [Function.comp_apply, hsmul]
  exact Quotient.sound (AddAction.orbitRel_apply.2 (AddAction.mem_orbit y γ))

end DeckTransformation

section Quotient

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousConstVAdd E E] [T2Space E]
  [LocallyCompactSpace E] (Γ : Type*) [AddGroup Γ] [AddAction Γ E] [ContinuousConstVAdd Γ E]
  [ProperlyDiscontinuousVAdd Γ E] [IsCancelVAdd Γ E]

/-- The orbit space of a free, properly discontinuous action by translations, such as that of a
lattice, has a translation atlas. -/
theorem hasGroupoid_translationGroupoid_quotient (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x) :
    HasGroupoid (AddAction.orbitRel.Quotient Γ E) (translationGroupoid E) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousVAdd
    |>.hasGroupoid_smulGroupoid_chartedSpaceOfRightInverse Quotient.out_eq
      (exists_smul_eq_of_quotientMk_eq h)

variable {Γ} in
/-- For a free, properly discontinuous action by translations, such as that of a lattice, every
local inverse of the projection of `E` to the orbit space is a chart of the maximal translation
atlas of the orbit space. -/
theorem localInverseAt_mem_maximalAtlas_translationGroupoid
    (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x)
    (hf : IsLocalHomeomorph (Quotient.mk (AddAction.orbitRel Γ E))) (z : E) :
    hf.localInverseAt z ∈
      (translationGroupoid E).maximalAtlas (AddAction.orbitRel.Quotient Γ E) :=
  hf.localInverseAt_mem_maximalAtlas_smulGroupoid Quotient.out_eq
    (exists_smul_eq_of_quotientMk_eq h) z

end Quotient

section Subgroup

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]

/-- The orbit space `E / Γ` of a subgroup `Γ` of `E` that acts properly discontinuously by
translations has a translation atlas. -/
instance hasGroupoid_translationGroupoid_quotient_addSubgroup [AddGroup E]
    [ContinuousAdd E] (Γ : AddSubgroup E) [ProperlyDiscontinuousVAdd Γ E] :
    HasGroupoid (AddAction.orbitRel.Quotient Γ E) (translationGroupoid E) :=
  hasGroupoid_translationGroupoid_quotient Γ fun γ ↦ ⟨γ, fun x ↦ by
    rw [AddSubgroup.vadd_def, vadd_eq_add]⟩

/-- The orbit space `E / L` of a properly discontinuous `ℤ`-submodule `L` of `E` acting by
translations, such as a lattice, has a translation atlas. -/
instance hasGroupoid_translationGroupoid_quotient_submodule [AddCommGroup E]
    [ContinuousAdd E] (L : Submodule ℤ E) [ProperlyDiscontinuousVAdd L E] :
    HasGroupoid (AddAction.orbitRel.Quotient L E) (translationGroupoid E) :=
  hasGroupoid_translationGroupoid_quotient L fun l ↦ ⟨l, fun x ↦ by
    rw [Submodule.vadd_def, vadd_eq_add]⟩

end Subgroup

end TauCeti
