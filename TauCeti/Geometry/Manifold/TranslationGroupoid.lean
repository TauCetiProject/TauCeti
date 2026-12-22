/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.SMulGroupoid
public import TauCeti.Topology.Algebra.MulAction.TypeTags
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# The translation groupoid

The *translation groupoid* of a normed space `E` is the structure groupoid of the open partial
homeomorphisms of `E` that agree near each point of their source with a translation `x ↦ c + x`. It
is the groupoid `TauCeti.smulGroupoid (Multiplicative E) E` of the action of `E` on itself by
translations. For `E = ℂ` it is the groupoid of the charts of a translation surface, such as the
charts obtained by integrating an Abelian differential away from its zeros.

A member need not be a translation, only a translation on each connected component of its source.
Equivalently, its derivative is the identity at every point of the source; for `E = ℂ` this says
that its complex derivative is `1`.

## Main definitions

* `TauCeti.translationGroupoid E`: the translation groupoid of `E`.

## Main results

* `TauCeti.mem_translationGroupoid_iff_hasFDerivAt`,
  `TauCeti.mem_translationGroupoid_iff_hasDerivAt`: membership by the derivative.
* `TauCeti.mem_translationGroupoid_iff_connectedComponentIn`: membership on the connected
  components of the source; `TauCeti.mem_translationGroupoid_iff_of_isPreconnected`: on a connected
  source the members are the translations.
* `TauCeti.translationGroupoid_le_contDiffGroupoid`: members of the translation groupoid are `C^n`,
  for every `n` including `ω`.
* `TauCeti.isManifold_of_hasGroupoid_translationGroupoid`: a space with a translation atlas is a
  `C^n` manifold.
* `TauCeti.tangentCoordChange_of_hasGroupoid_translationGroupoid`: the coordinate changes of its
  tangent bundle are the identity, so a vector of `E` defines a direction at every point.
* `TauCeti.hasGroupoid_translationGroupoid_quotient`: the quotient of `E` by a discrete group of
  translations has a translation atlas.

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
    e ∈ translationGroupoid E ↔ ∀ x ∈ e.source, ∃ c : E, e =ᶠ[𝓝 x] (c + ·) :=
  mem_smulGroupoid_iff

/-- Every translation of `E` lies in the translation groupoid. -/
theorem vadd_mem_translationGroupoid (c : E) :
    (Homeomorph.vadd c : E ≃ₜ E).toOpenPartialHomeomorph ∈ translationGroupoid E :=
  mem_translationGroupoid_iff.2 fun _ _ ↦ ⟨c, .rfl⟩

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

/-- An open partial homeomorphism lies in the translation groupoid iff its derivative is the
identity at every point of its source. -/
theorem mem_translationGroupoid_iff_hasFDerivAt [IsRCLikeNormedField 𝕜] :
    e ∈ translationGroupoid E ↔ ∀ x ∈ e.source, HasFDerivAt e (ContinuousLinearMap.id 𝕜 E) x := by
  refine ⟨fun he x ↦ hasFDerivAt_of_mem_translationGroupoid he, fun h ↦
    mem_translationGroupoid_iff.2 fun x hx ↦ ?_⟩
  -- On a ball inside the source, `e` differs from the identity by a constant.
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_source x hx
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (𝕜 := 𝕜) (g := id)
    (convex_ball x r).isPreconnected
    (fun y hy ↦ (h y (hball hy)).differentiableAt.differentiableWithinAt)
    differentiableOn_id fun y hy ↦ by rw [(h y (hball hy)).fderiv, fderiv_id]
  exact ⟨c, eventually_of_mem (Metric.ball_mem_nhds x hr) fun y hy ↦
    (hc hy).trans (add_comm _ _)⟩

/-- An open partial homeomorphism of `𝕜 = ℝ` or `ℂ` lies in the translation groupoid iff it has
derivative `1` at every point of its source. -/
theorem mem_translationGroupoid_iff_hasDerivAt [IsRCLikeNormedField 𝕜]
    {e : OpenPartialHomeomorph 𝕜 𝕜} :
    e ∈ translationGroupoid 𝕜 ↔ ∀ x ∈ e.source, HasDerivAt e 1 x := by
  rw [mem_translationGroupoid_iff_hasFDerivAt (𝕜 := 𝕜)]
  exact forall₂_congr fun x _ ↦
    ⟨fun h ↦ by simpa using h.hasDerivAt, fun h ↦ h.hasFDerivAt.congr_fderiv (by ext; simp)⟩

end Derivative

/-! ### Connected components -/

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : OpenPartialHomeomorph E E}

/-- On a preconnected open subset of its source, a member of the translation groupoid is a
translation. -/
theorem exists_eqOn_add_of_mem_translationGroupoid (he : e ∈ translationGroupoid E) {s : Set E}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hse : s ⊆ e.source) :
    ∃ c : E, EqOn e (c + ·) s := by
  have h (x) (hx : x ∈ s) := hasFDerivAt_of_mem_translationGroupoid (𝕜 := ℝ) he (hse hx)
  obtain ⟨c, hc⟩ := hs.exists_eq_add_of_fderiv_eq (𝕜 := ℝ) (g := id) hs'
    (fun y hy ↦ (h y hy).differentiableAt.differentiableWithinAt)
    differentiableOn_id fun y hy ↦ by rw [(h y hy).fderiv, fderiv_id]
  exact ⟨c, fun y hy ↦ (hc hy).trans (add_comm _ _)⟩

/-- An open partial homeomorphism lies in the translation groupoid iff it is a translation on each
connected component of its source. -/
theorem mem_translationGroupoid_iff_connectedComponentIn :
    e ∈ translationGroupoid E ↔
      ∀ x ∈ e.source, ∃ c : E, EqOn e (c + ·) (connectedComponentIn e.source x) := by
  refine ⟨fun he x _ ↦ exists_eqOn_add_of_mem_translationGroupoid he
    e.open_source.connectedComponentIn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _), fun h ↦ mem_translationGroupoid_iff.2 fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨c, hc.eventuallyEq_of_mem
    (e.open_source.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))⟩

/-- An open partial homeomorphism with preconnected source lies in the translation groupoid iff it
is a translation on its source. -/
theorem mem_translationGroupoid_iff_of_isPreconnected (hs : IsPreconnected e.source) :
    e ∈ translationGroupoid E ↔ ∃ c : E, EqOn e (c + ·) e.source :=
  ⟨fun he ↦ exists_eqOn_add_of_mem_translationGroupoid he e.open_source hs Subset.rfl,
    fun ⟨c, hc⟩ ↦ mem_translationGroupoid_iff.2 fun _ hx ↦
      ⟨c, hc.eventuallyEq_of_mem (e.open_source.mem_nhds hx)⟩⟩

end Connected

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
theorem isManifold_of_hasGroupoid_translationGroupoid : IsManifold 𝓘(𝕜, E) n M where
  __ := hasGroupoid_of_le ‹HasGroupoid M (translationGroupoid E)›
    (translationGroupoid_le_contDiffGroupoid 𝕜 E n)

variable {M} in
/-- The coordinate changes of the tangent bundle of a manifold with a translation atlas are the
identity: a vector of the model space defines the same tangent vector in every chart. -/
theorem tangentCoordChange_of_hasGroupoid_translationGroupoid
    [IsManifold 𝓘(𝕜, E) 1 M] {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source) :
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

section Quotient

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousConstVAdd E E] [T2Space E]
  [LocallyCompactSpace E] (Γ : Type*) [AddGroup Γ] [AddAction Γ E] [ContinuousConstVAdd Γ E]
  [ProperlyDiscontinuousVAdd Γ E] [IsCancelVAdd Γ E]

/-- The orbit space of a free, properly discontinuous action by translations, such as that of a
lattice, has a translation atlas. -/
theorem hasGroupoid_translationGroupoid_quotient (h : ∀ γ : Γ, ∃ c : E, ∀ x : E, γ +ᵥ x = c + x) :
    HasGroupoid (AddAction.orbitRel.Quotient Γ E) (translationGroupoid E) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousVAdd
    |>.hasGroupoid_smulGroupoid_chartedSpaceOfRightInverse Quotient.out_eq fun z w hzw ↦ by
      obtain ⟨γ, hγ⟩ := Quotient.exact hzw.symm
      obtain ⟨c, hc⟩ := h γ
      exact ⟨Multiplicative.ofAdd c, (hc z).symm.trans hγ, .of_eq <| funext fun y ↦
        Quotient.sound ⟨γ, hc y⟩⟩

end Quotient

end TauCeti
