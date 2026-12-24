/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action

/-!
# Lie action groupoids act smoothly on smooth equivariant maps

Let a Lie group `G` act smoothly on manifolds `X` and `Y`, and let `f : X →[G] Y` be a smooth
equivariant map. The action groupoid `G ⋉ Y` acts on the map `x ↦ f x` to its objects, the arrow
labelled `g` sending `x` to `g • x` (`TauCeti.GroupoidAction.instActionCategory`). With the Lie
groupoid structure of `G ⋉ Y` (`TauCeti.ActionGroupoid.isLieGroupoid`, whose arrows carry the
product atlas of labels and sources), this action is smooth
(`TauCeti.ActionGroupoid.isLieGroupoidAction`): on the action domain it is the restriction of the
smooth map `(a, x) ↦ label(a) • x` on arrows times points. The identification of the action domain
with `G × X`, `(g, x) ↦ ((g, f x), x)` (`TauCeti.GroupoidAction.actionDomainEquiv`), is smooth in
both directions (`TauCeti.ActionGroupoid.contMDiff_actionDomainEquiv`,
`TauCeti.ActionGroupoid.contMDiff_actionDomainEquiv_symm`), so forms on the action domain can be
computed on `G × X`.

Conversely, a smooth action of the Lie groupoid `G ⋉ Y` on a map `p : X → G ⋉ Y` is a smooth action
of the Lie group `G` on `X` for which `p` is equivariant. When the arrows of `G ⋉ Y` act through
their labels, the groupoid action is smooth exactly when `p` and the action of `G` are
(`TauCeti.ActionGroupoid.isLieGroupoidAction_iff`), and every action of `G ⋉ Y` is of this form,
for the action `TauCeti.GroupoidAction.toMulAction` of `G`
(`TauCeti.ActionGroupoid.contMDiffSMul_toMulAction`).

For a Hamiltonian action with equivariant momentum map `μ : P → 𝔤*` this is the smooth action of the
cotangent groupoid `T*G ⇉ 𝔤*`, the action groupoid of the coadjoint action, along `μ`.

## Main results

* `TauCeti.ActionGroupoid.isLieGroupoidAction_iff`: smoothness of an action of `G ⋉ Y` in terms of
  the action of `G`.
* `TauCeti.ActionGroupoid.isLieGroupoidAction`: `G ⋉ Y` acts smoothly on a smooth equivariant map.
* `TauCeti.ActionGroupoid.contMDiffSMul_toMulAction`: the action of `G` underlying a smooth action
  of `G ⋉ Y` is smooth.
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti.ActionGroupoid

variable {E H F K EX HX : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (J : ModelWithCorners ℝ F K) (I : ModelWithCorners ℝ E H) {IX : ModelWithCorners ℝ EX HX}
  [J.Boundaryless] [I.Boundaryless] [IX.Boundaryless]
  {G Y X : Type*} [Group G] [MulAction G Y] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace K G] [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace X] [ChartedSpace HX X]
  [LieGroup J ∞ G] [IsManifold I ∞ Y] [IsManifold IX ∞ X] [ContMDiffSMul J I ∞ G Y]
  [T2Space Y] [SecondCountableTopology G] [SecondCountableTopology Y]

/-- **Smooth actions of an action groupoid are smooth group actions.** Let `G ⋉ Y` act on a map
`p : X → G ⋉ Y`, every arrow acting through its label for an action of the Lie group `G` on `X`.
The groupoid action is smooth exactly when `p` and the action of `G` are smooth. -/
theorem isLieGroupoidAction_iff {p : X → ActionCategory G Y}
    [GroupoidAction (ActionCategory G Y) p]
    (hact : ∀ (a : Quiver.Total (ActionCategory G Y)) (x : X) (h : a.left = p x),
      GroupoidAction.act a x h = a.hom.hom • x) :
    IsLieGroupoidAction I (J.prod I) IX p ↔ ContMDiff IX I ∞ p ∧ ContMDiffSMul J IX ∞ G X := by
  refine ⟨fun h ↦ ⟨h.contMDiff_anchor, ⟨?_⟩⟩, fun ⟨hp, _⟩ ↦ ?_⟩
  · -- The arrow labelled `g` with source `p x` depends smoothly on `(g, x)`, and sends `x` to
    -- `g • x`.
    have hleft (q : G × X) :
        ((arrowDiffeomorph J I ∞ G Y).symm (q.1, (p q.2).back)).left = p q.2 :=
      (arrowDiffeomorph_symm_apply_left J I ∞ G Y _).trans (ActionCategory.back_coe _)
    refine ((contMDiff_arrowDiffeomorph_symm_prodMk_back J I ∞ h.contMDiff_anchor).groupoidAct I
      (J.prod I) le_rfl contMDiff_snd hleft).congr fun q ↦ ?_
    rw [hact, arrowDiffeomorph_symm_apply_hom_hom]
  · exact isLieGroupoidAction_of_eq I (J.prod I) hp
      (Φ := fun q : Quiver.Total (ActionCategory G Y) × X ↦ q.1.hom.hom • q.2)
      (((contMDiff_productLabel J I ∞ G Y).comp contMDiff_fst).smul contMDiff_snd)
      fun q ↦ hact q.val.1 q.val.2 q.property

/-- **The action groupoid acts smoothly on smooth equivariant maps.** For a smooth equivariant map
`f : X →[G] Y` between manifolds with smooth actions of a Lie group `G`, the action of the Lie
action groupoid `G ⋉ Y` on `x ↦ f x`, the arrow labelled `g` acting by `g • ·`, is smooth. -/
theorem isLieGroupoidAction [ContMDiffSMul J IX ∞ G X] (f : X →[G] Y) (hf : ContMDiff IX I ∞ f) :
    IsLieGroupoidAction I (J.prod I) IX (fun x ↦ ActionCategory.objEquiv G Y (f x)) :=
  (isLieGroupoidAction_iff J I (GroupoidAction.act_actionCategory f)).2
    ⟨contMDiff_objEquiv (G := G) hf, inferInstance⟩

omit [MulAction G X] in
/-- **The underlying action of a smooth action is smooth.** For a smooth action of the Lie groupoid
`G ⋉ Y` on a map `p : X → G ⋉ Y`, the action of `G` on `X` in which `g • x` is the result of acting
on `x` by the arrow labelled `g` with source `p x` is smooth. -/
theorem contMDiffSMul_toMulAction (p : X → ActionCategory G Y)
    [GroupoidAction (ActionCategory G Y) p] [IsLieGroupoidAction I (J.prod I) IX p] :
    letI := GroupoidAction.toMulAction p
    ContMDiffSMul J IX ∞ G X :=
  letI := GroupoidAction.toMulAction p
  ((isLieGroupoidAction_iff J I GroupoidAction.act_eq_toMulAction_smul).1 inferInstance).2

variable {J I} in
/-- The identification `G × X ≃ Γ ×_{s, f} X` of the action domain, `(g, x) ↦ ((g, f x), x)`, is
smooth for the fibre-product manifold structure of the action domain. -/
theorem contMDiff_actionDomainEquiv {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      (contMDiff_objEquiv (G := G) hf)
    ContMDiff (J.prod IX) 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) ∞ (GroupoidAction.actionDomainEquiv f) := by
  refine (IsLieGroupoid.contMDiff_actionDomain_iff I (J.prod I)
    (contMDiff_objEquiv (G := G) hf) le_rfl).2 ⟨?_, ?_⟩
  · -- The arrow of `(g, x)` is the arrow with product coordinates `(g, f x)`.
    refine ((arrowDiffeomorph J I ∞ G Y).symm.contMDiff.comp
      (contMDiff_fst.prodMk (hf.comp contMDiff_snd))).congr fun q ↦ ?_
    simp [arrowDiffeomorph_symm_apply]
  · simpa using contMDiff_snd

variable {J I} in
/-- The inverse identification `Γ ×_{s, f} X ≃ G × X` of the action domain, `(a, x) ↦ (label a, x)`,
is smooth for the fibre-product manifold structure of the action domain. -/
theorem contMDiff_actionDomainEquiv_symm {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      (contMDiff_objEquiv (G := G) hf)
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) (J.prod IX) ∞ (GroupoidAction.actionDomainEquiv f).symm := by
  let := IsLieGroupoid.actionDomainChartedSpace I (J.prod I) (contMDiff_objEquiv (G := G) hf)
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I (J.prod I)
    (contMDiff_objEquiv (G := G) hf)).contMDiff
  exact (((contMDiff_productLabel J I ∞ G Y).comp hemb.fst).prodMk hemb.snd).congr fun q ↦ by
    simp

end TauCeti.ActionGroupoid
