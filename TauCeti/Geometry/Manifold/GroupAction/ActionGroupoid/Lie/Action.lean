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

For a Hamiltonian action with equivariant moment map `μ : P → 𝔤*` this is the smooth action of the
cotangent groupoid `T*G ⇉ 𝔤*`, the action groupoid of the coadjoint action, along `μ`.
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
  [ContMDiffSMul J IX ∞ G X] [T2Space Y] [SecondCountableTopology G] [SecondCountableTopology Y]

/-- **The action groupoid acts smoothly on smooth equivariant maps.** For a smooth equivariant map
`f : X →[G] Y` between manifolds with smooth actions of a Lie group `G`, the action of the Lie
action groupoid `G ⋉ Y` on `x ↦ f x`, the arrow labelled `g` acting by `g • ·`, is smooth. -/
theorem isLieGroupoidAction (f : X →[G] Y) (hf : ContMDiff IX I ∞ f) :
    IsLieGroupoidAction I (J.prod I) IX (fun x ↦ ActionCategory.objEquiv G Y (f x)) :=
  isLieGroupoidAction_of_eq I (J.prod I)
    ((contMDiff_objects_iff I ∞).2 hf)
    (Φ := fun q : Quiver.Total (ActionCategory G Y) × X ↦ q.1.hom.hom • q.2)
    (((contMDiff_productLabel J I ∞ G Y).comp contMDiff_fst).smul contMDiff_snd)
    fun _ ↦ rfl

omit [ContMDiffSMul J IX ∞ G X] in
variable {J I} in
/-- The identification `G × X ≃ Γ ×_{s, f} X` of the action domain, `(g, x) ↦ ((g, f x), x)`, is
smooth for the fibre-product manifold structure of the action domain. -/
theorem contMDiff_actionDomainEquiv {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      ((contMDiff_objects_iff I ∞
        (f := fun x ↦ ActionCategory.objEquiv G Y (f x))).2 hf)
    ContMDiff (J.prod IX) 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) ∞ (GroupoidAction.actionDomainEquiv f) := by
  refine (IsLieGroupoid.contMDiff_actionDomain_iff I (J.prod I)
    ((contMDiff_objects_iff I ∞
        (f := fun x ↦ ActionCategory.objEquiv G Y (f x))).2 hf) le_rfl).2 ⟨?_, ?_⟩
  · -- The arrow of `(g, x)` is the arrow with product coordinates `(g, f x)`.
    refine ((arrowDiffeomorph J I ∞ G Y).symm.contMDiff.comp
      (contMDiff_fst.prodMk (hf.comp contMDiff_snd))).congr fun q ↦ ?_
    simp [arrowDiffeomorph_symm_apply]
  · simpa using contMDiff_snd

omit [ContMDiffSMul J IX ∞ G X] in
variable {J I} in
/-- The inverse identification `Γ ×_{s, f} X ≃ G × X` of the action domain, `(a, x) ↦ (label a, x)`,
is smooth for the fibre-product manifold structure of the action domain. -/
theorem contMDiff_actionDomainEquiv_symm {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      ((contMDiff_objects_iff I ∞
        (f := fun x ↦ ActionCategory.objEquiv G Y (f x))).2 hf)
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) (J.prod IX) ∞ (GroupoidAction.actionDomainEquiv f).symm := by
  let := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
    ((contMDiff_objects_iff I ∞ (f := fun x ↦ ActionCategory.objEquiv G Y (f x))).2 hf)
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I (J.prod I)
    ((contMDiff_objects_iff I ∞
        (f := fun x ↦ ActionCategory.objEquiv G Y (f x))).2 hf)).contMDiff
  exact (((contMDiff_productLabel J I ∞ G Y).comp hemb.fst).prodMk hemb.snd).congr fun q ↦ by
    simp

end TauCeti.ActionGroupoid
