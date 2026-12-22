/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Product
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# Invariant differential forms on a Lie action groupoid

Let a Lie group `G` act smoothly on a manifold `X`, both modelled on complete spaces, and give
the total arrows of the action groupoid `G ⋉ X` the product atlas of labels and sources
(`TauCeti.ActionGroupoid.arrowDiffeomorph`, available in the scope `TauCeti.ActionGroupoid`).
A form `φ` on the objects is *invariant*, `φ ∈ TauCeti.Quiver.invariantForms`, when its pullbacks
along the source and the target agree, `s^* φ = t^* φ`. For the étale action groupoid of a
discrete group this says exactly that every element of `G` preserves `φ`
(`TauCeti.ActionGroupoid.mpullback_objectDiffeomorph_mem_invariantForms_iff`).
For a Lie group the arrows near a unit can also move their label, and invariance says more.

A form `α` on `X`, transported to the objects, is invariant exactly when

* every `g ∈ G` preserves it, `(g • ·)^* α = α`, and
* `α` vanishes at `x` as soon as one of its arguments is the value `ξ_X(x)` of a fundamental
  vector field, that is, lies in the orbit tangent space `𝔤 · x`

(`mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`,
in the namespace `TauCeti.ActionGroupoid`). These are the forms on `X` that are *basic* for the
action: invariant and annihilated by the infinitesimal action. At the arrow labelled `g` with
source `x`, the differential of the target sends a tangent vector `(v, u)` of `G × X` to
`d(g • ·)_x (ξ_X(x) + u)`, where `ξ = d(L_{g⁻¹})_g v` (`TauCeti.mfderiv_smul_apply`), while the
differential of the source sends it to `u`. So `t^* α` is `s^* α` with the arguments shifted by
orbit directions and moved by `g`. Every label is retained, including those acting trivially
on `X`. Conversely, invariant forms vanishing on orbit directions do not see the group coordinate
of a map (`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`), so the projection `(g, x) ↦ x` and the
action map pull them back to the same form. Both directions together are
`TauCeti.SmoothForm.mpullback_snd_eq_mpullback_smul_iff`, which does not mention the groupoid.

## Main results

* `mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`,
  in the namespace `TauCeti.ActionGroupoid`: the invariant forms of a Lie action groupoid are the
  invariant forms on `X` that vanish on the orbit directions.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.1 (action groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (differential forms on a presenting
  groupoid as the forms on objects with `s^* φ = t^* φ`).
-/

public noncomputable section

open CategoryTheory TauCeti.Quiver
open scoped Manifold ContDiff

namespace TauCeti.ActionGroupoid

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {G X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace K G] [LieGroup J ∞ G]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MulAction G X]
  [ContMDiffSMul J I ∞ G X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Invariant forms on a Lie action groupoid.** Let a Lie group `G` act smoothly on a manifold
`X`, both modelled on complete spaces, and give the total arrows of `G ⋉ X` the product atlas of
labels and sources. A form `α` on `X`, transported to the objects of `G ⋉ X`, is invariant,
`s^* α = t^* α`, exactly when every element of `G` preserves `α` and `α` vanishes at each point `x`
as soon as one of its arguments lies in the orbit tangent space `𝔤 · x`, spanned by the values
`ξ_X(x)` of the fundamental vector fields. -/
theorem mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero
    [CompleteSpace E] [CompleteSpace F] {α : SmoothForm I X V k} :
    SmoothForm.mpullback (objectDiffeomorph I ∞ G X) (objectDiffeomorph I ∞ G X).contMDiff α ∈
        invariantForms I (J.prod I) (contMDiff_productSource J I ∞ G X)
          (contMDiff_productTarget J I ∞ G X) V k ↔
      (∀ g : G, SmoothForm.mpullback (fun y : X ↦ g • y)
          (ContMDiffSMul.contMDiff_const_smul (I := J) g) α = α) ∧
        ∀ (x : X) (v : Fin k → TangentSpace I x) (j : Fin k),
          v j ∈ (InfinitesimalAction.fundamental J G I X).orbitTangent x → α.val x v = 0 := by
  set e := arrowDiffeomorph J I ∞ G X
  -- Read in product coordinates, the source is the projection and the target the action map.
  have hs : (objectDiffeomorph I ∞ G X ∘ Quiver.Total.left :
      Quiver.Total (ActionCategory G X) → X) = Prod.snd ∘ e :=
    funext fun a ↦ by simp [e, arrowDiffeomorph_apply]
  have ht : (objectDiffeomorph I ∞ G X ∘ Quiver.Total.right :
      Quiver.Total (ActionCategory G X) → X) = (fun q : G × X ↦ q.1 • q.2) ∘ e :=
    funext fun a ↦ by simp [e, right_back_eq_smul J I ∞ G X a]
  rw [mem_invariantForms_iff, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_snd.comp e.contMDiff) hs,
    SmoothForm.mpullback_congr _ ((ContMDiffSMul.contMDiff_smul (I := J) (I' := I)).comp
      e.contMDiff) ht,
    ← SmoothForm.mpullback_mpullback _ _ e.contMDiff contMDiff_snd,
    ← SmoothForm.mpullback_mpullback _ _ e.contMDiff ContMDiffSMul.contMDiff_smul,
    ← SmoothForm.mpullback_snd_eq_mpullback_smul_iff]
  -- Pullback along the diffeomorphism `e` is injective.
  exact (SmoothForm.mpullback_injective_of_rightInverse e.contMDiff e.symm.contMDiff
    e.apply_symm_apply).eq_iff

end TauCeti.ActionGroupoid
