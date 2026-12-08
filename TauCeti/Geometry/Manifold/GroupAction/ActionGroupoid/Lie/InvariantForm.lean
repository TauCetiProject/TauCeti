/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Product
import TauCeti.LinearAlgebra.Multilinear.AddVanishing

/-!
# Invariant differential forms on a Lie action groupoid

Let a Lie group `G` act smoothly on a manifold `X`, and give the total arrows of the action
groupoid `G ⋉ X` the product atlas of labels and sources (`TauCeti.ActionGroupoid.arrowDiffeomorph`,
available in the scope `TauCeti.ActionGroupoid`). A form `φ` on the objects is *invariant*,
`φ ∈ TauCeti.Quiver.invariantForms`, when its pullbacks along the source and the target agree,
`s^* φ = t^* φ`. For the étale action groupoid of a discrete group this says exactly that every
element of `G` preserves `φ`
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
on `X`.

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

variable {E H F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {G X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace K G] [LieGroup J ∞ G]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MulAction G X]
  [ContMDiffSMul J I ∞ G X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pullback of a form `α` on `X` along the action map `(h, y) ↦ h • y`, at `(g, x)`, is the
pullback of `α` along `g • ·` evaluated on the vectors `ξ_X(x) + u`, for each argument with
components `(v, u)` and `ξ = d(L_{g⁻¹})_g v`. -/
private theorem mpullback_smul_apply (α : SmoothForm I X V k) (g : G) (x : X)
    (w : Fin k → TangentSpace (J.prod I) (g, x)) :
    (SmoothForm.mpullback (fun q : G × X ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α).val (g, x) w =
      (SmoothForm.mpullback (fun y : X ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := J) g)
          α).val x fun i ↦
        fundamentalVectorField (I := J) (G := G) I
            (mfderiv J J (g⁻¹ * ·) g (mfderiv (J.prod I) J Prod.fst (g, x) (w i))) x +
          mfderiv (J.prod I) I Prod.snd (g, x) (w i) := by
  have : ContMDiffMul J 1 G := ContMDiffMul.of_le ENat.LEInfty.out
  have : ContMDiffSMul J I 1 G X := ContMDiffSMul.of_le (M := X) ENat.LEInfty.out
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  congr 1
  funext i
  -- `mfderiv_fst` and `mfderiv_snd` give `ContinuousLinearMap.fst` and `snd` applied to `w i`,
  -- which reduce by `rfl` to the components `(w i).1`, `(w i).2` used by `mfderiv_smul_apply`.
  rw [mfderiv_smul_apply, map_add, mfderiv_fst, mfderiv_snd]
  rfl

/-- If the pullbacks of `α` along the projection `G × X → X` and along the action map agree, then
every `g ∈ G` preserves `α`: pull both back along `y ↦ (g, y)`, whose composites with the
projection and the action map are the identity and `g • ·`. -/
private theorem mpullback_smul_eq_of_mpullback_snd_eq {α : SmoothForm I X V k}
    (h : SmoothForm.mpullback (Prod.snd : G × X → X) (contMDiff_snd (I := J) (J := I)) α =
      SmoothForm.mpullback (fun q : G × X ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α) (g : G) :
    SmoothForm.mpullback (fun y : X ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := J) g) α =
      α := by
  have hι : ContMDiff I (J.prod I) ∞ fun y : X ↦ (g, y) := contMDiff_const.prodMk contMDiff_id
  have hg := congrArg (SmoothForm.mpullback _ hι) h
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at hg
  have hid := (SmoothForm.mpullback_congr (f := (Prod.snd : G × X → X) ∘ fun y : X ↦ (g, y))
    ((contMDiff_snd (I := J) (J := I)).comp hι) contMDiff_id (funext fun _ ↦ rfl) α).trans
      (LinearMap.congr_fun SmoothForm.mpullback_id α)
  exact hg.symm.trans hid

/-- If the pullbacks of `α` along the projection `G × X → X` and along the action map agree, then
`α` vanishes at `x` as soon as one of its arguments is `ξ_X(x)`: test both pullbacks at `(1, x)`
on `(ξ, 0)` in that slot and `(0, v i)` in the others. -/
private theorem apply_eq_zero_of_mpullback_snd_eq {α : SmoothForm I X V k}
    (h : SmoothForm.mpullback (Prod.snd : G × X → X) (contMDiff_snd (I := J) (J := I)) α =
      SmoothForm.mpullback (fun q : G × X ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α)
    (ξ : GroupLieAlgebra J G) (x : X) (v : Fin k → TangentSpace I x) (j : Fin k)
    (hj : v j = fundamentalVectorField (I := J) (G := G) I ξ x) : α.val x v = 0 := by
  classical
  let w : Fin k → TangentSpace (J.prod I) ((1 : G), x) := fun i ↦
    if i = j then ((ξ : TangentSpace J (1 : G)), (0 : TangentSpace I x))
    else ((0 : TangentSpace J (1 : G)), v i)
  have hw := congrArg (fun φ : SmoothForm (J.prod I) (G × X) V k ↦ φ.val (1, x) w) h
  rw [mpullback_smul_apply, mpullback_smul_eq_of_mpullback_snd_eq h,
    SmoothForm.mpullback_apply] at hw
  -- Left translation by `1⁻¹` is the identity; the tangent spaces at `1⁻¹ * 1` and `1` are the
  -- same model space, so the identity map closes the goal by `rfl`.
  have hL (u : TangentSpace J (1 : G)) : mfderiv J J (fun g' : G ↦ (1 : G)⁻¹ * g') 1 u = u := by
    have hid : (fun g' : G ↦ (1 : G)⁻¹ * g') = id := funext fun g' ↦ by simp
    rw [hid, mfderiv_id]
    rfl
  -- The components of the test vectors; `ContinuousLinearMap.fst` and `snd` applied to a pair
  -- reduce to its components by `rfl`.
  have hfst (i : Fin k) : mfderiv (J.prod I) J Prod.fst ((1 : G), x) (w i) =
      (if i = j then ξ else 0 : TangentSpace J (1 : G)) := by
    by_cases hi : i = j <;>
      simp only [w, hi, ↓reduceIte, mfderiv_fst] <;> rfl
  have hsnd (i : Fin k) : mfderiv (J.prod I) I Prod.snd ((1 : G), x) (w i) =
      (if i = j then 0 else v i : TangentSpace I x) := by
    by_cases hi : i = j <;>
      simp only [w, hi, ↓reduceIte, mfderiv_snd] <;> rfl
  have h0 : fundamentalVectorField (I := J) (G := G) I (0 : TangentSpace J (1 : G)) x = 0 := by
    simp
  -- The pullback along the action map sees the arguments `v`, the pullback along the projection
  -- sees `0` in the slot `j`.
  have hv : (fun i ↦ fundamentalVectorField (I := J) (G := G) I
        (mfderiv J J (fun g' : G ↦ (1 : G)⁻¹ * g') 1
          (mfderiv (J.prod I) J Prod.fst ((1 : G), x) (w i))) x +
      mfderiv (J.prod I) I Prod.snd ((1 : G), x) (w i)) = v := by
    funext i
    rw [hfst, hsnd]
    split_ifs with hi
    · subst hi
      rw [hL, add_zero, hj]
    · rw [hL, h0, zero_add]
  have hzero : mfderiv (J.prod I) I Prod.snd ((1 : G), x) (w j) = 0 := by
    rw [hsnd]
    simp
  exact (congrArg (α.val x) hv).symm.trans (hw.symm.trans ((α.val x).map_coord_zero j hzero))

/-- On `G × X`, the pullbacks of a form `α` along the projection and along the action map agree
exactly when `α` is invariant and vanishes on the orbit directions. -/
private theorem mpullback_snd_eq_mpullback_smul_iff {α : SmoothForm I X V k} :
    SmoothForm.mpullback (Prod.snd : G × X → X) (contMDiff_snd (I := J) (J := I)) α =
        SmoothForm.mpullback (fun q : G × X ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α ↔
      (∀ g : G, SmoothForm.mpullback (fun y : X ↦ g • y)
          (ContMDiffSMul.contMDiff_const_smul (I := J) g) α = α) ∧
        ∀ (ξ : GroupLieAlgebra J G) (x : X) (v : Fin k → TangentSpace I x) (j : Fin k),
          v j = fundamentalVectorField (I := J) (G := G) I ξ x → α.val x v = 0 := by
  refine ⟨fun h ↦ ⟨mpullback_smul_eq_of_mpullback_snd_eq h, apply_eq_zero_of_mpullback_snd_eq h⟩,
    fun ⟨hG, hξ⟩ ↦ ?_⟩
  -- Invariance under `g` and the vanishing on orbit directions remove `g` and the orbit components
  -- `ξ_X(x)` from the arguments of the pullback along the action map.
  refine Subtype.ext (funext fun q ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  obtain ⟨g, x⟩ := q
  rw [SmoothForm.mpullback_apply, mpullback_smul_apply α g x w, hG]
  exact ((α.val x).toMultilinearMap.map_add_eq_right_of_forall_mem
    (s := fun _ ↦ Set.range fun ξ : GroupLieAlgebra J G ↦ fundamentalVectorField I ξ x)
    (fun v i ⟨ξ, hv⟩ ↦ hξ ξ x v i hv.symm) (fun i ↦ ⟨_, rfl⟩) _).symm

/-- **Invariant forms on a Lie action groupoid.** Let a Lie group `G` act smoothly on a manifold
`X`, and give the total arrows of `G ⋉ X` the product atlas of labels and sources. A form `α` on
`X`, transported to the objects of `G ⋉ X`, is invariant, `s^* α = t^* α`, exactly when every
element of `G` preserves `α` and `α` vanishes at each point `x` as soon as one of its arguments is
the value `ξ_X(x)` of a fundamental vector field. -/
theorem mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero
    {α : SmoothForm I X V k} :
    SmoothForm.mpullback (objectDiffeomorph I ∞ G X) (objectDiffeomorph I ∞ G X).contMDiff α ∈
        invariantForms I (J.prod I) (contMDiff_productSource J I ∞ G X)
          (contMDiff_productTarget J I ∞ G X) V k ↔
      (∀ g : G, SmoothForm.mpullback (fun y : X ↦ g • y)
          (ContMDiffSMul.contMDiff_const_smul (I := J) g) α = α) ∧
        ∀ (ξ : GroupLieAlgebra J G) (x : X) (v : Fin k → TangentSpace I x) (j : Fin k),
          v j = fundamentalVectorField (I := J) (G := G) I ξ x → α.val x v = 0 := by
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
    ← mpullback_snd_eq_mpullback_smul_iff]
  -- Pullback along the diffeomorphism `e` is injective.
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg (SmoothForm.mpullback _ e.symm.contMDiff) h

end TauCeti.ActionGroupoid
