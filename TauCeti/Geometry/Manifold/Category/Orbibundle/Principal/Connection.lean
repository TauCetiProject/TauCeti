/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection

/-!
# Invariant connections on principal orbibundles

Let `Γ` be a Lie groupoid and `P` a principal orbibundle over it with structure group `G`
(`TauCeti.PrincipalOrbibundle`), so that an arrow `a : x ⟶ y` carries the fibre of `P` over `x` to
the fibre over `y`. A connection on `P` as an orbibundle is a connection form `A` on the total
space over the objects which the arrows preserve. The arrows do not act by maps of the whole total
space, so invariance is an identity on the action domain `Γ₁ ×_s P`, the manifold of pairs `(a, v)`
with `v` over the source of `a`: the pullbacks of `A` along the action `(a, v) ↦ a • v` and along
the projection `(a, v) ↦ v` agree (`TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm`).

No étaleness is assumed. When the arrows have positive-dimensional source fibres, the identity also
forces `A` to vanish along their orbits in `P`, as the pair `(a, v)` may vary with `v` fixed.

The identity on the action domain is the universal case: for every smooth family of arrows `a y` and
points `v y` over their sources, the pullbacks of `A` along `y ↦ a y • v y` and along `v` agree
(`TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm.mpullback_act_eq`). In particular `A` is
preserved by the local bisections of an étale groupoid. A connection form pulled back along a smooth
map which is constant along the arrows is invariant
(`TauCeti.PrincipalOrbibundle.isInvariantConnectionForm_mpullback`), and affine combinations of
invariant connection forms are invariant connection forms
(`TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm.smul_add_smul`).

## Main definitions

* `TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm`: an invariant connection form on a
  principal orbibundle.

## Main results

* `TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm.mpullback_act_eq`: a smooth family of
  arrows preserves an invariant connection form.
* `TauCeti.PrincipalOrbibundle.isInvariantConnectionForm_mpullback`: connection forms pulled back
  along a map constant along the arrows are invariant.
* `TauCeti.PrincipalOrbibundle.IsInvariantConnectionForm.smul_add_smul`: affine combinations.

## References

* C. Laurent-Gengoux, J.-L. Tu and P. Xu, *Chern–Weil map for principal bundles over groupoids*,
  Math. Z. 255 (2007), 451–491 (connections on principal bundles over a groupoid).
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.3.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Chapter II, §1.
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (proj)
open scoped Manifold ContDiff

namespace TauCeti.PrincipalOrbibundle

variable {E H E' H' EG HG : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : C → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]

/-- A connection form on the total space of a principal orbibundle is **invariant** when its
pullbacks to the action domain, the manifold of pairs `(a, v)` of an arrow `a` and a point `v` over
its source, along the action `(a, v) ↦ a • v` and along the projection `(a, v) ↦ v` agree. This is a
connection on the orbibundle. -/
structure IsInvariantConnectionForm (ρ : PrincipalOrbibundle J IG ∞ G P)
    (A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1) : Prop
    extends IsConnectionForm A where
  /-- The pullbacks of the form along the action and along the projection agree. -/
  mpullback_act :
    letI := ρ.toGroupoidAction
    haveI := ρ.isLieGroupoidAction_toGroupoidAction (I := I)
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (ManifoldTotalSpace.contMDiff_proj ∞ G P I IG)
    haveI := IsLieGroupoid.isManifold_actionDomain I J
      (ManifoldTotalSpace.contMDiff_proj ∞ G P I IG)
    SmoothForm.mpullback
        (fun q : {q : Quiver.Total C × ManifoldTotalSpace G P // q.1.left = proj G P q.2} ↦
          GroupoidAction.act q.val.1 q.val.2 q.property)
        IsLieGroupoidAction.contMDiff_act A =
      SmoothForm.mpullback
        (fun q : {q : Quiver.Total C × ManifoldTotalSpace G P // q.1.left = proj G P q.2} ↦ q.val.2)
        (contMDiff_snd.comp (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J
          (ManifoldTotalSpace.contMDiff_proj ∞ G P I IG)).contMDiff) A

variable {ρ : PrincipalOrbibundle J IG ∞ G P}

namespace IsInvariantConnectionForm

variable {A A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Smooth families of arrows preserve an invariant connection form.** If the arrows `a y` and the
points `v y` over their sources depend smoothly on `y`, then the pullbacks of an invariant
connection form along `y ↦ a y • v y` and along `v` agree. -/
theorem mpullback_act_eq (hA : ρ.IsInvariantConnectionForm A)
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {L : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold L ∞ M]
    {a : M → Quiver.Total C} {v : M → ManifoldTotalSpace G P} (ha : ContMDiff L J ∞ a)
    (hv : ContMDiff L (I.prod IG) ∞ v) (h : ∀ y, (a y).left = proj G P (v y)) :
    SmoothForm.mpullback (fun y ↦ ρ.toGroupoidAction.act (a y) (v y) (h y))
        (fun y ↦ ρ.contMDiffAt_toGroupoidAction_act h (ha y) (hv y)
          (IsLieGroupoid.contMDiff_target I J C _)) A =
      SmoothForm.mpullback v hv A := by
  have hp := ManifoldTotalSpace.contMDiff_proj ∞ G P I IG
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have := IsLieGroupoid.isManifold_actionDomain I J hp
  -- The family is a smooth map to the action domain.
  have hf := (IsLieGroupoid.contMDiff_actionDomain_iff I J hp le_rfl
    (f := fun y ↦ ⟨(a y, v y), h y⟩)).2 ⟨ha, hv⟩
  have := congrArg (SmoothForm.mpullback _ hf) hA.mpullback_act
  rwa [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at this

/-- **Affine combinations of invariant connection forms.** A combination `c • A + c' • A'` of
invariant connection forms with `c + c' = 1` is an invariant connection form. -/
theorem smul_add_smul (hA : ρ.IsInvariantConnectionForm A) (hA' : ρ.IsInvariantConnectionForm A')
    {c c' : ℝ} (hc : c + c' = 1) : ρ.IsInvariantConnectionForm (c • A + c' • A') where
  toIsConnectionForm := hA.toIsConnectionForm.smul_add_smul hA'.toIsConnectionForm hc
  mpullback_act := by
    have h := hA.mpullback_act
    have h' := hA'.mpullback_act
    simp only [map_add, map_smul] at h h' ⊢
    rw [h, h']

end IsInvariantConnectionForm

/-- **Connection forms pulled back from a space on which the arrows act trivially.** If a smooth map
`f` from the total space of a principal orbibundle satisfies `f (a • v) = f v` for every arrow `a`,
then a connection form of the form `f^* B` is invariant. -/
theorem isInvariantConnectionForm_mpullback
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold L ∞ N]
    {f : ManifoldTotalSpace G P → N} (hf : ContMDiff (I.prod IG) L ∞ f)
    (hfa : ∀ (a : Quiver.Total C) (v : ManifoldTotalSpace G P) (h : a.left = proj G P v),
      f (ρ.toGroupoidAction.act a v h) = f v) (B : SmoothForm L N EG 1)
    (hB : IsConnectionForm (SmoothForm.mpullback f hf B)) :
    ρ.IsInvariantConnectionForm (SmoothForm.mpullback f hf B) where
  toIsConnectionForm := hB
  mpullback_act := by
    have hp := ManifoldTotalSpace.contMDiff_proj ∞ G P I IG
    let := IsLieGroupoid.actionDomainChartedSpace I J hp
    have := IsLieGroupoid.isManifold_actionDomain I J hp
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext fun
      q : {q : Quiver.Total C × ManifoldTotalSpace G P // q.1.left = proj G P q.2} ↦
        hfa q.val.1 q.val.2 q.property) B

end TauCeti.PrincipalOrbibundle
