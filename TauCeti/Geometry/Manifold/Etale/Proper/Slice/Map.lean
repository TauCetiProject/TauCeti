/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.InvariantForm

/-!
# Slice presentations along equivariant maps

Let a Lie group `G` act on manifolds `M` and `N`, and let `σ : X → M` and `τ : X → N` be two
families of slices on the same manifold `X`. The pullbacks of the action groupoids along them,
`CategoryTheory.InducedCategory (ActionCategory G M) σ` and
`CategoryTheory.InducedCategory (ActionCategory G N) τ`, both have the points of `X` as objects;
their arrows from `x` to `y` are the elements `g ∈ G` with `g • σ x = σ y`, respectively with
`g • τ x = τ y`. When the first condition implies the second, keeping the objects and the labels is
a prefunctor between them (`CategoryTheory.InducedCategory.actionCategoryPrefunctor`). For the
charts of the total arrows pulled back along the source, it is smooth on total arrows whenever both
slice maps `(h, y) ↦ h • σ y` and `(h, y) ↦ h • τ y` are local diffeomorphisms
(`CategoryTheory.InducedCategory.contMDiff_mapTotal_actionCategoryPrefunctor`), and it pulls every
invariant form of the second presentation back to an invariant form of the first
(`CategoryTheory.InducedCategory.invariantForms_le_of_smul_eq_imp`). So when the two conditions are
equivalent the two presentations have exactly the same invariant forms
(`CategoryTheory.InducedCategory.invariantForms_eq_of_smul_eq_iff`): a form on `X` presents a form
on the open subset `G • σ(X) / G` of the orbit space of `M` exactly when it presents one on the
open subset `G • τ(X) / G` of the orbit space of `N`.

The main instance is transport along an equivariant map. If `e : M → N` is a local diffeomorphism
with `e (g • m) = g • e m` and the slice map of `σ` is a local diffeomorphism, then so is the slice
map of `e ∘ σ` (`TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul`), since it is the
slice map of `σ` followed by `e`. If `e` is moreover injective, an element `g` carries `σ x` to
`σ y` exactly when it carries `e (σ x)` to `e (σ y)`, so the slice presentations along `σ` and
along `e ∘ σ` are identified, with the same invariant forms
(`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`). Applied to an equivariant
diffeomorphism between two locally free levels of a moment map, this identifies the orbifold
presentations of the open subsets `G • σ(X) / G` and `G • e(σ(X)) / G` of their reduced spaces,
built from corresponding slices, which present the whole reduced spaces when `σ` meets every
orbit; every label is kept, including those acting trivially on the slices.

## Main definitions

* `CategoryTheory.InducedCategory.actionCategoryPrefunctor`: the prefunctor between two slice
  presentations on the same objects that keeps the labels.

## Main results

* `CategoryTheory.InducedCategory.contMDiff_mapTotal_actionCategoryPrefunctor`: it is smooth on
  total arrows.
* `CategoryTheory.InducedCategory.invariantForms_le_of_smul_eq_imp`: it pulls invariant forms back
  to invariant forms.
* `CategoryTheory.InducedCategory.invariantForms_eq_of_smul_eq_iff`: slice presentations with the
  same labels between the same objects have the same invariant forms.
* `CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`: composing slices with an
  injective equivariant local diffeomorphism does not change the invariant forms of the slice
  presentation.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace CategoryTheory.InducedCategory

section Prefunctor

variable {G M N X : Type*} [Group G] [MulAction G M] [MulAction G N] {σ : X → M} {τ : X → N}

/-- The prefunctor from the pullback of `G ⋉ M` along `σ` to the pullback of `G ⋉ N` along `τ`
that is the identity on the common objects `X` and keeps the label of every arrow. It exists when
every `g` with `g • σ x = σ y` also satisfies `g • τ x = τ y`. -/
def actionCategoryPrefunctor (h : ∀ (g : G) (x y : X), g • σ x = σ y → g • τ x = τ y) :
    InducedCategory (ActionCategory G M) (fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ⥤q
      InducedCategory (ActionCategory G N) (fun x : X ↦ ActionCategory.objEquiv G N (τ x)) where
  obj x := x
  map {x y} a :=
    InducedCategory.homMk
      (Functor.Elements.homMk a.hom.hom (h _ x y (ActionCategory.hom_smul a.hom)))

variable (h : ∀ (g : G) (x y : X), g • σ x = σ y → g • τ x = τ y)

/-- The prefunctor is the identity on objects. -/
@[simp]
theorem actionCategoryPrefunctor_obj (x : X) : (actionCategoryPrefunctor h).obj x = x :=
  (rfl)

/-- The object map of the prefunctor is the identity of `X`. -/
theorem actionCategoryPrefunctor_obj_eq_id : (actionCategoryPrefunctor h).obj = id :=
  funext (actionCategoryPrefunctor_obj h)

/-- The prefunctor keeps the label of every arrow. -/
@[simp]
theorem actionCategoryPrefunctor_map_hom_hom {x y : InducedCategory (ActionCategory G M)
    (fun x : X ↦ ActionCategory.objEquiv G M (σ x))} (a : x ⟶ y) :
    ((actionCategoryPrefunctor h).map a).hom.hom = a.hom.hom :=
  (rfl)

end Prefunctor

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {n : ℕ∞ω}
  {G M N X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [ContinuousInv G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace N] [ChartedSpace H'' N] [MulAction G N]
  [TopologicalSpace X] [ChartedSpace K X] {σ : X → M} {τ : X → N}

/-- **The prefunctor between slice presentations is smooth.** If both slice maps
`(h, y) ↦ h • σ y` and `(h, y) ↦ h • τ y` are `C^n` local diffeomorphisms, then the prefunctor
keeping the labels is `C^n` on total arrows, for the charts of the total arrows of both
presentations pulled back along the source. -/
theorem contMDiff_mapTotal_actionCategoryPrefunctor
    (hΦσ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hΦτ : IsLocalDiffeomorph (I.prod J) I'' n fun p : G × X ↦ p.1 • τ p.2)
    (h : ∀ (g : G) (x y : X), g • σ x = σ y → g • τ x = τ y) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦσ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦτ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J J n (actionCategoryPrefunctor h).mapTotal := by
  set hsσ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦσ.isLocalHomeomorph
  set hsτ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦτ.isLocalHomeomorph
  let := hsσ.chartedSpaceComap (H := K)
  let := hsτ.chartedSpaceComap (H := K)
  have hτ := (TauCeti.contMDiff_of_contMDiff_smul_slice hΦτ.contMDiff).continuous
  -- For the pulled-back charts it suffices that the map is continuous and keeps the source.
  refine hsτ.contMDiff_chartedSpaceComap_iff.2 ⟨?_, hsσ.contMDiff_chartedSpaceComap⟩
  -- An arrow of the target presentation is recorded by its endpoints, its label and the point
  -- `τ` of its source.
  refine continuous_total_iff.2 ⟨continuous_source _, continuous_target _,
    (TauCeti.ActionGroupoid.arrowHomeomorph G N).isInducing.continuous_iff.2 ?_⟩
  refine ((TauCeti.ActionGroupoid.continuous_label G M).comp
    (continuous_mapTotal_inducedFunctor _)).prodMk
      (hτ.comp (continuous_source _)) |>.congr fun a ↦ ?_
  simp only [Function.comp_apply, TauCeti.ActionGroupoid.arrowHomeomorph_apply,
    Prefunctor.mapTotal, actionCategoryPrefunctor_obj]
  exact Prod.ext rfl (ActionCategory.coe_back (M := G) (τ a.left)).symm

end Smooth

section InvariantForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M N X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [ContinuousInv G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace N] [ChartedSpace H'' N] [MulAction G N]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M} {τ : X → N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **The prefunctor keeping the labels pulls invariant forms back to invariant forms.** Let both
slice maps `(h, y) ↦ h • σ y` and `(h, y) ↦ h • τ y` be smooth local diffeomorphisms `G × X → M`
and `G × X → N`, and suppose that every `g` carrying `σ x` to `σ y` also carries `τ x` to `τ y`.
Then every invariant form of the pullback of `G ⋉ N` along `τ` is an invariant form of the pullback
of `G ⋉ M` along `σ`. -/
theorem invariantForms_le_of_smul_eq_imp
    (hΦσ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hΦτ : IsLocalDiffeomorph (I.prod J) I'' ∞ fun p : G × X ↦ p.1 • τ p.2)
    (h : ∀ (g : G) (x y : X), g • σ x = σ y → g • τ x = τ y) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦσ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦσ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦτ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G N)
        fun x : X ↦ ActionCategory.objEquiv G N (τ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦτ.isLocalHomeomorph).isManifold_chartedSpaceComap
    TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦτ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦτ) V k ≤
      TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦσ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦσ) V k := by
  set hsσ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦσ.isLocalHomeomorph
  set hsτ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦτ.isLocalHomeomorph
  let := hsσ.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hsσ.isManifold_chartedSpaceComap
  let := hsτ.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G N)
      fun x : X ↦ ActionCategory.objEquiv G N (τ x))) := hsτ.isManifold_chartedSpaceComap
  intro φ hφ
  have := (actionCategoryPrefunctor h).mpullback_mem_invariantForms
    (hs := hsσ.contMDiff_chartedSpaceComap)
    (ht := contMDiff_target_of_isLocalDiffeomorph_smul hΦσ) contMDiff_id
    (contMDiff_mapTotal_actionCategoryPrefunctor hΦσ hΦτ h) hφ
  -- The prefunctor keeping the labels is the identity on objects, so it pulls every invariant
  -- form back to itself.
  rwa [TauCeti.SmoothForm.mpullback_congr (f := (actionCategoryPrefunctor h).obj) contMDiff_id
    contMDiff_id (actionCategoryPrefunctor_obj_eq_id h), TauCeti.SmoothForm.mpullback_id,
    LinearMap.id_apply] at this

/-- **Slice presentations with the same labels have the same invariant forms.** Let both slice
maps `(h, y) ↦ h • σ y` and `(h, y) ↦ h • τ y` be smooth local diffeomorphisms `G × X → M` and
`G × X → N`, and suppose that an element `g` carries `σ x` to `σ y` exactly when it carries `τ x`
to `τ y`. Then a form on `X` is an invariant form of the pullback of `G ⋉ M` along `σ` exactly
when it is one of the pullback of `G ⋉ N` along `τ`. -/
theorem invariantForms_eq_of_smul_eq_iff
    (hΦσ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hΦτ : IsLocalDiffeomorph (I.prod J) I'' ∞ fun p : G × X ↦ p.1 • τ p.2)
    (h : ∀ (g : G) (x y : X), g • σ x = σ y ↔ g • τ x = τ y) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦσ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦσ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦτ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G N)
        fun x : X ↦ ActionCategory.objEquiv G N (τ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦτ.isLocalHomeomorph).isManifold_chartedSpaceComap
    TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦσ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦσ) V k =
      TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦτ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦτ) V k :=
  le_antisymm (invariantForms_le_of_smul_eq_imp hΦτ hΦσ fun g x y ↦ (h g x y).2)
    (invariantForms_le_of_smul_eq_imp hΦσ hΦτ fun g x y ↦ (h g x y).1)

end InvariantForm

section Comp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M N X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [ContinuousInv G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace N] [ChartedSpace H'' N] [MulAction G N]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M} {e : M → N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Transporting slices along an injective equivariant map keeps the invariant forms.** Let the
slice map `(h, y) ↦ h • σ y` be a smooth local diffeomorphism `G × X → M` and let `e : M → N` be an
injective smooth local diffeomorphism with `e (g • m) = g • e m`, such as an equivariant
diffeomorphism. Then the slice presentations along `σ` and along `e ∘ σ` have the same arrows, and
a form on `X` is an invariant form of one exactly when it is an invariant form of the other. -/
theorem invariantForms_comp_eq_of_injective
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (he : IsLocalDiffeomorph I' I'' ∞ e) (hinj : Function.Injective e)
    (heG : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul (σ := fun x ↦ e (σ x))
      (TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul hΦ he
        heG).isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G N)
        fun x : X ↦ ActionCategory.objEquiv G N (e (σ x)))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul (σ := fun x ↦ e (σ x))
        (TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul hΦ he
          heG).isLocalHomeomorph).isManifold_chartedSpaceComap
    TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k =
      TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul (σ := fun x ↦ e (σ x))
          (TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul hΦ he
            heG).isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul (σ := fun x ↦ e (σ x))
          (TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul hΦ he heG)) V k :=
  invariantForms_eq_of_smul_eq_iff hΦ
    (TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul hΦ he heG) fun g x y ↦ by
    rw [← heG, hinj.eq_iff]

end Comp

end CategoryTheory.InducedCategory
