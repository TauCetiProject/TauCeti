/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Groupoid.Action

/-!
# The principal bundle of a slice presentation

Let a group `G` act on `M` and let `σ : X → M` be a map. The pullback of the action groupoid
`G ⋉ M` along `σ`, Mathlib's induced category
`CategoryTheory.InducedCategory (ActionCategory G M) σ`, has the points of `X` as objects and the
elements `h ∈ G` with `h • σ x = σ y` as arrows from `x` to `y`. When the slice map
`(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M` and the action is proper, it is a proper
étale Lie groupoid
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`). When moreover
the slices meet every orbit, it is intended to serve as an étale slice presentation of the orbit
space `M ⧸ G`; this file does not state that presentation.

This file constructs a principal `G`-bundle over this groupoid, intended to present the projection
`M → M ⧸ G`. On objects it is the trivial bundle `P = X × G → X` (`TauCeti.sliceBundleProj`), with
the right action `(x, t) · k = (x, t k)` of `G`. An arrow `h : x ⟶ y` acts by

`(x, t) ↦ (y, h t)`

(`TauCeti.GroupoidAction.instInducedActionCategoryProd`), and the right action by each `k` is
equivariant for it (`TauCeti.GroupoidAction.isEquivariant_inducedActionCategoryProd_mul_right`).
The map

`π : P → M`, `(x, t) ↦ t⁻¹ • σ x`

(`TauCeti.sliceBundleMap`) is invariant under the arrows, since
`(h t)⁻¹ • σ y = t⁻¹ • h⁻¹ • σ y = t⁻¹ • σ x` (`TauCeti.sliceBundleMap_act`), and it intertwines
the right action on `P` with the right action `z · k = k⁻¹ • z` of `G` on `M`, since
`(t k)⁻¹ • σ x = k⁻¹ • (t⁻¹ • σ x)` (`TauCeti.sliceBundleMap_mk_mul`). The inverse matters: the
map `(x, t) ↦ t • σ x` would send `(y, h t)` to `h t h • σ x` rather than to `t • σ x`.

The map `π` identifies the orbits of the arrows on `P` with the points of `M` it reaches: two points
of `P` have the same image exactly when an arrow carries one to the other
(`TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`), and `π` is onto exactly when every orbit of `G`
meets the image of `σ` (`TauCeti.surjective_sliceBundleMap_iff`), as it does for a covering family
of slices. Then the orbits of the arrows on `P` are in bijection with the points of `M`, and the
right action of `G` descends to `z · k = k⁻¹ • z`. Written as a left action of the action groupoid
`G ⋉ M` along `π`, this right action makes `P` the Morita bibundle between the pullback and
`G ⋉ M` (`TauCeti.Geometry.Manifold.Etale.Proper.Slice.Bibundle`). For a locally free action of a
torus on a regular level of a momentum map, the bundle is intended to serve as the level principal
torus bundle of locally free reduction; this file does not prove that identification.

When the slice map is a `C^n` local diffeomorphism and `G` is a Lie group, `π` is a `C^n` local
diffeomorphism too, as the slice map composed with the diffeomorphism `(x, t) ↦ (t⁻¹, x)`
(`TauCeti.isLocalDiffeomorph_sliceBundleMap`). For a proper action the arrows act smoothly on `P`
(`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`), since the label of an arrow depends
smoothly on it (`CategoryTheory.InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul`).

## Main definitions

* `TauCeti.sliceBundleProj`: the projection `X × G → X` onto the objects of the pullback of `G ⋉ M`
  along `σ`.
* `TauCeti.GroupoidAction.instInducedActionCategoryProd`: the action of the arrows of the pullback
  of `G ⋉ M` along `σ` on `X × G`, an arrow `h : x ⟶ y` acting by `(x, t) ↦ (y, h t)`.
* `TauCeti.sliceBundleMap`: the map `(x, t) ↦ t⁻¹ • σ x` from `X × G` to `M`.

## Main results

* `TauCeti.GroupoidAction.isEquivariant_inducedActionCategoryProd_mul_right`: the right action of
  `G` on `X × G` is equivariant for the action of the arrows.
* `TauCeti.sliceBundleMap_act`: the map to `M` is invariant under the arrows.
* `TauCeti.sliceBundleMap_mk_mul`: it intertwines the right actions.
* `TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`: its fibres are the orbits of the arrows.
* `TauCeti.surjective_sliceBundleMap_iff`: it is onto exactly when the slices meet every orbit.
* `TauCeti.sliceBundleMap_comp`, `TauCeti.exists_smul_comp_eq_of_surjective`: composing the slices
  with an equivariant map composes the map to `M` with it, and keeps a covering family covering
  when the map is onto.
* `TauCeti.contMDiff_sliceBundleMap`: it is smooth when `σ` is.
* `TauCeti.isLocalDiffeomorph_sliceBundleMap`: it is a local diffeomorphism.
* `TauCeti.isLieGroupoidAction_inducedActionCategoryProd`: for a proper action, the arrows act
  smoothly.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
-/

public section

open CategoryTheory Function
open scoped Manifold ContDiff

namespace TauCeti

variable {G M X : Type*}

/-! ### The action of the arrows on `X × G` -/

section Monoid

variable [Monoid G] [MulAction G M]

variable (G) (σ : X → M) in
/-- The projection `(x, t) ↦ x` of the principal bundle `X × G` of a slice presentation onto the
objects `X` of the pullback of `G ⋉ M` along `σ`, the anchor of the action of its arrows. -/
@[expose]
def sliceBundleProj : X × G → InducedCategory (ActionCategory G M)
    fun x : X ↦ ActionCategory.objEquiv G M (σ x) :=
  Prod.fst

@[simp]
theorem sliceBundleProj_apply (σ : X → M) (q : X × G) : sliceBundleProj G σ q = q.1 :=
  (rfl)

/-- The projection `(x, t) ↦ x` of the principal bundle onto the objects is smooth. -/
theorem contMDiff_sliceBundleProj {E H F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {n : ℕ∞ω} [TopologicalSpace G]
    [ChartedSpace H G] [TopologicalSpace X] [ChartedSpace K X] (σ : X → M) :
    ContMDiff (J.prod I) J n (sliceBundleProj G σ) :=
  contMDiff_fst

/-- The projection `(x, t) ↦ x` of the principal bundle onto the objects is a submersion. -/
theorem isSubmersion_sliceBundleProj {E H F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {n : ℕ∞ω} [TopologicalSpace G]
    [ChartedSpace H G] [IsManifold I n G] [TopologicalSpace X] [ChartedSpace K X]
    [IsManifold J n X] (σ : X → M) :
    Manifold.IsSubmersion (J.prod I) J n (sliceBundleProj G σ) := by
  rw [show sliceBundleProj G σ = Prod.fst from funext (sliceBundleProj_apply σ)]
  exact Manifold.isSubmersion_fst

namespace GroupoidAction

/-- **The arrows of a slice presentation act on its principal bundle.** The pullback of the action
groupoid `G ⋉ M` along `σ : X → M` acts on the projection `X × G → X`: an arrow `h : x ⟶ y`,
an element `h` with `h • σ x = σ y`, sends `(x, t)` to `(y, h t)`. -/
instance instInducedActionCategoryProd (σ : X → M) :
    GroupoidAction (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) (sliceBundleProj G σ) where
  act a q _ := (a.right, a.hom.hom.hom * q.2)
  p_act _ _ _ := rfl
  act_unit q := Prod.ext rfl (one_mul q.2)
  act_comp a b q _ hab := by
    -- The label of a composite is the product of the labels, in the order of the action.
    rw [Quiver.Total.comp_def]
    simp [mul_assoc]

variable {σ : X → M}

/-- An arrow `h : x ⟶ y` sends `(x, t)` to `(y, h t)`. -/
@[simp]
theorem act_inducedActionCategoryProd (a : Quiver.Total (InducedCategory (ActionCategory G M)
    fun x : X ↦ ActionCategory.objEquiv G M (σ x))) (q : X × G) (h : a.left = q.1) :
    act (p := sliceBundleProj G σ) a q h = (a.right, a.hom.hom.hom * q.2) :=
  (rfl)

/-- **The arrows commute with the right action.** For each `k : G`, the right action
`(x, t) ↦ (x, t k)` is equivariant for the action of the arrows: acting by an arrow on `(x, t k)`
gives the image of `(x, t)` multiplied on the right by `k`. -/
theorem isEquivariant_inducedActionCategoryProd_mul_right (k : G) :
    IsEquivariant (sliceBundleProj G σ) (sliceBundleProj G σ) fun q : X × G ↦ (q.1, q.2 * k) where
  p_comp _ := rfl
  map_act _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

end GroupoidAction

end Monoid

/-! ### The map to `M` -/

variable [Group G] [MulAction G M]

variable (σ : X → M) in
/-- The projection of the principal bundle `X × G` of a slice presentation to `M`, the map
`(x, t) ↦ t⁻¹ • σ x`. It is invariant under the arrows (`sliceBundleMap_act`), intertwines the
right actions (`sliceBundleMap_mk_mul`), and its fibres are the orbits of the arrows
(`sliceBundleMap_eq_sliceBundleMap_iff`). -/
def sliceBundleMap (q : X × G) : M :=
  q.2⁻¹ • σ q.1

variable {σ : X → M}

theorem sliceBundleMap_apply (q : X × G) : sliceBundleMap σ q = q.2⁻¹ • σ q.1 :=
  (rfl)

@[simp]
theorem sliceBundleMap_mk (x : X) (t : G) : sliceBundleMap σ (x, t) = t⁻¹ • σ x :=
  (rfl)

/-- The unit section `x ↦ (x, 1)` is sent to `σ`. -/
theorem sliceBundleMap_mk_one (x : X) : sliceBundleMap σ (x, (1 : G)) = σ x := by
  simp

/-- **The map to `M` intertwines the right actions.** Multiplying `t` on the right by `k` acts
on `t⁻¹ • σ x` by `k⁻¹`. -/
theorem sliceBundleMap_mk_mul (x : X) (t k : G) :
    sliceBundleMap σ (x, t * k) = k⁻¹ • sliceBundleMap σ (x, t) := by
  simp [mul_smul]

/-- **The map to `M` is invariant under the arrows.** For an arrow `h : x ⟶ y`,
`(h t)⁻¹ • σ y = t⁻¹ • σ x`. -/
theorem sliceBundleMap_act (a : Quiver.Total (InducedCategory (ActionCategory G M)
    fun x : X ↦ ActionCategory.objEquiv G M (σ x))) (q : X × G) (h : a.left = q.1) :
    sliceBundleMap σ (GroupoidAction.act (p := sliceBundleProj G σ) a q h) =
      sliceBundleMap σ q := by
  obtain ⟨x, t⟩ := q
  obtain rfl : a.left = x := h
  -- The label `h` of the arrow satisfies `h • σ x = σ y`.
  have ha : a.hom.hom.hom • σ a.left = σ a.right := ActionCategory.hom_smul a.hom.hom
  simp only [GroupoidAction.act_inducedActionCategoryProd, sliceBundleMap_mk, mul_inv_rev,
    mul_smul, ← ha, inv_smul_smul]

/-- **The fibres of the map to `M` are the orbits of the arrows.** Two points of `X × G` have the
same image in `M` exactly when an arrow carries the first to the second. -/
theorem sliceBundleMap_eq_sliceBundleMap_iff {q q' : X × G} :
    sliceBundleMap σ q = sliceBundleMap σ q' ↔
      ∃ (a : Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) (h : a.left = q.1),
        GroupoidAction.act (p := sliceBundleProj G σ) a q h = q' := by
  refine ⟨fun hq ↦ ?_, fun ⟨a, h, ha⟩ ↦ ha ▸ (sliceBundleMap_act a q h).symm⟩
  obtain ⟨x, t⟩ := q
  obtain ⟨y, s⟩ := q'
  -- The arrow from `x` to `y` labelled `s t⁻¹` carries `(x, t)` to `(y, s)`.
  have hg : (s * t⁻¹) • σ x = σ y := by
    rw [sliceBundleMap_mk, sliceBundleMap_mk, inv_smul_eq_iff] at hq
    rw [mul_smul, hq, inv_smul_smul, smul_inv_smul]
  refine ⟨⟨x, y, InducedCategory.homMk (Functor.Elements.homMk (s * t⁻¹) hg)⟩, rfl, ?_⟩
  simp

/-- **The map to `M` is onto exactly when the slices meet every orbit.** -/
theorem surjective_sliceBundleMap_iff :
    Surjective (sliceBundleMap σ : X × G → M) ↔ ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨⟨x, t⟩, hy⟩ := h y
    exact ⟨t⁻¹, x, hy⟩
  · obtain ⟨g, x, hy⟩ := h y
    exact ⟨(x, g⁻¹), by rw [sliceBundleMap_mk, inv_inv, hy]⟩

/-- **Transport along an equivariant map.** If `e : M → N` commutes with the actions, the map to `N`
of the slices `e ∘ σ` is `e` composed with the map to `M` of the slices `σ`: the two families of
slices have the same bundle `X × G`, and `e` intertwines their maps to `M` and to `N`. -/
theorem sliceBundleMap_comp {N : Type*} [MulAction G N] {e : M → N}
    (he : ∀ (g : G) (y : M), e (g • y) = g • e y) :
    (sliceBundleMap (e ∘ σ) : X × G → N) = e ∘ sliceBundleMap σ :=
  funext fun q ↦ by rw [comp_apply, sliceBundleMap_apply, sliceBundleMap_apply, he, comp_apply]

/-- **Covering families of slices along an equivariant surjection.** If the slices `σ` meet every
orbit of `M` and `e : M → N` is an equivariant surjection, the slices `e ∘ σ` meet every orbit of
`N`. -/
theorem exists_smul_comp_eq_of_surjective {N : Type*} [MulAction G N] {e : M → N}
    (he : ∀ (g : G) (y : M), e (g • y) = g • e y) (hsurj : Surjective e)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) (y : N) :
    ∃ g : G, ∃ x : X, g • e (σ x) = y := by
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨g, x, rfl⟩ := hcov z
  exact ⟨g, x, (he g (σ x)).symm⟩

/-! ### Smoothness -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {n : ℕ∞ω}
  [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace M] [ChartedSpace H' M]
  [TopologicalSpace X] [ChartedSpace K X] {σ : X → M}

/-- **The map to `M` is smooth.** If `G` is a `C^n` Lie group acting `C^n` on `M` and `σ` is `C^n`,
then so is `(x, t) ↦ t⁻¹ • σ x`. -/
theorem contMDiff_sliceBundleMap [LieGroup I n G] [ContMDiffSMul I I' n G M]
    (hσ : ContMDiff J I' n σ) : ContMDiff (J.prod I) I' n (sliceBundleMap σ : X × G → M) :=
  ContMDiffSMul.contMDiff_smul.comp (((contMDiff_inv I n).comp contMDiff_snd).prodMk
    (hσ.comp contMDiff_fst))

/-- **The map to `M` is a local diffeomorphism.** If `G` is a `C^n` Lie group and the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, then so is
`(x, t) ↦ t⁻¹ • σ x`: it is the slice map composed with the diffeomorphism `(x, t) ↦ (t⁻¹, x)`. -/
theorem isLocalDiffeomorph_sliceBundleMap [LieGroup I n G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    IsLocalDiffeomorph (J.prod I) I' n (sliceBundleMap σ : X × G → M) := by
  let D : (X × G) ≃ₘ^n⟮J.prod I, I.prod J⟯ (G × X) :=
    (Diffeomorph.prodComm J I X G n).trans
      (Diffeomorph.prodCongr (Lie.invDiffeomorph I n G) (Diffeomorph.refl J X n))
  have hD : sliceBundleMap σ = (fun p : G × X ↦ p.1 • σ p.2) ∘ D := by
    funext ⟨x, t⟩
    simp [D]
  rw [hD]
  exact fun q ↦ (D.isLocalDiffeomorph q).comp (hg := hΦ (D q))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [IsManifold J ∞ X] [T2Space X] [SecondCountableTopology X] [T2Space G]
  [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M]

/-- **The arrows act smoothly on the principal bundle.** If a Lie group `G` acts continuously and
properly on `M`, and the slice map `(h, y) ↦ h • σ y` is a smooth local diffeomorphism
`G × X → M`, the action `(x, t) ↦ (y, h t)` of the arrows `h : x ⟶ y` of the proper étale Lie
groupoid, the pullback of `G ⋉ M` along `σ`, on `X × G` is smooth. -/
theorem isLieGroupoidAction_inducedActionCategoryProd [LieGroup I ∞ G] [IsTopologicalGroup G]
    [ContinuousSMul G M] [ProperSMul G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) :
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :=
      (InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hΦ).toIsLieGroupoid
    IsLieGroupoidAction J J (J.prod I) (sliceBundleProj G σ) := by
  intro _ _ _
  -- The action map is the restriction of `(a, (x, t)) ↦ (a.right, label a * t)`, smooth because the
  -- target and the label of an arrow are.
  refine isLieGroupoidAction_of_eq J J (contMDiff_sliceBundleProj σ)
    (Φ := fun r : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × (X × G) ↦
        ((r.1.right : X), r.1.hom.hom.hom * r.2.2)) ?_ fun _ ↦ rfl
  exact ((InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hΦ).comp contMDiff_fst).prodMk
    (((InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul hΦ).comp contMDiff_fst).mul
      (contMDiff_snd.comp contMDiff_snd))

end Smooth

end TauCeti
