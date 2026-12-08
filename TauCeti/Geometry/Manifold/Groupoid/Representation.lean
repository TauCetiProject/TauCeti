/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Representation
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Smooth representations of Lie groupoids on vector bundles

Let `C` be a Lie groupoid (`TauCeti.IsLieGroupoid I J C`) and `V` a smooth real vector bundle with
fibre `F` over its objects. A representation `ρ` of `C` on the fibres of `V`
(`TauCeti.GroupoidRepresentation`) acts on the total space `Bundle.TotalSpace F V` along the
bundle projection (`TauCeti.GroupoidRepresentation.toGroupoidAction`). The representation is
**smooth** (`TauCeti.GroupoidRepresentation.IsSmooth`) when this is a smooth groupoid action
(`TauCeti.IsLieGroupoidAction`): the map `(g, v) ↦ g · v`, from the pairs of an arrow and a vector
over its source to the total space, is smooth. On a proper étale presentation of an orbifold
(`TauCeti.IsProperEtaleGroupoid`), a smooth vector bundle on the objects with a smooth
representation of the arrows is a vector orbibundle: the fibres may carry nontrivial
representations of the isotropy, including of its ineffective part, and the invariant sections
need not contain a local frame
(`TauCeti.GroupoidRepresentation.invariants_ofRepresentation_sign_eq_bot`).

A smooth representation is recognized from a smooth map on all pairs of arrows and vectors that
restricts to the action (`TauCeti.GroupoidRepresentation.isSmooth_of_contMDiff`), and then smooth
families of arrows act smoothly on smooth families of vectors over their sources
(`TauCeti.GroupoidRepresentation.IsSmooth.contMDiff_act`).

The basic examples are the global quotients. For a discrete group `G` acting smoothly on a
manifold `Y`, with the étale Lie groupoid structure on the action groupoid `G ⋉ Y`, every
representation `σ` of `G` on a finite-dimensional space `F` gives a smooth representation of
`G ⋉ Y` on the trivial bundle `Y × F`, the arrow labelled `g` acting on fibres by `σ g`
(`TauCeti.GroupoidRepresentation.isSmooth_ofRepresentation`). For a finite group acting on a
chart this is the local model `[U/G]` of a vector orbibundle; elements of `G` acting trivially on
`U` may still act nontrivially on the fibres.

## Main definitions

* `TauCeti.GroupoidRepresentation.IsSmooth`: a representation on a smooth vector bundle is smooth
  when its action on the total space is a smooth groupoid action.

## Main results

* `TauCeti.GroupoidRepresentation.isSmooth_of_contMDiff`: a representation is smooth when its
  action is the restriction of a smooth map.
* `TauCeti.GroupoidRepresentation.IsSmooth.contMDiff_act`: smooth families of arrows act smoothly
  on smooth families of vectors.
* `TauCeti.GroupoidRepresentation.isSmooth_ofRepresentation`: a representation of a discrete group
  gives a smooth representation of its action groupoid on a trivial bundle.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Section 5.3 (representations of Lie groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in Math. 171,
  Cambridge University Press (2007), Section 2.1 (orbifold vector bundles).
-/

public section

open CategoryTheory Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.GroupoidRepresentation

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section LieGroupoid

variable {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {V : C → Type*} [TopologicalSpace (TotalSpace F V)] [∀ m, AddCommMonoid (V m)]
  [∀ m, Module ℝ (V m)] [∀ m, TopologicalSpace (V m)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {R : Type*} [Semiring R] [∀ m, Module R (V m)]

variable (F) in
/-- **Smooth representations.** A representation of the Lie groupoid `C` on the fibres of the
smooth vector bundle `V` is smooth when its action on the total space is a smooth groupoid action:
the map `(g, v) ↦ g · v` on the pairs of an arrow `g` and a vector `v` over its source is smooth.
On a proper étale presentation of an orbifold, such a representation makes `V` a vector
orbibundle. -/
def IsSmooth (ρ : GroupoidRepresentation R C V) : Prop :=
  letI := ρ.toGroupoidAction F
  IsLieGroupoidAction I J (I.prod 𝓘(ℝ, F)) (TotalSpace.proj : TotalSpace F V → C)

/-- A representation is smooth exactly when its action on the total space is a smooth groupoid
action. -/
theorem isSmooth_iff (ρ : GroupoidRepresentation R C V) :
    ρ.IsSmooth I J F ↔ letI := ρ.toGroupoidAction F
      IsLieGroupoidAction I J (I.prod 𝓘(ℝ, F)) (TotalSpace.proj : TotalSpace F V → C) :=
  Iff.rfl

/-- A representation is smooth when its action on the pairs of an arrow and a vector over its
source is the restriction of a smooth map `Φ` on all pairs of an arrow and a vector. -/
theorem isSmooth_of_contMDiff (ρ : GroupoidRepresentation R C V)
    {Φ : Quiver.Total C × TotalSpace F V → TotalSpace F V}
    (hΦ : ContMDiff (J.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞ Φ)
    (h : ∀ (a : Quiver.Total C) (x : TotalSpace F V) (hx : a.left = x.proj),
      TotalSpace.mk' F a.right (ρ.map (eqToHom hx.symm ≫ a.hom) x.snd) = Φ (a, x)) :
    ρ.IsSmooth I J F :=
  letI := ρ.toGroupoidAction F
  isLieGroupoidAction_of_eq I J (contMDiff_proj (E := V)) hΦ fun q ↦
    (ρ.act_toGroupoidAction F q.val.1 q.val.2 q.property).trans (h _ _ q.property)

/-- **Smooth families act smoothly.** For a smooth representation, if the arrows `a y` and the
vectors `x y` over their sources depend `C^n` on a parameter `y`, for `n ≤ ∞`, then so do the
vectors `a y · x y`. -/
theorem IsSmooth.contMDiff_act {ρ : GroupoidRepresentation R C V} (hρ : ρ.IsSmooth I J F)
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] {n : ℕ∞ω}
    (hn : n ≤ ∞) {a : Y → Quiver.Total C} {x : Y → TotalSpace F V}
    (ha : ContMDiff L J n a) (hx : ContMDiff L (I.prod 𝓘(ℝ, F)) n x)
    (h : ∀ y, (a y).left = (x y).proj) :
    ContMDiff L (I.prod 𝓘(ℝ, F)) n fun y ↦
      TotalSpace.mk' F (a y).right (ρ.map (eqToHom (h y).symm ≫ (a y).hom) (x y).snd) :=
  letI := ρ.toGroupoidAction F
  haveI : IsLieGroupoidAction I J (I.prod 𝓘(ℝ, F)) (TotalSpace.proj : TotalSpace F V → C) := hρ
  (ha.groupoidAct I J hn hx h).congr fun y ↦ (ρ.act_toGroupoidAction F (a y) (x y) (h y)).symm

end LieGroupoid

/-! ### Global quotients -/

section ActionGroupoid

variable {G Y : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [MulAction G Y]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [ContMDiffConstSMul I ∞ G Y]
  [IsLieGroupoid I I (ActionCategory G Y)]

/-- **Representations of a discrete group give smooth representations of its action groupoid.**
For a discrete group `G` acting smoothly on `Y`, a representation `σ` of `G` on `F` gives a smooth
representation of the étale action groupoid `G ⋉ Y` on the trivial bundle with fibre `F`, the
arrow labelled `g` acting on fibres by `σ g`. -/
theorem isSmooth_ofRepresentation (σ : Representation ℝ G F) :
    (ofRepresentation (Y := Y) σ).IsSmooth I I F := by
  -- The fibre coordinate of the total space of the trivial bundle is smooth.
  have hsnd : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      fun x : TotalSpace F (Trivial (ActionCategory G Y) F) ↦ x.snd :=
    (Trivial.contMDiff_mk_iff (b := fun x : TotalSpace F (Trivial (ActionCategory G Y) F) ↦
      x.proj) (f := fun x ↦ x.snd)).1 contMDiff_id |>.2
  refine isSmooth_of_contMDiff I I _
    (Φ := fun q ↦ TotalSpace.mk' F (E := Trivial (ActionCategory G Y) F) q.1.right
      (σ q.1.hom.hom q.2.snd))
    (Trivial.contMDiff_mk_iff.2 ⟨(ActionGroupoid.contMDiff_target I ∞ G Y).comp contMDiff_fst,
      fun q₀ ↦ ?_⟩) fun a x hx ↦ ?_
  · -- Near `q₀` every arrow has the label `g` of `q₀`, so the fibre map is the linear map `σ g`.
    have hL : ContMDiff (I.prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, F) ∞
        fun q : Quiver.Total (ActionCategory G Y) × TotalSpace F (Trivial (ActionCategory G Y) F) ↦
          LinearMap.toContinuousLinearMap (σ q₀.1.hom.hom) q.2.snd :=
      (LinearMap.toContinuousLinearMap (σ q₀.1.hom.hom)).contMDiff.comp
        (hsnd.comp contMDiff_snd)
    refine (hL q₀).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_discrete {q₀.1.hom.hom}).preimage
      ((ActionGroupoid.continuous_label G Y).comp continuous_fst)).mem_nhds rfl] with q hq
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hq
    simp [hq]
  · -- The arrow moved to start at the base point of `x` keeps its label.
    obtain ⟨a₁, a₂, f⟩ := a
    obtain ⟨m, v⟩ := x
    dsimp only at hx
    subst hx
    simp [ofRepresentation_map]

end ActionGroupoid

end TauCeti.GroupoidRepresentation
