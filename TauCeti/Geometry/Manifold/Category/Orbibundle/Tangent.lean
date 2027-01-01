/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Metric
public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Bisection
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Etale.Basic
import TauCeti.Geometry.Manifold.Groupoid.Functor
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.CategoryTheory.ActionGroupoid.Effective

/-!
# The tangent orbibundle of an étale Lie groupoid

Let `C` be an étale Lie groupoid, with object manifold `C` and arrow manifold `Quiver.Total C`:
its source, and hence its target, is a local diffeomorphism from the arrows to the objects. An
arrow `a : x ⟶ y` then acts on tangent vectors, by

`T_x C → T_y C,  v ↦ dt_a ((ds_a)⁻¹ v)`,

the derivative at `x` of the germ of diffeomorphism of the objects that `a` induces. This action
makes the tangent bundle of the objects an orbibundle (`TauCeti.Orbibundle.tangent`): the tangent
orbibundle of the orbifold presented by `C`. Every arrow is kept, so the fibre at `x` is a
representation of the whole isotropy group, ineffective arrows included.

The action is characterized by `dt_a = act a ∘ ds_a` (`TauCeti.Orbibundle.tangent_act_eq_iff`).
Along a local bisection `σ` through `a`, whose arrows `σ z : z ⟶ φ z` are typed by their targets,
it is the derivative of the target map: `act (σ z) = dφ_z`
(`TauCeti.Orbibundle.tangent_act_of_isLocalBisection`). Since every arrow lies on a local
bisection and the pointwise product of two local bisections is a local bisection with target map
the composite, functoriality of the action is the chain rule, and its smoothness in the arrow is
the smoothness of `z ↦ dφ_z`: near `a`, every arrow is the arrow of the bisection at its source.

An ineffective arrow, one near which source and target agree, acts by the identity
(`TauCeti.Orbibundle.tangent_act_eq_id_of_mem_ineffectiveArrows`): the ineffective kernel acts
trivially on tangent spaces. On a proper étale Lie groupoid the converse holds
(`TauCeti.IsProperEtaleGroupoid.tangent_act_eq_id_iff`): an isotropy arrow `g : x ⟶ x` acting by
the identity on `T_x C` is ineffective. Near `x` the finite isotropy group acts smoothly on a
neighbourhood of `x` (`TauCeti.exists_contMDiff_isotropy_action_of_proper_source_target`), the
tangent action of `g` is the derivative at `x` of the action of `g`, and by Bochner linearization
an element of a finite group fixing `x` with derivative the identity there acts as the identity
near `x` (`TauCeti.tangentRepresentation_eq_one_iff`). So the isotropy representations of the
tangent orbibundle detect exactly the ineffective arrows. Without properness this fails: the
action groupoid of `ℤ` acting on `ℝ` through `x ↦ x + x³` is étale, and its arrow labelled `1` at
`0` has derivative `1` there without inducing the identity germ.

The tangent orbibundle is natural in functors. If `K : D ⥤ C` is a functor between étale Lie
groupoids whose map of total arrows is differentiable at `a : x ⟶ y`, the derivative of the
object map intertwines the two tangent actions, `act (K.map a) ∘ dK_x = dK_y ∘ act a`
(`TauCeti.Orbibundle.tangent_act_map_comp_mfderiv`): both sides composed with the derivative of
the source at `a` are the derivative of the target of `C` along the map of total arrows, by the
chain rule for `K.obj ∘ s = s ∘ K` and `K.obj ∘ t = t ∘ K`
(`CategoryTheory.Functor.mfderiv_obj_comp_mfderiv_left`,
`CategoryTheory.Functor.mfderiv_obj_comp_mfderiv_right`). For a `C^∞` functor, the derivative
of its object map is thus an equivariant map from the tangent orbibundle of `D` to the pullback of
the tangent orbibundle of `C` (`TauCeti.Orbibundle.pullback`). Differentiability on total arrows
cannot be dropped: on the action groupoid of `ℤ/2` acting on `ℝ` by `x ↦ -x`, the functor that is
the identity except that it sends the isotropy arrow at `0` to the identity arrow is a functor,
the identity on objects, and the two sides at that arrow are `1` and `-1`.

On a proper étale Lie groupoid, averaging over the arrows with a cutoff function
(`TauCeti.Orbibundle.exists_contMDiffRiemannianMetric_inner_act_act`) gives a Riemannian metric on
the objects for which every arrow is an isometry
(`TauCeti.IsProperEtaleGroupoid.exists_contMDiffRiemannianMetric_inner_tangent_act`): an orbifold
carries a Riemannian metric, invariant under its full isotropy.

## Main definitions

* `TauCeti.Orbibundle.tangent`: the tangent orbibundle of an étale Lie groupoid.

## Main results

* `TauCeti.Orbibundle.tangent_act_eq_iff`: the action of `a` is the unique linear map `L` with
  `L ∘ ds_a = dt_a`.
* `TauCeti.Orbibundle.tangent_act_apply_mfderiv_left_comp`: along a differentiable family of
  arrows, the action sends the derivative of the sources to that of the targets.
* `TauCeti.Orbibundle.tangent_act_eq_mfderiv_right_comp`: along a local section of the source,
  differentiable at a point, the action is the derivative of the target of the section there.
* `TauCeti.Orbibundle.tangent_act_of_isLocalBisection`: along a local bisection, the action is
  the derivative of the target map.
* `TauCeti.Orbibundle.tangent_act_eq_id_of_mem_ineffectiveArrows`: ineffective arrows act by the
  identity.
* `TauCeti.Orbibundle.tangent_act_map_comp_mfderiv`: the derivative of a functor intertwines the
  tangent actions.
* `TauCeti.IsProperEtaleGroupoid.tangent_act_eq_id_iff`: in a proper étale Lie groupoid, an
  isotropy arrow acts by the identity exactly when it is ineffective.
* `TauCeti.IsProperEtaleGroupoid.exists_contMDiffRiemannianMetric_inner_tangent_act`: a proper
  étale Lie groupoid carries a smooth Riemannian metric on its objects for which every arrow acts
  isometrically.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.5 (étale groupoids and the
  action of arrows on germs).
* I. Moerdijk, [*Orbifolds as groupoids: an introduction*](https://arxiv.org/abs/math/0203100),
  Sections 2–3 (the tangent bundle of an orbifold groupoid and its linear charts).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 1 (the tangent bundle and Riemannian
  metrics of an orbifold).
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace Orbibundle

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))

/-! ### The action of an arrow on tangent vectors -/

include hs in
/-- Along a local bisection `σ` over `U`, the derivative of the target of the arrow `σ x`
composed with the inverse of the derivative of its source is the derivative of the target map
`φ` at `x ∈ U`. -/
private theorem mfderiv_right_comp_inverse_of_isLocalBisection {φ : C → C} {σ : ∀ z, z ⟶ φ z}
    {U : Set C} (h : IsLocalBisection I J σ U) {x : C} (hx : x ∈ U) :
    (mfderiv J I Quiver.Total.right (⟨x, φ x, σ x⟩ : Quiver.Total C)).comp
        (mfderiv J I Quiver.Total.left (⟨x, φ x, σ x⟩ : Quiver.Total C)).inverse =
      mfderiv I I φ x := by
  -- The arrows of `σ` form a section `β` of the source, whose composite with the target is `φ`.
  let β : C → Quiver.Total C := fun z ↦ ⟨z, φ z, σ z⟩
  have hβ : MDifferentiableAt I J β x :=
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt J I Quiver.Total.left (β x) :=
    (IsLieGroupoid.contMDiff_source I J C).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt J I Quiver.Total.right (β x) :=
    (IsLieGroupoid.contMDiff_target I J C).mdifferentiableAt (by simp)
  -- Differentiating `left ∘ β = id` identifies `dβ_x` with the inverse of `ds` at `β x`.
  -- `left ∘ β` is `id` and `right ∘ β` is `φ`, both by definition of `β`.
  have hid : (mfderiv J I Quiver.Total.left (β x)).comp (mfderiv I J β x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [← mfderiv_comp x hl hβ]
    exact mfderiv_id
  have hinv : (mfderiv J I Quiver.Total.left (β x)).inverse = mfderiv I J β x :=
    (ContinuousLinearMap.IsInvertible.eq_inverse_of_comp_eq_id_right
      ((hs (β x)).isInvertible_mfderiv (by simp)) hid).symm
  rw [hinv, ← mfderiv_comp x hr hβ]
  rfl

include hs in
/-- Near an arrow `a₀`, the derivative of the target composed with the inverse of the derivative
of the source, read in the trivializations of the tangent bundle at the source and the target of
`a₀`, is smooth in the arrow. -/
private theorem contMDiffAt_inCoordinates_mfderiv_right_comp_inverse (a₀ : Quiver.Total C) :
    ContMDiffAt J 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun a : Quiver.Total C ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
        (TangentSpace I) a₀.left a.left a₀.right a.right
        ((mfderiv J I Quiver.Total.right a).comp (mfderiv J I Quiver.Total.left a).inverse))
      a₀ := by
  obtain ⟨φ, σ, U, hσ, hU, h⟩ := IsLieGroupoid.exists_isLocalBisection I J a₀
  obtain ⟨x₀, y₀, a₀⟩ := a₀
  dsimp only at hU h
  obtain ⟨-, rfl, h⟩ := Quiver.Total.mk.inj h
  obtain rfl := eq_of_heq h
  -- The arrows of `σ`, as a section of the source.
  let β : C → Quiver.Total C := fun z ↦ ⟨z, φ z, σ z⟩
  have hβ : ContinuousAt β x₀ := (hσ.contMDiffOn.continuousOn).continuousAt (hσ.isOpen.mem_nhds hU)
  have hl : Tendsto Quiver.Total.left (𝓝 (β x₀)) (𝓝 x₀) :=
    hs.isLocalHomeomorph.continuous.continuousAt.tendsto
  -- Near `β x₀` the source is injective, so every arrow there is the arrow of `σ` at its source.
  obtain ⟨W, hW, hinj⟩ := isLocallyInjective_iff_nhds.mp hs.isLocalHomeomorph.isLocallyInjective
    (β x₀)
  have hev : ∀ᶠ a in 𝓝 (β x₀), a.left ∈ U ∧ β a.left = a := by
    filter_upwards [hW, hl.eventually (hβ.tendsto.eventually hW),
      hl.eventually (hσ.isOpen.mem_nhds hU)] with a ha hβa haU
    exact ⟨haU, hinj hβa ha rfl⟩
  -- There the coordinates are those of the derivative of `φ`, which is smooth in the point.
  have hφ : ContMDiffAt I I ∞ φ x₀ := (hσ.isLocalDiffeomorphOn ⟨x₀, hU⟩).contMDiffAt
  refine ((ContMDiffAt.mfderiv_const (m := ∞) hφ le_rfl).comp (β x₀)
    ((IsLieGroupoid.contMDiff_source I J C).contMDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with a ⟨haU, ha⟩
  rw [← ha]
  simp only [Function.comp_apply, inTangentCoordinates, id_eq, β]
  rw [mfderiv_right_comp_inverse_of_isLocalBisection hs hσ haU]

variable (I J C) in
/-- The **tangent orbibundle** of an étale Lie groupoid `C`: an arrow `a : x ⟶ y` acts on tangent
vectors of the objects by `dt_a ∘ (ds_a)⁻¹ : T_x C → T_y C`, the derivative at `x` of the germ of
diffeomorphism that `a` induces (`TauCeti.Orbibundle.tangent_act_of_isLocalBisection`). -/
def tangent : Orbibundle J ∞ E (TangentSpace I : C → Type _) where
  act {x y} a := (mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C)).comp
    (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C)).inverse
  act_id x := by
    rw [mfderiv_right_comp_inverse_of_isLocalBisection hs (isLocalBisection_id I J C)
      (mem_univ x)]
    exact mfderiv_id
  act_comp {x y z} a b := by
    -- Take local bisections through `a` and `b`; their product is a local bisection through
    -- `a ≫ b` whose target map is the composite of theirs.
    obtain ⟨φ, σ, U, hσ, hxU, h⟩ :=
      IsLieGroupoid.exists_isLocalBisection I J (⟨x, y, a⟩ : Quiver.Total C)
    dsimp only at hxU h
    obtain ⟨-, rfl, h⟩ := Quiver.Total.mk.inj h
    obtain rfl := eq_of_heq h
    obtain ⟨ψ, τ, V, hτ, hyV, h'⟩ :=
      IsLieGroupoid.exists_isLocalBisection I J (⟨φ x, z, b⟩ : Quiver.Total C)
    dsimp only at hyV h'
    obtain ⟨-, rfl, h'⟩ := Quiver.Total.mk.inj h'
    obtain rfl := eq_of_heq h'
    rw [mfderiv_right_comp_inverse_of_isLocalBisection hs (hτ.comp hσ) ⟨hxU, hyV⟩,
      mfderiv_right_comp_inverse_of_isLocalBisection hs hσ hxU,
      mfderiv_right_comp_inverse_of_isLocalBisection hs hτ hyV]
    exact mfderiv_comp x
      ((hτ.isLocalDiffeomorphOn ⟨φ x, hyV⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((hσ.isLocalDiffeomorphOn ⟨x, hxU⟩).contMDiffAt.mdifferentiableAt (by simp))
  contMDiffAt_inCoordinates_act a₀ :=
    contMDiffAt_inCoordinates_mfderiv_right_comp_inverse hs a₀

/-- The action of an arrow `a` on tangent vectors is the derivative of the target at `a`
composed with the inverse of the derivative of the source. -/
theorem tangent_act {x y : C} (a : x ⟶ y) :
    (tangent I J C hs).act a = (mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C)).comp
      (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C)).inverse :=
  (rfl)

/-- **The tangent action intertwines the derivatives of source and target**: the derivative of
the target at `a` is the action of `a` composed with the derivative of the source at `a`. -/
@[simp]
theorem tangent_act_comp_mfderiv_left {x y : C} (a : x ⟶ y) :
    ((tangent I J C hs).act a).comp
        (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C)) =
      mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C) := by
  rw [tangent_act, ContinuousLinearMap.comp_assoc,
    ((hs _).isInvertible_mfderiv (by simp)).inverse_comp_self, ContinuousLinearMap.comp_id]

/-- The action of `a` sends the derivative of the source at `a` of a tangent vector to the
derivative of the target at `a` of the same vector. -/
@[simp]
theorem tangent_act_apply_mfderiv_left {x y : C} (a : x ⟶ y)
    (v : TangentSpace J (⟨x, y, a⟩ : Quiver.Total C)) :
    (tangent I J C hs).act a (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C) v) =
      mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C) v :=
  DFunLike.congr_fun (tangent_act_comp_mfderiv_left hs a) v

/-- **The tangent action along a family of arrows.** If a family `β` of arrows is differentiable at
`y`, the arrow `β y` sends the derivative at `y` of the sources of `β` to that of the targets. -/
theorem tangent_act_apply_mfderiv_left_comp {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {β : N → Quiver.Total C} {y : N} (hβ : MDifferentiableAt L J β y)
    (v : TangentSpace L y) :
    (tangent I J C hs).act (β y).hom (mfderiv L I (Quiver.Total.left ∘ β) y v) =
      mfderiv L I (Quiver.Total.right ∘ β) y v := by
  rw [mfderiv_comp y ((IsLieGroupoid.contMDiff_source I J C).mdifferentiableAt (by simp)) hβ,
    mfderiv_comp y ((IsLieGroupoid.contMDiff_target I J C).mdifferentiableAt (by simp)) hβ]
  exact tangent_act_apply_mfderiv_left hs (β y).hom _

/-- Along a local section `σ` of the source, differentiable at `y`, the action of the arrow `σ y`
on tangent vectors is the derivative of the target of `σ`. -/
theorem tangent_act_eq_mfderiv_right_comp {σ : C → Quiver.Total C} {y : C}
    (hσ : MDifferentiableAt I J σ y) (hσs : ∀ᶠ z in 𝓝 y, (σ z).left = z) :
    ((tangent I J C hs).act (σ y).hom : E →L[ℝ] E) = mfderiv I I (Quiver.Total.right ∘ σ) y := by
  ext v
  have hid : mfderiv I I (Quiver.Total.left ∘ σ) y = ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (Filter.EventuallyEq.mfderiv_eq (f₁ := Quiver.Total.left ∘ σ) (f := id) hσs).trans mfderiv_id
  have h := tangent_act_apply_mfderiv_left_comp hs hσ v
  rw [hid] at h
  exact h

/-- **Characterization of the tangent action.** The action of `a : x ⟶ y` is the unique linear map
`L : T_x C → T_y C` with `L ∘ ds_a = dt_a`. -/
theorem tangent_act_eq_iff {x y : C} (a : x ⟶ y) (L : TangentSpace I x →L[ℝ] TangentSpace I y) :
    (tangent I J C hs).act a = L ↔
      L.comp (mfderiv J I Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total C)) =
        mfderiv J I Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total C) := by
  refine ⟨fun h ↦ h ▸ tangent_act_comp_mfderiv_left hs a, fun h ↦ ?_⟩
  rw [tangent_act, ← h, ContinuousLinearMap.comp_assoc,
    ((hs _).isInvertible_mfderiv (by simp)).self_comp_inverse, ContinuousLinearMap.comp_id]

/-- **The tangent action along a local bisection.** If `σ` is a local bisection over `U` with
target map `φ`, the arrow `σ x : x ⟶ φ x` acts on tangent vectors by the derivative of `φ` at
`x ∈ U`. -/
theorem tangent_act_of_isLocalBisection {φ : C → C} {σ : ∀ z, z ⟶ φ z} {U : Set C}
    (h : IsLocalBisection I J σ U) {x : C} (hx : x ∈ U) :
    (tangent I J C hs).act (σ x) = mfderiv I I φ x :=
  mfderiv_right_comp_inverse_of_isLocalBisection hs h hx

/-- **Ineffective arrows act trivially on tangent vectors.** An arrow `g : x ⟶ x` near which
source and target agree, one inducing the identity germ on objects, acts on `T_x C` by the
identity. -/
theorem tangent_act_eq_id_of_mem_ineffectiveArrows {x : C} {g : x ⟶ x}
    (hg : (⟨x, x, g⟩ : Quiver.Total C) ∈ ineffectiveArrows C) :
    (tangent I J C hs).act g = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  -- Source and target agree near `g`, so they have the same derivative there.
  have heq : mfderiv J I Quiver.Total.left (⟨x, x, g⟩ : Quiver.Total C) =
      mfderiv J I Quiver.Total.right (⟨x, x, g⟩ : Quiver.Total C) :=
    Filter.EventuallyEq.mfderiv_eq (mem_ineffectiveArrows_iff.mp hg)
  rw [tangent_act, ← heq, ((hs _).isInvertible_mfderiv (by simp)).self_comp_inverse]

/-! ### Naturality along functors -/

section Functor

variable {F G F' G' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]
  (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))

/-- **The derivative of a functor intertwines the tangent orbibundles.** Let `K : D ⥤ C` be a
functor between étale Lie groupoids whose map of total arrows is differentiable at an arrow
`a : x ⟶ y`. Then the derivative of `K.obj` carries the action of `a` on tangent vectors of `D` to
the action of `K.map a` on tangent vectors of `C`: `act (K.map a) ∘ dK_x = dK_y ∘ act a`. No
differentiability of `K.obj` is assumed: as source and target are local diffeomorphisms, `K.obj`
is differentiable at `x` and `y` because the map of total arrows is differentiable at `a`. For a
`C^∞` functor this holds for every arrow, so the derivative of the object map is an equivariant map
from the tangent orbibundle of `D` to the pullback of the tangent orbibundle of `C`. -/
theorem tangent_act_map_comp_mfderiv {K : D ⥤ C} {x y : D} (a : x ⟶ y)
    (hKa : MDifferentiableAt J' J K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total D)) :
    ((tangent I J C hs).act (K.map a)).comp (mfderiv I' I K.obj x) =
      (mfderiv I' I K.obj y).comp ((tangent I' J' D hs').act a) := by
  -- Both sides agree after composing with the invertible derivative of the source at `a`.
  have hinv := (hs' (⟨x, y, a⟩ : Quiver.Total D)).isInvertible_mfderiv (by simp)
  have key : (((tangent I J C hs).act (K.map a)).comp (mfderiv I' I K.obj x)).comp
        (mfderiv J' I' Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total D)) =
      ((mfderiv I' I K.obj y).comp ((tangent I' J' D hs').act a)).comp
        (mfderiv J' I' Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total D)) := by
    -- The total arrow `K.mapTotal a` is `K.map a` only after unfolding, so the steps are
    -- chained as terms rather than rewritten.
    calc _ = ((tangent I J C hs).act (K.map a)).comp ((mfderiv I' I K.obj x).comp
          (mfderiv J' I' Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total D))) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = ((tangent I J C hs).act (K.map a)).comp
          ((mfderiv J I Quiver.Total.left (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total C)).comp
            (mfderiv J' J K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total D))) :=
          congrArg _ (Functor.mfderiv_obj_comp_mfderiv_left a (by simp) (hs' _)
            ((IsLieGroupoid.contMDiff_source I J C).mdifferentiableAt (by simp)) hKa)
      _ = (((tangent I J C hs).act (K.map a)).comp
          (mfderiv J I Quiver.Total.left (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total C))).comp
            (mfderiv J' J K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total D)) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (mfderiv J I Quiver.Total.right (⟨K.obj x, K.obj y, K.map a⟩ : Quiver.Total C)).comp
            (mfderiv J' J K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total D)) :=
          congrArg (fun L ↦ L.comp
            (mfderiv J' J K.toPrefunctor.mapTotal (⟨x, y, a⟩ : Quiver.Total D)))
            (tangent_act_comp_mfderiv_left hs (K.map a))
      _ = (mfderiv I' I K.obj y).comp
            (mfderiv J' I' Quiver.Total.right (⟨x, y, a⟩ : Quiver.Total D)) :=
          (Functor.mfderiv_obj_comp_mfderiv_right a (by simp)
            ((IsLieGroupoid.isLocalDiffeomorph_source_iff_target I' J' D).1 hs' _)
            ((IsLieGroupoid.contMDiff_target I J C).mdifferentiableAt (by simp)) hKa).symm
      _ = (mfderiv I' I K.obj y).comp (((tangent I' J' D hs').act a).comp
            (mfderiv J' I' Quiver.Total.left (⟨x, y, a⟩ : Quiver.Total D))) :=
          congrArg _ (tangent_act_comp_mfderiv_left hs' a).symm
      _ = _ := (ContinuousLinearMap.comp_assoc _ _ _).symm
  rw [← ContinuousLinearMap.comp_id (((tangent I J C hs).act (K.map a)).comp _),
    ← ContinuousLinearMap.comp_id ((mfderiv I' I K.obj y).comp _), ← hinv.self_comp_inverse,
    ← ContinuousLinearMap.comp_assoc, key, ContinuousLinearMap.comp_assoc]

end Functor

end Orbibundle

/-! ### Invariant Riemannian metrics on proper étale Lie groupoids -/

namespace IsProperEtaleGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I J C]

/-- **Orbifolds carry Riemannian metrics.** A proper étale Lie groupoid carries a smooth
Riemannian metric on its objects for which every arrow, acting on tangent vectors by the tangent
orbibundle, is an isometry. -/
theorem exists_contMDiffRiemannianMetric_inner_tangent_act :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : C → Type _),
      ∀ ⦃x y : C⦄ (a : x ⟶ y) (v w : TangentSpace I x),
        g.inner y ((Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).act a v)
          ((Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).act a w) =
        g.inner x v w := by
  let := Groupoid.ofIsGroupoid (C := C)
  have : T2Space C := IsLieGroupoid.t2Space_objects I J
  have : SecondCountableTopology C := IsLieGroupoid.secondCountableTopology_objects I J C
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  have : T2Space (Quiver.Total C) := t2Space_arrows I J
  exact (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))
    ).exists_contMDiffRiemannianMetric_inner_act_act (isProperMap_source_target I J)
      (isLocalDiffeomorph_source (I := I) (J := J)) (isLocalDiffeomorph_target (I := I) (J := J))

/-- Let `σ` be a section of the source over an open subset `U` of the objects, differentiable at
`x'`, whose target is `Subtype.val ∘ f` for a map `f : U → U`. If source and target have the
same derivative at `σ x'`, then `f` has derivative the identity at `x'`. -/
private theorem mfderiv_eq_id_of_mfderiv_right_eq_left {U : TopologicalSpace.Opens C}
    {σ : U → Quiver.Total C} {f : U → U} {x' : U} (hσ : MDifferentiableAt I J σ x')
    (hsource : Quiver.Total.left ∘ σ = Subtype.val)
    (htarget : Quiver.Total.right ∘ σ = Subtype.val ∘ f)
    (h : mfderiv J I Quiver.Total.right (σ x') = mfderiv J I Quiver.Total.left (σ x')) :
    mfderiv I I f x' = ContinuousLinearMap.id ℝ (TangentSpace I x') := by
  -- Differentiating `left ∘ σ = val` and `right ∘ σ = val ∘ f` at `x'`.
  have hsrc : (mfderiv J I Quiver.Total.left (σ x')).comp (mfderiv I J σ x') =
      mfderiv I I (Subtype.val : U → C) x' := by
    rw [← mfderiv_comp x' ((IsLieGroupoid.contMDiff_source I J C).mdifferentiableAt (by simp)) hσ,
      hsource]
  have htgt : (mfderiv J I Quiver.Total.right (σ x')).comp (mfderiv I J σ x') =
      mfderiv I I (Subtype.val ∘ f) x' := by
    rw [← mfderiv_comp x' ((IsLieGroupoid.contMDiff_target I J C).mdifferentiableAt (by simp)) hσ,
      htarget]
  -- The inclusion of `U` does not change derivatives, and `val ∘ f` and `val` have equal ones.
  ext v
  rw [← Manifold.mfderiv_subtype_val_comp_apply, ← htgt, h]
  exact (DFunLike.congr_fun hsrc v).trans (Manifold.mfderiv_subtype_val_apply _ v)

/-- **The tangent action detects ineffective arrows.** In a proper étale Lie groupoid, an arrow
`g : x ⟶ x` acts by the identity on `T_x C` exactly when it is ineffective: source and target agree
near it, so that it induces the identity germ of diffeomorphism near `x`. -/
theorem tangent_act_eq_id_iff {x : C} (g : x ⟶ x) :
    (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).act g =
        ContinuousLinearMap.id ℝ (TangentSpace I x) ↔
      (⟨x, x, g⟩ : Quiver.Total C) ∈ ineffectiveArrows C := by
  refine ⟨fun h ↦ ?_, Orbibundle.tangent_act_eq_id_of_mem_ineffectiveArrows _⟩
  let := Groupoid.ofIsGroupoid (C := C)
  have := IsLieGroupoid.isTopologicalGroupoid I J C
  have : T2Space (Quiver.Total C) := t2Space_arrows I J
  have hs := isLocalDiffeomorph_source (I := I) (J := J) (C := C)
  -- Near `x`, the finite isotropy group acts smoothly on an open neighbourhood `U` of `x`, and the
  -- arrows labelled by `k = g` form an open embedding `σ` of `U` into the arrows.
  obtain ⟨U, hxU, act, F, hsmul, hfix, hobj, -, -, hopen, hloc, hsource, htarget, hcentre⟩ :=
    exists_contMDiff_isotropy_action_of_proper_source_target (isProperMap_source_target I J) hs
      (isLocalDiffeomorph_target (I := I) (J := J)) IsTopologicalGroupoid.continuous_unit
      IsTopologicalGroupoid.continuous_comp x
  let : MulAction (Aut x) U := act
  let k : Aut x := Aut.of (asIso g)
  let σ : U → Quiver.Total C := fun y ↦
    ⟨_, _, F.map ((ActionCategory.totalEquiv (Aut x) U).symm (k, y)).hom⟩
  let x' : U := ⟨x, hxU⟩
  have hσx : σ x' = ⟨x, x, g⟩ := hcentre k
  -- As `g` acts by the identity, source and target have the same derivative at `g`, so the
  -- action of `k`, the target of `σ`, has derivative the identity at `x`.
  have hst : mfderiv J I Quiver.Total.right (σ x') = mfderiv J I Quiver.Total.left (σ x') := by
    rw [hσx, ← (Orbibundle.tangent_act_eq_iff hs g _).1 h, ContinuousLinearMap.id_comp]
  have hk : mfderiv I I (fun y : U ↦ k • y) x' = ContinuousLinearMap.id ℝ (TangentSpace I x') :=
    mfderiv_eq_id_of_mfderiv_right_eq_left ((hloc k x').mdifferentiableAt (by simp)) (hsource k)
      (htarget k) hst
  -- By Bochner linearization of the finite isotropy action, `k` acts by the identity near `x`.
  have := finite_aut_of_proper_source_target (isProperMap_source_target I J) hs.isLocalHomeomorph x
  have : ContinuousConstSMul (Aut x) U := ⟨fun k ↦ (hsmul.contMDiff_const_smul k).continuous⟩
  have hgerm : k ∈ MulAction.germKernel (Aut x) x' := by
    have hk1 := (tangentRepresentation_eq_one_iff (I := I)
      (fun k _ ↦ (hsmul.contMDiff_const_smul k).contMDiffAt.of_le (by simp)) ⟨k, hfix k⟩).1
    exact hk1 (by rw [tangentRepresentation_apply, hk, ContinuousLinearMap.one_def])
  -- Hence `g`, the arrow of the chart labelled by `k` at `x`, is ineffective.
  rw [← hσx]
  refine (mem_ineffectiveArrows_map_iff_mem_germKernel Subtype.val_injective hobj
    ((ActionCategory.totalEquiv (Aut x) U).symm (k, x')).hom ?_).2 ?_
  · rw [ActionCategory.totalEquiv_symm_apply_hom_hom]
    exact hopen k
  · -- `ActionCategory.back` is the inverse of `ActionCategory.objEquiv`.
    have hback : (ActionCategory.objEquiv (Aut x) U x').back = x' :=
      (ActionCategory.objEquiv (Aut x) U).left_inv x'
    rw [ActionCategory.totalEquiv_symm_apply_hom_hom, ActionCategory.totalEquiv_symm_apply_left,
      hback]
    exact hgerm

end IsProperEtaleGroupoid

end TauCeti
