/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.GroupAction.Hom
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.Groupoid.Action

/-!
# Principal orbibundles

An orbifold is presented by a groupoid `Γ` with a manifold of objects `Γ₀` and a manifold of arrows
`Γ₁`. A **principal orbibundle** with structure group `G` over the presentation is an ordinary
principal `G`-bundle `P → Γ₀` on the objects together with an action of the arrows: an arrow
`a : x ⟶ y` gives a map `P x → P y` of fibres which commutes with the right action of `G`,
compatibly with units and composition and depending smoothly on `a`. This is
`TauCeti.PrincipalOrbibundle`, the principal counterpart of `TauCeti.Orbibundle`.

A `G`-equivariant map `P x → P y` is determined by one element of `G` once points of the two fibres
are chosen: in the preferred trivializations at `x₀` and `y₀` it is the left multiplication by
`TauCeti.PrincipalBundle.inCoordinates x₀ y₀ φ`
(`TauCeti.PrincipalBundle.trivializationAt_apply_eq_inCoordinates_mul`). Smooth dependence on the
arrow means that this element of `G` is a smooth function of the arrow.

No arrow is discarded, and the action need not be free. An arrow `f : x ⟶ x` of the isotropy of `x`
acts on the fibre over `x`, at a point `p`, through the element `g` with `f • p = p · g`, which
defines the isotropy homomorphism `End x →* G` (`TauCeti.PrincipalOrbibundle.isotropyHom`). It may
be nontrivial on arrows which act trivially near `x`, and the quotient of `P` by the arrows is a
principal `G`-bundle over the coarse space only when it is trivial at every point.

**The total space.** The arrows act on the total space of `P` over the projection to `Γ₀`, in the
sense of `TauCeti.GroupoidAction` (`TauCeti.PrincipalOrbibundle.toGroupoidAction`). When the
multiplication of `G` is smooth, they act smoothly: if the arrows `a y`, their targets and the
points `v y` depend smoothly on `y`, so do the points `a y • v y`
(`TauCeti.PrincipalOrbibundle.contMDiffAt_toGroupoidAction_act`). Over a Lie groupoid, and when `P`
is moreover a smooth bundle, this is a smooth groupoid action
(`TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`). Neither smoothness of the
multiplication nor of the bundle is part of `TauCeti.PrincipalOrbibundle`.

**Transition functors.** A functor `F` from `Γ` to `G`, smooth on the arrows, gives the principal
orbibundle on `Γ₀ × G` on which `a : x ⟶ y` acts by `(x, t) ↦ (y, F a * t)`
(`CategoryTheory.Functor.toPrincipalOrbibundle`). Conversely a section `s` of `P` over the objects
gives the functor `F` with `a • s x = s y · F a`
(`TauCeti.PrincipalOrbibundle.transitionFunctor`), which determines the action. It is smooth when
`G` is a Lie group and `s` and the source and target maps of `Γ` are smooth
(`TauCeti.PrincipalOrbibundle.contMDiff_transitionFunctor_map`).

## Main definitions

* `TauCeti.PrincipalOrbibundle`: a principal bundle on the objects with a smooth equivariant action
  of the arrows.
* `TauCeti.PrincipalOrbibundle.toGroupoidAction`: the action on the total space.
* `CategoryTheory.Functor.toPrincipalOrbibundle`: the principal orbibundle of a smooth functor to
  `G`.
* `TauCeti.PrincipalOrbibundle.transitionFunctor`: the transition functor along a section.
* `TauCeti.PrincipalOrbibundle.isotropyHom`: the isotropy homomorphism at a point.

## Main results

* `TauCeti.PrincipalOrbibundle.contMDiffAt_toGroupoidAction_act`: when the multiplication of `G`
  is smooth, smooth families of arrows with smoothly varying targets act smoothly on smooth families
  of points.
* `TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`: a principal orbibundle on a
  smooth bundle over a Lie groupoid, with smooth multiplication on `G`, is a smooth groupoid action.
* `TauCeti.PrincipalOrbibundle.contMDiff_transitionFunctor_map`: when `G` is a Lie group and the
  source and target maps are smooth, transition functors along smooth sections are smooth.
* `TauCeti.PrincipalOrbibundle.transitionFunctor_op_smul_map`: the change of the transition functor
  with the section.
* `TauCeti.PrincipalOrbibundle.isotropyHom_section`: the isotropy homomorphism at a point of a
  section is the restriction of the transition functor.
* `TauCeti.PrincipalOrbibundle.isotropyHom_op_smul` and
  `TauCeti.PrincipalOrbibundle.isotropyHom_act`: the isotropy homomorphism under the right action
  and along an arrow.

## Implementation notes

Smoothness in the arrow is stated as for `TauCeti.Orbibundle`, with
`TauCeti.PrincipalBundle.inCoordinates` in place of Mathlib's
`ContinuousLinearMap.inCoordinates`. The proofs that the arrows act smoothly on the total space
follow those for the frame bundle of a vector orbibundle,
`TauCeti.Orbibundle.contMDiffAt_frameAction_act` and
`TauCeti.Orbibundle.isLieGroupoidAction_frameAction`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.3 (principal
  bundles and their actions by a Lie groupoid).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 2 (orbibundles and
  principal orbibundles).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Chapter I, §5.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (equivSigma equivSigma_apply equivSigma_symm_apply homeomorph proj)
open scoped Manifold ContDiff Topology

namespace TauCeti

/-! ### Principal orbibundles -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A K : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace K]
  (J : ModelWithCorners 𝕜 A K)
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  (IG : ModelWithCorners 𝕜 EG HG) (n : ℕ∞ω)
  {C : Type*} [Category C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  (P : C → Type*) [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)]

/-- A **principal orbibundle** structure on a principal `G`-bundle `P` over the objects of a
category `C` whose total arrows form a manifold modelled on `J`: every arrow `a : x ⟶ y` acts by a
map `P x → P y` commuting with the right action of `G`, identities act by the identity, composites
by composites, and the action read in the preferred trivializations of `P` at the source and the
target of every total arrow, an element of `G`, is `C^n` in the total arrow. -/
@[ext]
structure PrincipalOrbibundle [PrincipalBundle G P] where
  /-- The action `P x → P y` of an arrow `a : x ⟶ y`, which commutes with the right action. -/
  act {x y : C} : (x ⟶ y) → P x →[Gᵐᵒᵖ] P y
  /-- Identity arrows act by the identity. -/
  act_id (x : C) : act (𝟙 x) = .id Gᵐᵒᵖ
  /-- The composite `a ≫ b` acts by the action of `a` followed by that of `b`. -/
  act_comp {x y z : C} (a : x ⟶ y) (b : y ⟶ z) : act (a ≫ b) = (act b).comp (act a)
  /-- The action is `C^n` in the total arrow, read in the trivializations of `P` at the source
  and the target of every total arrow. -/
  contMDiffAt_inCoordinates_act (a₀ : Quiver.Total C) :
    ContMDiffAt J IG n
      (fun a : Quiver.Total C ↦ inCoordinates a₀.left a₀.right (act a.hom)) a₀

namespace PrincipalOrbibundle

variable {J IG n G P} [PrincipalBundle G P] (ρ : PrincipalOrbibundle J IG n G P)

@[simp]
theorem act_id_apply (x : C) (p : P x) : ρ.act (𝟙 x) p = p := by
  simp [ρ.act_id]

@[simp]
theorem act_comp_apply {x y z : C} (a : x ⟶ y) (b : y ⟶ z) (p : P x) :
    ρ.act (a ≫ b) p = ρ.act b (ρ.act a p) := by
  simp [ρ.act_comp]

@[simp]
theorem act_inv_apply_act {x y : C} (a : x ⟶ y) [IsIso a] (p : P x) :
    ρ.act (inv a) (ρ.act a p) = p := by
  rw [← act_comp_apply, IsIso.hom_inv_id, act_id_apply]

@[simp]
theorem act_apply_act_inv {x y : C} (a : x ⟶ y) [IsIso a] (p : P y) :
    ρ.act a (ρ.act (inv a) p) = p := by
  rw [← act_comp_apply, IsIso.inv_hom_id, act_id_apply]

/-! ### The action on the total space -/

/-- The fibres of `P`, with an arrow acting by its action. -/
private def fibers : C ⥤ Type _ where
  obj := P
  map a := TypeCat.ofHom (ρ.act a)
  map_id x := by ext p; simp
  map_comp a b := by ext p; simp

/-- A principal orbibundle is a groupoid action on the projection of the total space of `P`: an
arrow `a` sends a point over its source to its image under the action of `a`, over the target. -/
@[instance_reducible]
def toGroupoidAction : GroupoidAction C (proj G P) :=
  GroupoidAction.ofEquiv (p := Sigma.fst) (X := Σ x, ρ.fibers.obj x) (equivSigma G P) fun v ↦
    congrArg Sigma.fst (equivSigma_apply v)

theorem toGroupoidAction_act (a : Quiver.Total C) (v : ManifoldTotalSpace G P)
    (h : a.left = proj G P v) :
    ρ.toGroupoidAction.act a v h = homeomorph G P
      ⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) ((homeomorph G P).symm v).snd⟩ :=
  -- The action of the functor of fibres on its total space, carried along `equivSigma`.
  (GroupoidAction.act_ofEquiv (X := Σ x, ρ.fibers.obj x) (equivSigma G P)
    (fun v ↦ congrArg Sigma.fst (equivSigma_apply v)) a v h).trans <|
  (congrArg (equivSigma G P).symm (GroupoidAction.act_congr (X := Σ x, ρ.fibers.obj x) rfl
    (equivSigma_apply v) _ h)).trans (equivSigma_symm_apply _)

/-- An arrow `a : x ⟶ y` sends the point `p` over `x` to the point `a • p` over `y`. -/
@[simp]
theorem toGroupoidAction_act_homeomorph {x y : C} (a : x ⟶ y) (p : P x) :
    ρ.toGroupoidAction.act ⟨x, y, a⟩ (homeomorph G P ⟨x, p⟩)
        (ManifoldTotalSpace.proj_homeomorph G x p).symm = homeomorph G P ⟨y, ρ.act a p⟩ := by
  -- The arrow is transported along the source of the point, so that point is generalized first.
  have key (w : TotalSpace G P) (hw : w = ⟨x, p⟩) (h : x = w.proj) :
      ρ.act (Quiver.homOfEq a h rfl) w.snd = ρ.act a p := by
    subst hw
    rw [Quiver.homOfEq_rfl]
  rw [toGroupoidAction_act, key _ ((homeomorph G P).symm_apply_apply _)]

/-- **The arrows commute with the right action** of `G` on the total space. -/
theorem toGroupoidAction_act_smul (a : Quiver.Total C) (g : Gᵐᵒᵖ) (v : ManifoldTotalSpace G P)
    (h : a.left = proj G P (g • v)) :
    ρ.toGroupoidAction.act a (g • v) h =
      g • ρ.toGroupoidAction.act a v (h.trans (ManifoldTotalSpace.proj_smul g v)) := by
  obtain ⟨⟨x, p⟩, rfl⟩ := (homeomorph G P).surjective v
  obtain ⟨z, y, a⟩ := a
  obtain rfl : z = x :=
    h.trans ((ManifoldTotalSpace.proj_smul g _).trans (ManifoldTotalSpace.proj_homeomorph G x p))
  rw [toGroupoidAction_act_homeomorph]
  let := ρ.toGroupoidAction
  refine (GroupoidAction.act_congr rfl (ManifoldTotalSpace.smul_homeomorph g _) _
    (ManifoldTotalSpace.proj_homeomorph G z (g • p)).symm).trans ?_
  rw [toGroupoidAction_act_homeomorph, map_smul, ManifoldTotalSpace.smul_homeomorph]

/-! ### Smoothness of the action on the total space -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]

/-- In the preferred trivializations at `x₀` and `y₀`, the fibre coordinate of `a • w` is the
coordinate of the action of `a` times the fibre coordinate of `w`. -/
private theorem trivializationAt_act_homOfEq (a : Quiver.Total C) (w : TotalSpace G P)
    (h : a.left = w.proj) {x₀ y₀ : C} (hx : w.proj ∈ (trivializationAt G P x₀).baseSet)
    (hy : a.right ∈ (trivializationAt G P y₀).baseSet) :
    (trivializationAt G P y₀ ⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) w.snd⟩).2 =
      inCoordinates x₀ y₀ (ρ.act a.hom) * (trivializationAt G P x₀ w).2 := by
  obtain ⟨x, p⟩ := w
  obtain ⟨z, y, a⟩ := a
  obtain rfl : z = x := h
  rw [Quiver.homOfEq_rfl]
  exact trivializationAt_apply_eq_inCoordinates_mul hx hy (ρ.act a) p

/-- **Smooth families of arrows act smoothly on smooth families of points.** Let the
multiplication of `G` be `C^n`. If the arrows `a y`, their targets and the points `v y` over their
sources are `C^n` functions of a parameter `y` at `y₀`, then the points `a y • v y` are `C^n` at
`y₀`. -/
theorem contMDiffAt_toGroupoidAction_act [ContMDiffMul IG n G]
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
    {L : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {a : M → Quiver.Total C} {v : M → ManifoldTotalSpace G P}
    (h : ∀ y, (a y).left = proj G P (v y)) {y₀ : M} (ha : ContMDiffAt L J n a y₀)
    (hv : ContMDiffAt L (I.prod IG) n v y₀)
    (hr : ContMDiffAt L I n (fun y ↦ (a y).right) y₀) :
    ContMDiffAt L (I.prod IG) n (fun y ↦ ρ.toGroupoidAction.act (a y) (v y) (h y)) y₀ := by
  simp only [toGroupoidAction_act]
  have hv' := ManifoldTotalSpace.contMDiffAt_iff.1 (hv.congr_of_eventuallyEq
    (.of_forall fun y ↦ (homeomorph G P).apply_symm_apply (v y)))
  refine ManifoldTotalSpace.contMDiffAt_iff.2 ⟨hr, ?_⟩
  -- The fibre coordinate of `a y • v y` is the coordinate of `a y` times that of `v y`.
  have hact : ContMDiffAt L IG n
      (fun y ↦ inCoordinates (proj G P (v y₀)) (a y₀).right (ρ.act (a y).hom)) y₀ := by
    rw [← h y₀]
    exact (ρ.contMDiffAt_inCoordinates_act (a y₀)).comp y₀ ha
  refine (hact.mul hv'.2).congr_of_eventuallyEq ?_
  filter_upwards [hv'.1.continuousAt.preimage_mem_nhds
      ((trivializationAt G P (proj G P (v y₀))).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P _)),
    hr.continuousAt.preimage_mem_nhds ((trivializationAt G P (a y₀).right).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P _))] with y hx hy
  exact ρ.trivializationAt_act_homOfEq (a y) _ (h y) hx hy

end Smooth

/-! ### Transition functors -/

section TransitionFunctor

/-- **Division along a composite arrow.** The element of `G` carrying `r` to `(a ≫ b) • p` is the
product of the one carrying `r` to `b • q` and the one carrying `q` to `a • p`, for any point `q`
over the middle object. -/
private theorem division_act_comp {x y z : C} (a : x ⟶ y) (b : y ⟶ z) (p : P x) (q : P y)
    (r : P z) :
    division G r (ρ.act (a ≫ b) p) =
      division G r (ρ.act b q) * division G q (ρ.act a p) := by
  have h : division G q (ρ.act a p) = division G (ρ.act b q) (ρ.act b (ρ.act a p)) :=
    map_division (ψ := id) (fun q g ↦ map_smul (ρ.act b) (op g) q) q _
  rw [act_comp_apply, h, division_mul_division]

variable (s : ∀ x, P x)

/-- The **transition functor** of a principal orbibundle along a global section `s` of `P` on the
objects, for instance after restriction to trivializing charts: the functor `F` to `G`, viewed as a
category with one object, with `a • s x = s y · F a` for every arrow `a : x ⟶ y`
(`TauCeti.PrincipalOrbibundle.transitionFunctor_map_eq_iff`). -/
def transitionFunctor : C ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} a := division G (s y) (ρ.act a (s x))
  map_id x := by rw [act_id_apply, division_self, SingleObj.id_as_one]
  map_comp a b := by rw [SingleObj.comp_as_mul, ρ.division_act_comp a b _ (s _)]

theorem transitionFunctor_map {x y : C} (a : x ⟶ y) :
    (ρ.transitionFunctor s).map a = division G (s y) (ρ.act a (s x)) :=
  (rfl)

/-- The value of the transition functor at `a : x ⟶ y` is the unique `g` with
`a • s x = s y · g`. -/
theorem transitionFunctor_map_eq_iff {x y : C} (a : x ⟶ y) (g : G) :
    (ρ.transitionFunctor s).map a = g ↔ ρ.act a (s x) = op g • s y :=
  division_eq_iff.trans eq_comm

/-- **The transition functor determines the action**: `a • (s x · g) = s y · (F a * g)` for every
arrow `a : x ⟶ y`. -/
theorem act_op_smul_section {x y : C} (a : x ⟶ y) (g : G) :
    ρ.act a (op g • s x) = op ((ρ.transitionFunctor s).map a * g : G) • s y := by
  rw [map_smul, op_mul, mul_smul, ← (ρ.transitionFunctor_map_eq_iff s a _).1 rfl]

/-- **Change of section**: moving the section by `g` multiplies the value of the transition functor
at `a : x ⟶ y` by `(g y)⁻¹` on the left and by `g x` on the right. -/
@[simp]
theorem transitionFunctor_op_smul_map (g : C → G) {x y : C} (a : x ⟶ y) :
    ((ρ.transitionFunctor fun x ↦ op (g x) • s x).map a : G) =
      (g y)⁻¹ * ((ρ.transitionFunctor s).map a : G) * g x := by
  rw [transitionFunctor_map, map_smul, division_smul_right, division_smul_left,
    transitionFunctor_map]

/-- If `G` is a `C^n` Lie group and the source and target maps of the total arrows are `C^n`, the
transition functor along a `C^n` section is `C^n` in the total arrow. -/
theorem contMDiff_transitionFunctor_map [LieGroup IG n G]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]
    (hs : ContMDiff I (I.prod IG) n fun x ↦ homeomorph G P ⟨x, s x⟩)
    (hl : ContMDiff J I n (Quiver.Total.left : Quiver.Total C → C))
    (hr : ContMDiff J I n (Quiver.Total.right : Quiver.Total C → C)) :
    ContMDiff J IG n fun a : Quiver.Total C ↦ ((ρ.transitionFunctor s).map a.hom : G) := by
  refine ContMDiff.division (f := Quiver.Total.right) (hs.comp hr) fun a₀ ↦ ?_
  refine (ρ.contMDiffAt_toGroupoidAction_act (I := I)
    (fun a ↦ (ManifoldTotalSpace.proj_homeomorph G a.left (s a.left)).symm) contMDiffAt_id
    ((hs.comp hl) a₀) (hr a₀)).congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
  exact (ρ.toGroupoidAction_act_homeomorph a.hom (s a.left)).symm

end TransitionFunctor

/-! ### Isotropy -/

section Isotropy

variable {x : C}

/-- The **isotropy homomorphism** of a principal orbibundle at a point `p` over the object `x`: an
arrow `f : x ⟶ x` is sent to the `g` with `f • p = p · g`. Every arrow `x ⟶ x` is kept,
including those which act trivially near `x` (ineffective isotropy). -/
def isotropyHom (p : P x) : End x →* G where
  toFun f := division G p (ρ.act f.asHom p)
  map_one' := by rw [End.one_asHom, act_id_apply, division_self]
  map_mul' f g := by rw [End.mul_asHom, ρ.division_act_comp _ _ _ p]

theorem isotropyHom_apply (p : P x) (f : End x) :
    ρ.isotropyHom p f = division G p (ρ.act f.asHom p) :=
  (rfl)

/-- The isotropy homomorphism at `p` sends `f` to the unique `g` with `f • p = p · g`. -/
theorem isotropyHom_eq_iff {p : P x} {f : End x} {g : G} :
    ρ.isotropyHom p f = g ↔ ρ.act f.asHom p = op g • p := by
  rw [isotropyHom_apply, division_eq_iff, eq_comm]

/-- On the arrows `x ⟶ x`, the transition functor along a section `s` is the isotropy homomorphism
at the point `s x`. -/
theorem isotropyHom_section (s : ∀ x, P x) (f : End x) :
    ρ.isotropyHom (s x) f = (ρ.transitionFunctor s).map f.asHom := by
  rw [isotropyHom_apply, transitionFunctor_map]

/-- Moving the point by `g` conjugates the isotropy homomorphism by `g⁻¹`. -/
@[simp]
theorem isotropyHom_op_smul (p : P x) (g : G) (f : End x) :
    ρ.isotropyHom (op g • p) f = g⁻¹ * ρ.isotropyHom p f * g := by
  rw [isotropyHom_apply, map_smul, division_smul_right, division_smul_left, isotropyHom_apply]

/-- **Isotropy homomorphisms along an arrow.** An isomorphism `a : x ⟶ y` carries the isotropy
homomorphism at `p` to that at `a • p`, through conjugation by `a`. -/
theorem isotropyHom_act {y : C} (a : x ≅ y) (p : P x) (f : End x) :
    ρ.isotropyHom (ρ.act a.hom p) (a.conj f) = ρ.isotropyHom p f := by
  rw [isotropyHom_eq_iff, ← map_smul, ← (ρ.isotropyHom_eq_iff (f := f)).1 rfl]
  simp [Iso.conj_apply_asHom, ← act_comp_apply]

/-- **The arrows act freely over `x` exactly when the isotropy embeds in `G`**: when every arrow
`x ⟶ x` is invertible, the isotropy homomorphism at `p` is injective if and only if only the
identity fixes `p`. -/
theorem injective_isotropyHom_iff [∀ f : x ⟶ x, IsIso f] (p : P x) :
    Function.Injective (ρ.isotropyHom p) ↔ ∀ f : x ⟶ x, ρ.act f p = p → f = 𝟙 x := by
  let : Group (End x) := groupOfIsUnit fun f ↦ (isUnit_iff_isIso f).2 inferInstance
  refine (injective_iff_map_eq_one (ρ.isotropyHom p)).trans (End.homEquiv.forall_congr fun f ↦ ?_)
  rw [isotropyHom_eq_iff, op_one, one_smul, End.ext_iff, End.one_asHom, End.homEquiv_apply]

end Isotropy

/-! ### Principal orbibundles over Lie groupoids -/

section LieGroupoid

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
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [ContMDiffMul IG ∞ G]
  {P : C → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG] (ρ : PrincipalOrbibundle J IG ∞ G P)

/-- **A principal orbibundle over a Lie groupoid is a smooth groupoid action** on the projection of
its total space, when the underlying bundle is smooth and so is the multiplication of `G`. -/
theorem isLieGroupoidAction_toGroupoidAction :
    letI := ρ.toGroupoidAction
    IsLieGroupoidAction I J (I.prod IG) (proj G P) := by
  let := ρ.toGroupoidAction
  have hp := ManifoldTotalSpace.contMDiff_proj ∞ G P I IG
  refine ⟨hp, ?_⟩
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hι := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff
  intro q
  exact ρ.contMDiffAt_toGroupoidAction_act (fun q ↦ q.property) (contMDiff_fst.comp hι q)
    (contMDiff_snd.comp hι q)
    ((IsLieGroupoid.contMDiff_target I J C).comp (contMDiff_fst.comp hι) q)

end LieGroupoid

end PrincipalOrbibundle

end TauCeti

/-! ### The principal orbibundle of a functor -/

namespace CategoryTheory.Functor

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A K : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace K]
  {J : ModelWithCorners 𝕜 A K}
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {C : Type*} [Category C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  (F : C ⥤ SingleObj G) (hF : ContMDiff J IG n fun a : Quiver.Total C ↦ (F.map a.hom : G))

-- Mathlib's composition monoid of equivariant self-maps, in which left multiplications multiply.
attribute [local instance] MulActionHom.End.instMonoidId in
/-- The principal orbibundle on the trivial bundle `C × G` given by a functor `F` from `C` to `G`,
viewed as a category with one object, that is `C^n` on the total arrows: an arrow `a : x ⟶ y` acts
by `(x, t) ↦ (y, F a * t)`. -/
def toPrincipalOrbibundle : PrincipalOrbibundle J IG n G (Trivial C G) where
  act a := MulActionHom.End.mulOppositeEquiv.symm (F.map a : G)
  act_id x := by
    rw [F.map_id, SingleObj.id_as_one]
    exact map_one MulActionHom.End.mulOppositeEquiv.symm
  act_comp a b := by
    rw [F.map_comp, SingleObj.comp_as_mul]
    exact map_mul MulActionHom.End.mulOppositeEquiv.symm _ _
  contMDiffAt_inCoordinates_act a₀ := by
    refine (hF a₀).congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
    beta_reduce
    rw [inCoordinates_trivial]
    exact (MulActionHom.End.mulOppositeEquiv_symm_apply_apply (F.map a.hom : G) 1).trans (mul_one _)

@[simp]
theorem toPrincipalOrbibundle_act {x y : C} (a : x ⟶ y) (t : G) :
    (F.toPrincipalOrbibundle hF).act a (t : Trivial C G x) = ((F.map a : G) * t : G) :=
  (rfl)

/-- The transition functor of `F.toPrincipalOrbibundle` along the unit section is `F`. -/
@[simp]
theorem transitionFunctor_toPrincipalOrbibundle_map {x y : C} (a : x ⟶ y) :
    ((F.toPrincipalOrbibundle hF).transitionFunctor fun _ ↦ (1 : G)).map a = F.map a := by
  rw [PrincipalOrbibundle.transitionFunctor_map_eq_iff]
  simp

@[simp]
theorem isotropyHom_toPrincipalOrbibundle {x : C} (t : G) (f : End x) :
    (F.toPrincipalOrbibundle hF).isotropyHom (t : Trivial C G x) f = t⁻¹ * F.map f.asHom * t := by
  rw [PrincipalOrbibundle.isotropyHom_apply, toPrincipalOrbibundle_act, division_trivial, mul_assoc]

end CategoryTheory.Functor
