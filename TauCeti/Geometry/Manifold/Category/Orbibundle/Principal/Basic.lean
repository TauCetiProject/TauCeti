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
import TauCeti.Topology.FiberBundle.Trivialization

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
sense of `TauCeti.GroupoidAction` (`TauCeti.PrincipalOrbibundle.toGroupoidAction`), and smoothly:
if the arrows `a y` and the points `v y` depend smoothly on `y`, so do the points `a y • v y`
(`TauCeti.PrincipalOrbibundle.contMDiffAt_toGroupoidAction_act`). Over a Lie groupoid this is a
smooth groupoid action (`TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`).

**Transition functors.** A functor `F` from `Γ` to `G`, smooth on the arrows, gives the principal
orbibundle on `Γ₀ × G` on which `a : x ⟶ y` acts by `(x, t) ↦ (y, F a * t)`
(`TauCeti.PrincipalOrbibundle.ofFunctor`). Conversely a section `s` of `P` over the objects gives
the functor `F` with `a • s x = s y · F a` (`TauCeti.PrincipalOrbibundle.transitionFunctor`), which
is smooth when `s` is and determines the action.

## Main definitions

* `TauCeti.PrincipalBundle.inCoordinates`: an equivariant map between fibres, read as an element of
  the structure group.
* `TauCeti.PrincipalOrbibundle`: a principal bundle on the objects with a smooth equivariant action
  of the arrows.
* `TauCeti.PrincipalOrbibundle.toGroupoidAction`: the action on the total space.
* `TauCeti.PrincipalOrbibundle.ofFunctor`: the principal orbibundle of a smooth functor to `G`.
* `TauCeti.PrincipalOrbibundle.transitionFunctor`: the transition functor along a section.
* `TauCeti.PrincipalOrbibundle.isotropyHom`: the isotropy homomorphism at a point.

## Main results

* `TauCeti.PrincipalOrbibundle.contMDiffAt_toGroupoidAction_act`: smooth families of arrows act
  smoothly on smooth families of points.
* `TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`: a principal orbibundle over a
  Lie groupoid is a smooth groupoid action.
* `TauCeti.PrincipalOrbibundle.contMDiff_transitionFunctor_map`: transition functors along smooth
  sections are smooth.
* `TauCeti.PrincipalOrbibundle.isotropyHom_op_smul` and
  `TauCeti.PrincipalOrbibundle.isotropyHom_act`: the isotropy homomorphism under the right action
  and along an arrow.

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
open TauCeti.ManifoldTotalSpace (homeomorph proj)
open scoped Manifold ContDiff Topology

namespace TauCeti

/-! ### Coordinates of equivariant maps between fibres -/

namespace PrincipalBundle

variable {B G : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- The **coordinate** of an equivariant map `φ : P x → P y` between fibres of a principal bundle,
in the preferred trivializations at `x₀` and `y₀`: the fibre coordinate of `φ p`, where `p` is the
point over `x` with fibre coordinate `1`. Read in these trivializations over their base sets, `φ`
is left multiplication by this element of `G`
(`TauCeti.PrincipalBundle.trivializationAt_apply_eq_inCoordinates_mul`). -/
def inCoordinates (x₀ y₀ : B) {x y : B} (φ : P x →[Gᵐᵒᵖ] P y) : G :=
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  (trivializationAt G P y₀ ⟨y, φ ((trivializationAt G P x₀).symm x 1)⟩).2

theorem inCoordinates_def [∀ b, Nonempty (P b)] (x₀ y₀ : B) {x y : B} (φ : P x →[Gᵐᵒᵖ] P y) :
    inCoordinates x₀ y₀ φ =
      (trivializationAt G P y₀ ⟨y, φ ((trivializationAt G P x₀).symm x 1)⟩).2 :=
  (rfl)

variable [PrincipalBundle G P]

/-- **Equivariant maps are left multiplications in coordinates.** Over the base sets of the
preferred trivializations at `x₀` and `y₀`, the fibre coordinate of `φ p` is the coordinate of `φ`
times the fibre coordinate of `p`. -/
theorem trivializationAt_apply_eq_inCoordinates_mul {x₀ y₀ x y : B}
    (hx : x ∈ (trivializationAt G P x₀).baseSet) (hy : y ∈ (trivializationAt G P y₀).baseSet)
    (φ : P x →[Gᵐᵒᵖ] P y) (p : P x) :
    (trivializationAt G P y₀ ⟨y, φ p⟩).2 =
      inCoordinates x₀ y₀ φ * (trivializationAt G P x₀ ⟨x, p⟩).2 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  set e := trivializationAt G P x₀
  -- The point `p` is the translate of the point with coordinate `1` by its own coordinate.
  have hp : op (e ⟨x, p⟩).2 • e.symm x 1 = p := by
    rw [← e.symm_apply_mul hx, one_mul, e.symm_apply_apply_mk hx]
  rw [inCoordinates_def, ← (trivializationAt G P y₀).snd_apply_smul hy, ← map_smul, hp]

end PrincipalBundle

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
structure PrincipalOrbibundle where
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

variable {J IG n G P} (ρ : PrincipalOrbibundle J IG n G P)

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

/-- The charted total space as the sigma type of the fibres. -/
private def totalSpaceEquivSigma : ManifoldTotalSpace G P ≃ Σ x, ρ.fibers.obj x :=
  (homeomorph G P).symm.toEquiv.trans
    { toFun v := ⟨v.proj, v.snd⟩
      invFun v := ⟨v.1, v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- A principal orbibundle is a groupoid action on the projection of the total space of `P`: an
arrow `a` sends a point over its source to its image under the action of `a`, over the target. -/
@[instance_reducible]
def toGroupoidAction : GroupoidAction C (proj G P) :=
  GroupoidAction.ofEquiv (p := Sigma.fst) ρ.totalSpaceEquivSigma fun _ ↦ rfl

theorem toGroupoidAction_act (a : Quiver.Total C) (v : ManifoldTotalSpace G P)
    (h : a.left = proj G P v) :
    ρ.toGroupoidAction.act a v h = homeomorph G P
      ⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) ((homeomorph G P).symm v).snd⟩ :=
  -- The action of the functor of fibres on its total space, carried along `totalSpaceEquivSigma`.
  GroupoidAction.act_ofEquiv (p := Sigma.fst) ρ.totalSpaceEquivSigma (fun _ ↦ rfl) a v h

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

variable [PrincipalBundle G P]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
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

/-- **Smooth families of arrows act smoothly on smooth families of points.** If the arrows `a y`
and the points `v y` over their sources are `C^n` functions of a parameter `y` at `y₀`, and the
target map is `C^n` at `a y₀`, then the points `a y • v y` are `C^n` at `y₀`. -/
theorem contMDiffAt_toGroupoidAction_act [ContMDiffMul IG n G]
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
    {L : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {a : M → Quiver.Total C} {v : M → ManifoldTotalSpace G P}
    (h : ∀ y, (a y).left = proj G P (v y)) {y₀ : M} (ha : ContMDiffAt L J n a y₀)
    (hv : ContMDiffAt L (I.prod IG) n v y₀)
    (ht : ContMDiffAt J I n (Quiver.Total.right : Quiver.Total C → C) (a y₀)) :
    ContMDiffAt L (I.prod IG) n (fun y ↦ ρ.toGroupoidAction.act (a y) (v y) (h y)) y₀ := by
  simp only [toGroupoidAction_act]
  have hv' := ManifoldTotalSpace.contMDiffAt_iff.1 (hv.congr_of_eventuallyEq
    (.of_forall fun y ↦ (homeomorph G P).apply_symm_apply (v y)))
  have hr := ht.comp y₀ ha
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

variable [PrincipalBundle G P] (s : ∀ x, P x)

/-- The **transition functor** of a principal orbibundle along a global section `s` of `P` on the
objects, for instance after restriction to trivializing charts: the functor `F` to `G`, viewed as a
category with one object, with `a • s x = s y · F a` for every arrow `a : x ⟶ y`
(`TauCeti.PrincipalOrbibundle.transitionFunctor_map_eq_iff`). -/
def transitionFunctor : C ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} a := division G (s y) (ρ.act a (s x))
  map_id x := by rw [act_id_apply, division_self, SingleObj.id_as_one]
  map_comp {x y z} a b := by
    have h : division G (s z) (ρ.act (a ≫ b) (s x)) =
        division G (s z) (ρ.act b (s y)) * division G (s y) (ρ.act a (s x)) := by
      rw [division_eq_iff, op_mul, mul_smul, smul_division, ← map_smul, smul_division,
        act_comp_apply]
    exact h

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

/-- The transition functor along a `C^n` section is `C^n` in the total arrow. -/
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

section OfFunctor

variable (F : C ⥤ SingleObj G)
  (hF : ContMDiff J IG n fun a : Quiver.Total C ↦ (F.map a.hom : G))

/-- The principal orbibundle on the trivial bundle `C × G` given by a functor `F` from `C` to `G`,
viewed as a category with one object, that is `C^n` on the total arrows: an arrow `a : x ⟶ y` acts
by `(x, t) ↦ (y, F a * t)`. -/
def ofFunctor : PrincipalOrbibundle J IG n G (Trivial C G) where
  act a :=
    { toFun t := (F.map a : G) * (t : G)
      map_smul' g t := (mul_assoc (F.map a : G) (t : G) (unop g)).symm }
  act_id x := by
    ext t
    exact (congrArg (fun g : G ↦ g * (t : G)) (F.map_id x)).trans (one_mul (t : G))
  act_comp a b := by
    ext t
    exact (congrArg (fun g : G ↦ g * (t : G)) (F.map_comp a b)).trans (mul_assoc _ _ _)
  contMDiffAt_inCoordinates_act a₀ := by
    have : ∀ x, Nonempty (Trivial C G x) := fun _ ↦ inferInstanceAs (Nonempty G)
    refine (hF a₀).congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
    have hsymm : (trivializationAt G (Trivial C G) a₀.left).symm a.left 1 = (1 : G) :=
      congrArg Prod.snd ((trivializationAt G (Trivial C G) a₀.left).apply_mk_symm
        (Set.mem_univ _) (1 : G))
    refine (inCoordinates_def _ _ _).trans ?_
    exact (congrArg (fun t : G ↦ (F.map a.hom : G) * t) hsymm).trans (mul_one _)

@[simp]
theorem ofFunctor_act {x y : C} (a : x ⟶ y) (t : G) :
    (ofFunctor F hF).act a (t : Trivial C G x) = ((F.map a : G) * t : G) :=
  (rfl)

/-- The transition functor of `ofFunctor F` along the unit section is `F`. -/
theorem transitionFunctor_ofFunctor_map {x y : C} (a : x ⟶ y) :
    ((ofFunctor F hF).transitionFunctor fun _ ↦ (1 : G)).map a = F.map a := by
  rw [transitionFunctor_map_eq_iff]
  simp

end OfFunctor

/-! ### Isotropy -/

section Isotropy

variable [PrincipalBundle G P] {x : C}

/-- The **isotropy homomorphism** of a principal orbibundle at a point `p` over the object `x`: an
arrow `f : x ⟶ x` is sent to the `g` with `f • p = p · g`. Every arrow is kept, including those
which act trivially on the objects. -/
def isotropyHom (p : P x) : End x →* G where
  toFun f := division G p (ρ.act f.asHom p)
  map_one' := by rw [End.one_asHom, act_id_apply, division_self]
  map_mul' f g := by
    rw [division_eq_iff, op_mul, mul_smul, smul_division, ← map_smul, smul_division,
      End.mul_asHom, act_comp_apply]

theorem isotropyHom_apply (p : P x) (f : End x) :
    ρ.isotropyHom p f = division G p (ρ.act f.asHom p) :=
  (rfl)

/-- The isotropy homomorphism at `p` sends `f` to the unique `g` with `f • p = p · g`. -/
theorem isotropyHom_eq_iff {p : P x} {f : End x} {g : G} :
    ρ.isotropyHom p f = g ↔ ρ.act f.asHom p = op g • p := by
  rw [isotropyHom_apply, division_eq_iff, eq_comm]

/-- Moving the point by `g` conjugates the isotropy homomorphism by `g⁻¹`. -/
theorem isotropyHom_op_smul (p : P x) (g : G) (f : End x) :
    ρ.isotropyHom (op g • p) f = g⁻¹ * ρ.isotropyHom p f * g := by
  rw [isotropyHom_apply, map_smul, division_smul_right, division_smul_left, isotropyHom_apply]

/-- **Isotropy homomorphisms along an arrow.** An isomorphism `a : x ⟶ y` carries the isotropy
homomorphism at `p` to that at `a • p`, through conjugation by `a`. -/
theorem isotropyHom_act {y : C} (a : x ≅ y) (p : P x) (f : End x) :
    ρ.isotropyHom (ρ.act a.hom p) (a.conj f) = ρ.isotropyHom p f := by
  rw [isotropyHom_eq_iff, ← map_smul, ← (ρ.isotropyHom_eq_iff (f := f)).1 rfl]
  simp [Iso.conj_apply_asHom, ← act_comp_apply]

/-- **The arrows act freely over `x` exactly when the isotropy embeds in `G`**: the isotropy
homomorphism at `p` is injective if and only if only the identity fixes `p`. -/
theorem injective_isotropyHom_iff [IsGroupoid C] (p : P x) :
    Function.Injective (ρ.isotropyHom p) ↔ ∀ f : x ⟶ x, ρ.act f p = p → f = 𝟙 x := by
  refine ⟨fun h f hf ↦ ?_, fun h f g hfg ↦ ?_⟩
  · have : End.of f = 1 := h <| by
      rw [map_one, isotropyHom_eq_iff]
      simpa using hf
    simpa using congrArg End.asHom this
  · rw [isotropyHom_eq_iff, ← (ρ.isotropyHom_eq_iff (f := g)).1 rfl] at hfg
    have := h (f.asHom ≫ inv g.asHom) (by rw [act_comp_apply, hfg, act_inv_apply_act])
    rw [IsIso.comp_inv_eq, Category.id_comp] at this
    exact End.ext this

@[simp]
theorem isotropyHom_ofFunctor (F : C ⥤ SingleObj G)
    (hF : ContMDiff J IG n fun a : Quiver.Total C ↦ (F.map a.hom : G)) (t : G) (f : End x) :
    (ofFunctor F hF).isotropyHom (t : Trivial C G x) f = t⁻¹ * F.map f.asHom * t := by
  rw [isotropyHom_apply, ofFunctor_act, division_trivial, mul_assoc]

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
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : C → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG] (ρ : PrincipalOrbibundle J IG ∞ G P)

/-- **A principal orbibundle over a Lie groupoid is a smooth groupoid action** on the projection of
its total space. -/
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
    (contMDiff_snd.comp hι q) (IsLieGroupoid.contMDiff_target I J C _)

end LieGroupoid

end PrincipalOrbibundle

end TauCeti
