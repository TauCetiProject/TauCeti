/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Groupoid.Action
public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Principal orbibundles

Let `C` be a category whose objects and total arrows are manifolds, such as a Lie groupoid, and let
`G` be a Lie group. A **principal orbibundle** over `C` is a principal `G`-bundle `P` over the
manifold of objects together with an action of the arrows: an arrow `a : x ⟶ y` acts by a map
`P x → P y` commuting with the right action of `G`, identities act trivially, composites act by
composites, and the action depends smoothly on the arrow. When `C` is a proper étale groupoid
presenting an orbifold, these are the principal bundles over the orbifold. They are the nonlinear
counterpart of the vector orbibundles `TauCeti.Orbibundle`.

The structure `TauCeti.PrincipalOrbibundle` records only the action of the arrows, for a fibre
bundle `P` with model fibre `G` and an action of `G` on each fibre. That `P` is principal is the
separate class `TauCeti.PrincipalBundle G P`, used for the isotropy homomorphisms, and that it is
smooth is the separate class `TauCeti.ContMDiffFiberBundle`, used for the smooth groupoid action on
the total space.

Smoothness is read in the trivializations of `P`. Near a total arrow `a₀`, in the trivializations at
the source and the target of `a₀`, the action of an arrow `a` is required to be left multiplication
by an element of `G` which is a `C^n` function of `a` at `a₀`. (When `P` is principal, so that
its trivializations are equivariant, every map commuting with the right action of `G` has this
form, and only the smoothness is a condition.) It follows that smooth families of arrows act
smoothly on smooth families of points (`TauCeti.PrincipalOrbibundle.contMDiffAt_homeomorph_act`).

An arrow `f : x ⟶ x` moves a point `p` over `x` to `p • h f` for a unique `h f` in `G`. This defines
the **isotropy homomorphism** `End x → G` at `p` (`TauCeti.PrincipalOrbibundle.isotropyHom`). It is
conjugated by `g` when `p` is replaced by `p • g`, and it is transported along the arrows of a
groupoid. Its kernel consists of the arrows that fix `p`, equivalently the whole fibre. Every arrow
is kept, including the ineffective ones, which may act nontrivially on `P`.

The arrows act on the total space of `P` (`TauCeti.PrincipalOrbibundle.toGroupoidAction`), and over
a Lie groupoid this is a smooth groupoid action
(`TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`) commuting with the right action
of `G`, a principal orbibundle in the sense of the class `TauCeti.IsPrincipalOrbibundle`
(`TauCeti.PrincipalOrbibundle.isPrincipalOrbibundle_toGroupoidAction`). That class is a condition on
an action on the total space over a Lie groupoid; the structure here is stated on the fibres, over
any category with a manifold of arrows, and in every smoothness class. On the trivial bundle a
smooth `G`-valued function `φ` of the arrows with `φ (a ≫ b) = φ b * φ a` defines a principal
orbibundle (`TauCeti.PrincipalOrbibundle.ofTrivial`).

## Main definitions

* `TauCeti.PrincipalOrbibundle`: a smooth action of the arrows on a bundle over the objects with
  model fibre `G`, commuting with the fibrewise right action of `G`.
* `TauCeti.PrincipalOrbibundle.actEquiv`: the action of an isomorphism as a bijection of fibres.
* `TauCeti.PrincipalOrbibundle.isotropyHom`: the isotropy homomorphism `End x →* G` at a point.
* `TauCeti.PrincipalOrbibundle.ofTrivial`: the structure on a trivial bundle given by a smooth
  functorial `G`-valued function of the arrows.
* `TauCeti.PrincipalOrbibundle.toGroupoidAction`: the action on the total space.

## Main results

* `TauCeti.PrincipalOrbibundle.isotropyHom_op_smul`, `TauCeti.PrincipalOrbibundle.isotropyHom_act`:
  the isotropy homomorphism under change of the point and under transport along an arrow.
* `TauCeti.PrincipalOrbibundle.contMDiffAt_homeomorph_act`: the action is smooth in the arrow and
  the point.
* `TauCeti.PrincipalOrbibundle.isLieGroupoidAction_toGroupoidAction`: over a Lie groupoid, the
  action on the total space is a smooth groupoid action.
* `TauCeti.PrincipalOrbibundle.isPrincipalOrbibundle_toGroupoidAction`: with this action the bundle
  satisfies `TauCeti.IsPrincipalOrbibundle`.

## References

* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21
  (bundles on étale groupoids as spaces with an action of the arrows).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.7 (principal bundles over
  Lie groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (orbifold principal bundles).
-/

public section

open Bundle CategoryTheory Filter MulOpposite
open scoped Manifold ContDiff Topology

namespace TauCeti

section Defs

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

/-- A **principal orbibundle** structure on a bundle `P` with model fibre `G` and a fibrewise right
action of `G`, over the objects of a category `C` whose total arrows form a manifold modelled on
`J`: every arrow `a : x ⟶ y` acts by a
map `P x → P y` which commutes with the right action of `G`, identities act by the identity,
composites by composites, and near every total arrow `a₀` the action, read in the trivializations
of `P` at the source and the target of `a₀`, is left multiplication by a `G`-valued function of the
arrow which is `C^n` at `a₀`.

The structure records only the action of the arrows. That `P` is a principal `G`-bundle is the
separate class `TauCeti.PrincipalBundle G P`, and that it is a smooth bundle is the separate class
`TauCeti.ContMDiffFiberBundle`; results which need them assume them. -/
@[ext]
structure PrincipalOrbibundle where
  /-- The action `P x → P y` of an arrow `a : x ⟶ y`. -/
  act {x y : C} : (x ⟶ y) → P x → P y
  /-- Identity arrows act by the identity. -/
  act_id (x : C) (p : P x) : act (𝟙 x) p = p
  /-- The composite `a ≫ b` acts by the action of `a` followed by that of `b`. -/
  act_comp {x y z : C} (a : x ⟶ y) (b : y ⟶ z) (p : P x) : act (a ≫ b) p = act b (act a p)
  /-- The action of the arrows commutes with the right action of `G`. -/
  act_op_smul {x y : C} (a : x ⟶ y) (g : G) (p : P x) : act a (op g • p) = op g • act a p
  /-- Read in the trivializations at the source and the target of a total arrow `a₀`, the action of
  the arrows near `a₀` is left multiplication by a function of the arrow which is `C^n` at `a₀`. -/
  exists_contMDiffAt_snd_act (a₀ : Quiver.Total C) :
    ∃ φ : Quiver.Total C → G, ContMDiffAt J IG n φ a₀ ∧ ∀ᶠ a in 𝓝 a₀, ∀ p : P a.left,
      (trivializationAt G P a₀.right ⟨a.right, act a.hom p⟩).2 =
        φ a * (trivializationAt G P a₀.left ⟨a.left, p⟩).2

end Defs

namespace PrincipalOrbibundle

section Basic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A K : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace K]
  {J : ModelWithCorners 𝕜 A K}
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {C : Type*} [Category C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : C → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)]
  (ρ : PrincipalOrbibundle J IG n G P)

attribute [simp] act_id act_comp act_op_smul

/-- The inverse of an isomorphism `a` undoes the action of `a`. -/
@[simp]
theorem act_inv_act {x y : C} (a : x ⟶ y) [IsIso a] (p : P x) : ρ.act (inv a) (ρ.act a p) = p := by
  rw [← act_comp, IsIso.hom_inv_id, act_id]

/-- An isomorphism `a` undoes the action of its inverse. -/
@[simp]
theorem act_act_inv {x y : C} (a : x ⟶ y) [IsIso a] (p : P y) : ρ.act a (ρ.act (inv a) p) = p := by
  rw [← act_comp, IsIso.inv_hom_id, act_id]

/-- An isomorphism `a : x ⟶ y` acts by a bijection `P x ≃ P y`, with inverse the action of
`inv a`. -/
noncomputable def actEquiv {x y : C} (a : x ⟶ y) [IsIso a] : P x ≃ P y where
  toFun := ρ.act a
  invFun := ρ.act (inv a)
  left_inv := ρ.act_inv_act a
  right_inv := ρ.act_act_inv a

@[simp]
theorem actEquiv_apply {x y : C} (a : x ⟶ y) [IsIso a] (p : P x) : ρ.actEquiv a p = ρ.act a p :=
  (rfl)

@[simp]
theorem actEquiv_symm_apply {x y : C} (a : x ⟶ y) [IsIso a] (p : P y) :
    (ρ.actEquiv a).symm p = ρ.act (inv a) p :=
  (rfl)

/-! ### The isotropy homomorphisms -/

section Isotropy

variable [PrincipalBundle G P]

/-- The arrows preserve the division map: `a` carries the two points `p` and `p • g` to points
which differ by the same `g`. -/
@[simp]
theorem division_act {x y : C} (a : x ⟶ y) (p q : P x) :
    PrincipalBundle.division G (ρ.act a p) (ρ.act a q) = PrincipalBundle.division G p q :=
  (PrincipalBundle.map_division (ψ := id) (fun q g ↦ ρ.act_op_smul a g q) p q).symm

/-- The **isotropy homomorphism** of a principal orbibundle at a point `p` over `x`: the
homomorphism `h : End x → G` with `f • p = p • h f` for the arrows `f : x ⟶ x`. Every arrow is kept,
including the ineffective ones, which act trivially near `x` but may act nontrivially on the fibre
`P x`. -/
noncomputable def isotropyHom {x : C} (p : P x) : End x →* G where
  toFun f := PrincipalBundle.division G p (ρ.act f.asHom p)
  map_one' := by simp [End.one_asHom]
  map_mul' f g := by
    rw [End.mul_asHom, act_comp, ← PrincipalBundle.division_mul_division p (ρ.act f.asHom p),
      division_act]

/-- An arrow `f : x ⟶ x` acts on `p` by the value at `f` of the isotropy homomorphism at `p`. -/
@[simp]
theorem op_isotropyHom_smul {x : C} (p : P x) (f : End x) :
    op (ρ.isotropyHom p f) • p = ρ.act f.asHom p :=
  PrincipalBundle.smul_division _ _

/-- The isotropy homomorphism at `p` is characterized by `f • p = p • h f`. -/
theorem isotropyHom_eq_iff {x : C} {p : P x} {f : End x} {g : G} :
    ρ.isotropyHom p f = g ↔ op g • p = ρ.act f.asHom p :=
  PrincipalBundle.division_eq_iff

/-- **Change of the point.** The isotropy homomorphisms at two points of a fibre are conjugate. -/
@[simp]
theorem isotropyHom_op_smul {x : C} (p : P x) (g : G) (f : End x) :
    ρ.isotropyHom (op g • p) f = g⁻¹ * ρ.isotropyHom p f * g := by
  rw [isotropyHom_eq_iff, act_op_smul, ← op_isotropyHom_smul, smul_smul, smul_smul, ← op_mul,
    ← op_mul, mul_assoc, mul_inv_cancel_left]

/-- **Transport along an arrow.** An isomorphism `a : x ⟶ y` conjugates the isotropy of `x` to that
of `y`, and carries the isotropy homomorphism at `p` to that at `a • p`. -/
theorem isotropyHom_act {x y : C} (a : x ⟶ y) [IsIso a] (p : P x) (f : End x) :
    ρ.isotropyHom (ρ.act a p) (.of (inv a ≫ f.asHom ≫ a)) = ρ.isotropyHom p f := by
  rw [isotropyHom_eq_iff, ← act_op_smul, op_isotropyHom_smul]
  simp

/-- An arrow `f : x ⟶ x` fixes a point `p` over `x` exactly when it lies in the kernel of the
isotropy homomorphism at `p`. -/
theorem isotropyHom_eq_one_iff {x : C} {p : P x} {f : End x} :
    ρ.isotropyHom p f = 1 ↔ ρ.act f.asHom p = p := by
  rw [isotropyHom_eq_iff, op_one, one_smul, eq_comm]

/-- An arrow which fixes one point of a fibre fixes all of it. -/
theorem act_eq_self_iff_forall {x : C} (f : x ⟶ x) (p : P x) :
    ρ.act f p = p ↔ ∀ q, ρ.act f q = q := by
  refine ⟨fun h q ↦ ?_, fun h ↦ h p⟩
  rw [← PrincipalBundle.smul_division (G := G) p q, act_op_smul, h]

end Isotropy

/-! ### Trivial bundles -/

section Trivial

variable (φ : ∀ {x y : C}, (x ⟶ y) → G) (hid : ∀ x : C, φ (𝟙 x) = 1)
  (hcomp : ∀ ⦃x y z : C⦄ (a : x ⟶ y) (b : y ⟶ z), φ (a ≫ b) = φ b * φ a)
  (hφ : ContMDiff J IG n fun a : Quiver.Total C ↦ φ a.hom)

/-- The principal orbibundle structure on the trivial bundle `C × G` given by a `G`-valued
function `φ` of the arrows which is functorial, `φ (a ≫ b) = φ b * φ a`, and `C^n` on the total
arrows: an arrow `a : x ⟶ y` sends `(x, g)` to `(y, φ a * g)`. -/
def ofTrivial : PrincipalOrbibundle J IG n G (Trivial C G) where
  act a g := φ a * g
  act_id x g := by rw [hid, one_mul]
  act_comp a b g := by rw [hcomp, mul_assoc]
  act_op_smul a g h := by rw [op_smul_eq_mul, op_smul_eq_mul, mul_assoc]
  exists_contMDiffAt_snd_act a₀ := ⟨fun a ↦ φ a.hom, hφ a₀, .of_forall fun a g ↦ by
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]⟩

@[simp]
theorem ofTrivial_act {x y : C} (a : x ⟶ y) (g : G) :
    (ofTrivial (J := J) (IG := IG) (n := n) φ hid hcomp hφ).act a g = φ a * g :=
  (rfl)

/-- The isotropy homomorphism of `ofTrivial φ` at the point `g` of a fibre is `φ`, conjugated
by `g`. -/
@[simp]
theorem isotropyHom_ofTrivial {x : C} (g : G) (f : End x) :
    (ofTrivial (J := J) (IG := IG) (n := n) φ hid hcomp hφ).isotropyHom (x := x) g f =
      g⁻¹ * φ f.asHom * g := by
  rw [isotropyHom_eq_iff, ofTrivial_act, op_smul_eq_mul, mul_assoc, mul_inv_cancel_left]

end Trivial

/-! ### The action on the total space -/

/-- The fibres `P x` at the points of `C`, with the action of the arrows. -/
private def fibers : C ⥤ Type _ where
  obj := P
  map a := TypeCat.ofHom (ρ.act a)
  map_id x := by ext p; simp
  map_comp a b := by ext p; simp

/-- The functor of fibres sends an arrow to its action on the fibres. -/
private theorem fibers_map_apply {x y : C} (a : x ⟶ y) (p : P x) :
    (fibers ρ).map a p = ρ.act a p :=
  TypeCat.ofHom_apply _ _

/-- A principal orbibundle is a groupoid action on the projection of the total space of `P`: an
arrow `a` sends a point over its source to its image under the action of `a`, over the target
of `a`. -/
@[instance_reducible]
def toGroupoidAction : GroupoidAction C (ManifoldTotalSpace.proj G P) :=
  -- The action of the functor of fibres on its total space, transported to the total space of `P`.
  GroupoidAction.ofEquiv (p := Sigma.fst) (X := Σ x, (fibers ρ).obj x)
    ((ManifoldTotalSpace.homeomorph G P).symm.toEquiv.trans
      ⟨fun q ↦ ⟨q.proj, q.snd⟩, fun q ↦ ⟨q.fst, q.snd⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩) fun _ ↦ rfl

/-- An arrow `a` sends a point `z` over its source to the image of `z` under the action of `a` on
the fibres, over the target of `a`. -/
theorem toGroupoidAction_act (a : Quiver.Total C) (z : ManifoldTotalSpace G P)
    (h : a.left = ManifoldTotalSpace.proj G P z) :
    ρ.toGroupoidAction.act a z h = ManifoldTotalSpace.homeomorph G P ⟨a.right,
      ρ.act (Quiver.homOfEq a.hom h rfl) ((ManifoldTotalSpace.homeomorph G P).symm z).snd⟩ :=
  -- The transported action is the action of the functor of fibres, read through the bijection
  -- `(ManifoldTotalSpace.homeomorph G P).symm` followed by `⟨q.proj, q.snd⟩`, whose value at `z`
  -- is `⟨(homeomorph.symm z).proj, (homeomorph.symm z).snd⟩` by unfolding `Equiv.trans`. The
  -- fibre `(fibers ρ).obj x` is `P x` by definition, and `fibers_map_apply` identifies the map.
  (GroupoidAction.act_ofEquiv (p := Sigma.fst) (X := Σ x, (fibers ρ).obj x) _ _ a z h).trans <|
    congrArg (fun q : Σ x, P x ↦ ManifoldTotalSpace.homeomorph G P ⟨q.fst, q.snd⟩)
      ((GroupoidAction.act_sigma (fibers ρ) a _ h).trans
        (congrArg (Sigma.mk a.right) (fibers_map_apply ρ _ _)))

/-- An arrow `a : x ⟶ y` sends the point `p` of the fibre over `x` to the point `a • p` of the
fibre over `y`. -/
@[simp]
theorem toGroupoidAction_act_homeomorph (a : Quiver.Total C) (p : P a.left) :
    ρ.toGroupoidAction.act a (ManifoldTotalSpace.homeomorph G P ⟨a.left, p⟩)
        (ManifoldTotalSpace.proj_homeomorph G a.left p).symm =
      ManifoldTotalSpace.homeomorph G P ⟨a.right, ρ.act a.hom p⟩ := by
  have key : ∀ (q : TotalSpace G P) (_ : q = ⟨a.left, p⟩) (h : a.left = q.proj),
      (⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) q.snd⟩ : TotalSpace G P) =
        ⟨a.right, ρ.act a.hom p⟩ := by
    rintro _ rfl _
    rw [Quiver.homOfEq_rfl]
  rw [toGroupoidAction_act, key _ (Homeomorph.symm_apply_apply _ _)]

/-- **The arrows commute with the right action of the structure group** on the total space. -/
theorem toGroupoidAction_act_op_smul (a : Quiver.Total C) (g : G) (z : ManifoldTotalSpace G P)
    (h : a.left = ManifoldTotalSpace.proj G P (op g • z)) :
    ρ.toGroupoidAction.act a (op g • z) h =
      op g • ρ.toGroupoidAction.act a z (h.trans (ManifoldTotalSpace.proj_smul _ _)) := by
  obtain ⟨p, rfl⟩ :=
    ManifoldTotalSpace.exists_homeomorph_mk_eq (h.trans (ManifoldTotalSpace.proj_smul _ _)).symm
  simp only [ManifoldTotalSpace.smul_homeomorph, toGroupoidAction_act_homeomorph, act_op_smul]

/-! ### Smoothness of the action -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {L : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [ContMDiffMul IG n G]

/-- **Smooth families of arrows act smoothly on smooth families of points.** If the arrows `a y`
and the points `p y` of the fibres over their sources are `C^n` functions of a parameter `y` at
`y₀`, and the target map is `C^n` at `a y₀`, then the points `a y • p y` are `C^n` at `y₀`. -/
theorem contMDiffAt_homeomorph_act {a : M → Quiver.Total C} {p : ∀ y, P (a y).left} {y₀ : M}
    (ha : ContMDiffAt L J n a y₀)
    (hp : ContMDiffAt L (I.prod IG) n
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨(a y).left, p y⟩) y₀)
    (ht : ContMDiffAt J I n (Quiver.Total.right : Quiver.Total C → C) (a y₀)) :
    ContMDiffAt L (I.prod IG) n
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨(a y).right, ρ.act (a y).hom (p y)⟩) y₀ := by
  obtain ⟨φ, hφ, hact⟩ := ρ.exists_contMDiffAt_snd_act (a y₀)
  rw [ManifoldTotalSpace.contMDiffAt_iff] at hp ⊢
  exact ⟨ht.comp y₀ ha, ((hφ.comp y₀ ha).mul hp.2).congr_of_eventuallyEq <|
    (ha.continuousAt.eventually hact).mono fun y hy ↦ hy (p y)⟩

/-- Smooth families of arrows act smoothly on smooth families of points of the total space, for
the groupoid action `TauCeti.PrincipalOrbibundle.toGroupoidAction`. -/
theorem contMDiffAt_toGroupoidAction_act {a : M → Quiver.Total C} {z : M → ManifoldTotalSpace G P}
    (h : ∀ y, (a y).left = ManifoldTotalSpace.proj G P (z y)) {y₀ : M}
    (ha : ContMDiffAt L J n a y₀) (hz : ContMDiffAt L (I.prod IG) n z y₀)
    (ht : ContMDiffAt J I n (Quiver.Total.right : Quiver.Total C → C) (a y₀)) :
    ContMDiffAt L (I.prod IG) n (fun y ↦ ρ.toGroupoidAction.act (a y) (z y) (h y)) y₀ := by
  -- Every point of the total space over the source of an arrow is a point of the fibre there.
  choose p hp using fun y ↦ ManifoldTotalSpace.exists_homeomorph_mk_eq (h y).symm
  obtain rfl : (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨(a y).left, p y⟩) = z := funext hp
  simpa only [toGroupoidAction_act_homeomorph] using ρ.contMDiffAt_homeomorph_act ha hz ht

end Smooth

end Basic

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
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [ContMDiffFiberBundle ∞ G P I IG]
  (ρ : PrincipalOrbibundle J IG ∞ G P)

/-- **A principal orbibundle over a Lie groupoid is a smooth groupoid action** on the total space
of the bundle: the action map `(a, z) ↦ a • z` is smooth on the fibre product of the source map and
the bundle projection, with its manifold structure as an action domain. -/
theorem isLieGroupoidAction_toGroupoidAction :
    letI := ρ.toGroupoidAction
    IsLieGroupoidAction I J (I.prod IG) (ManifoldTotalSpace.proj G P) := by
  let := ρ.toGroupoidAction
  have hp := ManifoldTotalSpace.contMDiff_proj ∞ G P I IG
  refine ⟨hp, ?_⟩
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hι := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff
  intro q
  exact ρ.contMDiffAt_toGroupoidAction_act (fun q ↦ q.property) (contMDiff_fst.comp hι q)
    (contMDiff_snd.comp hι q) (IsLieGroupoid.contMDiff_target I J C _)

/-- **A principal orbibundle over a Lie groupoid satisfies `TauCeti.IsPrincipalOrbibundle`**, for
the action of the arrows on its total space. -/
theorem isPrincipalOrbibundle_toGroupoidAction :
    letI := ρ.toGroupoidAction
    IsPrincipalOrbibundle I J IG G P :=
  letI := ρ.toGroupoidAction
  { ρ.isLieGroupoidAction_toGroupoidAction with
    act_op_smul := fun a g z h ↦
      ρ.toGroupoidAction_act_op_smul a g z (h.trans (ManifoldTotalSpace.proj_smul _ _).symm) }

end LieGroupoid

end PrincipalOrbibundle

end TauCeti
