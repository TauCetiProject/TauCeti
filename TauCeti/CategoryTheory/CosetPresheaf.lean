/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.CategoryTheory.Monoidal.Grp.FunctorCategory
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# The presheaf of left cosets of a subgroup presheaf

Let `i : N ⟶ G` be a morphism of group-valued functors. The image of `N(X)` is a subgroup of
`G(X)` for every `X`, compatibly with the functor maps. This file constructs the functor
`X ↦ G(X)/i(N(X))` of left cosets, with its projection from `G` and its universal property: maps
out of it are the natural maps out of `G` that are invariant under right multiplication by `N`.
The image need not be normal, and `i` need not be injective. `G(X)` acts on the cosets on the
left, naturally in `X`.

The homogeneous quotients of affine groups by closed subgroups are of this form, after
sheafification.

The cosets are lifted to a larger universe `w'`, as sheafification on a large site requires; the
functor of cosets without a lift is the case `w' = 0`, up to `ULift`.

## Main declarations

* `TauCeti.CategoryTheory.cosetPresheaf i`: the functor of left cosets, with the class
  `cosetPresheaf.mk i X g` of a section `g` and the comparison `cosetPresheaf.objEquiv` with the
  quotient by the subgroup.
* `TauCeti.CategoryTheory.cosetPresheaf.π`: the projection from `G`.
* `TauCeti.CategoryTheory.cosetPresheaf.homEquiv`: the universal property, with inverse
  `cosetPresheaf.desc`.
* `TauCeti.CategoryTheory.cosetPresheaf.map`: the map induced by a morphism `G ⟶ G'` that carries
  the image of `N` into the image of `N'`, equivariant for the left actions
  (`cosetPresheaf.map_app_smul`), and injective at `X` exactly when `β` pulls the image of `N'`
  back into the image of `N` (`cosetPresheaf.map_app_injective_iff`).
* `TauCeti.CategoryTheory.cosetPresheaf.whiskerLeftIso`: forming cosets commutes with restriction
  along a functor.
* `TauCeti.CategoryTheory.cosetPresheaf.instMulAction`: the left action of `G(X)`. Its orbits under
  subgroups are described by double cosets (`cosetPresheaf.mk_mem_orbit_iff`).
* `TauCeti.CategoryTheory.cosetPresheaf.mulRight`: right multiplication `G × N ⟶ G`.

## Main results

* `TauCeti.CategoryTheory.cosetPresheaf.isPullback_fst_mulRight`: if `i` is injective, then
  `(g, n) ↦ g` and `(g, n) ↦ g i(n)` are the kernel pair of every map out of `G` whose fibres are
  the left cosets of `N`. The case of the projection to the cosets is
  `TauCeti.CategoryTheory.cosetPresheaf.isPullback_π`. The kernel pair of the homogeneous quotient
  of an affine group by a closed subgroup,
  `CommHopfAlgCat.isPullback_homogeneousQuotientPresheafTorsor`, is another special case.
-/

public section

open CategoryTheory

universe w' w v u

noncomputable section

variable {D : Type u} [Category.{v} D] {N G : D ⥤ GrpCat.{w}} (i : N ⟶ G)

/-- A functor map of `G` carries the image of `N` into the image of `N`. -/
theorem CategoryTheory.NatTrans.map_mem_range_app {X Y : D} (f : X ⟶ Y) {g : G.obj X}
    (hg : g ∈ (i.app X).hom.range) :
    (G.map f).hom g ∈ (i.app Y).hom.range := by
  obtain ⟨n, rfl⟩ := hg
  exact ⟨N.map f n, NatTrans.naturality_apply i f n⟩

namespace TauCeti.CategoryTheory

/-- The functor `X ↦ G(X)/i(N(X))` of left cosets of the image of `i : N ⟶ G`. -/
def cosetPresheaf : D ⥤ Type (max w w') where
  obj X := ULift.{w'} (G.obj X ⧸ (i.app X).hom.range)
  map f := ↾fun q ↦ ULift.up <| Quotient.map' (G.map f).hom (fun x y hxy ↦ by
    refine QuotientGroup.leftRel_apply.mpr ?_
    simpa only [map_mul, map_inv] using
      i.map_mem_range_app f (QuotientGroup.leftRel_apply.mp hxy)) q.down
  map_id X := by
    ext ⟨q⟩
    induction q using Quotient.inductionOn with | _ g => simp
  map_comp f f' := by
    ext ⟨q⟩
    induction q using Quotient.inductionOn with | _ g => simp

namespace cosetPresheaf

/-- The sections of the coset presheaf are the left cosets, up to the universe lift. -/
def objEquiv (X : D) :
    (cosetPresheaf.{w'} i).obj X ≃ G.obj X ⧸ (i.app X).hom.range :=
  Equiv.ulift

/-- The left coset of a section of `G`. -/
def mk (X : D) (g : G.obj X) : (cosetPresheaf.{w'} i).obj X :=
  (objEquiv i X).symm (QuotientGroup.mk g)

/-- The comparison with the cosets of the subgroup preserves representatives. -/
@[simp]
theorem objEquiv_mk (X : D) (g : G.obj X) :
    objEquiv.{w'} i X (mk i X g) = QuotientGroup.mk g :=
  (rfl)

/-- The inverse comparison with the cosets of the subgroup preserves representatives. -/
@[simp]
theorem objEquiv_symm_mk (X : D) (g : G.obj X) :
    (objEquiv.{w'} i X).symm (QuotientGroup.mk g) = mk i X g :=
  (rfl)

/-- Every section of the coset presheaf has a representative. -/
theorem mk_surjective (X : D) : Function.Surjective (mk.{w'} i X) :=
  (objEquiv i X).symm.surjective.comp QuotientGroup.mk_surjective

/-- To prove a property of a section of the coset presheaf, it suffices to prove it for
representatives. -/
@[elab_as_elim]
theorem induction_on {X : D} {P : (cosetPresheaf.{w'} i).obj X → Prop}
    (q : (cosetPresheaf.{w'} i).obj X) (h : ∀ g, P (mk i X g)) : P q := by
  obtain ⟨g, rfl⟩ := mk_surjective i X q
  exact h g

/-- Two sections of `G` have the same coset exactly when they differ on the right by a section in
the image of `N`. -/
theorem mk_eq_mk_iff (X : D) (g g' : G.obj X) :
    mk.{w'} i X g = mk i X g' ↔ g⁻¹ * g' ∈ (i.app X).hom.range :=
  (objEquiv i X).symm.injective.eq_iff.trans QuotientGroup.eq

/-- Multiplying a representative on the right by the image of `N` does not change its coset. -/
theorem mk_mul_of_mem {X : D} (g : G.obj X) {n : G.obj X} (hn : n ∈ (i.app X).hom.range) :
    mk.{w'} i X (g * n) = mk i X g :=
  congrArg (objEquiv i X).symm (QuotientGroup.mk_mul_of_mem g hn)

/-- Functor maps of the coset presheaf are computed on representatives. -/
@[simp]
theorem map_mk {X Y : D} (f : X ⟶ Y) (g : G.obj X) :
    (cosetPresheaf.{w'} i).map f (mk i X g) = mk i Y (G.map f g) :=
  (rfl)

/-- Let a map `u` of cosets be given on representatives by a homomorphism `φ`. It is injective
exactly when `φ` pulls the second subgroup back into the first one. -/
private theorem injective_iff_of_apply_mk {N₁ G₁ N₂ G₂ : D ⥤ GrpCat.{w}} {i₁ : N₁ ⟶ G₁}
    {i₂ : N₂ ⟶ G₂} {X Y : D} {φ : G₁.obj X →* G₂.obj Y}
    {u : (cosetPresheaf.{w'} i₁).obj X → (cosetPresheaf.{w'} i₂).obj Y}
    (hu : ∀ g, u (mk i₁ X g) = mk i₂ Y (φ g)) :
    Function.Injective u ↔ ∀ g, φ g ∈ (i₂.app Y).hom.range → g ∈ (i₁.app X).hom.range := by
  refine ⟨fun h g hg ↦ ?_, fun h q q' hqq' ↦ ?_⟩
  · have h1 : u (mk i₁ X 1) = u (mk i₁ X g) := by
      rw [hu, hu, mk_eq_mk_iff, map_one, inv_one, one_mul]
      exact hg
    simpa using (mk_eq_mk_iff i₁ X 1 g).1 (h h1)
  · induction q using induction_on i₁ with | h g =>
    induction q' using induction_on i₁ with | h g' =>
    rw [hu, hu, mk_eq_mk_iff, ← map_inv, ← map_mul] at hqq'
    exact (mk_eq_mk_iff i₁ X g g').2 (h _ hqq')

/-- The projection from `G` onto its left cosets. -/
def π : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ cosetPresheaf.{w'} i where
  app X := ↾fun g ↦ mk i X g.down
  naturality _ _ _ := rfl

/-- The projection sends a section to its left coset. -/
@[simp]
theorem π_app_up (X : D) (g : G.obj X) :
    dsimp% (π.{w'} i).app X (ULift.up g) = mk i X g :=
  (rfl)

/-- Every section of the coset presheaf lifts to `G`. -/
theorem π_app_surjective (X : D) : Function.Surjective ((π.{w'} i).app X) := fun q ↦ by
  obtain ⟨g, rfl⟩ := mk_surjective i X q
  exact ⟨ULift.up g, π_app_up i X g⟩

/-- A map out of the coset presheaf is determined by its restriction to `G`. -/
theorem hom_ext {F : D ⥤ Type (max w w')} {f f' : cosetPresheaf.{w'} i ⟶ F}
    (h : π i ≫ f = π i ≫ f') : f = f' := by
  ext X q
  induction q using induction_on i with
  | h g => exact congrArg (fun t ↦ t.app X (ULift.up g)) h

section mulRight

open MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

/-- Right multiplication `G × N ⟶ G, (g, n) ↦ g i(n)`, on the universe-lifted functors of types
underlying `G` and `N`: the product of the first projection with the second one followed by `i`,
for the pointwise multiplication of `G`. -/
def mulRight :
    ((G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⊗ ((N ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'}) ⟶
      (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} :=
  let G' := Functor.toGrpObject (G ⋙ GrpCat.uliftFunctor.{w'})
  let N' := Functor.toGrpObject (N ⋙ GrpCat.uliftFunctor.{w'})
  (fst G'.X N'.X * (snd G'.X N'.X ≫
    (Functor.toGrpObjectMap (Functor.whiskerRight i GrpCat.uliftFunctor.{w'})).hom.hom) :
      G'.X ⊗ N'.X ⟶ G'.X)

/-- Right multiplication multiplies a section of `G` by the image of a section of `N`. -/
@[simp]
theorem mulRight_app (X : D) (g : G.obj X) (n : N.obj X) :
    dsimp% (mulRight.{w'} i).app X (ULift.up g, ULift.up n) = ULift.up (g * i.app X n) :=
  (rfl)

/-- Right multiplication by the image of `N` and the first projection have the same composite with
the projection to the left cosets. -/
@[reassoc (attr := simp)]
theorem mulRight_π : mulRight.{w'} i ≫ π i = fst _ _ ≫ π.{w'} i := by
  ext X ⟨⟨g⟩, ⟨n⟩⟩
  simp only [NatTrans.comp_app, Functor.Monoidal.fst_app, TypeCat.Fun.toFun_apply,
    ConcreteCategory.comp_apply]
  exact (congrArg ((π i).app X) (mulRight_app i X g n)).trans (mk_mul_of_mem i g ⟨n, rfl⟩)

/-- **Maps whose fibres are the left cosets have kernel pair `G × N`.** Let `i` be injective, and
let `q` be a map out of `G` that identifies two sections exactly when they differ on the right by a
section in the image of `N`. Then `G × N ≅ G ×_F G` through `(g, n) ↦ (g, g i(n))`. -/
theorem isPullback_fst_mulRight (hinj : ∀ X, Function.Injective (i.app X))
    {F : D ⥤ Type (max w w')} (q : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F)
    (hq : ∀ (X : D) (g g' : G.obj X),
      q.app X (ULift.up g) = q.app X (ULift.up g') ↔ g⁻¹ * g' ∈ (i.app X).hom.range) :
    IsPullback (fst _ _) (mulRight.{w'} i) q q := by
  refine IsPullback.of_forall_isPullback_app fun X ↦ ?_
  rw [Functor.Monoidal.fst_app]
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · ext ⟨⟨g⟩, ⟨n⟩⟩
    simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply]
    exact ((hq X g _).mpr ⟨n, (inv_mul_cancel_left g _).symm⟩).trans
      (congrArg (q.app X) (mulRight_app i X g n)).symm
  · -- Equal first components and equal products force equal second components.
    rintro ⟨⟨g⟩, ⟨n⟩⟩ ⟨⟨g'⟩, ⟨n'⟩⟩ ⟨h₁, h₂⟩
    obtain rfl : g = g' := congrArg ULift.down h₁
    rw [mulRight_app, mulRight_app] at h₂
    rw [hinj X (mul_left_cancel (congrArg ULift.down h₂))]
  · -- Two sections with the same image differ on the right by the image of a section of `N`.
    rintro ⟨g⟩ ⟨g'⟩ h
    obtain ⟨n, hn⟩ := (hq X g g').mp h
    refine ⟨(ULift.up g, ULift.up n), rfl, ?_⟩
    rw [mulRight_app]
    exact congrArg ULift.up ((congrArg (g * ·) hn).trans (mul_inv_cancel_left g g'))

/-- **The kernel pair of the projection to the left cosets.** If `i` is injective, then two
sections of `G` with the same coset differ on the right by a unique section of `N`. -/
theorem isPullback_π (hinj : ∀ X, Function.Injective (i.app X)) :
    IsPullback (fst _ _) (mulRight.{w'} i) (π.{w'} i) (π i) :=
  isPullback_fst_mulRight i hinj _ (mk_eq_mk_iff i)

end mulRight

section desc

variable {F : D ⥤ Type (max w w')} (f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F)
  (hf : ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range),
    f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g))

/-- A natural map out of `G` that is invariant under right multiplication by the image of `N`
descends to the coset presheaf. -/
def desc : cosetPresheaf.{w'} i ⟶ F where
  app X := ↾fun q ↦ Quotient.liftOn' (objEquiv i X q) (fun g ↦ f.app X (ULift.up g))
    (fun g g' hgg' ↦ by
      simpa only [mul_inv_cancel_left] using
        (hf X g ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.mp hgg'⟩).symm)
  naturality {X Y} χ := by
    ext q
    induction q using induction_on i with
    | h g => exact congrArg (fun t ↦ t (ULift.up g)) (f.naturality χ)

/-- The descended map has the prescribed value on representatives. -/
@[simp]
theorem desc_app_mk (X : D) (g : G.obj X) :
    (desc i f hf).app X (mk i X g) = f.app X (ULift.up g) :=
  (rfl)

/-- The descended map, composed with the projection, is the original map. -/
@[reassoc (attr := simp)]
theorem π_desc : π i ≫ desc i f hf = f := by
  ext X ⟨g⟩
  exact desc_app_mk i f hf X g

end desc

/-- **The universal property of the coset presheaf.** Maps out of it are the natural maps out of
`G` that are invariant under right multiplication by the image of `N`. -/
def homEquiv (F : D ⥤ Type (max w w')) :
    (cosetPresheaf.{w'} i ⟶ F) ≃
      {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F //
        ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range),
          f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)} where
  toFun f := ⟨π i ≫ f, fun X g n ↦ congrArg (f.app X) (mk_mul_of_mem i g n.property)⟩
  invFun f := desc i f.val f.property
  left_inv _ := hom_ext i (π_desc i _ _)
  right_inv _ := Subtype.ext (π_desc i _ _)

/-- The universal property restricts a map along the projection. -/
@[simp]
theorem homEquiv_apply (F : D ⥤ Type (max w w')) (f : cosetPresheaf.{w'} i ⟶ F) :
    (homEquiv i F f).val = π i ≫ f :=
  (rfl)

/-- The inverse of the universal property descends an invariant map. -/
@[simp]
theorem homEquiv_symm_apply (F : D ⥤ Type (max w w'))
    (f : {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F //
      ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range),
        f.app X (ULift.up (g * n.val)) = f.app X (ULift.up g)}) :
    (homEquiv i F).symm f = desc i f.val f.property :=
  (rfl)

section map

variable {N' G' N'' G'' : D ⥤ GrpCat.{w}} {i} {i' : N' ⟶ G'} {i'' : N'' ⟶ G''}

/-- The map of coset presheaves induced by a morphism `β : G ⟶ G'` that carries the image of `N`
into the image of `N'`. -/
def map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    cosetPresheaf.{w'} i ⟶ cosetPresheaf.{w'} i' :=
  desc i (Functor.whiskerRight (Functor.whiskerRight β (forget GrpCat)) uliftFunctor ≫ π i')
    fun X g n ↦ (congrArg (mk i' X) (map_mul (β.app X).hom g n.val)).trans
      (mk_mul_of_mem i' _ (h X n.val n.property))

/-- The induced map of coset presheaves applies `β` to representatives. -/
@[simp]
theorem map_app_mk (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (X : D) (g : G.obj X) :
    (map.{w'} β h).app X (mk i X g) = mk i' X (β.app X g) :=
  (rfl)

/-- The induced map of coset presheaves commutes with the projections. -/
@[reassoc (attr := simp)]
theorem π_map (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) :
    π.{w'} i ≫ map β h =
      Functor.whiskerRight (Functor.whiskerRight β (forget GrpCat)) uliftFunctor ≫ π i' :=
  π_desc i _ _

/-- The identity of `G` induces the identity of the coset presheaf. -/
@[simp]
theorem map_id
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, NatTrans.app (𝟙 G) X n ∈ (i.app X).hom.range) :
    map.{w'} (𝟙 G) h = 𝟙 (cosetPresheaf i) := by
  ext X q
  induction q using induction_on i with
  | h g => simp

/-- Induced maps of coset presheaves compose. -/
@[reassoc (attr := simp)]
theorem map_comp_map (β : G ⟶ G') (β' : G' ⟶ G'')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range)
    (h' : ∀ X, ∀ n ∈ (i'.app X).hom.range, β'.app X n ∈ (i''.app X).hom.range) :
    map.{w'} β h ≫ map β' h' =
      map (β ≫ β') fun X n hn ↦ by simpa using h' X _ (h X n hn) := by
  ext X q
  induction q using induction_on i with
  | h g => simp

/-- The induced map of coset presheaves is injective at `X` exactly when `β` pulls the image of
`N'` back into the image of `N`. -/
theorem map_app_injective_iff (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) (X : D) :
    Function.Injective ((map.{w'} β h).app X) ↔
      ∀ g : G.obj X, β.app X g ∈ (i'.app X).hom.range → g ∈ (i.app X).hom.range :=
  injective_iff_of_apply_mk (φ := (β.app X).hom) (map_app_mk β h X)

end map

section whiskerLeft

variable {D' : Type*} [Category* D'] (F : D' ⥤ D)

/-- Forming left cosets commutes with restriction along a functor `F`: the cosets of the
restriction of `i` along `F` are the restriction of the cosets of `i`. -/
def whiskerLeftIso :
    F ⋙ cosetPresheaf.{w'} i ≅ cosetPresheaf.{w'} (Functor.whiskerLeft F i) :=
  Iso.refl _

/-- The comparison `whiskerLeftIso` preserves representatives. -/
@[simp]
theorem whiskerLeftIso_hom_app_mk (X : D') (g : G.obj (F.obj X)) :
    dsimp% (whiskerLeftIso.{w'} i F).hom.app X (mk i (F.obj X) g) =
      mk (Functor.whiskerLeft F i) X g :=
  (rfl)

/-- The inverse of the comparison `whiskerLeftIso` preserves representatives. -/
@[simp]
theorem whiskerLeftIso_inv_app_mk (X : D') (g : G.obj (F.obj X)) :
    dsimp% (whiskerLeftIso.{w'} i F).inv.app X (mk (Functor.whiskerLeft F i) X g) =
      mk i (F.obj X) g :=
  (rfl)

end whiskerLeft

/-- The coset presheaf sends `f` to an injective map exactly when `G.map f` pulls the image of `N`
back into the image of `N`. -/
theorem map_injective_iff {X Y : D} (f : X ⟶ Y) :
    Function.Injective ((cosetPresheaf.{w'} i).map f) ↔
      ∀ g : G.obj X, G.map f g ∈ (i.app Y).hom.range → g ∈ (i.app X).hom.range :=
  injective_iff_of_apply_mk (φ := (G.map f).hom) (map_mk i f)

/-- `G(X)` acts on the left cosets by left multiplication. -/
instance instMulAction (X : D) : MulAction (G.obj X) ((cosetPresheaf.{w'} i).obj X) :=
  (objEquiv i X).mulAction (G.obj X)

/-- A section `x` of `G` sends the coset of `g` to the coset of `xg`. -/
@[simp]
theorem smul_mk (X : D) (x g : G.obj X) : x • mk.{w'} i X g = mk i X (x * g) :=
  (rfl)

/-- The coset of `g` lies in the orbit of the coset of `t` under a subgroup `K` of `G(X)` exactly
when `g` lies in the double coset of `t` for `K` and the image of `N`. -/
theorem mk_mem_orbit_iff {X : D} (K : Subgroup (G.obj X)) (t g : G.obj X) :
    mk.{w'} i X g ∈ MulAction.orbit K (mk.{w'} i X t) ↔
      g ∈ DoubleCoset.doubleCoset t K (i.app X).hom.range := by
  rw [mem_doubleCoset_iff_mk_mem_orbit]
  simp only [MulAction.mem_orbit_iff, Subgroup.smul_def, smul_mk, mk_eq_mk_iff,
    MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]

/-- The action on cosets is natural. -/
@[simp]
theorem map_smul {X Y : D} (f : X ⟶ Y) (x : G.obj X) (q : (cosetPresheaf.{w'} i).obj X) :
    (cosetPresheaf i).map f (x • q) = G.map f x • (cosetPresheaf i).map f q := by
  induction q using induction_on i with
  | h g => simp

variable {i} in
/-- Induced maps of coset presheaves are equivariant. -/
@[simp]
theorem map_app_smul {N' G' : D ⥤ GrpCat.{w}} {i' : N' ⟶ G'} (β : G ⟶ G')
    (h : ∀ X, ∀ n ∈ (i.app X).hom.range, β.app X n ∈ (i'.app X).hom.range) (X : D)
    (x : G.obj X) (q : (cosetPresheaf.{w'} i).obj X) :
    (map β h).app X (x • q) = β.app X x • (map β h).app X q := by
  induction q using induction_on i with
  | h g => simp

end cosetPresheaf

end TauCeti.CategoryTheory

end
