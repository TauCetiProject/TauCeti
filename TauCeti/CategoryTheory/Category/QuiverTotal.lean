/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Composition and sums of total arrows, and total components of natural transformations

The total arrows `Quiver.Total C` of a category form a space of their own, as for the arrows of a
topological or étale groupoid. Two total arrows `a` and `b` are composable when the target of `a`
is the source of `b`, and then `Quiver.Total.comp` is the total arrow `a ≫ b`. Its continuity on
the subspace of composable pairs is the continuity of composition of a topological groupoid.

A total arrow with identified endpoints is read as a morphism between those endpoints by Mathlib's
`Quiver.homOfEq`, which recovers the total arrow (`Quiver.Total.mk_homOfEq`) and turns composition
of morphisms into composition of total arrows (`Quiver.Total.mk_homOfEq_comp_homOfEq`).

A sum over the total arrows with source `x` is a sum over the arrows `x ⟶ y` for all `y`
(`Quiver.Total.finsum_mem_preimage_left_singleton`), and a sum of a function of the target counts
each object `y` as many times as there are arrows `x ⟶ y`
(`Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul`). In a category, an
isomorphism `x ≅ y` matches the arrows out of `x` with those out of `y` with the same targets, so
the sum of a function of the target over the arrows with source `x` depends only on the
isomorphism class of `x`
(`Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso`). Such sums define the cutoff
functions of étale groupoids. In a groupoid, inverting arrows turns it into the sum of the same
function of the source over the arrows `Quiver.Costar x` with target `x`
(`Quiver.Total.finsum_costar_eq_finsum_mem_preimage_left_singleton`), or over the total arrows
with target `x`
(`Quiver.Total.finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton`).
Along a fully faithful functor `F : C ⥤ D`, an arrow `F x ⟶ w` together with a point `z` over `w`
is the image of exactly one arrow `x ⟶ z`. So summing a function over the fibres of the object
map of `F`, and then over the targets of the arrows out of `y ≅ F x`, is summing it over the
targets of the arrows out of `x`
(`CategoryTheory.Functor.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso`).

The component `α.app x` of a natural transformation `α : F ⟶ G` at `x` is the total arrow
`CategoryTheory.NatTrans.totalApp α x` from `F.obj x` to `G.obj x`, so the components of `α` form
a map `C → Quiver.Total D`. Composites, whiskerings and inverses of natural transformations act on
these components through `Quiver.Total.comp` and `Prefunctor.mapTotal`. In a groupoid, naturality
recovers the image of an arrow under `G` from its image under `F` by conjugating with the
components at its endpoints (`CategoryTheory.NatTrans.mapTotal_eq_comp_comp`).

## Main declarations

* `Quiver.Total.comp`: the composite of two composable total arrows of a category, with its unit
  and associativity laws (`Quiver.Total.unit_comp`, `Quiver.Total.comp_unit`,
  `Quiver.Total.comp_assoc`).
* `Quiver.Total.comp_inv_self`, `Quiver.Total.inv_comp_self`, `Quiver.Total.comp_inv_comp`,
  `Quiver.Total.inv_comp_comp`, `Quiver.Total.comp_comp_inv`, `Quiver.Total.comp_inv_comp_right`,
  `Quiver.Total.inv_comp_inv_comp`, `Quiver.Total.comp_inv_inv_comp`, `Quiver.Total.inv_comp`:
  in a groupoid, unit-inverse, cancellation, and anti-homomorphism laws for total arrows.
* `CategoryTheory.NatTrans.totalApp`: the components of a natural transformation as total arrows,
  with their behaviour under identities, vertical and horizontal composition, whiskering and
  inversion. Naturality says that a functor into a groupoid is recovered from a naturally
  isomorphic one by conjugating with the components
  (`CategoryTheory.NatTrans.mapTotal_eq_comp_comp`).

The total components of natural transformations, like the maps `Prefunctor.mapTotal` of functors on
total arrows, are the maps whose smoothness defines smooth natural transformations of Lie
groupoids.
-/

public section

open CategoryTheory

namespace Quiver.Total

section Quiver

variable {V : Type*} [Quiver V]

/-- A total arrow, read as a morphism between objects equal to its endpoints, is again the
same total arrow. -/
@[simp]
theorem mk_homOfEq (a : Quiver.Total V) {y z : V} (hy : a.left = y) (hz : a.right = z) :
    (⟨y, z, Quiver.homOfEq a.hom hy hz⟩ : Quiver.Total V) = a := by
  subst hy hz
  rfl

/-- The total arrows with source `x` are the arrows `x ⟶ y`, for all objects `y`. -/
theorem preimage_left_singleton (x : V) :
    Quiver.Total.left ⁻¹' {x} =
      Set.range fun p : Σ y, (x ⟶ y) ↦ (⟨x, p.1, p.2⟩ : Quiver.Total V) := by
  ext ⟨a, b, f⟩
  constructor
  · rintro rfl
    exact ⟨⟨b, f⟩, rfl⟩
  · rintro ⟨p, h⟩
    exact congrArg Quiver.Total.left h.symm

/-- An arrow `x ⟶ y`, for some object `y`, is determined by its total arrow. -/
theorem mk_sigma_injective (x : V) :
    Function.Injective fun p : Σ y, (x ⟶ y) ↦ (⟨x, p.1, p.2⟩ : Quiver.Total V) := by
  rintro ⟨y, f⟩ ⟨y', f'⟩ h
  obtain ⟨-, rfl, hf⟩ := Quiver.Total.mk.inj h
  exact Sigma.ext rfl hf

/-- A sum over the total arrows with source `x` is a sum over the arrows `x ⟶ y`. -/
theorem finsum_mem_preimage_left_singleton {M : Type*} [AddCommMonoid M]
    (g : Quiver.Total V → M) (x : V) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a = ∑ᶠ p : Σ y, (x ⟶ y), g ⟨x, p.1, p.2⟩ := by
  rw [preimage_left_singleton, finsum_mem_range (mk_sigma_injective x)]

/-- A sum of a function of the target over the total arrows with source `x` counts each object
`y` as many times as there are arrows `x ⟶ y`, provided only finitely many of these arrows have a
target outside the zero set of the function. -/
theorem finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul {M : Type*} [AddCommMonoid M]
    (g : V → M) (x : V)
    (hg : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' Function.support g).Finite) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right = ∑ᶠ y, Nat.card (x ⟶ y) • g y := by
  have hfin : (Function.support fun p : Σ y, (x ⟶ y) ↦ g p.1).Finite :=
    (hg.preimage (mk_sigma_injective x).injOn).subset fun _ hp ↦ ⟨rfl, hp⟩
  -- Group the arrows out of `x` by their targets.
  rw [finsum_mem_preimage_left_singleton (fun a ↦ g a.right), TauCeti.finsum_sigma _ hfin]
  exact finsum_congr fun y ↦ TauCeti.finsum_const (g y)

end Quiver

variable {C : Type*} [Category C]

/-- The sum of a function of the target over the total arrows with source `x` only depends on the
isomorphism class of `x`: an isomorphism `x ≅ y` identifies the arrows out of `x` with those out
of `y`, preserving targets. -/
theorem finsum_mem_preimage_left_singleton_eq_of_iso {M : Type*} [AddCommMonoid M] (g : C → M)
    {x y : C} (e : x ≅ y) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, g a.right := by
  rw [finsum_mem_preimage_left_singleton, finsum_mem_preimage_left_singleton]
  exact finsum_comp_equiv (Equiv.sigmaCongrRight fun _ ↦ e.homFromEquiv)
    (f := fun p : Σ z, (y ⟶ z) ↦ g p.1)

/-- In a groupoid, inverting arrows identifies the arrows with target `x` with those with source
`x`. So the sum of a function of the source over the arrows with target `x` is the sum of the same
function of the target over the total arrows with source `x`. -/
theorem finsum_costar_eq_finsum_mem_preimage_left_singleton [IsGroupoid C] {M : Type*}
    [AddCommMonoid M] (g : C → M) (x : C) :
    ∑ᶠ b : Quiver.Costar x, g b.1 = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right := by
  rw [finsum_mem_preimage_left_singleton]
  let := Groupoid.ofIsGroupoid (C := C)
  exact (finsum_comp_equiv (Equiv.sigmaCongrRight fun _ ↦ Groupoid.invEquiv)
    (f := fun b : Quiver.Costar x ↦ g b.1)).symm

/-- In a groupoid, inverting arrows identifies the total arrows with target `x` with those with
source `x`, exchanging sources and targets. So the sum of a function of the source over the total
arrows with target `x` is the sum of the same function of the target over the total arrows with
source `x`. -/
theorem finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton [IsGroupoid C]
    {M : Type*} [AddCommMonoid M] (g : C → M) (x : C) :
    ∑ᶠ a ∈ Quiver.Total.right ⁻¹' {x}, g a.left = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {x}, g a.right := by
  let e (a : Quiver.Total C) : Quiver.Total C := ⟨a.right, a.left, inv a.hom⟩
  have he (a : Quiver.Total C) : e (e a) = a := by
    obtain ⟨y, z, f⟩ := a
    simp [e]
  exact finsum_mem_eq_of_bijOn e ⟨fun _ ha ↦ ha, fun a _ b _ h ↦ by rw [← he a, h, he b],
    fun b hb ↦ ⟨e b, hb, he b⟩⟩ fun _ _ ↦ rfl

/-- The composite of total arrows `a` and `b` of a category with the target of `a` equal to the
source of `b`: the first arrow is followed by the second. -/
def comp (a b : Quiver.Total C) (h : a.right = b.left) : Quiver.Total C :=
  ⟨a.left, b.right, a.hom ≫ eqToHom h ≫ b.hom⟩

theorem comp_def (a b : Quiver.Total C) (h : a.right = b.left) :
    a.comp b h = ⟨a.left, b.right, a.hom ≫ eqToHom h ≫ b.hom⟩ := (rfl)

@[simp]
theorem comp_left (a b : Quiver.Total C) (h : a.right = b.left) : (a.comp b h).left = a.left :=
  (rfl)

@[simp]
theorem comp_right (a b : Quiver.Total C) (h : a.right = b.left) :
    (a.comp b h).right = b.right := (rfl)

@[simp]
theorem mk_comp_mk {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (⟨x, y, f⟩ : Quiver.Total C).comp ⟨y, z, g⟩ rfl = ⟨x, z, f ≫ g⟩ := by
  simp [comp_def]

/-- The composite of total arrows depends only on the arrows, not on the proof that they are
composable. -/
theorem comp_congr {a a' b b' : Quiver.Total C} (ha : a = a') (hb : b = b')
    (h : a.right = b.left) (h' : a'.right = b'.left) : a.comp b h = a'.comp b' h' := by
  subst ha hb
  rfl

/-- Composing two total arrows read as morphisms with matching endpoints gives their composite as
total arrows. -/
theorem mk_homOfEq_comp_homOfEq (a b : Quiver.Total C) {y z w : C} (hy : a.left = y)
    (hz : a.right = z) (hz' : b.left = z) (hw : b.right = w) :
    (⟨y, w, Quiver.homOfEq a.hom hy hz ≫ Quiver.homOfEq b.hom hz' hw⟩ : Quiver.Total C) =
      a.comp b (hz.trans hz'.symm) := by
  obtain ⟨a₁, a₂, f⟩ := a
  obtain ⟨b₁, b₂, g⟩ := b
  dsimp only at hy hz hz' hw
  subst hy hz hz' hw
  simp

/-- Composing a total arrow on the left with the identity at its source leaves it unchanged. -/
@[simp]
theorem unit_comp (a : Quiver.Total C) :
    (⟨a.left, a.left, 𝟙 a.left⟩ : Quiver.Total C).comp a rfl = a := by
  obtain ⟨x, y, f⟩ := a
  simp [comp_def]

/-- Composing a total arrow on the right with the identity at its target leaves it unchanged. -/
@[simp]
theorem comp_unit (a : Quiver.Total C) :
    a.comp ⟨a.right, a.right, 𝟙 a.right⟩ rfl = a := by
  obtain ⟨x, y, f⟩ := a
  simp [comp_def]

/-- Composition of total arrows is associative. -/
theorem comp_assoc (a b c : Quiver.Total C) (hab : a.right = b.left) (hbc : b.right = c.left)
    (h₁ : (a.comp b hab).right = c.left) (h₂ : a.right = (b.comp c hbc).left) :
    (a.comp b hab).comp c h₁ = a.comp (b.comp c hbc) h₂ := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y', z, g⟩ := b
  obtain ⟨z', w, k⟩ := c
  dsimp only at hab hbc
  subst hab hbc
  simp [comp_def]

section IsGroupoid

variable [IsGroupoid C]

/-- Composing an arrow with its inverse gives the identity at its source. -/
@[simp]
theorem comp_inv_self (a : Quiver.Total C) :
    a.comp ⟨a.right, a.left, inv a.hom⟩ rfl = ⟨a.left, a.left, 𝟙 a.left⟩ := by
  obtain ⟨x, y, f⟩ := a
  simp [comp_def]

/-- Composing the inverse of an arrow with the arrow gives the identity at its target. -/
@[simp]
theorem inv_comp_self (a : Quiver.Total C) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp a rfl = ⟨a.right, a.right, 𝟙 a.right⟩ := by
  obtain ⟨x, y, f⟩ := a
  simp [comp_def]

/-- Following `a` by the composite of its inverse with `c` gives back `c`. -/
theorem comp_inv_comp (a c : Quiver.Total C) (h : a.left = c.left)
    (h' : a.right = ((⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp c h).left) :
    a.comp ((⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp c h) h' = c := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨x', z, g⟩ := c
  dsimp only at h
  subst h
  simp [comp_def]

/-- Following the inverse of `a` by the composite of `a` with `b` gives back `b`. -/
theorem inv_comp_comp (a b : Quiver.Total C) (h : a.right = b.left)
    (h' : (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).right = (a.comp b h).left) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp (a.comp b h) h' = b := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y', z, g⟩ := b
  dsimp only at h
  subst h
  simp [comp_def]

/-- Following the composite of `a` and `b` by the inverse of `b` gives back `a`. -/
theorem comp_comp_inv (a b : Quiver.Total C) (h : a.right = b.left)
    (h' : (a.comp b h).right = (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).left) :
    (a.comp b h).comp ⟨b.right, b.left, inv b.hom⟩ h' = a := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y', z, g⟩ := b
  dsimp only at h
  subst h
  simp [comp_def]

/-- Following the composite of `a` with the inverse of `b` by `b` gives back `a`. -/
theorem comp_inv_comp_right (a b : Quiver.Total C) (h : a.right = b.right)
    (h' : (a.comp ⟨b.right, b.left, inv b.hom⟩ h).right = b.left) :
    (a.comp ⟨b.right, b.left, inv b.hom⟩ h).comp b h' = a := by
  obtain ⟨x, z, f⟩ := a
  obtain ⟨y, z', g⟩ := b
  dsimp only at h
  subst h
  simp [comp_def]

/-- The inverse of a composite of total arrows reverses the order of the two inverses. -/
theorem inv_comp (a b : Quiver.Total C) (h : a.right = b.left) :
    (⟨(a.comp b h).right, (a.comp b h).left, inv (a.comp b h).hom⟩ : Quiver.Total C) =
      (⟨b.right, b.left, inv b.hom⟩ : Quiver.Total C).comp ⟨a.right, a.left, inv a.hom⟩ h.symm := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y', z, g⟩ := b
  dsimp only at h
  subst h
  rw [mk_comp_mk]
  simp [comp_def]

/-- Following the inverse of the composite of `a` with the inverse of `b` by `a` gives back `b`. -/
theorem inv_comp_inv_comp (a b : Quiver.Total C) (h : a.right = b.right)
    (h' : (a.comp ⟨b.right, b.left, inv b.hom⟩ h).left = a.left) :
    (⟨(a.comp ⟨b.right, b.left, inv b.hom⟩ h).right, (a.comp ⟨b.right, b.left, inv b.hom⟩ h).left,
        inv (a.comp ⟨b.right, b.left, inv b.hom⟩ h).hom⟩ : Quiver.Total C).comp a h' = b := by
  obtain ⟨x, z, f⟩ := a
  obtain ⟨y, z', g⟩ := b
  dsimp only at h
  subst h
  revert h'
  rw [mk_comp_mk]
  simp [comp_def]

/-- Following `a` by the inverse of the composite of the inverse of `k` with `a` gives back `k`. -/
theorem comp_inv_inv_comp (k a : Quiver.Total C) (h : k.left = a.left)
    (h' : a.right = ((⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h).right) :
    a.comp ⟨((⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h).right,
      ((⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h).left,
      inv ((⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h).hom⟩ h' = k := by
  obtain ⟨x, y, f⟩ := k
  obtain ⟨x', z, g⟩ := a
  dsimp only at h
  subst h
  revert h'
  rw [mk_comp_mk]
  simp [comp_def]

end IsGroupoid

end Quiver.Total

namespace CategoryTheory

variable {B C D E : Type*} [Category B] [Category C] [Category D] [Category E]

namespace NatTrans

variable {F G K : C ⥤ D}

/-- The component of a natural transformation `α : F ⟶ G` at `x`, as the total arrow
`α.app x : F.obj x ⟶ G.obj x`. Its body is exposed so that the endpoints of `α.totalApp x` are
definitionally `F.obj x` and `G.obj x`, as composites of total arrows require. -/
@[expose] def totalApp (α : F ⟶ G) (x : C) : Quiver.Total D :=
  ⟨F.obj x, G.obj x, α.app x⟩

theorem totalApp_def (α : F ⟶ G) (x : C) : α.totalApp x = ⟨F.obj x, G.obj x, α.app x⟩ := (rfl)

@[simp]
theorem totalApp_left (α : F ⟶ G) (x : C) : (α.totalApp x).left = F.obj x := (rfl)

@[simp]
theorem totalApp_right (α : F ⟶ G) (x : C) : (α.totalApp x).right = G.obj x := (rfl)

@[simp]
theorem totalApp_hom (α : F ⟶ G) (x : C) : (α.totalApp x).hom = α.app x := (rfl)

/-- The components of the identity transformation are units. -/
@[simp]
theorem id_totalApp (F : C ⥤ D) (x : C) :
    NatTrans.totalApp (𝟙 F) x = ⟨F.obj x, F.obj x, 𝟙 (F.obj x)⟩ := by
  simp [totalApp_def]

/-- The components of a vertical composite are the composites of the components. -/
@[simp]
theorem comp_totalApp (α : F ⟶ G) (β : G ⟶ K) (x : C) :
    (α ≫ β).totalApp x = (α.totalApp x).comp (β.totalApp x) rfl := by
  simp [totalApp_def]

/-- The components of a left whiskering are components at the images of objects. -/
@[simp]
theorem whiskerLeft_totalApp (L : B ⥤ C) (α : F ⟶ G) (x : B) :
    (Functor.whiskerLeft L α).totalApp x = α.totalApp (L.obj x) := (rfl)

/-- The components of a right whiskering are the images of the components. -/
@[simp]
theorem whiskerRight_totalApp (α : F ⟶ G) (L : D ⥤ E) (x : C) :
    (Functor.whiskerRight α L).totalApp x = L.toPrefunctor.mapTotal (α.totalApp x) := (rfl)

/-- The components of a horizontal composite `α ◫ β` are the images of the components of `α`
followed by the components of `β`. -/
@[simp]
theorem hcomp_totalApp {L L' : D ⥤ E} (α : F ⟶ G) (β : L ⟶ L') (x : C) :
    (α ◫ β).totalApp x =
      (L.toPrefunctor.mapTotal (α.totalApp x)).comp (β.totalApp (G.obj x)) rfl := by
  simp [totalApp_def]

/-- The components of the inverse of a natural isomorphism are the inverses of the components. -/
@[simp]
theorem inv_totalApp (α : F ⟶ G) [IsIso α] (x : C) :
    (inv α).totalApp x = ⟨G.obj x, F.obj x, inv (α.app x)⟩ := by
  simp [totalApp_def]

/-- Naturality of `α : F ⟶ G` in terms of total arrows: following the image of `a` under `F` by
the component at the target of `a` is following the component at the source by the image of `a`
under `G`. -/
theorem mapTotal_comp_totalApp (α : F ⟶ G) (a : Quiver.Total C) :
    (F.toPrefunctor.mapTotal a).comp (α.totalApp a.right) rfl =
      (α.totalApp a.left).comp (G.toPrefunctor.mapTotal a) rfl := by
  obtain ⟨x, y, f⟩ := a
  simp [totalApp_def]

/-- A functor into a groupoid is the conjugate of a naturally isomorphic one: `G.map f` is the
inverse of `α.app x`, then `F.map f`, then `α.app y`. -/
theorem mapTotal_eq_comp_comp [IsGroupoid D] (α : F ⟶ G) (a : Quiver.Total C) :
    G.toPrefunctor.mapTotal a =
      (⟨G.obj a.left, F.obj a.left, inv (α.app a.left)⟩ : Quiver.Total D).comp
        ((F.toPrefunctor.mapTotal a).comp (α.totalApp a.right) rfl)
        (Quiver.Total.comp_left (F.toPrefunctor.mapTotal a) (α.totalApp a.right) rfl).symm := by
  obtain ⟨x, y, f⟩ := a
  simp [totalApp_def]

end NatTrans

end CategoryTheory

namespace CategoryTheory.Functor

open Set

variable {C D : Type*} [Category C] [Category D]

/-- A functor sends the composite of two total arrows to the composite of their images. -/
@[simp]
theorem mapTotal_comp (F : C ⥤ D) (a b : Quiver.Total C) (h : a.right = b.left) :
    F.toPrefunctor.mapTotal (a.comp b h) =
      (F.toPrefunctor.mapTotal a).comp (F.toPrefunctor.mapTotal b) (congrArg F.obj h) := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨z, w, g⟩ := b
  cases h
  simp

/-- **Fibre sums along a fully faithful functor.** Let `F : C ⥤ D` be fully faithful, `g` a
function on the objects of `C` with values in a commutative additive monoid, and `e : F x ≅ y`,
where only finitely many arrows out of `x` have their target in the support of `g`. Summing `g`
over the fibres of the object map of `F` gives a function on the objects of `D` whose sum over the
targets of the arrows out of `y` is the sum of `g` over the targets of the arrows out of `x`. -/
theorem finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso (F : C ⥤ D)
    [F.Full] [F.Faithful] {M : Type*} [AddCommMonoid M] (g : C → M) {x : C} {y : D}
    (e : F.obj x ≅ y)
    (hg : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' Function.support g).Finite) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, ∑ᶠ z ∈ F.obj ⁻¹' {a.right}, g z =
      ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {x}, g b.right := by
  set φ : D → M := fun w ↦ ∑ᶠ z ∈ F.obj ⁻¹' {w}, g z
  -- A point `z` over the target of an arrow `u` out of `F x` is the target of the arrow out of `x`
  -- with image `u`.
  have hlift {w : D} (u : F.obj x ⟶ w) {z : C} (hz : F.obj z = w) (hgz : g z ≠ 0) :
      z ∈ Quiver.Total.right '' (Quiver.Total.left ⁻¹' {x} ∩
        Quiver.Total.right ⁻¹' Function.support g) :=
    ⟨⟨x, z, F.preimage (Quiver.homOfEq u rfl hz.symm)⟩, ⟨rfl, hgz⟩, rfl⟩
  -- The arrows out of `F x` with target in the support of `φ` are images of arrows out of `x`
  -- with target in the support of `g`.
  have hφ :
      (Quiver.Total.left ⁻¹' {F.obj x} ∩ Quiver.Total.right ⁻¹' Function.support φ).Finite := by
    refine (hg.image F.toPrefunctor.mapTotal).subset fun a ⟨ha, haφ⟩ ↦ ?_
    obtain ⟨z, hz, hgz⟩ := exists_ne_zero_of_finsum_mem_ne_zero haφ
    refine ⟨⟨x, z, F.preimage (Quiver.homOfEq a.hom ha (Eq.symm hz))⟩, ⟨rfl, hgz⟩, ?_⟩
    simpa using Quiver.Total.mk_homOfEq a ha (Eq.symm hz)
  -- The function `z ↦ |x ⟶ z| • g z` has finite support.
  have hsupp : (Function.support fun z ↦ Nat.card (x ⟶ z) • g z).Finite := by
    refine (hg.image Quiver.Total.right).subset fun z hz ↦ ?_
    obtain ⟨b⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_smul hz)).1
    exact ⟨⟨x, z, b⟩, ⟨rfl, right_ne_zero_of_smul hz⟩, rfl⟩
  have hfib := TauCeti.finsum_mem_fiberwise F.obj univ (fun z ↦ Nat.card (x ⟶ z) • g z)
    (by rwa [preimage_univ, univ_inter])
  rw [finsum_mem_univ, preimage_univ, finsum_mem_univ] at hfib
  calc ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, φ a.right
      = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {F.obj x}, φ a.right :=
        (Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso φ e).symm
    _ = ∑ᶠ w, Nat.card (F.obj x ⟶ w) • φ w :=
        Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul φ _ hφ
    _ = ∑ᶠ w, ∑ᶠ z ∈ F.obj ⁻¹' {w}, Nat.card (x ⟶ z) • g z := by
        refine finsum_congr fun w ↦ ?_
        -- An arrow `F x ⟶ F z` is the image of exactly one arrow `x ⟶ z`.
        have hcard (z : C) (hz : F.obj z = w) :
            Nat.card (x ⟶ z) • g z = Nat.card (F.obj x ⟶ w) • g z := by
          rw [← hz, Nat.card_congr (FullyFaithful.ofFullyFaithful F).homEquiv]
        rw [finsum_mem_congr rfl hcard]
        rcases eq_or_ne (Nat.card (F.obj x ⟶ w)) 0 with h | h
        · simp [h]
        obtain ⟨u⟩ := (Nat.card_ne_zero.1 h).1
        exact (DistribSMul.toAddMonoidHom M _).map_finsum_mem' ((hg.image _).subset
          fun z ⟨hz, hgz⟩ ↦ hlift u hz hgz)
    _ = ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {x}, g b.right := by
        rw [hfib, Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul g x hg]

end CategoryTheory.Functor
