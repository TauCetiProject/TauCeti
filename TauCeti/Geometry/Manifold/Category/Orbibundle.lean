/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.CategoryTheory.Groupoid.Action
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Orbibundles: vector bundles on objects with a smooth action of the arrows

Let `C` be a category whose objects and total arrows `Quiver.Total C` are manifolds, for instance a
proper étale presentation of an orbifold, and let `V` be a vector bundle with model fibre `F` over
the objects. An **orbibundle** structure on `V` (`TauCeti.Orbibundle`) is an action of the arrows
on the fibres: every arrow `a : x ⟶ y` acts by a continuous linear map `V x →L V y`, the identity
arrows act by the identity and composites act by composites, and the action depends `C^n` on the
total arrow. Smoothness is stated in coordinates, as Mathlib does for families of linear maps
between fibres over different base points (`ContinuousLinearMap.inCoordinates`): read in the
trivializations of `V` at the source and the target of a total arrow `a₀`, the action is a `C^n`
map from a neighbourhood of `a₀` into `F →L F`.

Every arrow is kept, so the fibre at an object `x` is a representation of its whole isotropy monoid
`End x`, the **isotropy representation** (`TauCeti.Orbibundle.isotropyRepresentation`), and on a
presentation with ineffective isotropy this representation is in general nontrivial on the arrows
that act trivially on the objects. Every isomorphism acts by an isomorphism
(`TauCeti.Orbibundle.actEquiv`). The action is jointly `C^n` on smooth families: applied to a smooth
section along the source, it gives a `C^n` map from the total arrows into the total space of `V`
(`TauCeti.Orbibundle.contMDiff_act_apply`).

The **invariant sections** (`TauCeti.Orbibundle.invariantSections`) are the `C^n` sections `s`
with `a • s x = s y` for every arrow `a : x ⟶ y`; they are the sections that descend to the
orbifold. Their values are fixed by the isotropy representations
(`isotropyRepresentation_apply_eq_of_mem_invariantSections`, in the namespace
`TauCeti.Orbibundle`). An invariant section need not be a combination of invariant local frames,
and there may be none but zero although the bundle on objects is trivial: if `2 ≠ 0` in `𝕜` and
some arrow `x ⟶ x` acts by `-1`, every invariant section vanishes at `x`
(`eq_zero_of_mem_invariantSections_of_act_eq_neg`, in the namespace `TauCeti.Orbibundle`). On a
trivial bundle, a smooth functorial family of linear maps of the model fibre is an orbibundle
structure (`TauCeti.Orbibundle.ofTrivial`).

Forgetting linearity and smoothness, an orbibundle is an action of `C` on the projection of the
total space of `V` (`TauCeti.Orbibundle.toGroupoidAction`), in the sense of
`TauCeti.GroupoidAction`.

No properness, étaleness or Hausdorff condition is used: these definitions apply to any category
with manifold structures on objects and arrows, and they are the orbibundles of the orbifold when
the category is a proper étale presentation.

## Main definitions

* `TauCeti.Orbibundle`: an action of the arrows of `C` on a vector bundle over its objects, linear
  on fibres, functorial and `C^n` in the total arrow.
* `TauCeti.Orbibundle.actEquiv`: the action of an isomorphism as a continuous linear
  equivalence of fibres.
* `TauCeti.Orbibundle.isotropyRepresentation`: the representation of `End x` on the fibre at `x`.
* `TauCeti.Orbibundle.invariantSections`: the submodule of invariant `C^n` sections.
* `TauCeti.Orbibundle.ofTrivial`: the orbibundle structure on a trivial bundle given by a smooth
  functorial family of linear maps of the model fibre.
* `TauCeti.Orbibundle.toGroupoidAction`: the underlying action on the total space.

## References

* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21
  (sheaves and bundles on étale groupoids as spaces with an action of the arrows).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge University Press,
  2007 (orbifold vector bundles).
-/

public section

open Bundle CategoryTheory ContinuousLinearMap
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A K : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace K]
  (J : ModelWithCorners 𝕜 A K) (n : ℕ∞ω)
  {C : Type*} [Category C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : C → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- An **orbibundle** structure on a vector bundle `V` over the objects of a category `C` whose
total arrows form a manifold modelled on `J`: every arrow `a : x ⟶ y` acts by a continuous linear
map `V x →L V y`, identities act by the identity, composites by composites, and the action read in
the trivializations of `V` at the source and the target of every total arrow is `C^n` in the total
arrow. -/
@[ext]
structure Orbibundle where
  /-- The action `V x →L V y` of an arrow `a : x ⟶ y`. -/
  act {x y : C} : (x ⟶ y) → V x →L[𝕜] V y
  /-- Identity arrows act by the identity. -/
  act_id (x : C) : act (𝟙 x) = .id 𝕜 (V x)
  /-- The composite `a ≫ b` acts by the action of `a` followed by that of `b`. -/
  act_comp {x y z : C} (a : x ⟶ y) (b : y ⟶ z) : act (a ≫ b) = (act b).comp (act a)
  /-- The action is `C^n` in the total arrow, read in the trivializations of `V` at the source
  and the target of every total arrow. -/
  contMDiffAt_inCoordinates_act (a₀ : Quiver.Total C) :
    ContMDiffAt J 𝓘(𝕜, F →L[𝕜] F) n
      (fun a : Quiver.Total C ↦ inCoordinates F V F V a₀.left a.left a₀.right a.right (act a.hom))
      a₀

namespace Orbibundle

variable {J n F V} (ρ : Orbibundle J n F V)

@[simp]
theorem act_id_apply (x : C) (v : V x) : ρ.act (𝟙 x) v = v := by
  simp [ρ.act_id]

@[simp]
theorem act_comp_apply {x y z : C} (a : x ⟶ y) (b : y ⟶ z) (v : V x) :
    ρ.act (a ≫ b) v = ρ.act b (ρ.act a v) := by
  simp [ρ.act_comp]

@[simp]
theorem act_inv_apply_act {x y : C} (a : x ⟶ y) [IsIso a] (v : V x) :
    ρ.act (inv a) (ρ.act a v) = v := by
  rw [← act_comp_apply, IsIso.hom_inv_id, act_id_apply]

@[simp]
theorem act_apply_act_inv {x y : C} (a : x ⟶ y) [IsIso a] (v : V y) :
    ρ.act a (ρ.act (inv a) v) = v := by
  rw [← act_comp_apply, IsIso.inv_hom_id, act_id_apply]

/-- An isomorphism `a : x ⟶ y` acts by a continuous linear equivalence `V x ≃L V y`, with
inverse the action of `inv a`. -/
noncomputable def actEquiv {x y : C} (a : x ⟶ y) [IsIso a] : V x ≃L[𝕜] V y :=
  .ofContinuousLinearMap (ρ.act a) (ρ.act (inv a)) (by ext; simp) (by ext; simp)

@[simp]
theorem actEquiv_apply {x y : C} (a : x ⟶ y) [IsIso a] (v : V x) : ρ.actEquiv a v = ρ.act a v :=
  (rfl)

/-- An isomorphism acts by an invertible continuous linear map. -/
theorem isInvertible_act {x y : C} (a : x ⟶ y) [IsIso a] : (ρ.act a).IsInvertible :=
  ⟨ρ.actEquiv a, ContinuousLinearMap.ext (ρ.actEquiv_apply a)⟩

@[simp]
theorem actEquiv_symm_apply {x y : C} (a : x ⟶ y) [IsIso a] (v : V y) :
    (ρ.actEquiv a).symm v = ρ.act (inv a) v :=
  (rfl)

/-- The **isotropy representation** of an orbibundle at an object `x`: the monoid `End x` of
arrows `x ⟶ x` acts on the fibre `V x`. Every arrow is kept, including those that act trivially on
the objects. -/
def isotropyRepresentation (x : C) : Representation 𝕜 (End x) (V x) where
  toFun f := (ρ.act f.asHom : V x →ₗ[𝕜] V x)
  map_one' := by ext v; simp [End.one_asHom]
  map_mul' f g := by ext v; simp [End.mul_asHom]

@[simp]
theorem isotropyRepresentation_apply (x : C) (f : End x) (v : V x) :
    (ρ.isotropyRepresentation x) f v = ρ.act f.asHom v :=
  (rfl)

/-- The action is jointly `C^n` on smooth families: for a map `v` from the total arrows to the total
space of `V`, lying over the source and `C^n` at `a₀`, applying to `v a` the action of `a` gives a
map into the total space of `V` that is `C^n` at `a₀`, provided the target is `C^n` at `a₀`. -/
theorem contMDiffAt_act_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]
    {v : ∀ a : Quiver.Total C, V a.left} {a₀ : Quiver.Total C}
    (hv : ContMDiffAt J (I.prod 𝓘(𝕜, F)) n (fun a ↦ (v a : TotalSpace F V)) a₀)
    (ht : ContMDiffAt J I n (Quiver.Total.right : Quiver.Total C → C) a₀) :
    ContMDiffAt J (I.prod 𝓘(𝕜, F)) n (fun a ↦ (ρ.act a.hom (v a) : TotalSpace F V)) a₀ :=
  ContMDiffAt.clm_apply_of_inCoordinates (ρ.contMDiffAt_inCoordinates_act a₀) hv ht

/-- The action on a `C^n` section along the source is `C^n` on the total arrows: for a `C^n`
section `s` of `V` and `C^n` source and target maps, `a ↦ a • s (source a)` is a `C^n` map from the
total arrows to the total space of `V`. -/
theorem contMDiff_act_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]
    (s : ContMDiffSection I F n V)
    (hs : ContMDiff J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I n (Quiver.Total.right : Quiver.Total C → C)) :
    ContMDiff J (I.prod 𝓘(𝕜, F)) n
      (fun a : Quiver.Total C ↦ (ρ.act a.hom (s a.left) : TotalSpace F V)) := fun a₀ ↦
  ρ.contMDiffAt_act_apply ((s.contMDiff a₀.left).comp a₀ (hs a₀)) (ht a₀)

section Sections

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [ChartedSpace H C]

/-- The **invariant sections** of an orbibundle: the `C^n` sections `s` with `a • s x = s y` for
every arrow `a : x ⟶ y`. These are the sections that descend to the orbifold. -/
def invariantSections : Submodule 𝕜 (ContMDiffSection I F n V) where
  carrier := {s | ∀ ⦃x y : C⦄ (a : x ⟶ y), ρ.act a (s x) = s y}
  add_mem' {s t} hs ht x y a := by
    simp only [ContMDiffSection.coe_add, Pi.add_apply, map_add, hs a, ht a]
  zero_mem' x y a := by
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, map_zero]
  smul_mem' c s hs x y a := by
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, hs a]

variable {I}

@[simp]
theorem mem_invariantSections_iff {s : ContMDiffSection I F n V} :
    s ∈ ρ.invariantSections I ↔ ∀ ⦃x y : C⦄ (a : x ⟶ y), ρ.act a (s x) = s y :=
  Iff.rfl

/-- The value of an invariant section at `x` is fixed by the isotropy representation at `x`. -/
theorem isotropyRepresentation_apply_eq_of_mem_invariantSections {s : ContMDiffSection I F n V}
    (hs : s ∈ ρ.invariantSections I) (x : C) (f : End x) :
    (ρ.isotropyRepresentation x) f (s x) = s x :=
  hs f.asHom

/-- **An arrow acting by `-1` kills the invariant sections at its object.** If `2 ≠ 0` in `𝕜`
and some arrow `a : x ⟶ x` acts on `V x` by `-1`, every invariant section vanishes at `x`,
although `V` may be trivial on objects: the invariant sections need not contain a local frame. -/
theorem eq_zero_of_mem_invariantSections_of_act_eq_neg [NeZero (2 : 𝕜)]
    {s : ContMDiffSection I F n V} (hs : s ∈ ρ.invariantSections I) {x : C} (a : x ⟶ x)
    (ha : ∀ v, ρ.act a v = -v) : s x = 0 := by
  have h := hs a
  rw [ha, neg_eq_iff_add_eq_zero, ← two_smul 𝕜] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end Sections

section Trivial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]

/-- The orbibundle structure on the trivial bundle `C × F` given by a family `ρ` of linear maps of
`F`, one for each arrow, that is functorial and `C^n` on the total arrows. -/
def ofTrivial (ρ : ∀ {x y : C}, (x ⟶ y) → F →L[𝕜] F) (hid : ∀ x : C, ρ (𝟙 x) = .id 𝕜 F)
    (hcomp : ∀ ⦃x y z : C⦄ (a : x ⟶ y) (b : y ⟶ z), ρ (a ≫ b) = (ρ b).comp (ρ a))
    (hρ : ContMDiff J 𝓘(𝕜, F →L[𝕜] F) n fun a : Quiver.Total C ↦ ρ a.hom) :
    Orbibundle J n F (Trivial C F) where
  act a := ρ a
  act_id := hid
  act_comp a b := hcomp a b
  contMDiffAt_inCoordinates_act a₀ := by
    -- The preferred trivializations of the trivial bundle are the identity on every fibre.
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hρ a₀

@[simp]
theorem ofTrivial_act (ρ : ∀ {x y : C}, (x ⟶ y) → F →L[𝕜] F) (hid : ∀ x : C, ρ (𝟙 x) = .id 𝕜 F)
    (hcomp : ∀ ⦃x y z : C⦄ (a : x ⟶ y) (b : y ⟶ z), ρ (a ≫ b) = (ρ b).comp (ρ a))
    (hρ : ContMDiff J 𝓘(𝕜, F →L[𝕜] F) n fun a : Quiver.Total C ↦ ρ a.hom) {x y : C}
    (a : x ⟶ y) : (ofTrivial ρ hid hcomp hρ).act a = ρ a :=
  (rfl)

end Trivial

/-! ### The action on the total space -/

/-- An orbibundle is a groupoid action on the projection of the total space of `V`: an arrow `a`
sends a vector over its source to its image under the action of `a`, over the target of `a`. -/
@[instance_reducible]
def toGroupoidAction : GroupoidAction C (TotalSpace.proj : TotalSpace F V → C) where
  act a v h := ⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) v.snd⟩
  p_act _ _ _ := rfl
  act_unit v := by simp
  act_comp a b v ha hab := by
    obtain ⟨al, ar, a⟩ := a
    obtain ⟨bl, br, b⟩ := b
    obtain ⟨x, v⟩ := v
    dsimp only at ha hab
    subst ha hab
    -- Read the composite total arrow through `Quiver.Total.comp_def`; the arrow is transported
    -- along a proof depending on it, so it is generalized first.
    have key : ∀ T : Quiver.Total C, T = ⟨al, br, a ≫ eqToHom rfl ≫ b⟩ → ∀ hT : T.left = al,
        (⟨T.right, ρ.act (Quiver.homOfEq T.hom hT rfl) v⟩ : TotalSpace F V) =
          ⟨br, ρ.act b (ρ.act a v)⟩ := by
      rintro _ rfl _
      simp
    exact key _ (Quiver.Total.comp_def _ _ _) _

@[simp]
theorem toGroupoidAction_act (a : Quiver.Total C) (v : TotalSpace F V) (h : a.left = v.proj) :
    ρ.toGroupoidAction.act a v h = ⟨a.right, ρ.act (Quiver.homOfEq a.hom h rfl) v.snd⟩ :=
  (rfl)

end Orbibundle

end TauCeti
