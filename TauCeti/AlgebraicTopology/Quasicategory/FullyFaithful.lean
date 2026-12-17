/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Fully faithful maps of simplicial sets

A map of simplicial sets `f : X ⟶ Y` is *fully faithful* (`SSet.IsFullyFaithful f`) when, for all
vertices `x` and `y` of `X`, the induced map of right mapping spaces
`Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)` is a weak equivalence for the Kan–Quillen model structure.
For quasicategories this is the notion of a fully faithful functor of `∞`-categories: the right
mapping spaces model the spaces of maps, and a weak equivalence is an isomorphism in the homotopy
category of spaces. It is the mapping-space condition in the characterization of the categorical
equivalences of quasicategories as the fully faithful and essentially surjective maps; that
categorical equivalences are fully faithful is
`SSet.QCat.IsCategoricalEquivalence.isFullyFaithful`.

Fully faithful maps are closed under composition and have the right cancellation property, and
every isomorphism is fully faithful. So is every trivial fibration: it induces trivial fibrations
of right mapping spaces (`SSet.rightMappingSpace.rlp_map`), since a lifting problem against the
map of right mapping spaces is, through `SSet.rightMappingSpace.sliceFiberIso`, one against a
relative slice map along the empty diagram. The inclusion of a full enhanced subcategory is fully
faithful: a simplex of a right mapping space has only its two endpoints as vertices, so the right
mapping spaces of the full enhanced subcategory are those of the ambient simplicial set. The right
mapping spaces of the nerve of a category are discrete on its morphisms, and the nerve of a fully
faithful functor is fully faithful.

Weak equivalences are bijective on connected components, and the connected components of the
right mapping spaces of a quasicategory are the morphisms of its homotopy category
(`SSet.rightMappingSpace.π₀Equiv`). Hence a fully faithful map of quasicategories is fully faithful
on homotopy categories, and, if it is also essentially surjective on homotopy categories, it induces
an equivalence of homotopy categories. Since the equivalences of a quasicategory are the edges
whose classes are invertible in the homotopy category, a fully faithful map of quasicategories
reflects equivalences.

Full faithfulness is invariant under natural equivalence. A natural transformation `α : F ⟶ G` of
maps `X ⟶ Y` into a quasicategory which is an equivalence of `Fun(X, Y)` has invertible components
(`SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`), so it is a map from `X` to the
quasicategory of equivalences `SSet.isom Y` whose evaluations at the two vertices of `Δ[1]` are
`F` and `G`. These evaluations are trivial fibrations (`SSet.isom.rlp_evalAt`), hence induce weak
homotopy equivalences of right mapping spaces, and two out of three shows that `F` and `G` induce
weak homotopy equivalences, or weak equivalences, of right mapping spaces together.

## Main definitions

* `SSet.IsFullyFaithful f`: the maps induced by `f` on right mapping spaces are weak equivalences.

## Main results

* `SSet.IsFullyFaithful.comp`, `SSet.IsFullyFaithful.of_comp`: composition and right
  cancellation.
* `SSet.IsFullyFaithful.fullEnhancedSubcategory_ι`: the inclusion of a full enhanced subcategory is
  fully faithful.
* `SSet.IsFullyFaithful.nerveMap`: the nerve of a fully faithful functor is fully faithful.
* `SSet.IsFullyFaithful.faithful_mapHomotopyCategory`,
  `SSet.IsFullyFaithful.full_mapHomotopyCategory`: a fully faithful map of quasicategories is fully
  faithful on homotopy categories, and `SSet.IsFullyFaithful.isEquivalence_mapHomotopyCategory`:
  it induces an equivalence of homotopy categories when it is also essentially surjective on them.
* `SSet.Edge.isEquivalence_map_iff_of_isFullyFaithful`: a fully faithful map of quasicategories
  reflects equivalences.
* `SSet.rightMappingSpace.rlp_map`, `SSet.IsFullyFaithful.of_rlp_monomorphisms`: a trivial
  fibration induces trivial fibrations of right mapping spaces, and is fully faithful.
* `SSet.rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence`,
  `SSet.rightMappingSpace.weakEquivalence_map_iff_of_isEquivalence`,
  `SSet.isFullyFaithful_iff_of_isEquivalence`: naturally equivalent maps into a quasicategory
  induce weak homotopy equivalences, or weak equivalences, of right mapping spaces together, and
  are fully faithful together.

## References

* J. Lurie, *Higher Topos Theory*, Definition 1.2.10.1 and §1.2.2.
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite Simplicial

open scoped SSet.modelCategoryQuillen

universe u v w

namespace SSet

variable {X Y Z : SSet.{u}}

namespace rightMappingSpace

open Limits MorphismProperty

/-- Inclusion of the right mapping space as the fibre of the slice projection. -/
noncomputable def fiberToSlice (x y : X _⦋0⦌) :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ slice (yonedaEquiv.symm y) :=
  (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι

/-- The slice inclusion factors through the inverse of the mapping-space identification. -/
lemma fiberToSlice_def (x y : X _⦋0⦌) :
    fiberToSlice x y = (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι :=
  (rfl)

instance (x y : X _⦋0⦌) : Mono (fiberToSlice x y) := by
  rw [fiberToSlice_def]
  infer_instance

/-- The fibre inclusion lies over its source vertex. -/
@[reassoc (attr := simp↓)]
lemma fiberToSlice_comp_π (x y : X _⦋0⦌) :
    fiberToSlice x y ≫ slice.π (yonedaEquiv.symm y) = const x := by
  rw [fiberToSlice_def, Category.assoc, fiber.ι_comp, comp_const]

-- The same inclusion over `Y`, transported to the slice over `yonedaEquiv.symm y ≫ p`.
private noncomputable def mappedFiberToSlice (p : X ⟶ Y) (x y : X _⦋0⦌) :
    (Y.rightMappingSpace (p.app _ x) (p.app _ y) : SSet.{u}) ⟶
      slice (yonedaEquiv.symm y ≫ p) :=
  fiberToSlice (p.app _ x) (p.app _ y) ≫
    slice.map (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.comp_id, yonedaEquiv_symm_comp])

private instance (p : X ⟶ Y) (x y : X _⦋0⦌) : Mono (mappedFiberToSlice p x y) := by
  dsimp only [mappedFiberToSlice]
  infer_instance

/-- Constant at `x` in the first component and the fibre inclusion in the second. -/
noncomputable def slicePullbackMap (p : X ⟶ Y) (x y : X _⦋0⦌) :
    (Y.rightMappingSpace (p.app _ x) (p.app _ y) : SSet.{u}) ⟶
      pullback (slice.map (𝟙 _) p (by simp) :
          slice ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y) ⟶
            slice ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y ≫ p))
        (slice.map (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (𝟙 Y) (by simp) :
          slice (yonedaEquiv.symm y ≫ p) ⟶
            slice ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y ≫ p)) := by
  have : IsIso (slice.π ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y ≫ p)) :=
    slice.isIso_π _ (by rintro ⟨⟨_, ⟨⟩⟩⟩)
  have : IsIso (slice.π ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y)) :=
    slice.isIso_π _ (by rintro ⟨⟨_, ⟨⟩⟩⟩)
  refine pullback.lift (const x ≫ inv (slice.π _)) (mappedFiberToSlice p x y) ?_
  rw [← cancel_mono (slice.π _), Category.assoc, slice.map_π, Category.assoc,
    IsIso.inv_hom_id_assoc, const_comp]
  simp only [mappedFiberToSlice, fiberToSlice_def, Category.assoc, slice.map_π,
    Category.comp_id, fiber.ι_comp, comp_const]

/-- The first projection recovers the source vertex. -/
@[reassoc (attr := simp↓)]
lemma slicePullbackMap_fst_π (p : X ⟶ Y) (x y : X _⦋0⦌) :
    slicePullbackMap p x y ≫ pullback.fst _ _ ≫ slice.π _ = const x := by
  have : IsIso (slice.π ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y)) :=
    slice.isIso_π _ (by rintro ⟨⟨_, ⟨⟩⟩⟩)
  simp only [slicePullbackMap, pullback.lift_fst_assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- The second projection includes the fibre in the transported slice. -/
@[reassoc (attr := simp)]
lemma slicePullbackMap_snd (p : X ⟶ Y) (x y : X _⦋0⦌) :
    slicePullbackMap p x y ≫ pullback.snd _ _ =
      fiberToSlice (p.app _ x) (p.app _ y) ≫
        slice.map (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.comp_id, yonedaEquiv_symm_comp]) :=
  pullback.lift_snd _ _ _

/-- Each vertex of the target of relative slice restriction along the empty diagram
comes from a target mapping space, with source prescribed by the first projection. -/
lemma exists_slicePullbackMap_app (p : X ⟶ Y) (y : X _⦋0⦌) (z) :
    ∃ x t, (slicePullbackMap p x y).app (op ⦋0⦌) t = z := by
  have : IsIso (slice.π ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y)) :=
    slice.isIso_π _ (by rintro ⟨⟨_, ⟨⟩⟩⟩)
  let f := yonedaEquiv.symm z
  let x := yonedaEquiv (f ≫ pullback.fst _ _ ≫ slice.π _)
  have hx : f ≫ pullback.fst _ _ ≫ slice.π _ = const x :=
    yonedaEquiv.injective (yonedaEquiv_const x).symm
  let e : slice (yonedaEquiv.symm y ≫ p) ⟶ slice (yonedaEquiv.symm (p.app _ y)) :=
    slice.map (𝟙 _) (𝟙 Y) (by simp)
  have h : (f ≫ pullback.snd _ _ ≫ e) ≫ slice.π _ = const (p.app _ x) := by
    have hh := (f ≫= pullback.condition) =≫ slice.π _
    simp only [Category.assoc, slice.map_π, Category.comp_id] at hh
    simp only [e, Category.assoc, slice.map_π, Category.comp_id, ← hh, reassoc_of% hx,
      const_comp]
  let t := fiber.lift _ _ _ h ≫ (sliceFiberIso (p.app _ x) (p.app _ y)).hom
  have ht : t ≫ slicePullbackMap p x y = f := by
    apply pullback.hom_ext
    · rw [← cancel_mono (slice.π _)]
      simp only [Category.assoc, slicePullbackMap_fst_π, comp_const, hx]
    · simp [t, slicePullbackMap_snd, fiberToSlice_def, e]
  exact ⟨x, yonedaEquiv t, by rw [← yonedaEquiv_comp, ht, Equiv.apply_symm_apply]⟩

/-- **The map of right mapping spaces is a base change of a relative slice map.** For a map
`p : X ⟶ Y` and vertices `x` and `y` of `X`, the map `Hom^R_X(x, y) ⟶ Hom^R_Y(p x, p y)` is,
through `SSet.rightMappingSpace.sliceFiberIso`, the base change of the relative slice map
`X_{/y} ⟶ X_{/∅} ×_{Y_{/∅}} Y_{/p y}` along the empty diagram. The bottom map is constant
at `x` in `X_{/∅} ≅ X` and includes `Hom^R_Y(p x, p y)` as the fibre of `Y_{/p y}` over `p x`. -/
lemma isPullback_map (p : X ⟶ Y) (x y : X _⦋0⦌) :
    IsPullback (fiberToSlice x y) (map x y p)
      (slice.restrictionMap (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p (yonedaEquiv.symm y))
      (slicePullbackMap p x y) := by
  have : IsIso (slice.π ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm y)) :=
    slice.isIso_π _ (by rintro ⟨⟨_, ⟨⟩⟩⟩)
  set fE := fiberToSlice x y with hfE
  set φ := mappedFiberToSlice p x y with hφ
  set g := slicePullbackMap p x y
  have hg₁ : g ≫ pullback.fst _ _ ≫ slice.π _ = const x := slicePullbackMap_fst_π p x y
  have hg₂ : g ≫ pullback.snd _ _ = φ := slicePullbackMap_snd p x y
  have hE : fE ≫ slice.π (yonedaEquiv.symm y) = const x := fiberToSlice_comp_π x y
  have hfst : slice.restrictionMap (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p (yonedaEquiv.symm y) ≫
      pullback.fst _ _ ≫ slice.π _ = slice.π (yonedaEquiv.symm y) := by
    rw [slice.restrictionMap_fst_assoc, slice.map_π, Category.comp_id]
  -- By naturality of `sliceFiberIso`, pushing cones forward along `p` is `map x y p`.
  have hsnd : fE ≫ slice.restrictionMap (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
      (yonedaEquiv.symm y) ≫ pullback.snd _ _ = map x y p ≫ φ := by
    simp only [slice.restrictionMap_snd, hfE, hφ, mappedFiberToSlice, fiberToSlice_def,
      Category.assoc]
    rw [← reassoc_of% (sliceFiberIso_inv_comp_map x y p), slice.map_comp]
    simp only [Category.comp_id]
  have w : fE ≫ slice.restrictionMap _ p _ = map x y p ≫ g := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (slice.π _), Category.assoc, Category.assoc, hfst, hE, Category.assoc,
        Category.assoc, hg₁, comp_const]
    · rw [Category.assoc, hsnd, Category.assoc, hg₂]
  -- A cone over the cospan lies, by `hfst`, over `x`, so it lifts to the fibre over `x`, which
  -- is the right mapping space.
  have hl (s : PullbackCone (slice.restrictionMap _ p _) g) :
      s.fst ≫ slice.π (yonedaEquiv.symm y) = const x := by
    rw [← hfst, reassoc_of% s.condition, hg₁, comp_const]
  have hlift (s : PullbackCone (slice.restrictionMap _ p _) g) :
      (fiber.lift s.fst _ x (hl s) ≫ (sliceFiberIso x y).hom) ≫ fE = s.fst := by
    rw [hfE, fiberToSlice_def, Category.assoc, Iso.hom_inv_id_assoc, fiber.lift_ι]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s ↦ fiber.lift s.fst _ x (hl s) ≫ (sliceFiberIso x y).hom) hlift
    (fun s ↦ ?_) (fun s m hm₁ _ ↦ by rw [← cancel_mono fE, hm₁, hlift]))
  rw [← cancel_mono φ, Category.assoc, ← hsnd, ← Category.assoc _ fE, hlift,
    reassoc_of% s.condition, hg₂]

/-- **A trivial fibration induces trivial fibrations of right mapping spaces**: if
`p : X ⟶ Y` has the right lifting property with respect to every monomorphism, then so does
`Hom^R_X(x, y) ⟶ Hom^R_Y(p x, p y)`. It is a base change of the relative slice map
`X_{/y} ⟶ X ×_Y Y_{/p y}` along the empty diagram (`isPullback_map`), which lifts against
monomorphisms since the pushout-joins of monomorphisms with `∅ ⟶ Δ[0]` are monomorphisms. -/
theorem rlp_map {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (map x y p) :=
  MorphismProperty.of_isPullback (isPullback_map p x y)
    (slice.rlp_restrictionMap_of_rlp_monomorphisms ⊥ hp _)

end rightMappingSpace

/-- A map of simplicial sets `f : X ⟶ Y` is fully faithful when, for all vertices `x` and `y` of
`X`, the induced map of right mapping spaces `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)` is a weak
equivalence. -/
class IsFullyFaithful (f : X ⟶ Y) : Prop where
  weakEquivalence_map (x y : X _⦋0⦌) : WeakEquivalence (rightMappingSpace.map x y f)

attribute [instance] IsFullyFaithful.weakEquivalence_map

namespace IsFullyFaithful

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- A map inducing isomorphisms on all right mapping spaces is fully faithful. -/
lemma of_isIso_map (h : ∀ x y : X _⦋0⦌, IsIso (rightMappingSpace.map x y f)) :
    IsFullyFaithful f :=
  ⟨fun x y ↦ have := h x y; inferInstance⟩

instance of_isIso [IsIso f] : IsFullyFaithful f :=
  of_isIso_map f fun _ _ ↦ inferInstance

variable {f} in
/-- A trivial fibration, a map with the right lifting property with respect to every monomorphism,
is fully faithful: it induces trivial fibrations of right mapping spaces. -/
lemma of_rlp_monomorphisms (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) :
    IsFullyFaithful f :=
  ⟨fun x y ↦ modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (rightMappingSpace.rlp_map hf x y)⟩

instance comp [IsFullyFaithful f] [IsFullyFaithful g] : IsFullyFaithful (f ≫ g) :=
  ⟨fun x y ↦ by
    rw [rightMappingSpace.map_comp]
    infer_instance⟩

/-- If `g` and `f ≫ g` are fully faithful, so is `f`. -/
lemma of_comp [IsFullyFaithful g] [IsFullyFaithful (f ≫ g)] : IsFullyFaithful f :=
  ⟨fun x y ↦ by
    have := weakEquivalence_map (f := f ≫ g) x y
    rw [rightMappingSpace.map_comp] at this
    exact weakEquivalence_of_postcomp _ (rightMappingSpace.map (f.app _ x) (f.app _ y) g)⟩

/-- The inclusion of a full enhanced subcategory is fully faithful: a simplex of a right mapping
space between vertices satisfying `P` has only these two vertices, so it lies in the full enhanced
subcategory. -/
instance fullEnhancedSubcategory_ι (P : X _⦋0⦌ → Prop) :
    IsFullyFaithful (X.fullEnhancedSubcategory P).ι :=
  of_isIso_map _ (rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι P)

/-- The nerve of a fully faithful functor is fully faithful. -/
instance nerveMap {C D : Type v} [Category.{w} C] [Category.{w} D] (F : C ⥤ D) [F.Full]
    [F.Faithful] : IsFullyFaithful (nerveMap F) := by
  refine of_isIso_map _ fun x y ↦ (rightMappingSpace.isIso_map_iff_bijective _).2 ?_
  -- Edges of nerves are morphisms, on which the nerve of `F` acts by `F.map`.
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  have hE : Function.Bijective (nerve.edgeMk : (a ⟶ b) → _) :=
    ⟨Function.LeftInverse.injective (g := nerve.homEquiv) fun _ ↦ nerve.homEquiv_edgeMk _,
      nerve.edgeMk_surjective⟩
  have hcomp : nerve.homEquiv ∘ (fun e ↦ e.map (CategoryTheory.nerveMap F)) ∘ nerve.edgeMk =
      fun f : a ⟶ b ↦ F.map f :=
    funext fun f ↦ nerve.homEquiv_edgeMk_map_nerveMap f F
  exact (Function.Bijective.of_comp_iff _ hE).1
    ((Function.Bijective.of_comp_iff' nerve.homEquiv.bijective _).1
      (hcomp ▸ ⟨F.map_injective, F.map_surjective⟩))

/-! ### Homotopy categories -/

section HomotopyCategory

variable [X.Quasicategory] [Y.Quasicategory] [IsFullyFaithful f]

/-- Under `rightMappingSpace.π₀Equiv`, the action of `mapHomotopyCategory f` on morphisms from `x`
to `y` is the bijection induced on connected components by the weak equivalence
`Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)`. -/
private theorem bijective_map_mapHomotopyCategory (x y : X _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory f).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → _) := by
  have h : ((mapHomotopyCategory f).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → _) =
      rightMappingSpace.π₀Equiv _ _ ∘ mapπ₀ (rightMappingSpace.map x y f) ∘
        (rightMappingSpace.π₀Equiv x y).symm := by
    funext φ
    rw [Function.comp_apply, Function.comp_apply, rightMappingSpace.π₀Equiv_mapπ₀_map,
      Equiv.apply_symm_apply]
  rw [h]
  exact (Equiv.bijective _).comp
    ((bijective_mapπ₀_of_weakEquivalence _).comp (Equiv.bijective _))

/-- A fully faithful map of quasicategories is faithful on homotopy categories. -/
instance faithful_mapHomotopyCategory : (mapHomotopyCategory f).Faithful where
  map_injective {a b} := by
    induction a with | mk x => ?_
    induction b with | mk y => ?_
    exact (bijective_map_mapHomotopyCategory f x y).1

/-- A fully faithful map of quasicategories is full on homotopy categories. -/
instance full_mapHomotopyCategory : (mapHomotopyCategory f).Full where
  map_surjective {a b} := by
    induction a with | mk x => ?_
    induction b with | mk y => ?_
    exact (bijective_map_mapHomotopyCategory f x y).2

/-- A fully faithful and essentially surjective map of quasicategories induces an equivalence of
homotopy categories. -/
instance isEquivalence_mapHomotopyCategory [(mapHomotopyCategory f).EssSurj] :
    (mapHomotopyCategory f).IsEquivalence where

end HomotopyCategory

end IsFullyFaithful

/-! ### Naturally equivalent maps -/

section isom

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable {F G : ((ihom X).obj Y) _⦋0⦌}

/-- For a natural transformation `α : F ⟶ G` of maps `X ⟶ Y` into a quasicategory whose
components are equivalences, and vertices `x` and `y` of `X`, the maps of right mapping spaces
`Hom^R_X(x, y) ⟶ Hom^R_Y(F x, F y)` and `Hom^R_X(x, y) ⟶ Hom^R_Y(G x, G y)` induced by `F` and
`G` factor through one map to a right mapping space of the quasicategory of equivalences
`SSet.isom Y`, followed by evaluations at the vertices of `Δ[1]`, which are trivial fibrations
(`SSet.isom.rlp_evalAt`). -/
private lemma exists_map_eq [Y.Quasicategory] (α : Edge F G) (hα : α.IsEquivalence) :
    ∃ (H : X ⟶ (isom Y : SSet.{u})),
      ihomObj₀Equiv X Y F = H ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y ∧
      ihomObj₀Equiv X Y G = H ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y := by
  -- The family of components of `α`, indexed by `X`.
  let H := ihomSwapEquiv X Δ[1] Y (yonedaEquiv.symm α.edge)
  have hH (v : Δ[1] _⦋0⦌) :
      H ≫ evalAt v Y = ihomObj₀Equiv X Y ((yonedaEquiv.symm α.edge).app _ v) := by
    exact ihomSwapEquiv_evalAt _ v
  have hr : Subcomplex.range H ≤ isom Y := by
    rw [range_ihomSwapEquiv_le_isom_iff, Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff α).2 hα
  refine ⟨Subcomplex.lift H hr, ?_, ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, hH, α.yonedaEquiv_symm_edge_app_zero]
  · rw [← Category.assoc, Subcomplex.lift_ι, hH, α.yonedaEquiv_symm_edge_app_one]

/-- For a natural transformation `α : F ⟶ G` of maps `X ⟶ Y` into a quasicategory which is an
equivalence of `Fun(X, Y)`, the maps of right mapping spaces induced by `F` and `G` satisfy together
any property `P` of maps which is invariant under postcomposition with trivial fibrations: by
`exists_map_eq`, they are one map followed by trivial fibrations. -/
private lemma map_iff_of_isEquivalence [Y.Quasicategory] (P : ∀ {A B : SSet.{u}}, (A ⟶ B) → Prop)
    (hP : ∀ {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C),
      (MorphismProperty.monomorphisms SSet.{u}).rlp g → (P (f ≫ g) ↔ P f))
    {α : Edge F G} (hα : α.IsEquivalence) (x y : X _⦋0⦌) :
    P (rightMappingSpace.map x y (ihomObj₀Equiv X Y F)) ↔
      P (rightMappingSpace.map x y (ihomObj₀Equiv X Y G)) := by
  obtain ⟨H, hF, hG⟩ := exists_map_eq α hα
  rw [hF, hG, rightMappingSpace.map_comp x y H, rightMappingSpace.map_comp x y H,
    hP _ _ (rightMappingSpace.rlp_map (isom.rlp_evalAt 0) _ _),
    hP _ _ (rightMappingSpace.rlp_map (isom.rlp_evalAt 1) _ _)]

/-- For a natural transformation `α : F ⟶ G` of maps `X ⟶ Y` into a quasicategory which is an
equivalence of `Fun(X, Y)`, **`F` and `G` induce weak homotopy equivalences
`Hom^R_X(x, y) ⟶ Hom^R_Y(F x, F y)` and `Hom^R_X(x, y) ⟶ Hom^R_Y(G x, G y)` together.** -/
theorem rightMappingSpace.isWeakHomotopyEquivalence_map_iff_of_isEquivalence [Y.Quasicategory]
    {α : Edge F G}
    (hα : α.IsEquivalence) (x y : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (ihomObj₀Equiv X Y F)) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (ihomObj₀Equiv X Y G)) :=
  map_iff_of_isEquivalence (fun f ↦ IsWeakHomotopyEquivalence f) (fun f g hg ↦
    have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hg
    ⟨fun _ ↦ .of_postcomp f g, fun _ ↦ inferInstance⟩) hα x y

/-- For a natural transformation `α : F ⟶ G` of maps `X ⟶ Y` into a quasicategory which is an
equivalence of `Fun(X, Y)`, `F` and `G` induce weak equivalences of right mapping spaces
together. -/
theorem rightMappingSpace.weakEquivalence_map_iff_of_isEquivalence [Y.Quasicategory]
    {α : Edge F G}
    (hα : α.IsEquivalence) (x y : X _⦋0⦌) :
    WeakEquivalence (rightMappingSpace.map x y (ihomObj₀Equiv X Y F)) ↔
      WeakEquivalence (rightMappingSpace.map x y (ihomObj₀Equiv X Y G)) :=
  map_iff_of_isEquivalence (fun f ↦ WeakEquivalence f) (fun f g hg ↦
    have := modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hg
    weakEquivalence_postcomp_iff f g) hα x y

/-- **Full faithfulness is invariant under natural equivalence**: for an equivalence `α : F ⟶ G`
of `Fun(X, Y)`, with `Y` a quasicategory, the map `X ⟶ Y` given by `F` is fully faithful exactly
when the one given by `G` is. -/
theorem isFullyFaithful_iff_of_isEquivalence [Y.Quasicategory] {α : Edge F G}
    (hα : α.IsEquivalence) :
    IsFullyFaithful (ihomObj₀Equiv X Y F) ↔ IsFullyFaithful (ihomObj₀Equiv X Y G) :=
  ⟨fun h ↦ ⟨fun x y ↦ (rightMappingSpace.weakEquivalence_map_iff_of_isEquivalence hα x y).1
    (h.weakEquivalence_map x y)⟩,
   fun h ↦ ⟨fun x y ↦ (rightMappingSpace.weakEquivalence_map_iff_of_isEquivalence hα x y).2
    (h.weakEquivalence_map x y)⟩⟩

end isom

/-- **Fully faithful maps reflect equivalences**: for a fully faithful map `f` of quasicategories,
an edge of the source is an equivalence exactly when its image under `f` is. -/
theorem Edge.isEquivalence_map_iff_of_isFullyFaithful [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsFullyFaithful f] {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁) :
    (e.map f).IsEquivalence ↔ e.IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← mapHomotopyCategory_map_homMk]
  exact isIso_iff_of_reflects_iso _ _

end SSet
