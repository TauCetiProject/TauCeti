/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
public import TauCeti.AlgebraicTopology.Quasicategory.Spaces.Basic
public import TauCeti.AlgebraicTopology.SimplicialCategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Transport in the homotopy category of spaces

A right fibration over an arbitrary simplicial set `S` defines a contravariant functor
on its homotopy category with values in the homotopy category of Kan complexes.
We lift edges simultaneously for all points of the target fibre. Lifting a final
two-dimensional horn in a function complex compares two such lifts and proves
compatibility with composition. Morphisms of right fibrations give natural transformations
of the resulting presheaves.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite Simplicial TauCeti

universe u

namespace SSet

variable {E F S K : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {x y z : S _⦋0⦌}

namespace fiber

/-- A family of lifts of `e`, indexed by `K`, with given source and target in the two fibres. -/
@[expose]
def HasLiftOver (p : E ⟶ S) (e : Edge x y)
    (a : K ⟶ fiber p x) (b : K ⟶ fiber p y) : Prop :=
  ∃ h : Homotopy (a ≫ (fiber p x).ι) (b ≫ (fiber p y).ι),
    h.h ≫ p = snd K Δ[1] ≫ yonedaEquiv.symm e.edge

namespace HasLiftOver

variable {e : Edge x y} {a : K ⟶ fiber p x} {b : K ⟶ fiber p y}

/-- A homotopy in one fibre is precisely a family lifting the identity edge. -/
lemma id_iff {a' : K ⟶ fiber p x} :
    HasLiftOver p (Edge.id x) a a' ↔ Nonempty (Homotopy a a') := by
  have he : yonedaEquiv.symm (Edge.id x).edge = const x :=
    (Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one x).symm
  constructor
  · rintro ⟨h, hh⟩
    rw [he, comp_const] at hh
    refine ⟨Homotopy.mk' (fiber.lift h.h p x hh) ?_ ?_⟩
    · rw [← cancel_mono (fiber p x).ι, Category.assoc, lift_ι, h.h₀]
    · rw [← cancel_mono (fiber p x).ι, Category.assoc, lift_ι, h.h₁]
  · rintro ⟨h⟩
    exact ⟨h.postcomp (fiber p x).ι, by rw [he, Homotopy.postcomp_h, Category.assoc,
      ι_comp, comp_const, comp_const]⟩

/-- Precomposition restricts the parameter of a family of lifts. -/
lemma precomp (h : HasLiftOver p e a b) {L : SSet.{u}} (i : L ⟶ K) :
    HasLiftOver p e (i ≫ a) (i ≫ b) := by
  obtain ⟨h, hh⟩ := h
  rw [HasLiftOver, Category.assoc, Category.assoc]
  exact ⟨h.precomp i, by rw [Homotopy.precomp_h, Category.assoc, hh, whiskerRight_snd_assoc]⟩

/-- A map over the base sends lifts to lifts. -/
lemma postcomp (h : HasLiftOver p e a b) (g : E ⟶ F) (hg : g ≫ q = p) :
    HasLiftOver q e (a ≫ fiber.map g hg x) (b ≫ fiber.map g hg y) := by
  obtain ⟨h, hh⟩ := h
  rw [HasLiftOver, Category.assoc, Category.assoc, map_ι, map_ι, ← Category.assoc,
    ← Category.assoc]
  exact ⟨h.postcomp g, by rw [Homotopy.postcomp_h, Category.assoc, hg, hh]⟩

/-- Lifting at the target of an edge permits transport of an entire family at once. -/
lemma exists_source (p : E ⟶ S) [HasLiftingProperty (ι₁ : K ⟶ K ⊗ Δ[1]) p] (e : Edge x y)
    (b : K ⟶ fiber p y) : ∃ a : K ⟶ fiber p x, HasLiftOver p e a b := by
  have sq : CommSq (b ≫ (fiber p y).ι) ι₁ p (snd K Δ[1] ≫ yonedaEquiv.symm e.edge) :=
    ⟨by rw [ι₁_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_one, Category.assoc,
      ι_comp, comp_const]⟩
  have hx : (ι₀ ≫ sq.lift) ≫ p = const x := by
    rw [Category.assoc, sq.fac_right, ι₀_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_zero]
  exact ⟨fiber.lift _ p x hx, Homotopy.mk' sq.lift (lift_ι _ _ _ _).symm sq.fac_left,
    by rw [Homotopy.mk'_h, sq.fac_right]⟩

private lemma δ_yonedaEquiv_curry_snd (K : SSet.{u}) (t : S _⦋2⦌) (i : Fin 3) :
    ((ihom K).obj S).δ i (yonedaEquiv (curry (snd K Δ[2] ≫ yonedaEquiv.symm t))) =
      yonedaEquiv (curry (snd K Δ[1] ≫ yonedaEquiv.symm (S.δ i t))) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, whiskerLeft_snd_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm]

variable {f : Edge y z} {g : Edge x z} {c : K ⟶ fiber p z}

/-- Two families of lifts with a common target, over the final and long edges of a
triangle, determine a family lifting its initial edge. -/
lemma of_compStruct [HasLiftingProperty Λ[2, 2].ι ((ihom K).map p)]
    (t : Edge.CompStruct e f g) (hf : HasLiftOver p f b c) (hg : HasLiftOver p g a c) :
    HasLiftOver p e a b := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  obtain ⟨l, -, hl⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ ((ihom K).map p)
    ((ihomEdgeEquiv _ _).symm F) ((ihomEdgeEquiv _ _).symm G)
    (yonedaEquiv (curry (snd K Δ[2] ≫ yonedaEquiv.symm t.simplex)))
    (by rw [δ_yonedaEquiv_curry_snd, t.d₀, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp,
      ← curry_natural_right, hF])
    (by rw [δ_yonedaEquiv_curry_snd, t.d₁, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp,
      ← curry_natural_right, hG])
  rw [δ_yonedaEquiv_curry_snd, t.d₂] at hl
  refine ⟨ihomEdgeEquiv _ _ l, ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← uncurry_natural_right, yonedaEquiv_symm_comp,
    hl, Equiv.symm_apply_apply, uncurry_curry]

/-- Two families of lifts of the same edge with the same target have homotopic
sources in the source fibre. -/
lemma homotopy [HasLiftingProperty Λ[2, 2].ι ((ihom K).map p)]
    {a' : K ⟶ fiber p x} (h : HasLiftOver p e a b) (h' : HasLiftOver p e a' b) :
    Nonempty (Homotopy a a') :=
  id_iff.1 (of_compStruct (Edge.CompStruct.idComp e) h' h)

end HasLiftOver

end fiber

namespace RightFibration

variable (p : E ⟶ S) [RightFibration p]

local instance hasLiftingProperty_ι₁ : HasLiftingProperty (ι₁ : K ⟶ K ⊗ Δ[1]) p :=
  (rightAnodyneExtensions_ι₁ K).hasLiftingProperty p

local instance hasLiftingProperty_ihom_horn₂₂ :
    HasLiftingProperty Λ[2, 2].ι ((ihom K).map p) :=
  (rightFibration_iff_hasLiftingProperty _).1 inferInstance (2 : Fin 3) (by decide)

/-- Transport along an edge is obtained by lifting all points of its target fibre at once. -/
noncomputable def transport (e : Edge x y) : (fiber p y : SSet) ⟶ fiber p x :=
  (fiber.HasLiftOver.exists_source p e (𝟙 _)).choose

/-- The chosen transport lifts the given edge and ends at the inclusion of its target fibre. -/
lemma hasLiftOver_transport (e : Edge x y) : fiber.HasLiftOver p e (transport p e) (𝟙 _) :=
  (fiber.HasLiftOver.exists_source p e (𝟙 _)).choose_spec

/-- A family lifting an edge computes transport up to homotopy. -/
lemma homotopy_transport {e : Edge x y} {a : K ⟶ fiber p x} {b : K ⟶ fiber p y}
    (h : fiber.HasLiftOver p e a b) : Nonempty (Homotopy (b ≫ transport p e) a) := by
  have hb := (hasLiftOver_transport p e).precomp b
  rw [Category.comp_id] at hb
  exact hb.homotopy h

/-- Transport along an identity edge is homotopic to the identity. -/
lemma homotopy_transport_id (x : S _⦋0⦌) :
    Nonempty (Homotopy (transport p (Edge.id x)) (𝟙 _)) :=
  fiber.HasLiftOver.id_iff.1 (hasLiftOver_transport p (Edge.id x))

/-- The transport of a composite is homotopic to the composite of the transports in
reverse order. -/
lemma homotopy_transport_comp {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) :
    Nonempty (Homotopy (transport p f ≫ transport p e) (transport p g)) :=
  homotopy_transport p (fiber.HasLiftOver.of_compStruct t
    (hasLiftOver_transport p f) (hasLiftOver_transport p g))

/-- Transport commutes up to homotopy with any map of right fibrations. -/
lemma homotopy_transport_map [RightFibration q] (e : Edge x y)
    (g : E ⟶ F) (hg : g ≫ q = p) :
    Nonempty (Homotopy (fiber.map g hg y ≫ transport q e) (transport p e ≫ fiber.map g hg x)) := by
  have h := (hasLiftOver_transport p e).postcomp g hg
  rw [Category.id_comp] at h
  exact homotopy_transport q h

end RightFibration

open SimplicialHomotopyCategory

namespace SpacesΔ

variable {A B C : SpacesΔ.{u}}

/-- A simplicial map of Kan complexes gives a morphism in their homotopy category. -/
@[expose]
noncomputable def homotopyClass (g : A.obj ⟶ B.obj) : of A ⟶ of B :=
  homMk ((ihomObj₀Equiv _ _).symm g)

/-- Two maps of Kan complexes give the same morphism exactly when they are homotopic. -/
lemma homotopyClass_eq_iff {g h : A.obj ⟶ B.obj} :
    homotopyClass g = homotopyClass h ↔ Nonempty (Homotopy g h) := by
  have : KanComplex B.obj := B.property
  rw [← homEquiv.apply_eq_iff_eq, homotopyClass, homotopyClass]
  erw [homEquiv_homMk, homEquiv_homMk]
  exact π₀_mk_ihomObj₀Equiv_symm_eq_iff g h

@[simp]
lemma homotopyClass_id (A : SpacesΔ.{u}) : homotopyClass (𝟙 A.obj) = 𝟙 (of A) := by
  rw [homotopyClass, ihomObj₀Equiv_symm_eq_unitHomEquiv]
  exact homMk_eId A

@[simp]
lemma homotopyClass_comp (g : A.obj ⟶ B.obj) (h : B.obj ⟶ C.obj) :
    homotopyClass (g ≫ h) = homotopyClass g ≫ homotopyClass h := by
  rw [homotopyClass, homotopyClass, homotopyClass]
  erw [homMk_comp_homMk]
  apply congrArg (homMk (X := A) (Y := C))
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ihomObj₀Equiv_symm_eq_unitHomEquiv,
    ihomObj₀Equiv_symm_eq_unitHomEquiv]
  exact congrArg (unitHomEquiv _) (eHomEquiv_comp SSet g h)

end SpacesΔ

namespace RightFibration

variable (p : E ⟶ S) [RightFibration p]

/-- A fibre of a right fibration as an object of the simplicial category of Kan complexes. -/
noncomputable abbrev fiberSpace (x : S _⦋0⦌) : SpacesΔ.{u} :=
  ⟨fiber p x, fiber.kanComplex_of_rightFibration p x⟩

/-- The morphism in the homotopy category of spaces induced by transport along an edge. -/
@[expose]
noncomputable def transportClass (e : Edge x y) : of (fiberSpace p y) ⟶ of (fiberSpace p x) :=
  SpacesΔ.homotopyClass (transport p e)

/-- Any lift of a whole target fibre represents the transport morphism. -/
lemma transportClass_eq {e : Edge x y} {a : (fiber p y : SSet) ⟶ fiber p x}
    (h : fiber.HasLiftOver p e a (𝟙 _)) :
    transportClass p e =
      SpacesΔ.homotopyClass (A := fiberSpace p y) (B := fiberSpace p x) a := by
  have H := homotopy_transport p h
  rw [Category.id_comp] at H
  exact SpacesΔ.homotopyClass_eq_iff.2 H

@[simp]
lemma transportClass_id (x : S _⦋0⦌) :
    transportClass p (Edge.id x) = 𝟙 (of (fiberSpace p x)) :=
  ((SpacesΔ.homotopyClass_eq_iff (A := fiberSpace p x) (B := fiberSpace p x)).2
    (homotopy_transport_id p x)).trans (SpacesΔ.homotopyClass_id _)

/-- The three transport morphisms on every triangle in the base satisfy composition. -/
lemma transportClass_comp {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) :
    transportClass p f ≫ transportClass p e = transportClass p g := by
  rw [transportClass, transportClass, transportClass, ← SpacesΔ.homotopyClass_comp]
  exact SpacesΔ.homotopyClass_eq_iff.2 (homotopy_transport_comp p t)

/-- The contravariant functor to the homotopy category of spaces classified by a right
fibration. Its value at a vertex is the fibre, and its morphisms are transport maps. -/
@[expose]
noncomputable def homotopyPresheaf :
    S.HomotopyCategoryᵒᵖ ⥤ SimplicialHomotopyCategory SpacesΔ.{u} :=
  (Truncated.HomotopyCategory.lift (V := (truncation 2).obj S)
    (D := (SimplicialHomotopyCategory SpacesΔ.{u})ᵒᵖ)
    (fun x ↦ op (of (fiberSpace p x)))
    (fun e ↦ (transportClass p (Edge.ofTruncated e)).op)
    (fun x ↦ Quiver.Hom.unop_inj (transportClass_id p x))
    (fun t ↦ Quiver.Hom.unop_inj (transportClass_comp p (Edge.CompStruct.ofTruncated t)))).leftOp

@[simp]
lemma homotopyPresheaf_obj_mk (x : S _⦋0⦌) :
    (homotopyPresheaf p).obj (op (HomotopyCategory.mk x)) = of (fiberSpace p x) := rfl

@[simp]
lemma homotopyPresheaf_map_homMk (e : Edge x y) :
    (homotopyPresheaf p).map (HomotopyCategory.homMk e).op = transportClass p e :=
  Category.comp_id (transportClass p e)

/-- The homotopy class of transport only depends on the morphism in the homotopy
category represented by the edge. -/
lemma homotopy_transport_of_homMk_eq {e e' : Edge x y}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    Nonempty (Homotopy (transport p e) (transport p e')) := by
  have H := congrArg (fun f ↦ (homotopyPresheaf p).map f.op) h
  rw [homotopyPresheaf_map_homMk, homotopyPresheaf_map_homMk] at H
  exact SpacesΔ.homotopyClass_eq_iff.1 H

/-- Transport along an equivalence is invertible in the homotopy category of spaces. -/
lemma isIso_transportClass (e : Edge x y) [IsIso (HomotopyCategory.homMk e)] :
    IsIso (transportClass p e) := by
  rw [← homotopyPresheaf_map_homMk]
  exact (homotopyPresheaf p).map_isIso _

variable {p} [RightFibration q]

/-- On each fibre a morphism over the base gives a morphism in the homotopy category
of spaces. -/
@[expose]
noncomputable def fiberMapClass (g : E ⟶ F) (hg : g ≫ q = p) (x : S _⦋0⦌) :
    of (fiberSpace p x) ⟶ of (fiberSpace q x) :=
  SpacesΔ.homotopyClass (fiber.map g hg x)

/-- Transport is natural for maps of right fibrations. -/
lemma transportClass_naturality (e : Edge x y) (g : E ⟶ F) (hg : g ≫ q = p) :
    transportClass p e ≫ fiberMapClass g hg x = fiberMapClass g hg y ≫ transportClass q e := by
  rw [transportClass, transportClass, fiberMapClass, fiberMapClass,
    ← SpacesΔ.homotopyClass_comp, ← SpacesΔ.homotopyClass_comp]
  exact (SpacesΔ.homotopyClass_eq_iff.2 (homotopy_transport_map p e g hg)).symm

/-- A map of right fibrations induces a natural transformation of the associated
presheaves valued in the homotopy category of spaces. -/
noncomputable def homotopyPresheafMap (g : E ⟶ F) (hg : g ≫ q = p) :
    homotopyPresheaf p ⟶ homotopyPresheaf q :=
  NatTrans.leftOp (Truncated.HomotopyCategory.mkNatTrans (V := (truncation 2).obj S)
    (F := (homotopyPresheaf q).rightOp) (G := (homotopyPresheaf p).rightOp)
    (fun x ↦ (fiberMapClass g hg x).op) (by
      intro x y e
      apply Quiver.Hom.unop_inj
      change fiberMapClass g hg y ≫
          (homotopyPresheaf q).map (HomotopyCategory.homMk (Edge.ofTruncated (X := S) e)).op =
        (homotopyPresheaf p).map (HomotopyCategory.homMk (Edge.ofTruncated (X := S) e)).op ≫
          fiberMapClass g hg x
      rw [homotopyPresheaf_map_homMk, homotopyPresheaf_map_homMk]
      exact (transportClass_naturality _ g hg).symm))

@[simp]
lemma homotopyPresheafMap_app_mk (g : E ⟶ F) (hg : g ≫ q = p) (x : S _⦋0⦌) :
    (homotopyPresheafMap g hg).app (op (HomotopyCategory.mk x)) = fiberMapClass g hg x :=
  (rfl)

@[simp]
lemma homotopyPresheafMap_id (p : E ⟶ S) [RightFibration p] :
    homotopyPresheafMap (𝟙 E) (Category.id_comp p) = 𝟙 (homotopyPresheaf p) := by
  ext ⟨x⟩
  cases x with
  | mk x =>
    rw [homotopyPresheafMap_app_mk, fiberMapClass, fiber.map_id]
    exact SpacesΔ.homotopyClass_id _

lemma homotopyPresheafMap_comp {G : SSet.{u}} {r : G ⟶ S} [RightFibration r]
    (g : E ⟶ F) (hg : g ≫ q = p) (h : F ⟶ G) (hh : h ≫ r = q) :
    homotopyPresheafMap (g ≫ h) (by rw [Category.assoc, hh, hg]) =
      homotopyPresheafMap g hg ≫ homotopyPresheafMap h hh := by
  ext ⟨x⟩
  cases x with
  | mk x =>
    rw [NatTrans.comp_app, homotopyPresheafMap_app_mk, homotopyPresheafMap_app_mk,
      homotopyPresheafMap_app_mk, fiberMapClass, fiberMapClass, fiberMapClass,
      fiber.map_comp g hg h hh]
    exact SpacesΔ.homotopyClass_comp (A := fiberSpace p x) (B := fiberSpace q x)
      (C := fiberSpace r x) (fiber.map g hg x) (fiber.map h hh x)

end RightFibration

end SSet
