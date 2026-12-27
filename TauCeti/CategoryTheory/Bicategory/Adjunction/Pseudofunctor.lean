/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pseudofunctors and composition of specified adjunctions

A pseudofunctor preserves identity and composite adjunctions after inserting its identity
and composition comparisons, and transports adjoint equivalences `a ≌ b` to `F.obj a ≌ F.obj b`
via `CategoryTheory.Pseudofunctor.mapEquivalence`. The equations here compare the specified units
and counits, rather than only the left and right adjoints. They apply in particular to the
singleton inclusion of a represented path bicategory. The file also records functoriality of
`mapAdjunction` along identity and composite pseudofunctors (`id_mapAdjunction`,
`comp_mapAdjunction`), commuting-square adjunction naturality
(`mapAdjunction_mapAdjunction_heq_of_comp_eq`), heterogeneous congruence
(`mapAdjunction_congr_heq`), and the corresponding `StrictlyUnitaryPseudofunctor`
(`mapAdjunction_id_heq`) and `StrictPseudofunctor` (`id_mapAdjunction`, `comp_mapAdjunction`,
`mapAdjunction_congr_heq`, `mapAdjunction_unit_heq`, `mapAdjunction_counit_heq`,
`mapAdjunction_comp_heq`) versions. Pseudofunctors and strict `2`-functors also preserve
horizontal and vertical pasting of left-adjoint squares
(`Pseudofunctor.map₂_leftAdjointSquare_hcomp`, `Pseudofunctor.map₂_leftAdjointSquare_vcomp`,
`StrictPseudofunctor.map₂_leftAdjointSquare_hcomp_heq`,
`StrictPseudofunctor.map₂_leftAdjointSquare_vcomp_heq`).

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7 and comparisons 2.9–2.10.

The adjunction action is Mathlib's `CategoryTheory.Pseudofunctor.mapAdjunction`.
The comparisons are packaged as isomorphisms in Joël Riou's Mathlib bicategory `Bicategory.Adj`:
the two comparison maps on adjoints are conjugate, with the right-adjoint map reversed.
-/

public section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

section

variable (Φ : B ⥤ᵖ C) {a b c d : B}

/-- Transport a mate-shaped pasting of a unit, a square and a counit through a pseudofunctor. -/
theorem map₂_mate_pasting {f : a ⟶ b} {f' : b ⟶ a} {g : a ⟶ c} {g' : b ⟶ d} {h : c ⟶ d}
    {h' : d ⟶ c} (η : 𝟙 c ⟶ h ≫ h') (τ : g ≫ h ⟶ f ≫ g') (ε : f' ≫ f ⟶ 𝟙 b) :
    Φ.map f' ◁ ((ρ_ _).inv ≫ Φ.map g ◁ ((Φ.mapId _).inv ≫ Φ.map₂ η ≫ (Φ.mapComp _ _).hom) ≫
      (α_ _ _ _).inv ≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ τ ≫ (Φ.mapComp _ _).hom) ▷ Φ.map h' ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          ((Φ.mapComp _ _).inv ≫ Φ.map₂ ε ≫ (Φ.mapId _).hom) ▷ (Φ.map g' ≫ Φ.map h') ≫
            (λ_ _).hom =
      (Φ.mapComp _ _).inv ≫ Φ.map₂ (f' ◁ ((ρ_ _).inv ≫ g ◁ η ≫ (α_ _ _ _).inv ≫ τ ▷ h' ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ ε ▷ (g' ≫ h') ≫ (λ_ _).hom) ≫
          (Φ.mapComp _ _).hom := by
  have h₁ : (Φ.mapComp f' g).inv ≫ (ρ_ _).inv ≫ Φ.map (f' ≫ g) ◁ (Φ.mapId c).inv ≫
      (Φ.mapComp f' g).hom ▷ Φ.map (𝟙 c) = (ρ_ _).inv ≫ (Φ.map f' ≫ Φ.map g) ◁ (Φ.mapId c).inv := by
    rw [whisker_exchange]
    simp
  have h₂ : Φ.map (𝟙 b) ◁ (Φ.mapComp g' h').inv ≫ (Φ.mapId b).hom ▷ Φ.map (g' ≫ h') ≫
      (λ_ _).hom ≫ (Φ.mapComp g' h').hom =
        (Φ.mapId b).hom ▷ (Φ.map g' ≫ Φ.map h') ≫ (λ_ _).hom := by
    rw [whisker_exchange_assoc]
    simp
  simp [Φ.map₂_iso_inv, h₂, reassoc_of% h₁]

end

/-- Pseudofunctors preserve conjugate pairs for the full mapped adjunctions. -/
@[simp]
theorem conjugateEquiv_map₂ {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    conjugateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) (F.map₂ α) =
      F.map₂ (conjugateEquiv adj₁ adj₂ α) := by
  apply (Adjunction.conjugateEquiv_eq_iff _ _ _ _).2
  have h := congrArg F.map₂
    ((Adjunction.conjugateEquiv_eq_iff adj₁ adj₂ α
      (conjugateEquiv adj₁ adj₂ α)).1 rfl)
  simpa [mapAdjunction_unit, Category.assoc] using
    congrArg (fun θ ↦ (F.mapId a).inv ≫ θ ≫ (F.mapComp l₁ r₂).hom) h

/-- The mapped identity unit agrees with the identity unit after changing both adjoints
by the identity comparison. -/
theorem mapAdjunction_id_unit (a : B) :
    (F.mapAdjunction (Adjunction.id a)).unit ≫
        (F.mapId a).hom ▷ F.map (𝟙 a) ≫ 𝟙 (F.obj a) ◁ (F.mapId a).hom =
      (Adjunction.id (F.obj a)).unit := by
  simp only [Adjunction.id, mapAdjunction_unit, F.map₂_iso_inv, map₂_right_unitor,
    IsIso.inv_comp, IsIso.Iso.inv_hom, inv_whiskerLeft, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, id_whiskerLeft, unitors_inv_equal]
  rw [whisker_exchange_assoc]
  simp

/-- The mapped identity counit agrees with the identity counit after changing both adjoints
by the identity comparison. -/
theorem mapAdjunction_id_counit (a : B) :
    (F.mapId a).inv ▷ 𝟙 (F.obj a) ≫ F.map (𝟙 a) ◁ (F.mapId a).inv ≫
        (F.mapAdjunction (Adjunction.id a)).counit =
      (Adjunction.id (F.obj a)).counit := by
  simp [Adjunction.id, Category.assoc]

/-- Mapping the identity adjunction is isomorphic to the identity specified adjunction.
The comparison on left adjoints is `mapId`; on right adjoints it is its inverse. -/
def mapAdjunctionIdIso (a : B) :
    @Iso ((Adj.mk (F.obj a) : Adj C) ⟶ Adj.mk (F.obj a)) inferInstance
      (Adj.Hom.mk (F.mapAdjunction (Adjunction.id a))) (𝟙 (Adj.mk (F.obj a))) :=
  Adj.iso₂Mk (F.mapId a) (F.mapId a).symm (by
    apply (Adjunction.conjugateEquiv_eq_iff _ _ _ _).2
    rw [← cancel_mono (𝟙 (F.obj a) ◁ (F.mapId a).hom)]
    simpa [Category.assoc] using F.mapAdjunction_id_unit a)

@[simp]
theorem mapAdjunctionIdIso_hom_τl (a : B) :
    (F.mapAdjunctionIdIso a).hom.τl = (F.mapId a).hom := (rfl)

@[simp]
theorem mapAdjunctionIdIso_hom_τr (a : B) :
    (F.mapAdjunctionIdIso a).hom.τr = (F.mapId a).inv := (rfl)

@[simp]
theorem mapAdjunctionIdIso_inv_τl (a : B) :
    (F.mapAdjunctionIdIso a).inv.τl = (F.mapId a).inv := (rfl)

@[simp]
theorem mapAdjunctionIdIso_inv_τr (a : B) :
    (F.mapAdjunctionIdIso a).inv.τr = (F.mapId a).hom := (rfl)

variable {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- Mapping a composite unit and changing its two adjoints by the composition comparisons
gives the unit of the composite of the mapped adjunctions. -/
theorem mapAdjunction_comp_unit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapAdjunction (adj₁.comp adj₂)).unit ≫
        (F.mapComp f₁ f₂).hom ▷ F.map (g₂ ≫ g₁) ≫
          (F.map f₁ ≫ F.map f₂) ◁ (F.mapComp g₂ g₁).hom =
      ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)).unit := by
  -- Expand composite units; pseudofunctor naturality and coherence cancel the internal
  -- comparison pairs, leaving precisely the two comparisons on the external adjoints.
  simp [Adjunction.compUnit, bicategoricalComp, Category.assoc, F.map₂_iso_inv]

/-- The counit of the composite of mapped adjunctions is obtained by changing both
adjoints of the mapped composite counit by the inverse composition comparisons. -/
theorem mapAdjunction_comp_counit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapComp g₂ g₁).inv ▷ (F.map f₁ ≫ F.map f₂) ≫
        F.map (g₂ ≫ g₁) ◁ (F.mapComp f₁ f₂).inv ≫
          (F.mapAdjunction (adj₁.comp adj₂)).counit =
      ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)).counit := by
  -- Use the explicit counit formula so normalization takes place in the target bicategory.
  simp only [whiskerRight_comp, mapAdjunction_counit, Adjunction.comp_counit,
    Adjunction.compCounit_eq, PrelaxFunctor.map₂_comp, F.map₂_iso_inv, map₂_associator,
    map₂_whisker_left, map₂_whisker_right, map₂_right_unitor, IsIso.inv_comp,
    IsIso.Iso.inv_inv, IsIso.Iso.inv_hom, inv_whiskerLeft, inv_whiskerRight,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  simp

/-- The two composition comparisons are conjugate for the specified composite adjunctions.
The comparison on right adjoints points opposite to the one on left adjoints. -/
theorem conjugateEquiv_mapComp (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    conjugateEquiv ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂))
        (F.mapAdjunction (adj₁.comp adj₂)) (F.mapComp f₁ f₂).hom =
      (F.mapComp g₂ g₁).inv := by
  apply (Adjunction.conjugateEquiv_eq_iff _ _ _ _).2
  rw [← cancel_mono ((F.map f₁ ≫ F.map f₂) ◁ (F.mapComp g₂ g₁).hom)]
  simpa [Category.assoc] using F.mapAdjunction_comp_unit adj₁ adj₂

/-- Mapping a specified composite adjunction is isomorphic to composing the mapped
adjunctions. Both components are the pseudofunctor's composition comparisons, with the
right-adjoint component reversed. -/
def mapAdjunctionCompIso (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    @Iso ((Adj.mk (F.obj a) : Adj C) ⟶ Adj.mk (F.obj c)) inferInstance
      (Adj.Hom.mk (F.mapAdjunction (adj₁.comp adj₂)))
      (Adj.Hom.mk (F.mapAdjunction adj₁) ≫ Adj.Hom.mk (F.mapAdjunction adj₂)) :=
  Adj.iso₂Mk (F.mapComp f₁ f₂) (F.mapComp g₂ g₁).symm
    (F.conjugateEquiv_mapComp adj₁ adj₂)

@[simp]
theorem mapAdjunctionCompIso_hom_τl (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapAdjunctionCompIso adj₁ adj₂).hom.τl = (F.mapComp f₁ f₂).hom := (rfl)

@[simp]
theorem mapAdjunctionCompIso_hom_τr (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapAdjunctionCompIso adj₁ adj₂).hom.τr = (F.mapComp g₂ g₁).inv := (rfl)

@[simp]
theorem mapAdjunctionCompIso_inv_τl (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapAdjunctionCompIso adj₁ adj₂).inv.τl = (F.mapComp f₁ f₂).inv := (rfl)

@[simp]
theorem mapAdjunctionCompIso_inv_τr (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (F.mapAdjunctionCompIso adj₁ adj₂).inv.τr = (F.mapComp g₂ g₁).hom := (rfl)

/-- Mapping heterogeneously equal specified adjunctions across equal endpoints along a
pseudofunctor yields heterogeneously equal adjunctions. -/
theorem mapAdjunction_congr_heq {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (hl : l₁ = l₂) (hr : r₁ = r₂) {adj₁ : l₁ ⊣ r₁} {adj₂ : l₂ ⊣ r₂} (h : HEq adj₁ adj₂) :
    HEq (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) := by
  subst hl hr
  cases eq_of_heq h
  exact HEq.rfl

/-- Mapping a specified adjunction along the identity pseudofunctor does nothing. -/
@[simp]
theorem id_mapAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (Pseudofunctor.id B).mapAdjunction adj = adj := by
  ext
  · simp only [mapAdjunction_unit, id_mapId, id_mapComp, Iso.refl_hom, Iso.refl_inv]
    -- `(Pseudofunctor.id B)` is definitionally the identity on objects, 1-cells, and 2-cells.
    change 𝟙 (𝟙 a) ≫ adj.unit ≫ 𝟙 (f ≫ g) = adj.unit
    simp
  · simp only [mapAdjunction_counit, id_mapId, id_mapComp, Iso.refl_hom, Iso.refl_inv]
    -- `(Pseudofunctor.id B)` is definitionally the identity on objects, 1-cells, and 2-cells.
    change 𝟙 (g ≫ f) ≫ adj.counit ≫ 𝟙 (𝟙 b) = adj.counit
    simp

/-- Mapping a specified adjunction along a composite of pseudofunctors agrees with
applying the two mapped-adjunction operations successively. -/
@[simp]
theorem comp_mapAdjunction {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (F.comp G).mapAdjunction adj = G.mapAdjunction (F.mapAdjunction adj) := by
  ext
  · simp only [mapAdjunction_unit, comp_mapId, comp_mapComp, G.map₂_comp, G.map₂_iso_inv,
      Category.assoc]
    -- `(F.comp G)` acts definitionally by applying `F` then `G` on objects, 1-cells, and 2-cells.
    change (G.map₂Iso (F.mapId a) ≪≫ G.mapId (F.obj a)).inv ≫ G.map₂ (F.map₂ adj.unit) ≫
      (G.map₂Iso (F.mapComp f g) ≪≫ G.mapComp (F.map f) (F.map g)).hom = _
    simp [G.map₂_iso_inv, Category.assoc]
  · simp only [mapAdjunction_counit, comp_mapId, comp_mapComp, G.map₂_comp, G.map₂_iso_inv,
      Category.assoc]
    -- `(F.comp G)` acts definitionally by applying `F` then `G` on objects, 1-cells, and 2-cells.
    change (G.map₂Iso (F.mapComp g f) ≪≫ G.mapComp (F.map g) (F.map f)).inv ≫
      G.map₂ (F.map₂ adj.counit) ≫
      (G.map₂Iso (F.mapId b) ≪≫ G.mapId (F.obj b)).hom = _
    simp [G.map₂_iso_inv, Category.assoc]

/-- A pseudofunctor carries an adjoint equivalence `a ≌ b` to an adjoint equivalence
`F.obj a ≌ F.obj b`. -/
-- The body is exposed so that the types of `mapEquivalence_unit` and `mapEquivalence_counit`,
-- which mention the `1`-morphisms of `F.mapEquivalence e`, can be computed.
@[expose] def mapEquivalence {a b : B} (e : a ≌ b) : F.obj a ≌ F.obj b where
  hom := F.map e.hom
  inv := F.map e.inv
  unit := (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv
  counit := (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b
  left_triangle := by
    apply Iso.ext
    simpa [leftZigzagIso, bicategoricalIsoComp, leftZigzag, bicategoricalComp] using
      (F.mapAdjunction e.adj).left_triangle

@[simp]
theorem mapEquivalence_hom {a b : B} (e : a ≌ b) : (F.mapEquivalence e).hom = F.map e.hom :=
  (rfl)

@[simp]
theorem mapEquivalence_inv {a b : B} (e : a ≌ b) : (F.mapEquivalence e).inv = F.map e.inv :=
  (rfl)

@[simp]
theorem mapEquivalence_unit {a b : B} (e : a ≌ b) :
    (F.mapEquivalence e).unit = (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv :=
  (rfl)

@[simp]
theorem mapEquivalence_counit {a b : B} (e : a ≌ b) :
    (F.mapEquivalence e).counit =
      (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b :=
  (rfl)

@[simp]
theorem mapEquivalence_adj {a b : B} (e : a ≌ b) :
    (F.mapEquivalence e).adj = F.mapAdjunction e.adj := by
  ext <;> rfl

/-- Mapping heterogeneously equal adjoint equivalences across equal endpoints along a
pseudofunctor yields heterogeneously equal adjoint equivalences. -/
theorem mapEquivalence_congr_heq {a₁ a₂ b₁ b₂ : B} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {e₁ : a₁ ≌ b₁} {e₂ : a₂ ≌ b₂} (h : HEq e₁ e₂) :
    HEq (F.mapEquivalence e₁) (F.mapEquivalence e₂) := by
  subst ha hb
  cases eq_of_heq h
  exact HEq.rfl

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictlyUnitaryPseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Mapping the identity adjunction along a strictly unitary pseudofunctor agrees
heterogeneously with the identity adjunction on the image object. -/
theorem mapAdjunction_id_heq (F : StrictlyUnitaryPseudofunctor B C) (a : B) :
    HEq (F.mapAdjunction (Adjunction.id a)) (Adjunction.id (F.obj a)) := by
  have hu := F.toPseudofunctor.mapAdjunction_id_unit a
  simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso] at hu
  exact Adjunction.heq_of_eqToIso (F.map_id a) (F.map_id a) hu

end CategoryTheory.StrictlyUnitaryPseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory

/-- In a strictly commuting square of pseudofunctors `F₁.comp H = G.comp F₂`, mapping a
specified adjunction along `F₁` then `H` is heterogeneously equal to mapping it along `G`
then `F₂`. -/
theorem mapAdjunction_mapAdjunction_heq_of_comp_eq
    {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {C₁ : Type u₂} [Bicategory.{w₂, v₂} C₁]
    {B₂ : Type u₃} [Bicategory.{w₃, v₃} B₂] {C₂ : Type u₄} [Bicategory.{w₄, v₄} C₂]
    {F₁ : B₁ ⥤ᵖ C₁} {F₂ : B₂ ⥤ᵖ C₂} {G : B₁ ⥤ᵖ B₂} {H : C₁ ⥤ᵖ C₂}
    (hsq : F₁.comp H = G.comp F₂)
    {a b : B₁} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (H.mapAdjunction (F₁.mapAdjunction adj))
      (F₂.mapAdjunction (G.mapAdjunction adj)) := by
  rw [← F₁.comp_mapAdjunction H adj, ← G.comp_mapAdjunction F₂ adj]
  exact congr_arg_heq (fun K : B₁ ⥤ᵖ C₂ ↦ K.mapAdjunction adj) hsq

section SquarePasting

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor preserves horizontal pasting of left-adjoint squares up to its composition
comparisons. -/
theorem map₂_leftAdjointSquare_hcomp (F : B ⥤ᵖ C)
    {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f}
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    F.map₂ (leftAdjointSquare.hcomp α β) =
      (F.mapComp g (l₂ ≫ l₄)).hom ≫ F.map g ◁ (F.mapComp l₂ l₄).hom ≫
        leftAdjointSquare.hcomp
          ((F.mapComp g l₂).inv ≫ F.map₂ α ≫ (F.mapComp l₁ h).hom)
          ((F.mapComp h l₄).inv ≫ F.map₂ β ≫ (F.mapComp l₃ k).hom) ≫
        (F.mapComp l₁ l₃).inv ▷ F.map k ≫ (F.mapComp (l₁ ≫ l₃) k).inv := by
  simp only [leftAdjointSquare.hcomp, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- A pseudofunctor preserves vertical pasting of left-adjoint squares up to its composition
comparisons. -/
theorem map₂_leftAdjointSquare_vcomp (F : B ⥤ᵖ C)
    {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f}
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    F.map₂ (leftAdjointSquare.vcomp α β) =
      (F.mapComp (g₁ ≫ g₂) l₃).hom ≫ (F.mapComp g₁ g₂).hom ▷ F.map l₃ ≫
        leftAdjointSquare.vcomp
          ((F.mapComp g₁ l₂).inv ≫ F.map₂ α ≫ (F.mapComp l₁ h₁).hom)
          ((F.mapComp g₂ l₃).inv ≫ F.map₂ β ≫ (F.mapComp l₂ h₂).hom) ≫
        F.map l₁ ◁ (F.mapComp h₁ h₂).inv ≫ (F.mapComp l₁ (h₁ ≫ h₂)).inv := by
  simp only [leftAdjointSquare.vcomp, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

end SquarePasting

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Mapping heterogeneously equal specified adjunctions across equal endpoints along a
strict 2-functor yields heterogeneously equal adjunctions. -/
theorem mapAdjunction_congr_heq (F : StrictPseudofunctor B C) {a b : B}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (hl : l₁ = l₂) (hr : r₁ = r₂)
    {adj₁ : l₁ ⊣ r₁} {adj₂ : l₂ ⊣ r₂} (h : HEq adj₁ adj₂) :
    HEq (F.mapAdjunction adj₁) (F.mapAdjunction adj₂) :=
  F.toPseudofunctor.mapAdjunction_congr_heq hl hr h

/-- Mapping a specified adjunction along the identity strict 2-functor does nothing. -/
@[simp]
theorem id_mapAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (StrictPseudofunctor.id B).mapAdjunction adj = adj :=
  Pseudofunctor.id_mapAdjunction adj

/-- Mapping a specified adjunction along a composite of strict 2-functors agrees with
applying the two mapped-adjunction operations successively. -/
@[simp]
theorem comp_mapAdjunction {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (F.comp G).mapAdjunction adj = G.mapAdjunction (F.mapAdjunction adj) :=
  F.toPseudofunctor.comp_mapAdjunction G.toPseudofunctor adj

/-- The unit of a strict-2-functor-mapped adjunction is heterogeneously equal to the
image of the unit under `map₂`. -/
theorem mapAdjunction_unit_heq (F : StrictPseudofunctor B C)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.mapAdjunction adj).unit (F.map₂ adj.unit) := by
  rw [StrictPseudofunctor.mapAdjunction_unit']
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The counit of a strict-2-functor-mapped adjunction is heterogeneously equal to the
image of the counit under `map₂`. -/
theorem mapAdjunction_counit_heq (F : StrictPseudofunctor B C)
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    HEq (F.mapAdjunction adj).counit (F.map₂ adj.counit) := by
  rw [StrictPseudofunctor.mapAdjunction_counit']
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Mapping a composite of specified adjunctions along a strict `2`-functor agrees
heterogeneously with composing the mapped adjunctions. -/
theorem mapAdjunction_comp_heq (F : StrictPseudofunctor B C)
    {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    HEq (F.mapAdjunction (adj₁.comp adj₂))
      ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂)) := by
  have hu := F.toPseudofunctor.mapAdjunction_comp_unit adj₁ adj₂
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso] at hu
  exact Adjunction.heq_of_eqToIso (F.map_comp f₁ f₂) (F.map_comp g₂ g₁) hu

/-- A strict `2`-functor preserves horizontal pasting of left-adjoint squares up to heterogeneous
equality. -/
theorem map₂_leftAdjointSquare_hcomp_heq (F : StrictPseudofunctor B C)
    {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ : a ⟶ b} {l₂ : d ⟶ e} {l₃ : b ⟶ c} {l₄ : e ⟶ f}
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k)
    {α' : F.map g ≫ F.map l₂ ⟶ F.map l₁ ≫ F.map h}
    {β' : F.map h ≫ F.map l₄ ⟶ F.map l₃ ≫ F.map k}
    (hα : HEq (F.map₂ α) α') (hβ : HEq (F.map₂ β) β') :
    HEq (F.map₂ (leftAdjointSquare.hcomp α β)) (leftAdjointSquare.hcomp α' β') := by
  have hsq := F.toPseudofunctor.map₂_leftAdjointSquare_hcomp α β
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc, eqToHom_trans] at hsq
  have hα' : eqToHom (F.map_comp g l₂).symm ≫ F.map₂ α ≫ eqToHom (F.map_comp l₁ h) = α' :=
    eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans hα))
  have hβ' : eqToHom (F.map_comp h l₄).symm ≫ F.map₂ β ≫ eqToHom (F.map_comp l₃ k) = β' :=
    eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans hβ))
  rw [hsq, hα', hβ']
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- A strict `2`-functor preserves vertical pasting of left-adjoint squares up to heterogeneous
equality. -/
theorem map₂_leftAdjointSquare_vcomp_heq (F : StrictPseudofunctor B C)
    {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
    {l₁ : a ⟶ b} {l₂ : c ⟶ d} {l₃ : e ⟶ f}
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂)
    {α' : F.map g₁ ≫ F.map l₂ ⟶ F.map l₁ ≫ F.map h₁}
    {β' : F.map g₂ ≫ F.map l₃ ⟶ F.map l₂ ≫ F.map h₂}
    (hα : HEq (F.map₂ α) α') (hβ : HEq (F.map₂ β) β') :
    HEq (F.map₂ (leftAdjointSquare.vcomp α β)) (leftAdjointSquare.vcomp α' β') := by
  have hsq := F.toPseudofunctor.map₂_leftAdjointSquare_vcomp α β
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc, eqToHom_trans] at hsq
  have hα' : eqToHom (F.map_comp g₁ l₂).symm ≫ F.map₂ α ≫ eqToHom (F.map_comp l₁ h₁) = α' :=
    eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans hα))
  have hβ' : eqToHom (F.map_comp g₂ l₃).symm ≫ F.map₂ β ≫ eqToHom (F.map_comp l₂ h₂) = β' :=
    eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans hβ))
  rw [hsq, hα', hβ']
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end CategoryTheory.StrictPseudofunctor
