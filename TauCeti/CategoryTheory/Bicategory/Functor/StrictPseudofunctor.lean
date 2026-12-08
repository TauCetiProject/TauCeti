/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Forgetful projections, extensionality, unitors and reflection of strictness for strict 2-functors

Forgetting strictness preserves the identity and composition, including their pseudofunctor
comparison maps. These projections let proofs use the corresponding pseudofunctor API
without unfolding the strictly unitary intermediate structure.

A strict pseudofunctor is determined by its actions on objects, arrows and 2-cells:
its comparison isomorphisms are forced by strictness. This lets strict inverse laws
be proved from the underlying maps, without comparing redundant coherence data.

The unitors and associator are preserved up to the equality transports supplied by strictness,
giving heterogeneous equalities with the target coherence 2-cells.

A strict 2-functor faithful on 2-cells reflects the required equalities of coherence
isomorphisms once the source arrow laws are known. Injectivity on arrows suffices
to reflect those laws from a strict target bicategory as well.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (B) in
/-- Forgetting strictness sends the identity strict 2-functor to the identity pseudofunctor. -/
@[simp]
theorem id_toPseudofunctor : (id B).toPseudofunctor = Pseudofunctor.id B := (rfl)

/-- Forgetting strictness preserves composition, including the comparison maps. -/
@[simp]
theorem comp_toPseudofunctor {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).toPseudofunctor = F.toPseudofunctor.comp G.toPseudofunctor := (rfl)

/-- Strict 2-functors with the same underlying prelax functor are equal. -/
@[ext]
theorem ext {F G : StrictPseudofunctor B C}
    (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  rcases F with ⟨⟨⟨F, Fi, Fc, _⟩, _, hFi⟩, _, hFc⟩
  rcases G with ⟨⟨⟨G, Gi, Gc, _⟩, _, hGi⟩, _, hGc⟩
  cases h
  have hi : Fi = Gi := by
    funext a
    exact (hFi a).trans (hGi a).symm
  have hc : @Fc = @Gc := by
    funext a b c f g
    exact (hFc f g).trans (hGc f g).symm
  cases hi
  cases hc
  rfl

/-- Pointwise extensionality for strict 2-functors. Heterogeneous equalities allow the
object and arrow maps to be compared without manually transporting 2-cells. -/
theorem hext {F G : StrictPseudofunctor B C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  apply ext
  rcases F with ⟨⟨⟨⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩, _, _, _⟩, _, _⟩, _, _⟩
  rcases G with ⟨⟨⟨⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩, _, _, _⟩, _, _⟩, _, _⟩
  obtain rfl : Fo = Go := funext h_obj
  have hm : @Fm = @Gm := by
    funext a b f
    exact eq_of_heq (h_map f)
  cases hm
  have h₂ : @F₂ = @G₂ := by
    funext a b f g α
    exact eq_of_heq (h_map₂ α)
  cases h₂
  rfl

open Bicategory

/-- A strict 2-functor preserves the inverse left unitor up to its strictness transports. -/
theorem map₂_leftUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv =
      (λ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (𝟙 a ≫ f) = 𝟙 (F.obj a) ≫ F.map f)) := by
  simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
    Pseudofunctor.toLax_mapComp, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_trans] using
    F.toPseudofunctor.toLax.map₂_leftUnitor f

/-- A strict 2-functor preserves the inverse right unitor up to its strictness transports. -/
theorem map₂_rightUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (f ≫ 𝟙 b) = F.map f ≫ 𝟙 (F.obj b))) := by
  simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
    Pseudofunctor.toLax_mapComp, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans] using
    F.toPseudofunctor.toLax.map₂_rightUnitor f

/-- A strict 2-functor sends the left unitor to the target left unitor up to heterogeneous
equality. -/
theorem map₂_leftUnitor_hom_heq (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    HEq (F.map₂ (λ_ f).hom) (λ_ (F.map f)).hom := by
  have h := F.toPseudofunctor.map₂_left_unitor f
  simp only [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight,
    eqToHom_trans_assoc] at h
  exact (heq_of_eq h).trans (eqToHom_comp_heq _ _)

/-- A strict 2-functor sends the right unitor to the target right unitor up to heterogeneous
equality. -/
theorem map₂_rightUnitor_hom_heq (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    HEq (F.map₂ (ρ_ f).hom) (ρ_ (F.map f)).hom := by
  have h := F.toPseudofunctor.map₂_right_unitor f
  simp only [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom,
    eqToHom_trans_assoc] at h
  exact (heq_of_eq h).trans (eqToHom_comp_heq _ _)

/-- A strict 2-functor sends the associator to the target associator up to heterogeneous
equality. -/
theorem map₂_associator_hom_heq (F : StrictPseudofunctor B C) {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (F.map₂ (α_ f g h).hom) (α_ (F.map f) (F.map g) (F.map h)).hom := by
  have ha := F.toPseudofunctor.map₂_associator f g h
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans] at ha
  exact (heq_of_eq ha).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- A locally faithful strict 2-functor into a strict bicategory reflects the
coherence equalities when composition of source arrows is strictly unital and associative. -/
theorem strict_of_faithful (F : StrictPseudofunctor B C)
    (hi : ∀ {a b : B} (f : a ⟶ b), 𝟙 a ≫ f = f)
    (hr : ∀ {a b : B} (f : a ⟶ b), f ≫ 𝟙 b = f)
    (ha : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
      (f ≫ g) ≫ h = f ≫ g ≫ h)
    [∀ a b, (F.mapFunctor a b).Faithful] [Bicategory.Strict C] : Bicategory.Strict B := by
  refine ⟨hi, hr, ha, ?_, ?_, ?_⟩
  · intro a b f
    apply Iso.ext
    apply (F.mapFunctor a b).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_left_unitor, F.mapComp_eq_eqToIso,
      F.mapId_eq_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
  · intro a b f
    apply Iso.ext
    apply (F.mapFunctor a b).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_right_unitor, F.mapComp_eq_eqToIso,
      F.mapId_eq_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
  · intro a b c d f g h
    apply Iso.ext
    apply (F.mapFunctor a d).map_injective
    simp [PrelaxFunctor.mapFunctor, F.map₂_associator, F.mapComp_eq_eqToIso,
      Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom]

/-- An arrow-injective, locally faithful strict 2-functor into a strict bicategory
reflects strictness, including the equality of all coherence maps with equality maps. -/
theorem strict_of_injective (F : StrictPseudofunctor B C)
    (hinj : ∀ a b, Function.Injective (F.map (X := a) (Y := b)))
    [∀ a b, (F.mapFunctor a b).Faithful] [Bicategory.Strict C] : Bicategory.Strict B := by
  have hi {a b : B} (f : a ⟶ b) : 𝟙 a ≫ f = f :=
    hinj a b (by rw [F.map_comp, F.map_id, Bicategory.Strict.id_comp])
  have hr {a b : B} (f : a ⟶ b) : f ≫ 𝟙 b = f :=
    hinj a b (by rw [F.map_comp, F.map_id, Bicategory.Strict.comp_id])
  have ha {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      (f ≫ g) ≫ h = f ≫ g ≫ h :=
    hinj a d (by simp only [F.map_comp, Bicategory.Strict.assoc])
  exact F.strict_of_faithful hi hr ha

/-- A strict 2-functor with a strict left inverse reflects strictness of its target.
The inverse identity is an equality of functors, including their object and arrow maps;
a bicategorical equivalence alone does not reflect strictness. -/
theorem strict_of_comp_eq_id (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B)
    (hFG : F.comp G = id B) [Bicategory.Strict C] : Bicategory.Strict B := by
  have hm {a b : B} (f : a ⟶ b) : HEq (G.map (F.map f)) f :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map f) hFG
  have h₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) : HEq (G.map₂ (F.map₂ α)) α :=
    congr_arg_heq (fun K : StrictPseudofunctor B B ↦ K.map₂ α) hFG
  let (a b : B) : (F.mapFunctor a b).Faithful :=
    { map_injective := fun {f g} α β h ↦ eq_of_heq
        ((h₂ α).symm.trans ((congr_arg_heq (fun σ ↦ G.map₂ σ) h).trans (h₂ β))) }
  apply F.strict_of_injective
  intro a b f g h
  exact eq_of_heq ((hm f).symm.trans ((heq_of_eq (congrArg G.map h)).trans (hm g)))

end CategoryTheory.StrictPseudofunctor
