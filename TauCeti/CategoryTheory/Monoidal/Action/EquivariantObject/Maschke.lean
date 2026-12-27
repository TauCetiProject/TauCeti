/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Algebra.Module.NatInt

/-!
# Maschke's theorem for equivariant objects

Let a monoid `G` act on a category `C`. For equivariant objects `X` and `Y`, conjugation defines
an action of `G` on `X.obj ⟶ Y.obj` whose fixed points are exactly the equivariant morphisms.

For averaging and its consequences, assume that `G` is a finite group acting by additive functors
on a preadditive category `C` that is linear over a semiring `k`. Assume that the order of `G`
is invertible in `k`. Averaging then turns a morphism in `C` into an equivariant morphism and
commutes with composition by equivariant morphisms.

## Main definitions

* `TauCeti.EquivariantObject.conjHom`: the conjugate of a morphism of the underlying objects by an
  element of `G`.
* `TauCeti.EquivariantObject.average`: the average of a morphism of the underlying objects, as a
  morphism of equivariant objects.

## Main results

* `TauCeti.EquivariantObject.average_eq_self`: the average of an equivariant morphism is itself.
* `TauCeti.EquivariantObject.exists_lift` and `TauCeti.EquivariantObject.exists_extension`: a lift
  or an extension in `C` gives an equivariant one.
* `TauCeti.EquivariantObject.isSplitEpi_iff` and `TauCeti.EquivariantObject.isSplitMono_iff`: an
  equivariant morphism splits if and only if its underlying morphism splits.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7 and §4.15.
-/

public section

namespace TauCeti.EquivariantObject

open CategoryTheory MonoidalCategory MonoidalLeftAction

section Conjugation

variable {G C : Type*} [Monoid G] [Category* C] [MonoidalLeftAction (Discrete G) C]
  {X Y Z : EquivariantObject G C}

/-- The conjugate of a morphism `f : X.obj ⟶ Y.obj` by `g : G`: the twist of `f` by `g`,
transported along the equivariant structures of `X` and `Y`. -/
def conjHom (g : G) (f : X.obj ⟶ Y.obj) : X.obj ⟶ Y.obj :=
  (X.iso (Discrete.mk g)).inv ≫ (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (Discrete.mk g)).hom

/-- The conjugate of `f` by `g` is `f` twisted by `g` between the equivariant structures. -/
lemma conjHom_def (g : G) (f : X.obj ⟶ Y.obj) :
    conjHom g f =
      (X.iso (.mk g)).inv ≫ (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (.mk g)).hom :=
  (rfl)

/-- A morphism is fixed by `g` precisely when it intertwines the two structure maps at `g`. -/
lemma conjHom_eq_iff (g : G) (f : X.obj ⟶ Y.obj) :
    conjHom g f = f ↔
      (Discrete.mk g) ⊴ₗ f ≫ (Y.iso (.mk g)).hom = (X.iso (.mk g)).hom ≫ f := by
  rw [conjHom_def, Iso.inv_comp_eq]

/-- Conjugation by the unit fixes every morphism. -/
@[simp]
lemma conjHom_one (f : X.obj ⟶ Y.obj) : conjHom (1 : G) f = f := by
  rw [conjHom_eq_iff]
  -- `rw` cannot match the tensor unit until we unfold it to `.mk 1` in the discrete category.
  change (𝟙_ (Discrete G)) ⊴ₗ f ≫ (Y.iso (𝟙_ _)).hom = (X.iso (𝟙_ _)).hom ≫ f
  rw [iso_unit, iso_unit, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- Conjugation does not change equivariant morphisms. -/
@[simp]
lemma conjHom_hom (g : G) (f : X ⟶ Y) : conjHom g f.hom = f.hom :=
  (conjHom_eq_iff g f.hom).2 (f.comm _)

/-- The fixed points of conjugation are exactly the equivariant morphisms. -/
lemma conjHom_eq_self_iff (f : X.obj ⟶ Y.obj) :
    (∀ g, conjHom g f = f) ↔ ∃ φ : X ⟶ Y, φ.hom = f := by
  constructor
  · intro h
    exact ⟨{ hom := f, comm := fun ⟨g⟩ ↦ (conjHom_eq_iff g f).1 (h g) }, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact fun g ↦ conjHom_hom g φ

/-- Conjugation preserves composition. -/
lemma conjHom_comp (g : G) (f : X.obj ⟶ Y.obj) (h : Y.obj ⟶ Z.obj) :
    conjHom g (f ≫ h) = conjHom g f ≫ conjHom g h := by
  simp [conjHom_def]

/-- Conjugation commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_comp_hom (g : G) (f : X.obj ⟶ Y.obj) (h : Y ⟶ Z) :
    conjHom g (f ≫ h.hom) = conjHom g f ≫ h.hom := by
  rw [conjHom_comp, conjHom_hom]

/-- Conjugation commutes with precomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_hom_comp (g : G) (h : X ⟶ Y) (f : Y.obj ⟶ Z.obj) :
    conjHom g (h.hom ≫ f) = h.hom ≫ conjHom g f := by
  rw [conjHom_comp, conjHom_hom]

/-- Conjugation by a product is successive conjugation. -/
lemma conjHom_mul (c g : G) (f : X.obj ⟶ Y.obj) :
    conjHom (c * g) f = conjHom c (conjHom g f) := by
  -- In both formulas, `.mk (c * g)` is `.mk c ⊗ .mk g` by definition.
  have iso_mk_mul (A : EquivariantObject G C) :
      (A.iso (.mk (c * g))).hom = (αₗ (Discrete.mk c) (Discrete.mk g) A.obj).hom ≫
        (Discrete.mk c) ⊴ₗ (A.iso (.mk g)).hom ≫ (A.iso (.mk c)).hom :=
    A.iso_tensor _ _
  have hf : (Discrete.mk (c * g)) ⊴ₗ f = (αₗ (Discrete.mk c) (Discrete.mk g) X.obj).hom ≫
      (Discrete.mk c) ⊴ₗ (Discrete.mk g) ⊴ₗ f ≫ (αₗ (Discrete.mk c) (Discrete.mk g) Y.obj).inv :=
    tensor_actionHomRight _ _ _
  rw [conjHom_def, Iso.inv_comp_eq, iso_mk_mul X, iso_mk_mul Y, hf]
  simp [conjHom_def]

/-- Twisting the conjugate of `f` by `g` with `c` gives the conjugate of `f` by `c * g`. -/
@[reassoc]
lemma actionHomRight_conjHom (c g : G) (f : X.obj ⟶ Y.obj) :
    (Discrete.mk c) ⊴ₗ conjHom g f ≫ (Y.iso (Discrete.mk c)).hom =
      (X.iso (Discrete.mk c)).hom ≫ conjHom (c * g) f := by
  rw [conjHom_mul, ← Iso.inv_comp_eq, ← conjHom_def]

end Conjugation

variable {G C : Type*} [Group G] [Category* C] [MonoidalLeftAction (Discrete G) C]
  {X Y Z : EquivariantObject G C}
variable [Preadditive C] [∀ c : Discrete G, (actionLeft C c).Additive]
  (k : Type*) [Semiring k] [Linear k C]

section Average

variable [Fintype G] [Invertible (Fintype.card G : k)]

/-- The average over `G` of the conjugates of a morphism of the underlying objects of two
equivariant objects, as a morphism of equivariant objects. -/
noncomputable def average (f : X.obj ⟶ Y.obj) : X ⟶ Y where
  hom := ⅟(Fintype.card G : k) • ∑ g : G, conjHom g f
  comm c := by
    obtain ⟨c⟩ := c
    set s := ∑ g : G, conjHom g f with hs
    -- The map of `actionLeft C (Discrete.mk c)` is definitionally `(Discrete.mk c) ⊴ₗ ·`.
    have hmap : (Discrete.mk c) ⊴ₗ s = ∑ g : G, (Discrete.mk c) ⊴ₗ conjHom g f :=
      (actionLeft C (Discrete.mk c)).map_sum (fun g ↦ conjHom g f) Finset.univ
    have hsum : (Discrete.mk c) ⊴ₗ s ≫ (Y.iso (.mk c)).hom = (X.iso (.mk c)).hom ≫ s := by
      rw [hmap]
      simp only [hs, Preadditive.sum_comp, actionHomRight_conjHom, ← Preadditive.comp_sum]
      exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft c) fun g ↦ conjHom g f)
    have hsmul : (Discrete.mk c) ⊴ₗ (⅟(Fintype.card G : k) • s) =
        ⅟(Fintype.card G : k) • (Discrete.mk c) ⊴ₗ s := by
      rw [← Ring.inverse_invertible]
      exact map_ringInverse_natCast_smul (R := k) (actionLeft C (Discrete.mk c)).mapAddHom
        (Fintype.card G) s
    rw [hsmul, Linear.smul_comp, hsum, Linear.comp_smul]

/-- The underlying morphism of the average is the sum of the conjugates divided by the order of
`G`. -/
@[simp]
lemma average_hom (f : X.obj ⟶ Y.obj) :
    (average k f).hom = ⅟(Fintype.card G : k) • ∑ g : G, conjHom g f :=
  (rfl)

/-- The average of an equivariant morphism is the morphism itself. -/
@[simp]
lemma average_eq_self (f : X ⟶ Y) : average k f.hom = f := by
  ext
  simp only [average_hom, conjHom_hom, Fintype.invOf_card_smul_sum_const]

/-- Averaging commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma average_comp_hom (f : X.obj ⟶ Y.obj) (h : Y ⟶ Z) :
    average k (f ≫ h.hom) = average k f ≫ h := by
  ext
  simp [Preadditive.sum_comp]

/-- Averaging commutes with precomposition by an equivariant morphism. -/
@[simp]
lemma average_hom_comp (h : X ⟶ Y) (f : Y.obj ⟶ Z.obj) :
    average k (h.hom ≫ f) = h ≫ average k f := by
  ext
  simp [Preadditive.comp_sum]

end Average

variable {k} [Finite G] (hG : IsUnit (Nat.card G : k))

include hG

/-- A lift of the underlying morphism of `f` along that of `p` gives an equivariant lift of `f`
along `p`. -/
lemma exists_lift (p : Y ⟶ Z) (f : X ⟶ Z) (l : X.obj ⟶ Y.obj) (h : l ≫ p.hom = f.hom) :
    ∃ l' : X ⟶ Y, l' ≫ p = f := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let := hG.invertible
  exact ⟨average k l, by rw [← average_comp_hom, h, average_eq_self]⟩

/-- An extension of the underlying morphism of `f` along that of `i` gives an equivariant extension
of `f` along `i`. -/
lemma exists_extension (i : X ⟶ Y) (f : X ⟶ Z) (e : Y.obj ⟶ Z.obj) (h : i.hom ≫ e = f.hom) :
    ∃ e' : Y ⟶ Z, i ≫ e' = f := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let := hG.invertible
  exact ⟨average k e, by rw [← average_hom_comp, h, average_eq_self]⟩

/-- **Maschke's theorem** for equivariant objects: an equivariant morphism is a split epimorphism if
and only if its underlying morphism is one. -/
lemma isSplitEpi_iff (p : X ⟶ Y) : IsSplitEpi p ↔ IsSplitEpi p.hom := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  -- Both the endpoints and the map reduce by definition (forget_obj and forget_map).
  · exact inferInstanceAs (IsSplitEpi ((forget G C).map p))
  obtain ⟨s, hs⟩ := exists_lift hG p (𝟙 Y) (section_ p.hom) (IsSplitEpi.id p.hom)
  exact IsSplitEpi.mk' ⟨s, hs⟩

/-- **Maschke's theorem** for equivariant objects: an equivariant morphism is a split monomorphism
if and only if its underlying morphism is one. -/
lemma isSplitMono_iff (i : X ⟶ Y) : IsSplitMono i ↔ IsSplitMono i.hom := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  -- Both the endpoints and the map reduce by definition (forget_obj and forget_map).
  · exact inferInstanceAs (IsSplitMono ((forget G C).map i))
  obtain ⟨r, hr⟩ := exists_extension hG i (𝟙 X) (retraction i.hom) (IsSplitMono.id i.hom)
  exact IsSplitMono.mk' ⟨r, hr⟩

end TauCeti.EquivariantObject
