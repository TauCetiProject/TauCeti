/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic

/-!
# Maschke's theorem for equivariant objects

Let a finite group `G` act on a preadditive category `C` by additive functors, and let `X` and `Y`
be equivariant objects. The group `G` acts on the morphisms `X.obj ⟶ Y.obj` by conjugation with the
equivariant structures, and the morphisms fixed by this action are the equivariant ones. If `C` is
`k`-linear and the order of `G` is invertible in `k`, then averaging over `G` turns any morphism of
the underlying objects into an equivariant one. It does not change equivariant morphisms and it
commutes with composition by them. Hence lifting and extension problems for equivariant morphisms
can be solved in `C`.

## Main definitions

* `TauCeti.EquivariantObject.conjHom`: the conjugate of a morphism of the underlying objects by an
  element of `G`.
* `TauCeti.EquivariantObject.average`: the average of a morphism of the underlying objects, as a
  morphism of equivariant objects.

## Main results

* `TauCeti.EquivariantObject.average_hom`: the average of an equivariant morphism is itself.
* `TauCeti.EquivariantObject.exists_comp_eq` and `TauCeti.EquivariantObject.exists_eq_comp`: a lift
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

variable {G C : Type*} [Group G] [Category* C] [MonoidalLeftAction (Discrete G) C]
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

/-- Conjugation does not change equivariant morphisms. -/
@[simp]
lemma conjHom_hom (g : G) (f : X ⟶ Y) : conjHom g f.hom = f.hom := by
  simp [conjHom]

/-- Conjugation commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_comp_hom (g : G) (f : X.obj ⟶ Y.obj) (h : Y ⟶ Z) :
    conjHom g (f ≫ h.hom) = conjHom g f ≫ h.hom := by
  simp [conjHom]

/-- Conjugation commutes with precomposition by an equivariant morphism. -/
@[simp]
lemma conjHom_hom_comp (g : G) (h : X ⟶ Y) (f : Y.obj ⟶ Z.obj) :
    conjHom g (h.hom ≫ f) = h.hom ≫ conjHom g f := by
  have := (Iso.inv_comp_eq (X.iso (.mk g))).2
    (h.comm_assoc (.mk g) ((Y.iso (.mk g)).inv ≫ (Discrete.mk g) ⊴ₗ f ≫ (Z.iso (.mk g)).hom))
  simpa [conjHom] using this

/-- Twisting the conjugate of `f` by `g` with `c` gives the conjugate of `f` by `c * g`. -/
lemma actionHomRight_conjHom (c g : G) (f : X.obj ⟶ Y.obj) :
    (Discrete.mk c) ⊴ₗ conjHom g f ≫ (Y.iso (Discrete.mk c)).hom =
      (X.iso (Discrete.mk c)).hom ≫ conjHom (c * g) f := by
  have hX : (X.iso (Discrete.mk (c * g))).hom = (αₗ (Discrete.mk c) (Discrete.mk g) X.obj).hom ≫
      (Discrete.mk c) ⊴ₗ (X.iso (Discrete.mk g)).hom ≫ (X.iso (Discrete.mk c)).hom :=
    X.iso_tensor _ _
  have hY : (Y.iso (Discrete.mk (c * g))).hom = (αₗ (Discrete.mk c) (Discrete.mk g) Y.obj).hom ≫
      (Discrete.mk c) ⊴ₗ (Y.iso (Discrete.mk g)).hom ≫ (Y.iso (Discrete.mk c)).hom :=
    Y.iso_tensor _ _
  have hf : (Discrete.mk (c * g)) ⊴ₗ f = (αₗ (Discrete.mk c) (Discrete.mk g) X.obj).hom ≫
      (Discrete.mk c) ⊴ₗ (Discrete.mk g) ⊴ₗ f ≫ (αₗ (Discrete.mk c) (Discrete.mk g) Y.obj).inv :=
    tensor_actionHomRight _ _ _
  rw [← Iso.inv_comp_eq]
  simp only [conjHom]
  rw [Iso.eq_inv_comp, hX, hY, hf]
  simp

variable [Preadditive C] [∀ c : Discrete G, (actionLeft C c).Additive]
  (k : Type*) [Semiring k] [Linear k C] [Fintype G] [Invertible (Fintype.card G : k)]

/-- The average over `G` of the conjugates of a morphism of the underlying objects of two
equivariant objects, as a morphism of equivariant objects. -/
noncomputable def average (f : X.obj ⟶ Y.obj) : X ⟶ Y where
  hom := ⅟(Fintype.card G : k) • ∑ g : G, conjHom g f
  comm c := by
    obtain ⟨c⟩ := c
    have hadd : ∀ a b : X.obj ⟶ Y.obj,
        (Discrete.mk c) ⊴ₗ (a + b) = (Discrete.mk c) ⊴ₗ a + (Discrete.mk c) ⊴ₗ b :=
      fun a b ↦ (actionLeft C (Discrete.mk c)).map_add
    let F := AddMonoidHom.mk' (fun a : X.obj ⟶ Y.obj ↦ (Discrete.mk c) ⊴ₗ a) hadd
    set s := ∑ g : G, conjHom g f with hs
    have hsum : F s ≫ (Y.iso (Discrete.mk c)).hom = (X.iso (Discrete.mk c)).hom ≫ s := by
      simp only [hs, map_sum, Preadditive.sum_comp, F, AddMonoidHom.mk'_apply,
        actionHomRight_conjHom, ← Preadditive.comp_sum]
      exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft c) fun g ↦ conjHom g f)
    -- An additive functor commutes with division by the order of `G`.
    have hsmul : F (⅟(Fintype.card G : k) • s) = ⅟(Fintype.card G : k) • F s := by
      have h : Fintype.card G • F (⅟(Fintype.card G : k) • s) = F s := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_invOf_self, one_smul]
      rw [← h, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
    -- `change` states the goal with the additive map `F`, which `rw` cannot introduce by itself.
    change F _ ≫ _ = _
    rw [hsmul, Linear.smul_comp, hsum, Linear.comp_smul]

/-- The underlying morphism of the average is the sum of the conjugates divided by the order of
`G`. -/
@[simp]
lemma hom_average (f : X.obj ⟶ Y.obj) :
    (average k f).hom = ⅟(Fintype.card G : k) • ∑ g : G, conjHom g f :=
  (rfl)

/-- The average of an equivariant morphism is the morphism itself. -/
@[simp]
lemma average_hom (f : X ⟶ Y) : average k f.hom = f := by
  ext
  simp [← Nat.cast_smul_eq_nsmul k, smul_smul]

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

include k

/-- A lift of the underlying morphism of `f` along that of `p` gives an equivariant lift of `f`
along `p`. -/
lemma exists_comp_eq (p : Y ⟶ Z) (f : X ⟶ Z) (l : X.obj ⟶ Y.obj) (h : l ≫ p.hom = f.hom) :
    ∃ l' : X ⟶ Y, l' ≫ p = f :=
  ⟨average k l, by rw [← average_comp_hom, h, average_hom]⟩

/-- An extension of the underlying morphism of `f` along that of `i` gives an equivariant extension
of `f` along `i`. -/
lemma exists_eq_comp (i : X ⟶ Y) (f : X ⟶ Z) (e : Y.obj ⟶ Z.obj) (h : i.hom ≫ e = f.hom) :
    ∃ e' : Y ⟶ Z, i ≫ e' = f :=
  ⟨average k e, by rw [← average_hom_comp, h, average_hom]⟩

/-- **Maschke's theorem** for equivariant objects: an equivariant morphism is a split epimorphism if
and only if its underlying morphism is one. -/
lemma isSplitEpi_iff (p : X ⟶ Y) : IsSplitEpi p ↔ IsSplitEpi p.hom := by
  refine ⟨fun _ ↦ inferInstanceAs (IsSplitEpi ((forget G C).map p)), fun _ ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_comp_eq k p (𝟙 Y) (section_ p.hom) (IsSplitEpi.id p.hom)
  exact IsSplitEpi.mk' ⟨s, hs⟩

/-- **Maschke's theorem** for equivariant objects: an equivariant morphism is a split monomorphism
if and only if its underlying morphism is one. -/
lemma isSplitMono_iff (i : X ⟶ Y) : IsSplitMono i ↔ IsSplitMono i.hom := by
  refine ⟨fun _ ↦ inferInstanceAs (IsSplitMono ((forget G C).map i)), fun _ ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_eq_comp k i (𝟙 X) (retraction i.hom) (IsSplitMono.id i.hom)
  exact IsSplitMono.mk' ⟨r, hr⟩

end TauCeti.EquivariantObject
