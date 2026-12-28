/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
import TauCeti.CategoryTheory.Preadditive.Radical.Functor

/-!
# The radical of a quotient category

For an ideal `I` of a preadditive category `C` contained in the radical `J(C)`, the quotient
functor `C ⥤ C ⧸ I` reflects isomorphisms, and a morphism lies in the radical of `C ⧸ I` exactly
when it is the class of a radical morphism of `C`. In particular the quotient `C ⧸ J(C)` by the
radical itself has zero radical, and its endomorphism rings are the radical quotients
`End X ⧸ Ring.jacobson (End X)`. These are the categorical forms of the facts that units lift
modulo an ideal inside the Jacobson radical of a ring, and that the Jacobson radical of such a
quotient is the image of the Jacobson radical.

## Main results

* `TauCeti.MorphismIdeal.isIso_quotientFunctor_map_iff_of_le_jacobsonRadicalIdeal`: modulo an
  ideal inside the radical, a morphism is invertible exactly when its class is.
* `TauCeti.MorphismIdeal.reflectsIsomorphisms_quotientFunctor_of_le_jacobsonRadicalIdeal`:
  the quotient functor by an ideal inside the radical reflects isomorphisms.
* `TauCeti.MorphismIdeal.quotientFunctor_map_mem_jacobsonRadical_iff`: the radical of `C ⧸ I`
  consists of the classes of radical morphisms.
* `TauCeti.jacobsonRadicalIdeal_quotient_jacobsonRadicalIdeal`: `J(C ⧸ J(C)) = 0`.
* `TauCeti.homOrthogonal_quotientFunctor_obj_jacobsonRadicalIdeal`: objects with only radical
  morphisms between distinct members become orthogonal in `C ⧸ J(C)`.
* `TauCeti.quotientJacobsonEndRingEquiv`: the endomorphism ring of an object of `C ⧸ J(C)` is
  the radical quotient of its endomorphism ring in `C`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Proposition (4.6), the ring case
  `rad (R ⧸ 𝔄) = rad R ⧸ 𝔄` for an ideal `𝔄 ⊆ rad R`.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace MorphismIdeal

variable (I : MorphismIdeal C)

/-- **Isomorphisms lift modulo an ideal inside the radical**: if `I ≤ J(C)`, a morphism of `C`
is invertible exactly when its class in `C ⧸ I` is. -/
theorem isIso_quotientFunctor_map_iff_of_le_jacobsonRadicalIdeal
    (hI : I ≤ jacobsonRadicalIdeal C) {X Y : C} (f : X ⟶ Y) :
    IsIso (I.quotientFunctor.map f) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨g, hfg, hgf⟩ := (I.isIso_quotientFunctor_map_iff f).1 h
  -- A morphism `𝟙 + j` with `j` radical is invertible, so `f ≫ g` and `g ≫ f` are.
  have hunit {Z : C} {u : Z ⟶ Z} (hu : u - 𝟙 Z ∈ I.hom Z Z) : IsIso u := by
    have : u - 𝟙 Z ∈ jacobsonRadical Z Z := by
      simpa only [jacobsonRadicalIdeal_hom] using MorphismIdeal.le_def.1 hI _ hu
    simpa using mem_jacobsonRadical_iff_isIso_id_sub_comp_right.1 this (-𝟙 Z)
  have := hunit hfg
  have := hunit hgf
  have : IsSplitMono f := .mk' ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsSplitEpi f := .mk' ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi f

/-- The quotient functor by an ideal contained in the Jacobson radical reflects isomorphisms. -/
lemma reflectsIsomorphisms_quotientFunctor_of_le_jacobsonRadicalIdeal
    (hI : I ≤ jacobsonRadicalIdeal C) : I.quotientFunctor.ReflectsIsomorphisms where
  reflects f hf := (I.isIso_quotientFunctor_map_iff_of_le_jacobsonRadicalIdeal hI f).1 hf

/-- **The radical of a quotient by an ideal inside the radical**: if `I ≤ J(C)`, the class of `f`
in `C ⧸ I` is radical exactly when `f` is radical in `C`. -/
theorem quotientFunctor_map_mem_jacobsonRadical_iff (hI : I ≤ jacobsonRadicalIdeal C) {X Y : C}
    {f : X ⟶ Y} :
    I.quotientFunctor.map f ∈ jacobsonRadical (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)
      ↔ f ∈ jacobsonRadical X Y := by
  have := I.reflectsIsomorphisms_quotientFunctor_of_le_jacobsonRadicalIdeal hI
  exact I.quotientFunctor.map_mem_jacobsonRadical_iff f

end MorphismIdeal

/-- The quotient functor by the radical reflects isomorphisms. -/
instance : (jacobsonRadicalIdeal C).quotientFunctor.ReflectsIsomorphisms :=
  (jacobsonRadicalIdeal C).reflectsIsomorphisms_quotientFunctor_of_le_jacobsonRadicalIdeal le_rfl

/-- **The quotient by the radical has zero radical**: `J(C ⧸ J(C)) = 0`. -/
@[simp]
theorem jacobsonRadicalIdeal_quotient_jacobsonRadicalIdeal :
    jacobsonRadicalIdeal (jacobsonRadicalIdeal C).Quotient = ⊥ := by
  refine MorphismIdeal.ext fun X Y f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  swap
  · rw [MorphismIdeal.mem_bot.1 hf]
    exact zero_mem _
  rw [MorphismIdeal.mem_bot]
  obtain ⟨f, rfl⟩ := (jacobsonRadicalIdeal C).quotientFunctor.map_surjective (X := X.as)
    (Y := Y.as) f
  rw [jacobsonRadicalIdeal_hom] at hf
  have := (MorphismIdeal.quotientFunctor_map_mem_jacobsonRadical_iff _ le_rfl (X := X.as)
    (Y := Y.as)).1 hf
  rwa [MorphismIdeal.quotientFunctor_map_eq_zero_iff, jacobsonRadicalIdeal_hom]

/-- If every morphism between distinct members of a family `t` is radical, the images of the `t k`
in the quotient category `C ⧸ J(C)` have no nonzero morphisms between distinct members. -/
theorem homOrthogonal_quotientFunctor_obj_jacobsonRadicalIdeal {κ : Type*} {t : κ → C}
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    HomOrthogonal fun k ↦ (jacobsonRadicalIdeal C).quotientFunctor.obj (t k) := by
  intro k l hkl
  have h0 (f : (jacobsonRadicalIdeal C).quotientFunctor.obj (t k) ⟶
      (jacobsonRadicalIdeal C).quotientFunctor.obj (t l)) : f = 0 := by
    obtain ⟨f, rfl⟩ := (jacobsonRadicalIdeal C).quotientFunctor.map_surjective f
    rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, jacobsonRadicalIdeal_hom, hrad hkl]
    exact AddSubgroup.mem_top _
  exact ⟨fun f g ↦ (h0 f).trans (h0 g).symm⟩

/-- The kernel of the ring map `End X →+* End_{C ⧸ J(C)} X` is the Jacobson radical of `End X`. -/
theorem ker_mapEndRingHom_quotientFunctor_jacobsonRadicalIdeal (X : C) :
    RingHom.ker ((jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom X) =
      Ring.jacobson (End X) := by
  ext a
  rw [RingHom.mem_ker, ← mem_jacobsonRadical_self_iff_mem_jacobson, End.ext_iff,
    Functor.mapEndRingHom_apply_asHom, End.zero_asHom,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff, jacobsonRadicalIdeal_hom]

/-- **The endomorphism rings of `C ⧸ J(C)`** are the radical quotients of the endomorphism rings
of `C`. -/
noncomputable def quotientJacobsonEndRingEquiv (X : C) :
    End X ⧸ Ring.jacobson (End X) ≃+* End ((jacobsonRadicalIdeal C).quotientFunctor.obj X) :=
  (Ideal.quotEquivOfEq (ker_mapEndRingHom_quotientFunctor_jacobsonRadicalIdeal X).symm).trans
    (RingHom.quotientKerEquivOfSurjective (Functor.mapEndRingHom_surjective _ X))

/-- The class of an endomorphism is sent to its image in the quotient category. -/
@[simp]
theorem quotientJacobsonEndRingEquiv_mk (X : C) (a : End X) :
    quotientJacobsonEndRingEquiv X (Ideal.Quotient.mk _ a) =
      (jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom X a :=
  (rfl)

end TauCeti
