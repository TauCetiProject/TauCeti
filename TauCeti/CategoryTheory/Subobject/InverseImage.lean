/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Inverse images along a fixed morphism

Pullbacks of monomorphisms along a single morphism suffice to take inverse images of
subobjects. This applies in particular to deflations in an exact category. The formula
on representatives agrees with Mathlib’s `Subobject.pullback` when all pullbacks exist.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] {X Y : C}

/-- Supply the pullbacks required by `Subobject.pullbackAlong` from a morphism property.
Only base changes along monomorphisms into `Y` are needed. -/
lemma MorphismProperty.hasPullback_of_mem_of_mono (P : MorphismProperty C) {f : X ⟶ Y}
    [h : ∀ {A : C} (i : A ⟶ Y) [Mono i], P.HasPullbacksAlong i] (hp : P f) :
    ∀ {A : C} (i : A ⟶ Y) [Mono i], HasPullback f i :=
  fun i ↦ (h i).hasPullback f hp

namespace Subobject

/-- The inverse image of a subobject along a morphism admitting pullbacks of monomorphisms. -/
noncomputable def pullbackAlong (f : X ⟶ Y)
    (hf : ∀ {A : C} (i : A ⟶ Y) [Mono i], HasPullback f i) (S : Subobject Y) : Subobject X :=
  have := hf S.arrow
  mk (pullback.fst f S.arrow)

variable {f : X ⟶ Y} (hf : ∀ {A : C} (i : A ⟶ Y) [Mono i], HasPullback f i)

/-- Compute the inverse image using any pullback square on a representative. -/
theorem pullbackAlong_mk {A B : C} {i : A ⟶ Y} [Mono i] {j : B ⟶ X} {g : B ⟶ A}
    (sq : IsPullback j g f i) :
    letI : Mono j := sq.mono_fst_of_mono
    pullbackAlong f hf (mk i) = mk j := by
  have : Mono j := sq.mono_fst_of_mono
  have := hf (mk i).arrow
  have h : IsPullback j (g ≫ (underlyingIso i).inv) f (mk i).arrow :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (underlyingIso i).symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact (mk_eq_mk_of_comm _ _ h.isoPullback h.isoPullback_hom_fst).symm

/-- A morphism factors through the inverse image exactly when its composite factors through the
original subobject. -/
@[simp]
theorem pullbackAlong_factors_iff {Z : C} (S : Subobject Y) (g : Z ⟶ X) :
    (pullbackAlong f hf S).Factors g ↔ S.Factors (g ≫ f) := by
  have := hf S.arrow
  simp only [pullbackAlong, mk_factors_iff, MonoOver.Factors, MonoOver.mk_coe, MonoOver.mk_arrow]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, Category.assoc, pullback.condition, ← Category.assoc]
    exact factors_comp_arrow _
  · intro hg
    exact ⟨pullback.lift g (S.factorThru _ hg) (S.factorThru_arrow _ hg).symm,
      pullback.lift_fst _ _ _⟩

/-- Taking inverse images preserves inclusion of subobjects. -/
theorem pullbackAlong_monotone : Monotone (pullbackAlong f hf) := by
  intro S T hST
  apply le_of_factors
  rw [pullbackAlong_factors_iff]
  exact factors_of_le _ hST ((pullbackAlong_factors_iff hf S _).mp (factors_self _))

/-- The inverse image of the whole object is the whole object. -/
@[simp]
theorem pullbackAlong_top : pullbackAlong f hf ⊤ = ⊤ :=
  pullbackAlong_mk hf (IsPullback.id_horiz f)

/-- With all pullbacks available, the inverse image agrees with the usual pullback functor. -/
theorem pullbackAlong_eq_pullback [HasPullbacks C] :
    pullbackAlong f hf = (pullback f).obj := by
  funext S
  simpa only [mk_arrow, pullbackAlong] using
    (pullback_obj_mk (IsPullback.of_hasPullback f S.arrow).flip).symm

end Subobject

end CategoryTheory
