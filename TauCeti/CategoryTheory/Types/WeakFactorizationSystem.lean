/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Injections and surjections form a weak factorization system on types

In the category of types an injective map has the left lifting property against a surjective one
(`CategoryTheory.Types.hasLiftingProperty_of_mono_of_epi`), and every map `f : A ⟶ B` factors as the
injection `A ⟶ A ⊕ B` followed by the surjection `A ⊕ B ⟶ B` given by `f` and the identity. So the
monomorphisms and the epimorphisms of `Type u` form a weak factorization system
(`CategoryTheory.Types.isWeakFactorizationSystem_monomorphisms_epimorphisms`).
-/

public section

universe u

namespace CategoryTheory.Types

open MorphismProperty

/-- In the category of types, an injective map has the left lifting property against a
surjective map. -/
instance hasLiftingProperty_of_mono_of_epi {A B X Y : Type u} (i : A ⟶ B) (p : X ⟶ Y)
    [Mono i] [Epi p] : HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    classical
    have hi := (mono_iff_injective i).1 inferInstance
    have hp := (epi_iff_surjective p).1 inferInstance
    let l : B ⟶ X := ↾fun b ↦
      if h : ∃ a, i a = b then u h.choose else Function.surjInv hp (v b)
    have hl (a : A) : l (i a) = u a := by
      have h : ∃ a', i a' = i a := ⟨a, rfl⟩
      simp [l, h, hi h.choose_spec]
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext a
      exact hl a
    · ext b
      by_cases h : ∃ a, i a = b
      · obtain ⟨a, rfl⟩ := h
        simpa [hl a] using ConcreteCategory.congr_hom sq.w a
      · simp [l, h, Function.surjInv_eq]

instance : HasFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) where
  nonempty_mapFactorizationData {A B} f :=
    ⟨{ Z := A ⊕ B
       i := ↾Sum.inl
       p := ↾(Sum.elim f id)
       hi := (monomorphisms.iff _).2 ((mono_iff_injective _).2 Sum.inl_injective)
       hp := (epimorphisms.iff _).2 ((epi_iff_surjective _).2 fun b ↦ ⟨Sum.inr b, rfl⟩) }⟩

/-- The monomorphisms and the epimorphisms of the category of types, that is the injective and the
surjective maps, form a weak factorization system. -/
instance isWeakFactorizationSystem_monomorphisms_epimorphisms :
    IsWeakFactorizationSystem (monomorphisms (Type u)) (epimorphisms (Type u)) :=
  .mk' _ _ fun i p hi hp ↦ by
    rw [monomorphisms.iff] at hi
    rw [epimorphisms.iff] at hp
    infer_instance

end CategoryTheory.Types
