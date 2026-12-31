/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.CategoryTheory.Abelian.Coresolution

/-!
# Embedding finite-length modules into finite-length injectives

To carry out dimension shifting within finite-length modules, it suffices to have
injective embeddings of the simples with finite-length targets. These embeddings
exhibit first syzygies relative to the finite-length injectives. The injective
horseshoe lemma gives closure under extensions.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

variable {R : Type u} [Ring R]

/-- If each simple module embeds in a finite-length injective, so does every
finite-length module. Injectivity is taken in the ambient module category. -/
theorem exists_mono_injective_of_isFiniteLength (M : ModuleCat.{v} R)
    (hM : IsFiniteLength R M)
    (hs : ∀ S : ModuleCat.{v} R, Simple S →
      ∃ (J : ModuleCat.{v} R) (f : S ⟶ J), Mono f ∧ Injective J ∧ IsFiniteLength R J) :
    ∃ (J : ModuleCat.{v} R) (f : M ⟶ J), Mono f ∧ Injective J ∧ IsFiniteLength R J := by
  let P : ObjectProperty (ModuleCat.{v} R) := fun J ↦ Injective J ∧ IsFiniteLength R J
  apply (ObjectProperty.isSyzygy_one_iff (P := P)).mp
  refine M.prop_of_isFiniteLength hM (P.IsSyzygy 1) ?_ ?_
    (ObjectProperty.IsSyzygy.of_shortExact (P := P) (fun _ h ↦ h.1) ?_)
  · intro X hX
    exact ObjectProperty.isSyzygy_one_iff.mpr ⟨X, 𝟙 X, inferInstance, hX.injective,
      (isFiniteLength_iff X).mp ((isFiniteLength R).prop_of_isZero hX)⟩
  · intro X hX
    exact ObjectProperty.isSyzygy_one_iff.mpr (hs X ((simple_iff_isSimpleModule' X).2 hX))
  rintro J K ⟨hJ, hlenJ⟩ ⟨hK, hlenK⟩
  exact ⟨inferInstance,
    (isFiniteLength_iff _).mp ((isFiniteLength R).prop_biprod_of_isClosedUnderBinaryProducts
      ((isFiniteLength_iff _).mpr hlenJ) ((isFiniteLength_iff _).mpr hlenK))⟩

end ModuleCat
