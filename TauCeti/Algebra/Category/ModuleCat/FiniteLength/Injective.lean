/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic

/-!
# Embedding finite-length modules into finite-length injectives

To carry out dimension shifting within finite-length modules, it suffices to have
injective embeddings of the simples with finite-length targets. The extension step
is the degree-zero step of the injective horseshoe construction.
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
  refine M.prop_of_isFiniteLength hM
    (fun X ↦ ∃ (J : ModuleCat.{v} R) (f : X ⟶ J), Mono f ∧ Injective J ∧ IsFiniteLength R J)
    (fun X hX ↦ ⟨X, 𝟙 X, inferInstance, hX.injective,
      (isFiniteLength_iff X).mp ((isFiniteLength R).prop_of_isZero hX)⟩)
    (fun X hX ↦ hs X ((simple_iff_isSimpleModule' X).2 hX)) ?_
  rintro S hS ⟨J, i, hi, hJ, hlenJ⟩ ⟨K, j, hj, hK, hlenK⟩
  have := hS.mono_f
  let T := ShortComplex.mk (biprod.inl : J ⟶ J ⊞ K) biprod.snd (by simp)
  let φ : S ⟶ T := ShortComplex.homMk i
    (biprod.lift (Injective.factorThru i S.f) (S.g ≫ j)) j
    (by apply biprod.hom_ext <;> simp [T]) (by simp [T])
  have : Mono φ.τ₁ := hi
  have : Mono φ.τ₃ := hj
  have : Mono T.f := inferInstanceAs (Mono (biprod.inl : J ⟶ J ⊞ K))
  exact ⟨J ⊞ K, φ.τ₂, ShortComplex.mono_τ₂_of_exact_of_mono φ hS.exact, inferInstance,
    (isFiniteLength_iff _).mp ((isFiniteLength R).prop_biprod_of_isClosedUnderBinaryProducts
      ((isFiniteLength_iff _).mpr hlenJ) ((isFiniteLength_iff _).mpr hlenK))⟩

end ModuleCat
