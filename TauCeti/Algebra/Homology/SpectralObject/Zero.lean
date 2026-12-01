/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ExactSequence
public import TauCeti.Algebra.Homology.SpectralObject.ConvergingSpectralSequence

/-!
# The zero spectral object

The zero spectral object (`CategoryTheory.Abelian.SpectralObject.zero`) has every functor `H^n`
constant at `0` and every connecting morphism zero. Every spectral object has a unique morphism to
it (`CategoryTheory.Abelian.SpectralObject.toZero`,
`CategoryTheory.Abelian.SpectralObject.toZero_ext`), so it is a terminal object
(`CategoryTheory.Abelian.SpectralObject.isTerminalZero`). Indexed by `EInt`, it has convergence
bounds `a, b` in every degree for all `a` and `b`
(`CategoryTheory.Abelian.SpectralObject.hasConvergenceBounds_zero`). So for a spectral object `X`
with convergence bounds in degrees `I`, the morphism `X ⟶ 0` induces a morphism of weakly
converging spectral sequences
(`CategoryTheory.Abelian.SpectralObject.weaklyConvergingSpectralSequenceToZero`).
-/

@[expose] public section

open CategoryTheory Limits ZeroObject ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable (C : Type*) [Category* C] [Abelian C] (ι : Type*) [Category* ι]

/-- The zero spectral object: every `H^n` is the constant functor at `0`, and every connecting
morphism is zero. -/
noncomputable def zero : SpectralObject C ι where
  H _ := (Functor.const _).obj 0
  δ' _ _ _ := 0
  exact₁' _ _ _ _ := exact_mk₂_of_isZero _ _ (isZero_zero C)
  exact₂' _ _ := exact_mk₂_of_isZero _ _ (isZero_zero C)
  exact₃' _ _ _ _ := exact_mk₂_of_isZero _ _ (isZero_zero C)

variable {C ι}

/-- Every `H^n` of the zero spectral object is the constant functor at `0`. -/
@[simp]
lemma zero_H (n : ℤ) : (zero C ι).H n = (Functor.const _).obj 0 :=
  rfl

/-- Every connecting morphism of the zero spectral object is zero. -/
@[simp]
lemma zero_δ {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n₀ n₁ : ℤ) (hn₁ : n₀ + 1 = n₁) :
    (zero C ι).δ f g n₀ n₁ hn₁ = 0 :=
  rfl

/-- Every `H^n` of the zero spectral object vanishes. -/
lemma isZero_zero_H (n : ℤ) (D : ComposableArrows ι 1) : IsZero (((zero C ι).H n).obj D) :=
  isZero_zero C

/-- The morphism from a spectral object to the zero spectral object. -/
noncomputable def toZero (X : SpectralObject C ι) : X ⟶ zero C ι where
  hom _ := 0
  comm _ _ _ _ _ _ _ _ := (isZero_zero_H _ _).eq_of_tgt _ _

/-- Every component of the morphism to the zero spectral object is zero. -/
@[simp]
lemma toZero_hom (X : SpectralObject C ι) (n : ℤ) : (toZero X).hom n = 0 :=
  rfl

/-- Morphisms to the zero spectral object are equal. -/
lemma toZero_ext {X : SpectralObject C ι} (φ ψ : X ⟶ zero C ι) : φ = ψ :=
  Hom.ext (funext fun n ↦ NatTrans.ext (funext fun D ↦ (isZero_zero_H n D).eq_of_tgt _ _))

/-- The morphism `toZero X` is the unique morphism from `X` to the zero spectral object. -/
noncomputable instance (X : SpectralObject C ι) : Unique (X ⟶ zero C ι) where
  default := toZero X
  uniq _ := toZero_ext _ _

/-- The zero spectral object is a terminal object. -/
noncomputable def isTerminalZero : IsTerminal (zero C ι) :=
  IsTerminal.ofUnique _

/-- The zero spectral object indexed by `EInt` has convergence bounds `a, b` in every degree. -/
lemma hasConvergenceBounds_zero (n a b : ℤ) : (zero C EInt).HasConvergenceBounds n a b :=
  .of_isZero (fun _ _ ↦ isZero_zero_H _ _) (fun _ _ ↦ isZero_zero_H _ _)
    (fun _ _ ↦ isZero_zero_H _ _) (fun _ _ ↦ isZero_zero_H _ _)

/-- **The zero morphism to the zero spectral object is a morphism of converging structures.** For
a spectral object `X` indexed by `EInt` with convergence bounds in every degree of `I`, the
morphism `X ⟶ 0` induces a morphism from the weakly converging spectral sequence of `X` to that
of the zero spectral object. -/
noncomputable def weaklyConvergingSpectralSequenceToZero {I : Set ℤ} (X : SpectralObject C EInt)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    X.weaklyConvergingSpectralSequence I hX ⟶
      (zero C EInt).weaklyConvergingSpectralSequence I
        (fun n _ ↦ ⟨0, 0, hasConvergenceBounds_zero n 0 0⟩) :=
  weaklyConvergingSpectralSequenceMap (toZero X) hX _

/-- The morphism of weakly converging spectral sequences induced by `X ⟶ 0` is the one
`weaklyConvergingSpectralSequenceMap` assigns to `toZero X`. -/
@[simp]
lemma weaklyConvergingSpectralSequenceToZero_eq {I : Set ℤ} (X : SpectralObject C EInt)
    (hX : ∀ n ∈ I, ∃ a b, X.HasConvergenceBounds n a b) :
    weaklyConvergingSpectralSequenceToZero X hX =
      weaklyConvergingSpectralSequenceMap (toZero X) hX _ :=
  rfl

end CategoryTheory.Abelian.SpectralObject
