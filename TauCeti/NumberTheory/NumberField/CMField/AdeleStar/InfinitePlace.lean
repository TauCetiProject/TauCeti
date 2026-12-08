/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# The infinite adeles read in `ℂ` at an infinite place

For an infinite place `w` of a number field `E`, the component at `w` of an infinite adele lies in
the completion `E_w`, which embeds isometrically in `ℂ`. This file names the resulting ring
homomorphism `E_∞ → ℂ` (`TauCeti.infiniteAdeleToComplex`). For a CM field it turns the conjugation
of `E_∞` into complex conjugation, and when every infinite place is complex the components read in
`ℂ` give a homeomorphism `E_∞ ≃ ∏_w ℂ` (`TauCeti.infiniteAdeleHomeomorphPi`).

## Main definitions

* `TauCeti.infiniteAdeleToComplex E w`: the ring homomorphism `E_∞ → ℂ` at an infinite place `w`.
* `TauCeti.infiniteAdeleHomeomorphPi E`: the homeomorphism `E_∞ ≃ ∏_w ℂ` of a totally complex
  field.

## Main results

* `TauCeti.infiniteAdeleToComplex_comp_algebraMap`: on `E`, the map at `w` is `w.embedding`.
* `TauCeti.infiniteAdeleToComplex_star`: for a CM field, it commutes with conjugation.
* `Matrix.ext_map_infiniteAdeleToComplex`: matrices over `E_∞` are determined by their images in
  `ℂ` at the infinite places.
* `Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm`: the matrix over `E_∞`
  with prescribed complex matrices at the infinite places has those images.
-/

public section

noncomputable section

open NumberField Matrix

namespace TauCeti

section ToComplex

variable (E : Type*) [Field E]

/-- The ring homomorphism `E_∞ → ℂ` at an infinite place `w`: the component at `w`, read in `ℂ`
through the embedding of `w`. -/
@[expose] def infiniteAdeleToComplex (w : InfinitePlace E) : InfiniteAdeleRing E →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)

variable {E}

/-- `infiniteAdeleToComplex E w a` is the component `a w`, read in `ℂ`. -/
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    infiniteAdeleToComplex E w a = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The map `E_∞ → ℂ` at an infinite place is continuous. -/
theorem continuous_infiniteAdeleToComplex (w : InfinitePlace E) :
    Continuous (infiniteAdeleToComplex E w) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)

/-- On the diagonal embedding of `E` in its infinite adeles, the map at `w` is `w.embedding`. -/
theorem infiniteAdeleToComplex_comp_algebraMap (w : InfinitePlace E) :
    (infiniteAdeleToComplex E w).comp (algebraMap E (InfiniteAdeleRing E)) = w.embedding :=
  InfiniteAdeleRing.extensionEmbedding_comp_evalRingHom_comp_algebraMap w

/-- Matrices over the infinite adeles are equal when their images in `ℂ` at every infinite place
are. -/
theorem _root_.Matrix.ext_map_infiniteAdeleToComplex {m n : Type*}
    {M N : Matrix m n (InfiniteAdeleRing E)}
    (h : ∀ w, M.map (infiniteAdeleToComplex E w) = N.map (infiniteAdeleToComplex E w)) :
    M = N :=
  Matrix.ext fun i j ↦ funext fun w ↦
    (InfinitePlace.Completion.isometry_extensionEmbedding w).injective (congr_fun₂ (h w) i j)

end ToComplex

section CM

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- Read in `ℂ` at an infinite place, the conjugation of `E_∞` is complex conjugation. -/
theorem infiniteAdeleToComplex_star (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    infiniteAdeleToComplex E w (star a) = star (infiniteAdeleToComplex E w a) :=
  InfiniteAdeleRing.extensionEmbedding_star_apply a w

/-- Read in `ℂ` at an infinite place, the star (conjugate transpose) of a square matrix over `E_∞`
is the star of its image. -/
@[simp]
theorem _root_.Matrix.map_star_infiniteAdeleToComplex {n : Type*}
    (M : Matrix n n (InfiniteAdeleRing E)) (w : InfinitePlace E) :
    (star M).map (infiniteAdeleToComplex E w) = star (M.map (infiniteAdeleToComplex E w)) := by
  rw [star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_map _ (infiniteAdeleToComplex_star w)]

end CM

section TotallyComplex

variable {E : Type*} [Field E] [IsTotallyComplex E]

variable (E) in
/-- The homeomorphism `E_∞ ≃ ∏_w ℂ` of a totally complex field, given by the components read in
`ℂ`. -/
def infiniteAdeleHomeomorphPi : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ) :=
  Homeomorph.piCongrRight fun w ↦
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)).toHomeomorph

/-- The component at `w` of `infiniteAdeleHomeomorphPi E a` is the component `a w`, read in
`ℂ`. -/
@[simp]
theorem infiniteAdeleHomeomorphPi_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    infiniteAdeleHomeomorphPi E a w = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The infinite adele `(infiniteAdeleHomeomorphPi E).symm x` has component `x w` at `w`, read in
`ℂ`. -/
@[simp]
theorem extensionEmbedding_infiniteAdeleHomeomorphPi_symm_apply (x : InfinitePlace E → ℂ)
    (w : InfinitePlace E) :
    InfinitePlace.Completion.extensionEmbedding w ((infiniteAdeleHomeomorphPi E).symm x w) = x w :=
  congr_fun ((infiniteAdeleHomeomorphPi E).apply_symm_apply x) w

/-- The matrix over `E_∞` whose entries have components `M w i j` at the infinite places `w` is
`M w` when read in `ℂ` at `w`. -/
@[simp]
theorem _root_.Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm {m n : Type*}
    (M : InfinitePlace E → Matrix m n ℂ) (w : InfinitePlace E) :
    (of fun i j ↦ (infiniteAdeleHomeomorphPi E).symm fun w ↦ M w i j).map
      (infiniteAdeleToComplex E w) = M w := by
  ext i j
  simp

end TotallyComplex

end TauCeti
