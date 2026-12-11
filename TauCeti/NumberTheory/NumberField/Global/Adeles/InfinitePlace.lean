/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# The infinite adeles read in `ℂ` at an infinite place

For an infinite place `w` of a field `K`, the component at `w` of an infinite adele lies in the
completion `K_w`, which embeds isometrically in `ℂ`. This file names the resulting ring
homomorphism `K_∞ → ℂ` (`TauCeti.infiniteAdeleToComplex`). On the diagonal copy of `K` it is the
embedding of `w`, and when every infinite place is complex the components read in `ℂ` give a
homeomorphism `K_∞ ≃ ∏_w ℂ` (`TauCeti.infiniteAdeleHomeomorphPi`), the totally complex analogue
of `NumberField.InfiniteAdeleRing.homeomorphMixedSpace`.

## Main definitions

* `TauCeti.infiniteAdeleToComplex K w`: the ring homomorphism `K_∞ → ℂ` at an infinite place `w`.
* `TauCeti.infiniteAdeleHomeomorphPi K`: the homeomorphism `K_∞ ≃ ∏_w ℂ` of a totally complex
  field.

## Main results

* `TauCeti.infiniteAdeleToComplex_comp_algebraMap`: on `K`, the map at `w` is `w.embedding`, with
  the pointwise form `NumberField.InfiniteAdeleRing.extensionEmbedding_algebraMap_apply`.
* `Matrix.ext_map_infiniteAdeleToComplex`: matrices over `K_∞` are determined by their images in
  `ℂ` at the infinite places.
* `Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm`: the matrix over `K_∞`
  with prescribed complex matrices at the infinite places has those images.
-/

public section

noncomputable section

open NumberField Matrix

namespace TauCeti

section ToComplex

variable (K : Type*) [Field K]

/-- The ring homomorphism `K_∞ → ℂ` at an infinite place `w`: the component at `w`, read in `ℂ`
through the embedding of `w`. -/
def infiniteAdeleToComplex (w : InfinitePlace K) : InfiniteAdeleRing K →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)

variable {K}

/-- `infiniteAdeleToComplex K w a` is the component `a w`, read in `ℂ`. -/
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace K) (a : InfiniteAdeleRing K) :
    infiniteAdeleToComplex K w a = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The map `K_∞ → ℂ` at an infinite place is continuous. -/
theorem continuous_infiniteAdeleToComplex (w : InfinitePlace K) :
    Continuous (infiniteAdeleToComplex K w) := by
  simp only [funext (infiniteAdeleToComplex_apply w)]
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    (continuous_apply w)

/-- On the diagonal embedding of `K` in its infinite adeles, the map at `w` is `w.embedding`. -/
theorem infiniteAdeleToComplex_comp_algebraMap (w : InfinitePlace K) :
    (infiniteAdeleToComplex K w).comp (algebraMap K (InfiniteAdeleRing K)) = w.embedding := by
  ext x
  rw [RingHom.comp_apply, infiniteAdeleToComplex_apply, InfiniteAdeleRing.algebraMap_apply,
    InfinitePlace.Completion.extensionEmbedding_coe, WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]

/-- Matrices over the infinite adeles are equal when their images in `ℂ` at every infinite place
are. -/
theorem _root_.Matrix.ext_map_infiniteAdeleToComplex {m n : Type*}
    {M N : Matrix m n (InfiniteAdeleRing K)}
    (h : ∀ w, M.map (infiniteAdeleToComplex K w) = N.map (infiniteAdeleToComplex K w)) :
    M = N :=
  Matrix.ext fun i j ↦ funext fun w ↦
    (InfinitePlace.Completion.isometry_extensionEmbedding w).injective <| by
      simpa only [map_apply, infiniteAdeleToComplex_apply] using congr_fun₂ (h w) i j

end ToComplex

section TotallyComplex

variable {K : Type*} [Field K] [IsTotallyComplex K]

variable (K) in
/-- The homeomorphism `K_∞ ≃ ∏_w ℂ` of a totally complex field, given by the components read in
`ℂ`. -/
def infiniteAdeleHomeomorphPi : InfiniteAdeleRing K ≃ₜ (InfinitePlace K → ℂ) :=
  Homeomorph.piCongrRight fun w ↦
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)).toHomeomorph

/-- The component at `w` of `infiniteAdeleHomeomorphPi K a` is the component `a w`, read in
`ℂ`. -/
@[simp]
theorem infiniteAdeleHomeomorphPi_apply (a : InfiniteAdeleRing K) (w : InfinitePlace K) :
    infiniteAdeleHomeomorphPi K a w = InfinitePlace.Completion.extensionEmbedding w (a w) :=
  (rfl)

/-- The infinite adele `(infiniteAdeleHomeomorphPi K).symm x` has component `x w` at `w`, read in
`ℂ`. -/
@[simp]
theorem extensionEmbedding_infiniteAdeleHomeomorphPi_symm_apply (x : InfinitePlace K → ℂ)
    (w : InfinitePlace K) :
    InfinitePlace.Completion.extensionEmbedding w ((infiniteAdeleHomeomorphPi K).symm x w) = x w :=
  congr_fun ((infiniteAdeleHomeomorphPi K).apply_symm_apply x) w

/-- The matrix over `K_∞` whose entries have components `M w i j` at the infinite places `w` is
`M w` when read in `ℂ` at `w`. -/
@[simp]
theorem _root_.Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm {m n : Type*}
    (M : InfinitePlace K → Matrix m n ℂ) (w : InfinitePlace K) :
    (of fun i j ↦ (infiniteAdeleHomeomorphPi K).symm fun w ↦ M w i j).map
      (infiniteAdeleToComplex K w) = M w := by
  ext i j
  simp

end TotallyComplex

end TauCeti

namespace NumberField.InfiniteAdeleRing

/-- Pointwise form of `TauCeti.infiniteAdeleToComplex_comp_algebraMap`: evaluating the diagonal
embedding of `x : K` at an infinite place `w` and reading in `ℂ` gives `w.embedding x`. -/
theorem extensionEmbedding_algebraMap_apply {K : Type*} [Field K] (w : InfinitePlace K) (x : K) :
    InfinitePlace.Completion.extensionEmbedding w ((algebraMap K (InfiniteAdeleRing K) x) w) =
      w.embedding x := by
  rw [← TauCeti.infiniteAdeleToComplex_apply, ← RingHom.comp_apply,
    TauCeti.infiniteAdeleToComplex_comp_algebraMap]

end NumberField.InfiniteAdeleRing
