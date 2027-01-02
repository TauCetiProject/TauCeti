/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Data.Matrix.Basic

/-!
# The infinite adeles read in `ℂ` at an infinite place

For an infinite place `w` of a field `K`, the component at `w` of an infinite adele lies in the
completion `K_w`, which embeds isometrically in `ℂ`. This file names the resulting ring
homomorphism `K_∞ → ℂ` (`TauCeti.infiniteAdeleToComplex`). On the diagonal copy of `K` it is the
embedding of `w`, and when every infinite place is complex the components read in `ℂ` give a
homeomorphism `K_∞ ≃ ∏_w ℂ` (`TauCeti.infiniteAdeleHomeomorphPi`), the totally complex analogue
of `NumberField.InfiniteAdeleRing.homeomorphMixedSpace`. A real number `a` gives the infinite
adele with component `a` at every infinite place (`TauCeti.infiniteAdeleOfReal`), and real numbers
`r_w` indexed by the infinite places the infinite adele with component `r_w` at `w`
(`TauCeti.infiniteAdeleOfReals`).

## Main definitions

* `TauCeti.infiniteAdeleToComplex K w`: the ring homomorphism `K_∞ → ℂ` at an infinite place `w`.
* `TauCeti.infiniteAdeleHomeomorphPi K`: the homeomorphism `K_∞ ≃ ∏_w ℂ` of a totally complex
  field.
* `TauCeti.infiniteAdeleOfReals K`: the ring homomorphism `ℝ^{∞} → K_∞` with real component `r w`
  at each infinite place `w`.
* `TauCeti.infiniteAdeleOfReal K`: the ring homomorphism `ℝ → K_∞` onto the real infinite adeles,
  the case of equal components.

## Main results

* `TauCeti.infiniteAdeleToComplex_comp_algebraMap`: on `K`, the map at `w` is `w.embedding`, with
  the pointwise form `NumberField.InfiniteAdeleRing.extensionEmbedding_algebraMap_apply`.
* `TauCeti.infiniteAdeleToComplex_invOf_two`: `⅟2` reads as `2⁻¹` at every infinite place.
* `TauCeti.infiniteAdeleToComplex_algebraMap_maximalRealSubfield`: an element `β` of the maximal
  real subfield reads as the real number `Re w(β)`.
* `TauCeti.eq_infiniteAdeleOfReals_iff`: the infinite adeles with prescribed real components.
* `Matrix.ext_map_infiniteAdeleToComplex`: matrices over `K_∞` are determined by their images in
  `ℂ` at the infinite places.
* `Matrix.map_infiniteAdeleToComplex_of_infiniteAdeleHomeomorphPi_symm`: the matrix over `K_∞`
  with prescribed complex matrices at the infinite places has those images.
* `Matrix.GeneralLinearGroup.exists_map_infiniteAdeleToComplex_eq`: for a totally complex `K`,
  invertible complex matrices, one for each infinite place, are the images of an invertible matrix
  over `K_∞`.

## Attribution

`TauCeti.infiniteAdeleOfReals` replaces the real infinite adeles `realInf` of
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` in
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from
https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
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
    ← InfinitePlace.Completion.algebraMap_apply_eq_coe,
    InfinitePlace.Completion.extensionEmbedding_algebraMap]

/-- At an element `β` of the maximal real subfield, the map at `w` is the real number
`Re w(β)`. -/
theorem infiniteAdeleToComplex_algebraMap_maximalRealSubfield (β : maximalRealSubfield K)
    (w : InfinitePlace K) :
    infiniteAdeleToComplex K w (algebraMap K (InfiniteAdeleRing K) β) =
      ((w.embedding (β : K)).re : ℂ) := by
  rw [← RingHom.comp_apply, infiniteAdeleToComplex_comp_algebraMap]
  exact (Complex.conj_eq_iff_re.1 ((mem_maximalRealSubfield_iff _).1 β.property w.embedding)).symm

/-- At an infinite place, `⅟2` reads as `2⁻¹`. -/
theorem infiniteAdeleToComplex_invOf_two [Invertible (2 : K)] (w : InfinitePlace K) :
    infiniteAdeleToComplex K w (⅟2 : InfiniteAdeleRing K) = 2⁻¹ :=
  eq_inv_of_mul_eq_one_right (two_mul_map_invOf_two (infiniteAdeleToComplex K w))

/-- Matrices over the infinite adeles are equal when their images in `ℂ` at every infinite place
are. -/
theorem _root_.Matrix.ext_map_infiniteAdeleToComplex {m n : Type*}
    {M N : Matrix m n (InfiniteAdeleRing K)}
    (h : ∀ w, M.map (infiniteAdeleToComplex K w) = N.map (infiniteAdeleToComplex K w)) :
    M = N :=
  Matrix.ext_of_map_injective_family (fun w ↦ infiniteAdeleToComplex K w)
    (fun _ _ hab ↦ funext fun w ↦
      (InfinitePlace.Completion.isometry_extensionEmbedding w).injective (congr_fun hab w)) h

end ToComplex

section OfReal

variable (K : Type*) [Field K]

/-- The infinite adele with **real component `r w` at each infinite place `w`**, as a ring
homomorphism `ℝ^{∞} → K_∞`. -/
def infiniteAdeleOfReals : (InfinitePlace K → ℝ) →+* InfiniteAdeleRing K :=
  RingHom.pi fun w ↦ (InfinitePlace.Completion.ofReal w).comp (Pi.evalRingHom _ w)

variable {K}

/-- The component at `w` of `infiniteAdeleOfReals K r` is the image of `r w` in `K_w`. -/
@[simp]
theorem infiniteAdeleOfReals_apply (r : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    infiniteAdeleOfReals K r w = InfinitePlace.Completion.ofReal w (r w) :=
  -- `RingHom.pi` evaluates componentwise.
  (rfl)

/-- Read in `ℂ` at `w`, the infinite adele with real components `r` is `r w`. Not a simp lemma:
`simp` already proves it from `infiniteAdeleToComplex_apply` and `infiniteAdeleOfReals_apply`. -/
theorem infiniteAdeleToComplex_infiniteAdeleOfReals (w : InfinitePlace K)
    (r : InfinitePlace K → ℝ) : infiniteAdeleToComplex K w (infiniteAdeleOfReals K r) = r w := by
  rw [infiniteAdeleToComplex_apply, infiniteAdeleOfReals_apply,
    InfinitePlace.Completion.extensionEmbedding_ofReal]

/-- **An infinite adele has the real components `r`** exactly when each of its components, read
in `ℂ`, is `r w`. -/
theorem eq_infiniteAdeleOfReals_iff {z : InfiniteAdeleRing K} {r : InfinitePlace K → ℝ} :
    z = infiniteAdeleOfReals K r ↔ ∀ w, infiniteAdeleToComplex K w z = r w := by
  refine ⟨fun h w ↦ by rw [h, infiniteAdeleToComplex_infiniteAdeleOfReals],
    fun h ↦ funext fun w ↦ ?_⟩
  rw [infiniteAdeleOfReals_apply, InfinitePlace.Completion.eq_ofReal_iff,
    ← infiniteAdeleToComplex_apply, h]

/-- The infinite adele with real components `r` depends continuously on `r`. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleOfReals : Continuous (infiniteAdeleOfReals K) :=
  continuous_pi fun w ↦ (InfinitePlace.Completion.continuous_ofReal w).comp (continuous_apply w)

variable (K) in
/-- The **real infinite adeles**: the ring homomorphism sending a real number `a` to the infinite
adele with component `a` at every infinite place, the case of a constant family of
`TauCeti.infiniteAdeleOfReals`. -/
def infiniteAdeleOfReal : ℝ →+* InfiniteAdeleRing K :=
  (infiniteAdeleOfReals K).comp (Pi.constRingHom _ ℝ)

/-- The real infinite adele of `a` is the infinite adele with all real components `a`. -/
theorem infiniteAdeleOfReal_eq_infiniteAdeleOfReals (a : ℝ) :
    infiniteAdeleOfReal K a = infiniteAdeleOfReals K fun _ ↦ a :=
  (rfl)

/-- The component of a real infinite adele at `w` is the image of the real number in `K_w`. -/
@[simp]
theorem infiniteAdeleOfReal_apply (a : ℝ) (w : InfinitePlace K) :
    infiniteAdeleOfReal K a w = InfinitePlace.Completion.ofReal w a := by
  rw [infiniteAdeleOfReal_eq_infiniteAdeleOfReals, infiniteAdeleOfReals_apply]

/-- Read in `ℂ` at any infinite place, the real infinite adele of `a` is `a`. Not a simp lemma:
`simp` already proves it from `infiniteAdeleToComplex_apply` and `infiniteAdeleOfReal_apply`. -/
theorem infiniteAdeleToComplex_infiniteAdeleOfReal (w : InfinitePlace K) (a : ℝ) :
    infiniteAdeleToComplex K w (infiniteAdeleOfReal K a) = a := by
  rw [infiniteAdeleOfReal_eq_infiniteAdeleOfReals, infiniteAdeleToComplex_infiniteAdeleOfReals]

/-- **An infinite adele is the real infinite adele of `a`** exactly when each of its components,
read in `ℂ`, is `a`. -/
theorem eq_infiniteAdeleOfReal_iff {z : InfiniteAdeleRing K} {a : ℝ} :
    z = infiniteAdeleOfReal K a ↔ ∀ w, infiniteAdeleToComplex K w z = a := by
  rw [infiniteAdeleOfReal_eq_infiniteAdeleOfReals, eq_infiniteAdeleOfReals_iff]

/-- The real infinite adeles depend continuously on the real number. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleOfReal : Continuous (infiniteAdeleOfReal K) := by
  simp only [funext (infiniteAdeleOfReal_eq_infiniteAdeleOfReals (K := K))]
  exact continuous_infiniteAdeleOfReals.comp (continuous_pi fun _ ↦ continuous_id)

end OfReal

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

/-- For a totally complex field `K`, a family of invertible complex matrices, one for each infinite
place, is the family of components of an invertible matrix over `K_∞`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_map_infiniteAdeleToComplex_eq
    {n : Type*} [Fintype n] [DecidableEq n] (a : InfinitePlace K → GL n ℂ) :
    ∃ g : GL n (InfiniteAdeleRing K),
      ∀ w, (g : Matrix n n (InfiniteAdeleRing K)).map (infiniteAdeleToComplex K w) = a w := by
  refine ⟨(GeneralLinearGroup.piEquiv (n := n) fun w : InfinitePlace K ↦ w.Completion).symm
    fun w ↦ (GeneralLinearGroup.mapEquiv n (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w))).symm (a w), fun w ↦ ?_⟩
  ext i j
  rw [Matrix.map_apply, infiniteAdeleToComplex_apply,
    ← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply (IsTotallyComplex.isComplex w)]
  simp [GeneralLinearGroup.piEquiv_symm_apply]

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
