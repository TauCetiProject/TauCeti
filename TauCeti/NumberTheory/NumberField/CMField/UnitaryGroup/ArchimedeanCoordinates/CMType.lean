/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Archimedean coordinates read through a CM type

For a framed hermitian space `V` (`TauCeti.FramedHermitianSpace`) over a CM field `E` with a CM
type `Φ`, reading the inverse-frame coordinates of a rational vector `y ∈ E^ι` at an infinite place
`w` through the embedding `Φ_w` (`TauCeti.CMType.infiniteAdeleToComplex`) gives a complex vector
`V.cmArchCoordsAt Φ w y : ι → ℂ`. Its coordinates have the same norms as `V.archCoordsAt w y`, so
summing their squared norms over all infinite places recovers `V.vectorLength y ^ 2`, and the
signed Hermitian pairing against `TauCeti.Fock.signMatrix s` recovers `Φ_w(⟨y, y⟩_J)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.cmArchCoordsAt`: the inverse-frame coordinates of `y` at `w` read
  through a CM type `Φ`.

## Main results

* `TauCeti.FramedHermitianSpace.cmArchCoordsAt_apply`: coordinate formula for `cmArchCoordsAt`.
* `TauCeti.FramedHermitianSpace.norm_cmArchCoordsAt`: `Φ`-coordinates have the same entrywise norms
  as `archCoordsAt`.
* `TauCeti.FramedHermitianSpace.sum_norm_cmArchCoordsAt_sq`: summing squared norms over all
  infinite places recovers `V.vectorLength y ^ 2`.
* `TauCeti.FramedHermitianSpace.star_dotProduct_signMatrix_mulVec_cmArchCoordsAt`: the signed
  pairing of `V.cmArchCoordsAt Φ w y` with itself is `Φ_w(⟨y, y⟩_J)`.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The archimedean inverse-frame coordinates of `y ∈ E^ι` at an infinite place `w`, read in `ℂ`
through a CM type `Φ`. -/
def cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) : ι → ℂ :=
  fun i ↦ Φ.infiniteAdeleToComplex w
    (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i)

/-- A single coordinate of `V.cmArchCoordsAt Φ w y`. -/
@[simp]
theorem cmArchCoordsAt_apply (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) (i : ι) :
    V.cmArchCoordsAt Φ w y i = Φ.infiniteAdeleToComplex w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ y)) i) :=
  (rfl)

/-- The `Φ`-coordinates at `w` have the same entrywise norms as `V.archCoordsAt w y`. -/
theorem norm_cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) (i : ι) :
    ‖V.cmArchCoordsAt Φ w y i‖ = ‖V.archCoordsAt w y i‖ := by
  rw [cmArchCoordsAt_apply, CMType.infiniteAdeleToComplex_apply, Φ.norm_completionEmbedding,
    archCoordsAt_apply, archCoords_apply,
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]

/-- Summing the squared Euclidean norms of `V.cmArchCoordsAt Φ w y` over all infinite places `w`
recovers `V.vectorLength y ^ 2`. -/
theorem sum_norm_cmArchCoordsAt_sq (Φ : CMType E) (y : ι → E) :
    ∑ w : InfinitePlace E, ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 = V.vectorLength y ^ 2 := by
  rw [V.vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [V.norm_cmArchCoordsAt Φ w y i]

/-- In `Φ`-coordinates at `w`, the signed pairing of `y` with itself is `Φ_w(⟨y, y⟩_J)`. -/
theorem star_dotProduct_signMatrix_mulVec_cmArchCoordsAt (Φ : CMType E)
    (w : InfinitePlace E) (y : ι → E) :
    star (V.cmArchCoordsAt Φ w y) ⬝ᵥ Fock.signMatrix s *ᵥ V.cmArchCoordsAt Φ w y =
      Φ.embedding w (star y ⬝ᵥ V.gram *ᵥ y) := by
  have h := congrArg (Φ.infiniteAdeleToComplex w) (V.algebraMap_star_dotProduct_gram_mulVec y y)
  have hleft : Φ.infiniteAdeleToComplex w (algebraMap E (InfiniteAdeleRing E)
      (star y ⬝ᵥ V.gram *ᵥ y)) = Φ.embedding w (star y ⬝ᵥ V.gram *ᵥ y) := by
    rw [CMType.infiniteAdeleToComplex_apply]
    exact Φ.completionEmbedding_algebraMap w _
  rw [hleft] at h
  rw [h, Fock.signMatrix_eq_diagonal]
  simp [cmArchCoordsAt_apply, dotProduct, mulVec_diagonal, map_sum, map_mul,
    Φ.infiniteAdeleToComplex_star]

end TauCeti.FramedHermitianSpace
