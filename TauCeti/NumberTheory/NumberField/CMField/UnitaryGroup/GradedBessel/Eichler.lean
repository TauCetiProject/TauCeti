/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.SiegelTransvection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo

/-!
# Adelic Eichler transformations in the graded coordinates

For a framed hermitian space `V` over a CM field `E` with a grading `Y` of its Gram matrix, the
graded coordinates `G(s) → U(gradedGram)(E_∞) × U(gradedGram)(𝔸_f)` are jointly surjective, so
the matrix-level Eichler (Siegel) transformations at the infinite and at the finite places lift to
a single element of `G(s)`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_gradedCoords_eq_siegelTransvection`: given vectors `x, y`
  of suitable grades at the infinite and at the finite places, some `g ∈ G(s)` has graded
  coordinates in `gradedUnipotent` equal to the Eichler maps `S(x, -y, -h(y, y) / 2)` at both.

## Attribution

This follows `exists_ratCoordMatrix_eq_eichlerMap` in `src/Lib/Weil/Periods/BesselIntegral.lean`
of grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the adele ring is a single ring; here the lift is split over the infinite and finite places.
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

variable {x₁ y₁ : X ⊕ Fin m → InfiniteAdeleRing E} {x₂ y₂ : X ⊕ Fin m → 𝔸ᶠ[E]} {d : ℤ}

omit [Fintype X] in
include V Y in
/-- The graded Gram matrix, mapped to a star `E`-algebra `S`, is hermitian. -/
private theorem isHermitian_gradedGram_algebraMap {S : Type*} [CommRing S] [StarRing S]
    [Algebra E S] [StarModule E S] : (gradedGram X m (algebraMap E S N)).IsHermitian :=
  (Y.map (algebraMap E S)).isHermitian_gradedGram
    (V.isHermitian_gram.map (algebraMap E S) fun z ↦ algebraMap_star_comm z)

/-- **Adelic Eichler transformations.** Let `0 ≤ d`, and let `x` vanish in grades `≤ d` and `y`
in grades `< -d`, at the infinite and at the finite places. Some `g ∈ G(s)` has graded coordinates
in `gradedUnipotent`, whose matrices are the Eichler maps `S(x, -y, -h(y, y) / 2)`, with
`h(y, y) = yᴴ J y` for the graded Gram matrix `J`, at the infinite and at the finite places. -/
theorem exists_gradedCoords_eq_siegelTransvection (hd : 0 ≤ d)
    (hx₁ : ∀ p, gradedGrade X m p ≤ d → x₁ p = 0) (hy₁ : ∀ q, gradedGrade X m q < -d → y₁ q = 0)
    (hx₂ : ∀ p, gradedGrade X m p ≤ d → x₂ p = 0) (hy₂ : ∀ q, gradedGrade X m q < -d → y₂ q = 0) :
    ∃ g : adelicUnitaryGroup E s,
      V.infiniteGradedCoords Y g ∈ gradedUnipotent X m (algebraMap E (InfiniteAdeleRing E) N) ∧
      V.finiteGradedCoords Y g ∈ gradedUnipotent X m (algebraMap E 𝔸ᶠ[E] N) ∧
      ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
          Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E)) =
        (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)).siegelTransvection
          (starRingEnd _) 1 x₁ (-y₁) (-(⅟2 * (star y₁ ⬝ᵥ
            gradedGram X m (algebraMap E (InfiniteAdeleRing E) N) *ᵥ y₁))) ∧
      ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) :
          Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) =
        (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)).siegelTransvection
          (starRingEnd _) 1 x₂ (-y₂) (-(⅟2 * (star y₂ ⬝ᵥ
            gradedGram X m (algebraMap E 𝔸ᶠ[E] N) *ᵥ y₂))) := by
  obtain ⟨u₁, hu₁, e₁⟩ := exists_mem_gradedUnipotent_val_eq_siegelTransvection
    (isHermitian_gradedGram_algebraMap V Y) hd hx₁ hy₁
  obtain ⟨u₂, hu₂, e₂⟩ := exists_mem_gradedUnipotent_val_eq_siegelTransvection
    (isHermitian_gradedGram_algebraMap V Y) hd hx₂ hy₂
  obtain ⟨g, rfl, rfl⟩ := V.exists_gradedCoords_eq Y u₁ u₂
  exact ⟨g, hu₁, hu₂, e₁, e₂⟩

end TauCeti.FramedHermitianSpace
