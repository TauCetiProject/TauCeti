/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice

/-!
# Images of lattices in the finite adeles under matrices over the number field

Let `E` be a number field, `𝔸_f` its finite adeles and `Ô` the integral ones. A matrix `η` over
`E` with independent columns (`η v = 0` only for `v = 0`) maps a lattice `L` of rank `r` in
`𝔸_f^κ` to a lattice `η L` of rank `r` in `𝔸_f^ι`: a basis `x a` of `L` is sent to the basis
`(η x) a` of `η L`. If `E` is a CM field and `η` is an isometry of the standard hermitian form,
`ηᴴ η = 1`, then `η L` has the discriminant of `L`, since `(η x)ᴴ (η x) = xᴴ x`.

## Main declarations

* `NumberField.FiniteAdeleRing.map_mulVecLin_span_col`: the image of the `Ô`-span of the columns
  of `B` under `A` is the `Ô`-span of the columns of `A B`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.map_mulVecLin`: a matrix over `E` with injective
  `mulVec` maps lattices of rank `r` to lattices of rank `r`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.latticeDiscriminant_map_mulVecLin`: an isometry
  `ηᴴ η = 1` over a CM field keeps the discriminant.

## Attribution

Adapted from `New.Filling.map_colLattice_finAdeleMatrix_mul`,
`New.Filling.IsLatticeOfRank.map_of_hasLeftInv`,
`New.Filling.IsLatticeOfRank.discriminant_map_of_unitary` and
`New.Filling.IsLatticeOfRank.map_of_unitary` in
`src/New/Spanning/RemainingTerms/Discriminants.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There `η`
is a square matrix with a left inverse; here it may be rectangular, with injective `mulVec`. The
source assumes a primitive root of unity of order `5040` in `E`; nothing here needs it.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] {κ ι : Type*} [Fintype κ] {r : ℕ}

/-- The image under `A` of the `Ô`-span of the columns of `B` is the `Ô`-span of the columns of
`A B`. -/
theorem map_mulVecLin_span_col {n : Type*} (A : Matrix ι κ 𝔸ᶠ[E]) (B : Matrix κ n 𝔸ᶠ[E]) :
    (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).map
        (A.mulVecLin.restrictScalars (integralAdeles (𝓞 E) E)) =
      Submodule.span (integralAdeles (𝓞 E) E) (Set.range (A * B).col) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2

omit [NumberField E] in
/-- A matrix with injective `mulVec` keeps the independence of the columns. -/
private theorem linearIndependent_col_mul {x : Matrix κ (Fin r) E} (hx : LinearIndependent E x.col)
    {η : Matrix ι κ E} (hη : Function.Injective η.mulVec) : LinearIndependent E (η * x).col := by
  have h_col : (η * x).col = η.mulVecLin ∘ x.col := by
    ext j : 1
    simp [col_mul_eq_mulVec_col]
  rw [h_col]
  exact hx.map' η.mulVecLin (LinearMap.ker_eq_bot.2 hη)

/-- **Images of lattices.** A matrix `η` over `E` with injective `mulVec` maps a lattice of rank
`r` in `𝔸_f^κ` to a lattice of rank `r` in `𝔸_f^ι`. -/
theorem IsLatticeOfRank.map_mulVecLin {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hL : IsLatticeOfRank r L) {η : Matrix ι κ E} (hη : Function.Injective η.mulVec) :
    IsLatticeOfRank r (L.map ((η.map (algebraMap E 𝔸ᶠ[E])).mulVecLin.restrictScalars
      (integralAdeles (𝓞 E) E))) := by
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  rw [map_mulVecLin_span_col, ← Matrix.mul_assoc, ← Matrix.map_mul]
  exact isLatticeOfRank_span_col (linearIndependent_col_mul hx hη) a

/-- **Isometries keep the discriminant.** Over a CM field `E`, a matrix `η` with `ηᴴ η = 1` maps a
lattice `L` of rank `r` in `𝔸_f^κ` to a lattice of rank `r` in `𝔸_f^ι` with the discriminant of
`L`. -/
theorem IsLatticeOfRank.latticeDiscriminant_map_mulVecLin [IsCMField E] [Fintype ι]
    [DecidableEq κ] {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hL : IsLatticeOfRank r L) {η : Matrix ι κ E} (hη : ηᴴ * η = 1) :
    IsCMField.latticeDiscriminant r (L.map ((η.map (algebraMap E 𝔸ᶠ[E])).mulVecLin.restrictScalars
      (integralAdeles (𝓞 E) E))) = IsCMField.latticeDiscriminant r L := by
  have h_inj : Function.Injective η.mulVec := fun v w h ↦ by
    simpa [mulVec_mulVec, hη] using congr_arg (ηᴴ *ᵥ ·) h
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  rw [map_mulVecLin_span_col, ← Matrix.mul_assoc, ← Matrix.map_mul,
    IsCMField.latticeDiscriminant_span_col_eq_genIndex_mul_prod
      (linearIndependent_col_mul hx h_inj),
    IsCMField.latticeDiscriminant_span_col_eq_genIndex_mul_prod hx, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ, hη, Matrix.one_mul]

end NumberField.FiniteAdeleRing
