/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Discriminants of isometric images of lattices in the finite adeles

Let `E` be a CM field, `𝔸_f` its finite adeles and `Ô` the integral ones. A matrix `η` over `E`
with injective `mulVec` maps a lattice `L` of rank `r` in `𝔸_f^κ` to a lattice `η L` of rank `r`
in `𝔸_f^ι` (`NumberField.FiniteAdeleRing.IsLatticeOfRank.map_mulVecLin`): a basis `x a` of `L` is
sent to the basis `(η x) a` of `η L`. If `η` is an isometry of the standard hermitian form,
`ηᴴ η = 1`, then `η L` has the discriminant of `L`, since `(η x)ᴴ (η x) = xᴴ x`.

## Main declarations

* `NumberField.FiniteAdeleRing.IsLatticeOfRank.latticeDiscriminant_map_mulVecLin`: an isometry
  `ηᴴ η = 1` keeps the discriminant.

## Attribution

Adapted from `New.Filling.IsLatticeOfRank.discriminant_map_of_unitary` and
`New.Filling.IsLatticeOfRank.map_of_unitary` in
`src/New/Spanning/RemainingTerms/Discriminants.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There `η`
is a square matrix; here it may be rectangular. The source assumes a primitive root of unity of
order `5040` in `E`; nothing here needs it.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {κ ι : Type*} [Fintype κ]
  [Fintype ι] {r : ℕ}

/-- **Isometries keep the discriminant.** Over a CM field `E`, if `η` is a matrix with `ηᴴ η = 1`
and `L` is a lattice of rank `r` in `𝔸_f^κ`, then the image `η L` in `𝔸_f^ι` has the discriminant
of `L`. (That `η L` is a lattice of rank `r` is `IsLatticeOfRank.map_mulVecLin`.) -/
theorem IsLatticeOfRank.latticeDiscriminant_map_mulVecLin [DecidableEq κ]
    {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hL : IsLatticeOfRank r L) {η : Matrix ι κ E} (hη : ηᴴ * η = 1) :
    IsCMField.latticeDiscriminant r (L.map ((η.map (algebraMap E 𝔸ᶠ[E])).mulVecLin.restrictScalars
      (integralAdeles (𝓞 E) E))) = IsCMField.latticeDiscriminant r L := by
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  rw [← span_col_mul, ← Matrix.mul_assoc, ← Matrix.map_mul,
    IsCMField.latticeDiscriminant_span_col_eq_genIndex_mul_prod
      (linearIndependent_col_mul hx (mulVec_injective_of_mul_eq_one hη)),
    IsCMField.latticeDiscriminant_span_col_eq_genIndex_mul_prod hx, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ, hη, Matrix.one_mul]

end NumberField.FiniteAdeleRing
