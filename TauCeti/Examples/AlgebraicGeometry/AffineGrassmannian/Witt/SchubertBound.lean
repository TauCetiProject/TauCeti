/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Checks for the bounded pieces of the functor of Witt vector lattices

For `GL_2` the coweight `(2, 0)` dominates `(1, 1)`. So `Gr_{≤(1, 1)}` is contained in
`Gr_{≤(2, 0)}`, and the lattice `diag(p, p)` lies in both. The inclusion is strict: over `𝔽_p` the
lattice `diag(p ^ 2, 1)` lies in the larger piece only.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian.SchubertWittLatticeExamples

open ProjectiveLattice

variable (p : ℕ) [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The dominance conditions for `(1, 1) ≤ (2, 0)`. -/
example : schubertWittLatticeSubfunctor p 2 ![1, 1] ≤ schubertWittLatticeSubfunctor p 2 ![2, 0] :=
  schubertWittLatticeSubfunctor_mono (by simp) fun k ↦ by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- `𝔽_p` is a coefficient ring. -/
theorem isReducedFpAlgebra_zmod : isReducedFpAlgebra p (CommRingCat.of (ZMod p)) :=
  isReducedFpAlgebra_iff.mpr ⟨inferInstanceAs (IsReduced (ZMod p)), ZMod.natCast_self p⟩

/-- The lattice `diag(p ^ 2, 1)` lies in `Gr_{≤(2, 0)}`. -/
example : (diagonal (fun i ↦ ((![2, 0] i : ℕ) : ℤ))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 (ZMod p))) :
        ProjectiveLattice (𝕎 (ZMod p)) _ (Fin 2 → Localization.Away (p : 𝕎 (ZMod p)))) ∈
    (schubertWittLatticeSubfunctor p 2 ![2, 0]).obj ⟨_, isReducedFpAlgebra_zmod p⟩ :=
  diagonal_mem_schubertWittLatticeSubfunctor _ _

/-- The lattice `diag(p ^ 2, 1)` does not lie in `Gr_{≤(1, 1)}`: its quotient is cyclic. -/
example : (diagonal (fun i ↦ ((![2, 0] i : ℕ) : ℤ))
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 (ZMod p))) :
        ProjectiveLattice (𝕎 (ZMod p)) _ (Fin 2 → Localization.Away (p : 𝕎 (ZMod p)))) ∉
    (schubertWittLatticeSubfunctor p 2 ![1, 1]).obj ⟨_, isReducedFpAlgebra_zmod p⟩ := by
  rw [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE,
    hasQuotientTypeLE_diagonal_iff (WittVector.irreducible p)]
  rintro ⟨-, h⟩
  simpa using h 1

end TauCeti.AffineGrassmannian.SchubertWittLatticeExamples
