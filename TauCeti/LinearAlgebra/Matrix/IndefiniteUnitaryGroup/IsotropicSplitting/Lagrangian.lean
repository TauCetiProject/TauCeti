/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Existence
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The Lagrangians of complete splittings

Let `A` be a hermitian matrix on `n`, the Gram matrix of the form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. The
span of the frame `k` of a complete splitting of `A` (`Matrix.CompleteSplitting A p`) is a
Lagrangian of `A` (`Matrix.IsLagrangian`), the *Lagrangian* of the splitting.

Conversely, for `A` invertible and hermitian over a nontrivial commutative ring with involution in
which `2` is invertible, a left-invertible frame `k` whose span is a Lagrangian is the frame `k` of
a complete splitting. Over a field every Lagrangian `L` has such a frame, so `L` is the Lagrangian
of a complete splitting into `dim L` hyperbolic planes, and one such splitting is chosen for each
Lagrangian. These are the complete splittings and Lagrangians along which the zero terms of theta
functions are taken in the Siegel–Weil formula.

The hypothesis on `2` is needed: over `𝔽₂` with the trivial involution the line spanned by `(1, 1)`
is a Lagrangian of the identity matrix on `𝔽₂²`, but no isotropic vector is dual to `(1, 1)`.

## Main definitions

* `Matrix.CompleteSplitting.lagrangian`: the Lagrangian of a complete splitting, the span of `k`.
* `Matrix.IsLagrangian.chosenSplitting`: for an invertible hermitian `A` over a field in which `2`
  is invertible, a complete splitting whose Lagrangian is a given Lagrangian.

## Main results

* `Matrix.CompleteSplitting.isLagrangian_lagrangian`: the Lagrangian of a complete splitting is a
  Lagrangian.
* `Matrix.IsLagrangian.exists_completeSplitting_k_eq`: a left-invertible frame spanning a Lagrangian
  is the frame `k` of a complete splitting, for an invertible hermitian `A` over a nontrivial
  commutative ring in which `2` is invertible.
* `Matrix.IsLagrangian.exists_completeSplitting_lagrangian_eq`: for an invertible hermitian `A` over
  a field in which `2` is invertible, every Lagrangian is the Lagrangian of a complete splitting.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.CompleteSplitting`, `New.SiegelWeil.Lagrangian`,
`New.SiegelWeil.CompleteSplitting.lagrangian`, `New.SiegelWeil.Lagrangian.exists_completeSplitting`,
`New.SiegelWeil.Lagrangian.completeSplitting` and `New.SiegelWeil.Lagrangian.chosenSplitting`.
There they are stated for adelically framed hermitian spaces over a CM field, with the number of
planes chosen with the splitting; here they are stated for a hermitian matrix over a commutative
ring with involution, and the planes are indexed by `Fin (dim L)`.
-/

public section

noncomputable section

open Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n p : Type*} [Fintype n] [Fintype p]
  [DecidableEq p] {A : Matrix n n R}

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting A p)

/-- The **Lagrangian** of a complete splitting: the span of its frame `k`. -/
def lagrangian : Submodule R (n → R) :=
  LinearMap.range P.k.mulVecLin

theorem lagrangian_def : P.lagrangian = LinearMap.range P.k.mulVecLin :=
  (rfl)

/-- The Lagrangian of a complete splitting is a Lagrangian of `A`. -/
theorem isLagrangian_lagrangian : A.IsLagrangian P.lagrangian := by
  classical
  -- A vector orthogonal to `k` has no component along `l`, and there is no core.
  rw [isLagrangian_def, lagrangian_def]
  refine (orthogonalBilin_range_mulVecLin A P.k).trans (le_antisymm (fun y hy ↦ ?_) ?_)
  · have hl : P.lCoord *ᵥ y = 0 := by
      rw [P.lCoord_def, ← mulVecLin_apply, ← LinearMap.mem_ker]
      exact hy
    refine ⟨P.kCoord *ᵥ y, ?_⟩
    simpa [add_mulVec, ← mulVec_mulVec, hl] using congrArg (· *ᵥ y) P.k_mul_kCoord_add_l_mul_lCoord
  · rw [← mul_eq_zero_iff_range_mulVecLin_le_ker, P.gram_kk]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

/-- **A frame spanning a Lagrangian extends to a complete splitting.** For an invertible hermitian
matrix `A` over a nontrivial commutative ring in which `2` is invertible, a left-invertible frame
`k` whose span is a Lagrangian of `A` is the frame `k` of a complete splitting of `A`. -/
theorem exists_completeSplitting_k_eq [Nontrivial R] [Invertible (2 : R)] [DecidableEq n]
    {k : Matrix n p R} (hL : A.IsLagrangian (LinearMap.range k.mulVecLin)) (hA : A.IsHermitian)
    (huA : IsUnit A) (hk : ∃ k' : Matrix p n R, k' * k = 1) :
    ∃ P : Matrix.CompleteSplitting A p, P.k = k := by
  -- The orthogonal of `k`, the kernel of `kᴴ A`, is the span of `k`.
  have hker := (orthogonalBilin_range_mulVecLin A k).symm.trans (isLagrangian_def.1 hL)
  obtain ⟨P, hPk, -⟩ := TauCeti.IsotropicSplitting.exists_of_perp_eq (A₀ := 1)
    (ι := (0 : Matrix n Empty R)) hA huA isUnit_one hk
    (mul_eq_zero_iff_range_mulVecLin_le_ker.2 hker.ge) (Subsingleton.elim _ _) fun y ↦ by
      rw [← mulVecLin_apply, ← LinearMap.mem_ker, hker]
      simp [eq_comm]
  exact ⟨P, hPk⟩

variable {K : Type*} [Field K] [StarRing K] [DecidableEq n] [Invertible (2 : K)]
  {A : Matrix n n K} {L : Submodule K (n → K)}

/-- **Every Lagrangian is the Lagrangian of a complete splitting.** For an invertible hermitian
matrix `A` over a field in which `2` is invertible, a Lagrangian `L` of `A` is the Lagrangian of a
complete splitting of `A` into `dim L` hyperbolic planes. -/
theorem exists_completeSplitting_lagrangian_eq (hL : A.IsLagrangian L) (hA : A.IsHermitian)
    (huA : IsUnit A) :
    ∃ P : Matrix.CompleteSplitting A (Fin (Module.finrank K L)), P.lagrangian = L := by
  -- Take a left-invertible basis `k` of `L` and extend it.
  obtain ⟨k, k', hk'k, hrange⟩ := L.exists_matrix_mul_eq_one_range_mulVecLin_eq
  obtain ⟨P, rfl⟩ :=
    exists_completeSplitting_k_eq (by rw [hrange]; exact hL) hA huA ⟨k', hk'k⟩
  exact ⟨P, hrange⟩

/-- For an invertible hermitian matrix `A` over a field in which `2` is invertible, a complete
splitting of `A` into `dim L` hyperbolic planes whose Lagrangian is the Lagrangian `L`, chosen
once. -/
def chosenSplitting (hL : A.IsLagrangian L) (hA : A.IsHermitian) (huA : IsUnit A) :
    Matrix.CompleteSplitting A (Fin (Module.finrank K L)) :=
  (hL.exists_completeSplitting_lagrangian_eq hA huA).choose

/-- The Lagrangian of the chosen splitting is the given Lagrangian. -/
@[simp]
theorem lagrangian_chosenSplitting (hL : A.IsLagrangian L) (hA : A.IsHermitian)
    (huA : IsUnit A) : (hL.chosenSplitting hA huA).lagrangian = L :=
  (hL.exists_completeSplitting_lagrangian_eq hA huA).choose_spec

end Matrix.IsLagrangian
