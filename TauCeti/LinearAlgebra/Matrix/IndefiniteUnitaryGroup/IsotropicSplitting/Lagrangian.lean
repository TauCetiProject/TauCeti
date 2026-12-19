/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Lagrangian
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Existence
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Complete splittings and Lagrangians of a hermitian matrix

Let `A` be a hermitian matrix on `n`, the Gram matrix of the form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. A
**complete splitting** of `A` into `p` hyperbolic planes (`TauCeti.CompleteSplitting A p`) is an
isotropic splitting of `A` whose core is empty: dual isotropic frames `k, l : Matrix n p R` that
together span `R^n`, so that `|n| = 2 |p|`. A **Lagrangian** of `A` (`Matrix.IsLagrangian A L`) is
a submodule `L` of `R^n` equal to its own orthogonal for the form.

The span of the frame `k` of a complete splitting is a Lagrangian, its *Lagrangian*. Conversely,
over a field in which `2` is invertible and for `A` invertible, every Lagrangian `L` is the span of
the frame `k` of a complete splitting into `dim L` hyperbolic planes, and one such splitting is
chosen for each Lagrangian. The hypothesis on `2` is needed: over `𝔽₂` with the trivial involution
the line spanned by `(1, 1)` is a Lagrangian of the identity matrix on `𝔽₂²`, but no isotropic
vector is dual to `(1, 1)`. These are the complete splittings and Lagrangians along which the zero
terms of theta functions are taken in the Siegel–Weil formula.

The abstract notion `TauCeti.SignedHermitianSpace.IsLagrangian` needs a left-separating form, and
its complete splittings are isometries from a hyperbolic space. The matrix version here makes no
assumption on `A` and works with the frames of `TauCeti.IsotropicSplitting`, in which the zero
terms are computed; the two notions agree on `TauCeti.SignedHermitianSpace.ofMatrix A`
(`TauCeti.SignedHermitianSpace.isLagrangian_ofMatrix_iff`).

## Main definitions

* `TauCeti.CompleteSplitting A p`: the isotropic splittings of `A` along `p` with empty core.
* `Matrix.IsLagrangian A L`: `L` is equal to its own orthogonal for the form of `A`.
* `Matrix.IsLagrangian.chosenSplitting`: a complete splitting whose frame `k` spans a given
  Lagrangian.

## Main results

* `TauCeti.SignedHermitianSpace.isLagrangian_ofMatrix_iff`: the Lagrangians of `A` are those of
  the hermitian space `TauCeti.SignedHermitianSpace.ofMatrix A`.
* `TauCeti.CompleteSplitting.isLagrangian_range_k`: the frame `k` of a complete splitting spans a
  Lagrangian.
* `Matrix.IsLagrangian.exists_completeSplitting`: every Lagrangian is spanned by the frame `k` of a
  complete splitting.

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
  [DecidableEq p]

namespace TauCeti

/-- A **complete splitting** of the hermitian matrix `A` into `p` hyperbolic planes: an isotropic
splitting of `A` along `p` with empty core, that is dual isotropic frames `k, l : Matrix n p R`
spanning `R^n`. -/
abbrev CompleteSplitting (A : Matrix n n R) (p : Type*) [Fintype p] [DecidableEq p] : Type _ :=
  IsotropicSplitting A (1 : Matrix Empty Empty R) p

end TauCeti

namespace Matrix

/-- A **Lagrangian** of the matrix `A`: a submodule `L` of `R^n` equal to its own orthogonal for the
form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
def IsLagrangian (A : Matrix n n R) (L : Submodule R (n → R)) : Prop :=
  ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0

variable {A : Matrix n n R} {L : Submodule R (n → R)}

/-- `L` is a Lagrangian of `A` when `y ∈ L` exactly if `star x ⬝ᵥ A *ᵥ y = 0` for all `x ∈ L`. -/
theorem isLagrangian_iff :
    A.IsLagrangian L ↔ ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 :=
  Iff.rfl

end Matrix

namespace TauCeti

/-- The Lagrangians of a hermitian matrix `A` are those of the hermitian space `ofMatrix A`. -/
theorem SignedHermitianSpace.isLagrangian_ofMatrix_iff [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsHermitian) (hSep : A.SeparatingLeft) {L : Submodule R (n → R)} :
    (SignedHermitianSpace.ofMatrix A hA hSep).IsLagrangian L ↔ A.IsLagrangian L := by
  simp only [isLagrangian_iff, Matrix.isLagrangian_iff, SetLike.ext_iff,
    Submodule.mem_orthogonalBilin, ofMatrix_form_apply]
  exact forall_congr' fun _ ↦ Iff.comm

namespace CompleteSplitting

variable {A : Matrix n n R} (P : CompleteSplitting A p)

/-- The frame `k` of a complete splitting spans a Lagrangian: a vector orthogonal to `k` has no
component along `l`, and there is no core. -/
theorem isLagrangian_range_k : A.IsLagrangian (LinearMap.range P.k.mulVecLin) := by
  classical
  refine isLagrangian_iff.2 fun y ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨b, rfl⟩ x ⟨a, rfl⟩
    simp only [mulVecLin_apply, star_mulVec_dotProduct, mulVec_mulVec, ← Matrix.mul_assoc,
      P.gram_kk, zero_mulVec, dotProduct_zero]
  · have hl : P.lCoord *ᵥ y = 0 := funext fun j ↦ by
      have hj := h (P.k *ᵥ Pi.single j 1) ⟨_, mulVecLin_apply _ _⟩
      rwa [star_mulVec_dotProduct, mulVec_mulVec, ← P.lCoord_def, Pi.star_single, star_one,
        single_one_dotProduct] at hj
    have hι (w : Empty → R) : P.ι *ᵥ w = 0 := funext fun i ↦ by simp [mulVec, dotProduct]
    refine ⟨P.kCoord *ᵥ y, ?_⟩
    simpa [hl, hι] using
      P.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec y

end CompleteSplitting

end TauCeti

namespace Matrix.IsLagrangian

variable {K : Type*} [Field K] [StarRing K] [DecidableEq n] [Invertible (2 : K)]
  {A : Matrix n n K} {L : Submodule K (n → K)}

/-- **Every Lagrangian is the Lagrangian of a complete splitting.** For an invertible hermitian
matrix `A` over a field in which `2` is invertible, a Lagrangian `L` of `A` is spanned by the frame
`k` of a complete splitting of `A` into `dim L` hyperbolic planes. -/
theorem exists_completeSplitting (hA : A.IsHermitian) (huA : IsUnit A) (hL : A.IsLagrangian L) :
    ∃ P : TauCeti.CompleteSplitting A (Fin (Module.finrank K L)),
      LinearMap.range P.k.mulVecLin = L := by
  -- Take a left-invertible basis `k` of `L`. As `L` is its own orthogonal, the orthogonal of `k` is
  -- spanned by `k`, which is the hypothesis for extending `k` to a splitting with empty core.
  obtain ⟨k, k', hk'k, hrange⟩ := L.exists_matrix_mul_eq_one_range_mulVecLin_eq
  have mem_iff (y : n → K) : y ∈ L ↔ (kᴴ * A) *ᵥ y = 0 := by
    rw [isLagrangian_iff.1 hL y]
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h x hx ↦ ?_⟩
    · have hj := h (k *ᵥ Pi.single j 1) (hrange.le ⟨_, mulVecLin_apply _ _⟩)
      rwa [star_mulVec_dotProduct, mulVec_mulVec, Pi.star_single, star_one,
        single_one_dotProduct] at hj
    · obtain ⟨a, rfl⟩ := hrange.ge hx
      rw [mulVecLin_apply, star_mulVec_dotProduct, mulVec_mulVec, h, dotProduct_zero]
  have hkk : kᴴ * A * k = 0 := ext_iff_mulVec.2 fun b ↦ by
    simpa [mulVec_mulVec] using (mem_iff (k *ᵥ b)).1 (hrange.le ⟨b, mulVecLin_apply _ _⟩)
  obtain ⟨P, hPk, -⟩ := TauCeti.IsotropicSplitting.exists_of_perp_eq (A₀ := 1)
    (ι := (0 : Matrix n Empty K)) hA huA isUnit_one ⟨k', hk'k⟩ hkk (Subsingleton.elim _ _)
    fun y ↦ by simp [← mem_iff, ← hrange, eq_comm]
  exact ⟨P, by rw [hPk, hrange]⟩

/-- A complete splitting of `A` into `dim L` hyperbolic planes whose frame `k` spans the
Lagrangian `L`, chosen once. -/
def chosenSplitting (hA : A.IsHermitian) (huA : IsUnit A) (hL : A.IsLagrangian L) :
    TauCeti.CompleteSplitting A (Fin (Module.finrank K L)) :=
  (hL.exists_completeSplitting hA huA).choose

/-- The frame `k` of the chosen splitting spans the Lagrangian. -/
theorem range_k_chosenSplitting (hA : A.IsHermitian) (huA : IsUnit A) (hL : A.IsLagrangian L) :
    LinearMap.range (hL.chosenSplitting hA huA).k.mulVecLin = L :=
  (hL.exists_completeSplitting hA huA).choose_spec

end Matrix.IsLagrangian
