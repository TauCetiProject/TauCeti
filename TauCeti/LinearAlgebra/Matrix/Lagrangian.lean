/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Lagrangians of a matrix

Let `A` be a square matrix on `n` over a commutative ring with involution, and consider the
sesquilinear form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y` (`Matrix.toLinearMap₂'Aux (starRingEnd R)
(RingHom.id R) A`). A **Lagrangian** of `A` (`Matrix.IsLagrangian A L`) is a submodule `L` of
`R^n` equal to its orthogonal for this form.

The orthogonal of the column span of a frame `k : Matrix n p R` is the kernel of `kᴴ A`
(`Matrix.orthogonalBilin_range_mulVecLin`), so the column span of `k` is a Lagrangian exactly when
it is that kernel.

This is the matrix counterpart of `TauCeti.SignedHermitianSpace.IsLagrangian`, which asks for a
left-separating hermitian form; here no assumption is made on `A`. The form is taken as
`Matrix.toLinearMap₂'Aux` rather than `Matrix.toLinearMapₛₗ₂'`, which is the same map but needs
`DecidableEq n` (as Mathlib does for `Matrix.toBilin'Aux`).

## Main definitions

* `Matrix.IsLagrangian A L`: `L` is equal to its orthogonal for the form of `A`.

## Main results

* `Matrix.orthogonalBilin_range_mulVecLin`: the orthogonal of the column span of `k` is the kernel
  of `kᴴ A`.
* `Matrix.IsLagrangian.mem_iff`: a vector lies in a Lagrangian `L` exactly when it is orthogonal
  to `L`.
-/

public section

open Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n p : Type*} [Fintype n] [Fintype p]

namespace Matrix

/-- The form of `A` is `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
@[simp]
theorem toLinearMap₂'Aux_star_apply (A : Matrix n n R) (x y : n → R) :
    toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A x y = star x ⬝ᵥ A *ᵥ y := by
  classical
  rw [toLinearMapₛₗ₂'_aux_eq (R := R), toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]

/-- **The orthogonal of the column span of a frame**: a vector `y` is orthogonal to the columns of
`k` for the form of `A` exactly when `kᴴ A y = 0`. -/
theorem orthogonalBilin_range_mulVecLin (A : Matrix n n R) (k : Matrix n p R) :
    (LinearMap.range k.mulVecLin).orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R)
      (RingHom.id R) A) = LinearMap.ker (kᴴ * A).mulVecLin := by
  ext y
  simp only [Submodule.mem_orthogonalBilin, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, mulVecLin_apply,
    toLinearMap₂'Aux_star_apply, star_mulVec_dotProduct, mulVec_mulVec, LinearMap.mem_ker]
  -- Test against `star w` for every `w`.
  exact ⟨fun h ↦ dotProduct_eq_zero_iff.1 fun w ↦ by rw [dotProduct_comm, ← h (star w), star_star],
    fun h a ↦ by rw [h, dotProduct_zero]⟩

/-- A **Lagrangian** of the matrix `A`: a submodule `L` of `R^n` equal to its orthogonal for the
form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
@[expose]
def IsLagrangian (A : Matrix n n R) (L : Submodule R (n → R)) : Prop :=
  L.orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A) = L

variable {A : Matrix n n R} {L : Submodule R (n → R)}

/-- `L` is a Lagrangian of `A` when `y ∈ L` exactly if `star x ⬝ᵥ A *ᵥ y = 0` for all `x ∈ L`. -/
theorem isLagrangian_iff :
    A.IsLagrangian L ↔ ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 := by
  simp only [IsLagrangian, SetLike.ext_iff, Submodule.mem_orthogonalBilin,
    toLinearMap₂'Aux_star_apply]
  exact forall_congr' fun _ ↦ Iff.comm

/-- A vector lies in a Lagrangian `L` exactly when it is orthogonal to `L`. -/
theorem IsLagrangian.mem_iff (hL : A.IsLagrangian L) {y : n → R} :
    y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 :=
  isLagrangian_iff.1 hL y

/-- The form of `A` vanishes on pairs of vectors of a Lagrangian. -/
theorem IsLagrangian.dotProduct_eq_zero (hL : A.IsLagrangian L) {x y : n → R} (hx : x ∈ L)
    (hy : y ∈ L) : star x ⬝ᵥ A *ᵥ y = 0 :=
  hL.mem_iff.1 hy x hx

end Matrix
