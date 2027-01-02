/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The lattice of a matrix in a basis

Given a basis `ω : Basis ι A M` of an `A`-module `M` with `ι` finite, a matrix `H` with rows indexed
by `ι` and finitely many columns determines the `A`-submodule of `M` whose `ω`-coordinates form the
column span of `H`. For `A = ℤ` this is the lattice in `M` cut out by the integer matrix `H`.

## Main definitions

* `Module.Basis.latticeOfMatrix ω H`: the `A`-submodule spanned by the vectors whose
  `ω`-coordinates are the columns of the matrix `H`.

## Main results

* `Module.Basis.mem_latticeOfMatrix`, `Module.Basis.latticeOfMatrix_eq_iff`: membership in and
  equality with the lattice of `H`, read in `ω`-coordinates.
* `Module.Basis.latticeOfMatrix_eq_span`: the lattice of `H` is spanned by the vectors
  `∑ i, H i j • ω i`.
* `Module.Basis.forall_mul_mem_latticeOfMatrix_iff`: when `M` is an algebra, the lattice of `H`
  is stable under multiplication by `x` if and only if `M_x H = H X` for a matrix `X`, where `M_x`
  is the matrix of multiplication by `x` in `ω` (`Algebra.leftMulMatrix`).
* `Module.Basis.natCard_quotient_latticeOfMatrix`: for `A = ℤ` and a square matrix `H`, the index
  of the lattice of `H` in `M` is `|det H|`, and `0` (infinite index) when `det H = 0`.
-/

public section

open Matrix

namespace Module.Basis

variable {A M ι κ : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [Fintype ι] [Fintype κ]
  (ω : Basis ι A M)

/-- The *lattice* of a matrix `H` read in the basis `ω`: the `A`-submodule spanned by the vectors
`∑ i, H i j • ω i` whose `ω`-coordinates are the columns of `H`, see
`Module.Basis.latticeOfMatrix_eq_span`. -/
noncomputable def latticeOfMatrix (H : Matrix ι κ A) : Submodule A M :=
  (LinearMap.range H.mulVecLin).map (ω.equivFun.symm : (ι → A) →ₗ[A] M)

variable {ω} {H : Matrix ι κ A}

/-- A vector lies in the lattice of `H` if and only if its `ω`-coordinates are an `A`-linear
combination of the columns of `H`. -/
@[simp]
theorem mem_latticeOfMatrix {x : M} : x ∈ ω.latticeOfMatrix H ↔ ∃ c, H *ᵥ c = ω.equivFun x := by
  simp [latticeOfMatrix]

/-- The lattice of `H` is `N` if and only if the column lattice of `H` is the lattice of
`ω`-coordinates of `N`. -/
theorem latticeOfMatrix_eq_iff {N : Submodule A M} :
    ω.latticeOfMatrix H = N ↔
      LinearMap.range H.mulVecLin = N.map (ω.equivFun : M →ₗ[A] ι → A) := by
  rw [latticeOfMatrix, Submodule.map_symm_eq_iff, eq_comm]

variable (ω H) in
/-- The lattice of `H` is spanned by the vectors `∑ i, H i j • ω i` whose `ω`-coordinates are the
columns of `H`. -/
theorem latticeOfMatrix_eq_span :
    ω.latticeOfMatrix H = Submodule.span A (Set.range fun j ↦ ∑ i, H i j • ω i) := by
  rw [latticeOfMatrix, range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  congr 2
  ext j
  rw [Function.comp_apply, LinearEquiv.coe_toLinearMap, equivFun_symm_apply]
  simp

variable (ω) in
/-- The lattice of the identity matrix is the whole module. -/
@[simp]
theorem latticeOfMatrix_one [DecidableEq ι] : ω.latticeOfMatrix (1 : Matrix ι ι A) = ⊤ := by
  simp [latticeOfMatrix]

/-- The lattice of `H` is zero if and only if `H` is the zero matrix. -/
@[simp]
theorem latticeOfMatrix_eq_bot_iff : ω.latticeOfMatrix H = ⊥ ↔ H = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, latticeOfMatrix]⟩
  rw [latticeOfMatrix_eq_iff, Submodule.map_bot] at h
  ext i j
  have hj : H.col j = 0 := (Submodule.mem_bot A).mp (h ▸ H.col_mem_range_mulVecLin j)
  simpa using congrFun hj i

end Module.Basis

namespace Module.Basis

variable {A R ι κ : Type*} [CommSemiring A] [Semiring R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype κ]

/-- **Lattices stable under a multiplication.** Let `ω` be a basis of an `A`-algebra `R`, and let
`M_x` be the matrix of left multiplication by `x` in `ω` (`Algebra.leftMulMatrix`). The lattice of
`H` is stable under left multiplication by `x` if and only if `M_x H = H X` for some matrix `X`
over `A`. -/
theorem forall_mul_mem_latticeOfMatrix_iff (ω : Basis ι A R) (x : R) (H : Matrix ι κ A) :
    (∀ y ∈ ω.latticeOfMatrix H, x * y ∈ ω.latticeOfMatrix H) ↔
      ∃ X : Matrix κ κ A, Algebra.leftMulMatrix ω x * H = H * X := by
  have hcoord (y : R) : ω.equivFun (x * y) = Algebra.leftMulMatrix ω x *ᵥ ω.equivFun y := by
    simp [Algebra.leftMulMatrix_mulVec_repr]
  simp only [mem_latticeOfMatrix]
  constructor
  · intro h
    classical
    -- The image under `x` of the `j`-th column of `H` is the `j`-th column of `M_x H`.
    obtain ⟨X, hX⟩ := exists_mul_eq_of_range_le (L := H) (L' := Algebra.leftMulMatrix ω x * H)
      fun j ↦ by
        obtain ⟨c, hc⟩ := h (ω.equivFun.symm (H.col j))
          ⟨Pi.single j 1, by rw [LinearEquiv.apply_symm_apply, mulVec_single_one]⟩
        rw [hcoord, LinearEquiv.apply_symm_apply, ← mulVec_single_one, mulVec_mulVec] at hc
        rw [← mulVec_single_one]
        exact ⟨c, hc⟩
    exact ⟨X, hX.symm⟩
  · rintro ⟨X, hX⟩ y ⟨c, hc⟩
    exact ⟨X *ᵥ c, by rw [hcoord, ← hc, mulVec_mulVec, ← hX, ← mulVec_mulVec]⟩

end Module.Basis

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]

/-- **The index of the lattice of a square integer matrix** is the absolute value of its
determinant: for a `ℤ`-basis `ω` of `M`, the quotient of `M` by the lattice of `H` has `|det H|`
elements. When `det H = 0` both sides are `0`: the quotient is infinite. -/
theorem natCard_quotient_latticeOfMatrix (ω : Basis ι ℤ M) (H : Matrix ι ι ℤ) :
    Nat.card (M ⧸ ω.latticeOfMatrix H) = H.det.natAbs := by
  rw [← H.natCard_quotient_range_mulVecLin_eq_natAbs_det]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ ω.equivFun
    (latticeOfMatrix_eq_iff.mp rfl).symm).toEquiv

end Module.Basis
