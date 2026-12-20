/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.Eigenspace.Binomial

/-!
# The integral lattice in a rational coordinate space

For a finite index type `ι`, this file packages the standard integral lattice in `ι → ℚ`: the
`ℤ`-span of the coordinate vectors. It records its coordinatewise membership criterion and its
canonical basis. These declarations are shared by the standard Chevalley carriers and the Geck
module instead of rebuilding the same restricted-scalars basis in each construction.

## Main declarations

* `TauCeti.coordinateLattice`: the `ℤ`-span of the standard basis of `ι → ℚ`.
* `TauCeti.mem_coordinateLattice_iff`: membership means that every coordinate is integral.
* `TauCeti.basisFun_mem_coordinateLattice` and `TauCeti.coordinateLatticeBasis`: the standard
  coordinate vectors and basis over `ℤ`.
* `Matrix.intCast_mulVec_coordinateLatticeBasis_eq_sum`: an integral matrix sends a
  coordinate-lattice basis vector to the combination of basis vectors given by its column.
* `TauCeti.apply_coordinateLatticeBasis_eq_sum_of_forall_apply_eq_mulVec`: an endomorphism
  represented by an integer matrix has that matrix in the coordinate-lattice basis.
-/

public section

open scoped Matrix

namespace TauCeti

universe u

variable (ι : Type u) [Finite ι]

attribute [local instance] TauCeti.moduleNNRat

/-- The standard integral lattice in the rational coordinate space `ι → ℚ`. -/
noncomputable def coordinateLattice : Submodule ℤ (ι → ℚ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℚ ι))

/-- A rational coordinate vector lies in the standard lattice exactly when every coordinate is
an integer. -/
@[simp] theorem mem_coordinateLattice_iff {v : ι → ℚ} :
    v ∈ coordinateLattice ι ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = v i := by
  rw [coordinateLattice, Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, algebraMap_int_eq, Int.coe_castRingHom, Set.mem_range]

/-- Every standard coordinate basis vector lies in the coordinate lattice. -/
theorem basisFun_mem_coordinateLattice (i : ι) :
    Pi.basisFun ℚ ι i ∈ coordinateLattice ι := by
  rw [coordinateLattice]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Binomial coefficients of an endomorphism preserve the coordinate lattice when every standard
coordinate vector is an eigenvector with an integer eigenvalue. -/
theorem ringChoose_end_apply_mem_coordinateLattice_of_apply_eq_intCast_smul
    {f : Module.End ℚ (ι → ℚ)} {weight : ι → ℤ}
    (heigen : ∀ i, f (Pi.basisFun ℚ ι i) = (weight i : ℚ) • Pi.basisFun ℚ ι i)
    (n : ℕ) {v : ι → ℚ} (hv : v ∈ coordinateLattice ι) :
    (Ring.choose f n) v ∈ coordinateLattice ι := by
  rw [coordinateLattice] at hv ⊢
  exact ringChoose_end_apply_mem_span_of_apply_eq_intCast_smul heigen n hv

/-- The standard coordinate vectors, regarded as a basis of the coordinate lattice over `ℤ`. -/
noncomputable def coordinateLatticeBasis :
    Module.Basis ι ℤ (coordinateLattice ι) :=
  (Pi.basisFun ℚ ι).restrictScalars ℤ

/-- A coordinate-lattice basis vector is the corresponding standard coordinate vector. -/
@[simp] theorem coe_coordinateLatticeBasis (i : ι) :
    ((coordinateLatticeBasis ι i : coordinateLattice ι) : ι → ℚ) = Pi.basisFun ℚ ι i := by
  unfold coordinateLatticeBasis coordinateLattice
  rw [Module.Basis.restrictScalars_apply]

/-- An integral matrix acts on a coordinate-lattice basis vector by its corresponding column. -/
theorem _root_.Matrix.intCast_mulVec_coordinateLatticeBasis_eq_sum {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n ℤ) (s : n) :
    M.map (Int.castRingHom ℚ) *ᵥ
        ((coordinateLatticeBasis n s : coordinateLattice n) : n → ℚ) =
      ∑ r, M r s • ((coordinateLatticeBasis m r : coordinateLattice m) : m → ℚ) := by
  classical
  rw [coe_coordinateLatticeBasis, Pi.basisFun_apply, Matrix.mulVec_single_one]
  ext a
  simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, coe_coordinateLatticeBasis,
    Pi.basisFun_apply, Pi.single_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · simp

/-- An endomorphism represented by an integral matrix has that matrix as its coordinate-lattice
basis expansion. -/
theorem apply_coordinateLatticeBasis_eq_sum_of_forall_apply_eq_mulVec [Fintype ι]
    (f : Module.End ℚ (ι → ℚ)) (X : Matrix ι ι ℤ)
    (hf : ∀ v, f v = X.map (Int.cast : ℤ → ℚ) *ᵥ v) (s : ι) :
    f ((coordinateLatticeBasis ι s : coordinateLattice ι) : ι → ℚ) =
      ∑ r, X r s •
        ((coordinateLatticeBasis ι r : coordinateLattice ι) : ι → ℚ) := by
  rw [hf]
  -- `X.map (Int.castRingHom ℚ)` is `X.map Int.cast` by definition of `Int.castRingHom`
  exact Matrix.intCast_mulVec_coordinateLatticeBasis_eq_sum X s

/-- Extending a coordinate-lattice basis coefficient to `ℚ` recovers the corresponding rational
coordinate. -/
@[simp] theorem intCast_coordinateLatticeBasis_repr (v : coordinateLattice ι) (i : ι) :
    ((coordinateLatticeBasis ι).repr v i : ℚ) = (v : ι → ℚ) i := by
  unfold coordinateLatticeBasis coordinateLattice at *
  rw [← eq_intCast (algebraMap ℤ ℚ) _, Module.Basis.restrictScalars_repr_apply,
    Pi.basisFun_repr]

/-- The standard coordinate lattice is finitely generated and spans its rational coordinate
space. -/
instance instIsFullLatticeCoordinateLattice : Submodule.IsFullLattice ℚ (coordinateLattice ι) where
  __ := Submodule.IsLattice.of_fg ℚ (by
    rw [coordinateLattice]
    exact Submodule.fg_span (Set.finite_range _))
  span_eq_top := by
    rw [coordinateLattice, Submodule.span_span_of_tower, (Pi.basisFun ℚ ι).span_eq]

end TauCeti
