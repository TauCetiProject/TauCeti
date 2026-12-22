/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The Hermitian Gram map

For a Hermitian matrix `J` the Gram matrix `Xᴴ J X` of the columns of a complex matrix `X` is
Hermitian, so `X ↦ Xᴴ J X` is a map `Matrix.IsHermitian.gram` into the real submodule
`selfAdjoint.submodule ℝ (Matrix m m ℂ)` of Hermitian matrices. It is continuous and measurable,
and it is invariant under left multiplication by matrices `g` with `star g * J * g = J`. The case
`J = 1` is `Matrix.hermitianGram`, `Y ↦ Yᴴ Y`, invariant under unitary matrices.

## Main declarations

* `Matrix.IsHermitian.gram hJ X`: the Gram matrix `Xᴴ J X`, as a Hermitian matrix.
* `Matrix.IsHermitian.preimage_gram`: the preimage of a set `S` under the Gram map is the set of
  matrices `X` with `Xᴴ J X ∈ S`.
* `Matrix.IsHermitian.gram_mul`: `hJ.gram (g * X) = hJ.gram X` if `star g * J * g = J`.
* `Matrix.hermitianGram Y`: the Gram matrix `Yᴴ Y`, as a Hermitian matrix.
* `Matrix.hermitianGram_unitary_mul`: `hermitianGram (u * Y) = hermitianGram Y` for `u` unitary.
-/

public section

namespace Matrix

variable {l m : Type*} [Fintype l]

/-- The Gram matrix `Xᴴ J X` of the columns of `X` for the Hermitian form `J`, as a point of the
Hermitian subspace. -/
def IsHermitian.gram {J : Matrix l l ℂ} (hJ : J.IsHermitian) (X : Matrix l m ℂ) :
    selfAdjoint.submodule ℝ (Matrix m m ℂ) :=
  ⟨Xᴴ * J * X, isHermitian_conjTranspose_mul_mul X hJ⟩

namespace IsHermitian

variable {J : Matrix l l ℂ} (hJ : J.IsHermitian)
include hJ

/-- The underlying matrix of `hJ.gram X` is `Xᴴ * J * X`. -/
@[simp] theorem coe_gram (X : Matrix l m ℂ) : (hJ.gram X : Matrix m m ℂ) = Xᴴ * J * X := (rfl)

/-- The preimage of a set `S` of Hermitian matrices under the Gram map is the set of matrices `X`
with `Xᴴ J X ∈ S`. -/
theorem preimage_gram (S : Set (selfAdjoint.submodule ℝ (Matrix m m ℂ))) :
    (hJ.gram : Matrix l m ℂ → _) ⁻¹' S = (fun X ↦ Xᴴ * J * X) ⁻¹' ((↑) '' S) := by
  conv_lhs => rw [← Set.preimage_image_eq S Subtype.coe_injective, ← Set.preimage_comp]
  simp only [Function.comp_def, hJ.coe_gram]

/-- The Gram map is invariant under left multiplication by a matrix `g` preserving the form,
`star g * J * g = J`. -/
theorem gram_mul {g : Matrix l l ℂ} (hg : star g * J * g = J) (X : Matrix l m ℂ) :
    hJ.gram (g * X) = hJ.gram X :=
  Subtype.ext <| by
    simpa only [coe_gram] using conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := ℂ) hg X X

/-- The Gram map is continuous. -/
@[fun_prop] theorem continuous_gram : Continuous (hJ.gram : Matrix l m ℂ → _) :=
  (Continuous.matrix_mul (Continuous.matrix_mul (by fun_prop) continuous_const)
    continuous_id).subtype_mk _

/-- The Gram map is measurable: each entry of `Xᴴ J X` is a finite sum of products of entries of
`X` and constants. -/
@[fun_prop] theorem measurable_gram : Measurable (hJ.gram : Matrix l m ℂ → _) := by
  refine Measurable.subtype_mk (.of_eval fun a ↦ .of_eval fun b ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum _ fun i _ ↦ by fun_prop

end IsHermitian

variable [DecidableEq l]

/-- The Gram matrix `Yᴴ Y` of the columns of a complex matrix `Y`, as a Hermitian matrix: the Gram
map `IsHermitian.gram` of the form `1`. -/
def hermitianGram (Y : Matrix l m ℂ) : selfAdjoint.submodule ℝ (Matrix m m ℂ) :=
  isHermitian_one.gram Y

/-- The underlying matrix of `hermitianGram Y` is `Yᴴ * Y`. -/
@[simp] theorem coe_hermitianGram (Y : Matrix l m ℂ) :
    (hermitianGram Y : Matrix m m ℂ) = Yᴴ * Y := by
  rw [hermitianGram, IsHermitian.coe_gram, Matrix.mul_one]

/-- The Gram map is invariant under left multiplication by a unitary matrix. -/
theorem hermitianGram_unitary_mul {u : Matrix l l ℂ} (hu : u ∈ unitaryGroup l ℂ)
    (Y : Matrix l m ℂ) : hermitianGram (u * Y) = hermitianGram Y :=
  isHermitian_one.gram_mul (by rw [Matrix.mul_one, mem_unitaryGroup_iff'.1 hu]) Y

/-- The Gram map is continuous. -/
@[fun_prop] theorem continuous_hermitianGram :
    Continuous (hermitianGram : Matrix l m ℂ → _) :=
  isHermitian_one.continuous_gram

/-- The Gram map is measurable. -/
@[fun_prop] theorem measurable_hermitianGram :
    Measurable (hermitianGram : Matrix l m ℂ → _) :=
  isHermitian_one.measurable_gram

end Matrix
