/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Examples.Geometry.Lie.Subgroup.SelfAdjoint.GeneralLinear
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Overalgebra
import TauCeti.LinearAlgebra.Matrix.NonnegEigenspaces

/-!
# Subalgebras of `𝔤𝔩(n, ℝ)` containing the upper triangular matrices

For `G = GL(m, ℝ)` with `m` linearly ordered, `𝔞` the diagonal matrices and `H₀ = diag(d)` with `d`
strictly decreasing, the minimal parabolic subalgebra consists of the upper triangular matrices.
`Subgroup.IsMaximalAbelianSymmetric.exists_eq_nonnegEigenspaces_of_le` then says that every Lie
subalgebra of the real matrices containing the upper triangular ones is a block upper triangular
algebra: it is `{Z | ∀ i j, e i < e j → Z i j = 0}` for some `e : m → ℝ`, which is necessarily
decreasing. The blocks are the fibres of `e`.

For `m = Fin 3` and `e = (1, 1, -2)`, the subalgebra is the `(2, 1)`-block upper triangular one.
-/

public section

open Matrix

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.MinimalParabolic

/-- **Subalgebras containing the upper triangular matrices are block upper triangular**: a Lie
subalgebra of the real square matrices that contains every upper triangular matrix consists of the
`Z` with `Z i j = 0` whenever `e i < e j`, for some decreasing `e`. -/
theorem exists_antitone_forall_mem_iff {m : Type*} [Fintype m] [LinearOrder m]
    {𝔮 : LieSubalgebra ℝ (Matrix m m ℝ)}
    (h𝔮 : ∀ Z : Matrix m m ℝ, Z.BlockTriangular id → Z ∈ 𝔮) :
    ∃ e : m → ℝ, Antitone e ∧ ∀ Z, Z ∈ 𝔮 ↔ ∀ i j, e i < e j → Z i j = 0 := by
  have htop : (⊤ : Subgroup (GL m ℝ)).linearLieSubalgebra = ⊤ :=
    eq_top_iff.2 fun Z _ ↦ Subgroup.mem_linearLieSubalgebra_iff.2 (by simp)
  -- A strictly decreasing `d`.
  let d : m → ℝ := fun i ↦ -((Fintype.orderIsoFinOfCardEq m rfl).symm i : ℕ)
  have hd : StrictAnti d := fun i j hij ↦ by simpa [d] using hij
  obtain ⟨Y, hY, h⟩ := isMaximalAbelianSymmetric_diagonal.exists_eq_nonnegEigenspaces_of_le
    (fun _ _ ↦ by simp) (diagonal_mem_diagonalCartan d) (𝔮 := 𝔮) (by rw [htop]; exact le_top)
    fun Z hZ ↦ h𝔮 Z fun i j hij ↦ mem_nonnegEigenspaces_ad_diagonal_iff.1 hZ.2 i j (hd hij)
  obtain ⟨e, rfl⟩ : ∃ e, diagonal e = Y := ⟨_, (mem_diagonalCartan_iff_isDiag.1 hY).diagonal_diag⟩
  have hmem (Z : Matrix m m ℝ) : Z ∈ 𝔮 ↔ ∀ i j, e i < e j → Z i j = 0 := by
    rw [← LieSubalgebra.mem_toSubmodule, h, htop, ← mem_nonnegEigenspaces_ad_diagonal_iff]
    simp
  refine ⟨e, fun i j hij ↦ not_lt.1 fun hlt ↦ ?_, hmem⟩
  -- The matrix unit `E i j` is upper triangular, so it lies in `𝔮`.
  have h1 := (hmem _).1 (h𝔮 (single i j 1) fun a b hab ↦ single_apply_of_ne _ _ _ _ _ ?_) i j hlt
  · simp at h1
  · rintro ⟨rfl, rfl⟩
    exact hij.not_gt hab

end TauCeti.Examples.MinimalParabolic
