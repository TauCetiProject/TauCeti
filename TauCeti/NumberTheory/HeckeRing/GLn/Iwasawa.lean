/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.GroupTheory.GroupAction.Orbit.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The Iwasawa decomposition on `GL_m(K) ⧸ GL_m(O)`

Let `O` be a valuation subring of a field `K`, let `N` be the group of upper unitriangular matrices
and `T` the group of diagonal matrices in `GL_m(K)`, and let `x₀` be the base point of
`GL_m(K) ⧸ GL_m(O)`. The Iwasawa decomposition `GL_m(K) = N T GL_m(O)` says that every point can be
moved into the orbit `N x₀` by an element of `T`. This element is unique up to the diagonal matrices
in `GL_m(O)`: these are the elements of `T` which map some point of `N x₀` into `N x₀`, and they
then map every point of `N x₀` into it.

## Main results

* `HeckeRing.GLn.exists_diagonal_smul_mem_orbit`: existence.
* `HeckeRing.GLn.diagonal_smul_mem_orbit_iff`: uniqueness up to the diagonal matrices in `GL_m(O)`.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.2.
-/

public section

open Matrix MulAction TauCeti

namespace HeckeRing.GLn

variable {m K : Type*} [Fintype m] [LinearOrder m] [Field K] {O : ValuationSubring K}

local notation "x₀" => (QuotientGroup.mk (1 : GL m K) : GL m K ⧸ integralGL O K m)

/-- By the Iwasawa decomposition, every point can be moved into the `N`-orbit of the base point by a
diagonal matrix. -/
theorem exists_diagonal_smul_mem_orbit (x : GL m K ⧸ integralGL O K m) :
    ∃ t : m → Kˣ, GeneralLinearGroup.diagonal t • x ∈
      orbit (upperUnitriangularGroup m K) x₀ := by
  induction x using QuotientGroup.induction_on with | _ g
  obtain ⟨u, hu, t, σ, k, hk, rfl⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul O g
  refine ⟨t⁻¹, ⟨_, (Subgroup.mem_normalizer_iff''.1
    (UpperUnitriangularGroup.diagGL_mem_normalizer t) u).1 hu⟩, ?_⟩
  rw [map_inv]
  simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  refine QuotientGroup.eq.2 ?_
  simpa [mul_assoc] using
    mul_mem (permutationGL_mem_integralGL (R := O) σ) (Subgroup.map_le_range _ _ hk)

/-- A diagonal matrix maps a point of the `N`-orbit of the base point into this orbit exactly when
it is in `GL_m(O)`. -/
theorem diagonal_smul_mem_orbit_iff {x : GL m K ⧸ integralGL O K m}
    (hx : x ∈ orbit (upperUnitriangularGroup m K) x₀) (t : m → Kˣ) :
    GeneralLinearGroup.diagonal t • x ∈ orbit (upperUnitriangularGroup m K) x₀ ↔
      GeneralLinearGroup.diagonal t ∈ integralGL O K m := by
  constructor
  · obtain ⟨⟨u, hu⟩, rfl⟩ := hx
    rintro ⟨⟨v, hv⟩, hvu⟩
    have hle := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup (m := m)
      (R := K)
    -- `g` is an integral upper triangular matrix with diagonal `t`
    let g : upperTriangularGroup m K :=
      ⟨v, hle hv⟩⁻¹ * UpperTriangularGroup.diagonalHom t * ⟨u, hle hu⟩
    have hg : (g : GL m K) ∈ integralGL O K m := by
      simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hvu
      simpa [g, mul_assoc, UpperTriangularGroup.coe_diagonalHom] using QuotientGroup.eq.1 hvu
    have hdiag : UpperTriangularGroup.diag g = t := by
      simp [g, UpperTriangularGroup.diag_diagonalHom,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨v, hle hv⟩)).2 hv,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨u, hle hu⟩)).2 hu]
    have hg' := O.mem_range_map_algebraMap_iff_forall_apply_mem.1 hg
    have hentry (s : m → Kˣ) (hs : ∀ i, (s i : K) ∈ O) :
        ∀ i j, (GeneralLinearGroup.diagonal s : Matrix m m K) i j ∈ O := by
      rw [GeneralLinearGroup.coe_diagonal_apply]
      exact Set.mem_matrix.1
        ((Matrix.diagonal_mem_matrix_iff (S := (O : Set K)) (zero_mem O)).2 hs)
    refine O.mem_range_map_algebraMap_iff_forall_apply_mem.2
      ⟨hentry t fun i ↦ ?_, map_inv GeneralLinearGroup.diagonal t ▸ hentry t⁻¹ fun i ↦ ?_⟩
    · rw [← hdiag, UpperTriangularGroup.diag_apply_val]
      exact hg'.1 i i
    · rw [← hdiag, ← map_inv, UpperTriangularGroup.diag_apply_val, Subgroup.coe_inv]
      exact hg'.2 i i
  · intro ht
    have hfix : GeneralLinearGroup.diagonal t • x₀ = x₀ := by
      rwa [← mem_stabilizer_iff, stabilizer_quotient]
    have := Set.mem_image_of_mem (GeneralLinearGroup.diagonal t • ·) hx
    rwa [Subgroup.image_smul_orbit_of_mem_normalizer _
      (UpperUnitriangularGroup.diagGL_mem_normalizer t), hfix] at this

end HeckeRing.GLn
