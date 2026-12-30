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

/-!
# The Iwasawa decomposition on `GL_m(K) ⧸ GL_m(O)`

Let `O` be a valuation subring of a field `K`, let `N` be the group of upper unitriangular matrices
and `T` the group of diagonal matrices in `GL_m(K)`, and let `x₀` be the base point of
`GL_m(K) ⧸ GL_m(O)`. The Iwasawa decomposition `GL_m(K) = N T GL_m(O)` says that every point can be
moved into the orbit `N x₀` by an element of `T`. This element is unique up to the diagonal matrices
in `GL_m(O)`: these are the elements of `T` which map some point of `N x₀` into `N x₀`, and they
then map every point of `N x₀` into it. The uniqueness holds for
every homomorphism `R → K` of commutative rings in place of the inclusion of `O`.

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

/-- An upper unitriangular matrix with entries in the image of `R` lifts to an upper unitriangular
matrix over `R`. -/
private theorem mem_integralGL_of_mem_upperUnitriangularGroup {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] {g : GL m K} (hg : g ∈ upperUnitriangularGroup m K)
    (h : ∀ i j, (g : Matrix m m K) i j ∈ (algebraMap R K).range) : g ∈ integralGL R K m := by
  choose a ha using h
  replace hg := UpperUnitriangularGroup.mem_iff.1 hg
  let A : Matrix m m R := of fun i j ↦ if i < j then a i j else if i = j then 1 else 0
  have hA : A.IsUpperUnitriangular := (isUpperUnitriangular_iff _).2
    ⟨fun i j hij ↦ by simp [A, not_lt.2 (le_of_lt hij), ne_of_gt hij], fun i ↦ by simp [A]⟩
  refine mem_integralGL_iff.2 ⟨A, hA.isUnit_det, Matrix.ext fun i j ↦ ?_⟩
  obtain hij | rfl | hij := lt_trichotomy i j
  · simp [A, hij, ha]
  · simp [A, hg.apply_diag]
  · simp [A, not_lt.2 hij.le, hij.ne', hg.isUpperTriangular hij]

/-- A diagonal matrix maps a point of the `N`-orbit of the base point into this orbit exactly when
it is in `GL_m(R)`, the image of the invertible matrices over `R`. Here `R → K` can be any
homomorphism of commutative rings. -/
theorem diagonal_smul_mem_orbit_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {x : GL m K ⧸ integralGL R K m}
    (hx : x ∈ orbit (upperUnitriangularGroup m K) ((1 : GL m K) : GL m K ⧸ integralGL R K m))
    (t : m → Kˣ) :
    GeneralLinearGroup.diagonal t • x ∈
        orbit (upperUnitriangularGroup m K) ((1 : GL m K) : GL m K ⧸ integralGL R K m) ↔
      GeneralLinearGroup.diagonal t ∈ integralGL R K m := by
  constructor
  · obtain ⟨⟨u, hu⟩, rfl⟩ := hx
    rintro ⟨⟨v, hv⟩, hvu⟩
    have hle := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup (m := m)
      (R := K)
    -- `g` is an integral upper triangular matrix with diagonal `t`
    let g : upperTriangularGroup m K :=
      ⟨v, hle hv⟩⁻¹ * UpperTriangularGroup.diagonalHom t * ⟨u, hle hu⟩
    have hg : (g : GL m K) ∈ integralGL R K m := by
      simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hvu
      simpa [g, mul_assoc, UpperTriangularGroup.coe_diagonalHom] using QuotientGroup.eq.1 hvu
    have hdiag : UpperTriangularGroup.diag g = t := by
      simp [g, UpperTriangularGroup.diag_diagonalHom,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨v, hle hv⟩)).2 hv,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨u, hle hu⟩)).2 hu]
    have hentry {h : GL m K} (hh : h ∈ integralGL R K m) (i j : m) :
        (h : Matrix m m K) i j ∈ (algebraMap R K).range := by
      obtain ⟨A, rfl⟩ := hh
      exact ⟨_, (GeneralLinearGroup.map_apply _ i j A).symm⟩
    -- `t⁻¹ g` is upper unitriangular with entries in the image of `R`, so it is integral too
    have hw : (GeneralLinearGroup.diagonal t)⁻¹ * (g : GL m K) ∈ integralGL R K m := by
      have huni := (UpperTriangularGroup.diag_eq_one_iff
        (g := (UpperTriangularGroup.diagonalHom t)⁻¹ * g)).1
          (by simp [hdiag, UpperTriangularGroup.diag_diagonalHom])
      rw [Subgroup.coe_mul, Subgroup.coe_inv, UpperTriangularGroup.coe_diagonalHom] at huni
      refine mem_integralGL_of_mem_upperUnitriangularGroup huni fun i j ↦ ?_
      rw [← map_inv, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul]
      refine mul_mem ?_ (hentry hg i j)
      rw [← hdiag, ← map_inv, UpperTriangularGroup.diag_apply_val, Subgroup.coe_inv]
      exact hentry (inv_mem hg) i i
    simpa using mul_mem hg (inv_mem hw)
  · intro ht
    have hfix : GeneralLinearGroup.diagonal t • ((1 : GL m K) : GL m K ⧸ integralGL R K m) =
        ((1 : GL m K) : GL m K ⧸ integralGL R K m) := by
      rwa [← mem_stabilizer_iff, stabilizer_quotient]
    have := Set.mem_image_of_mem (GeneralLinearGroup.diagonal t • ·) hx
    rwa [Subgroup.image_smul_orbit_of_mem_normalizer _
      (UpperUnitriangularGroup.diagGL_mem_normalizer t), hfix] at this

end HeckeRing.GLn
