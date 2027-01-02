/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Opposite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The Iwasawa decomposition relative to a pair of indices

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. For indices
`i ≠ j` let `u(x)` be the transvection with entry `x` at `(i, j)` and `v(x)` the one with entry `x`
at `(j, i)`. In the Iwasawa decomposition `y = n ϖ ^ μ κ` of an element of `GL_m(K)`, with `n` upper
unitriangular and `κ` in `GL_m(R)`, the entry of `n` at `(i, j)` is arbitrary if `i < j`. This file
moves it into a transvection with entry in `R`: every `y` is a product `n z κ`, where `n` has the
entry `0` at `(i, j)` and `z` is `u(c) ϖ ^ μ` or `v(ϖ c) ϖ ^ μ` with `c ∈ R`.

The other results are relations between transvections and matrices `π ^ μ`, modulo `GL_m(R)` on the
right. They hold for every commutative ring `R` and every commutative `R`-algebra `K` in which `ϖ`
has a unit `π` as its image.

## Main results

* `HeckeRing.GLn.exists_eq_mul_transvectionUnit_mul_diagonal_mul`: the decomposition above.
* `HeckeRing.GLn.exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq`: for `s` the
  permutation matrix of the transposition of `i` and `j`, the factorization of `s u(x) π ^ μ`.
* `HeckeRing.GLn.exists_transvectionUnit_mul_opposite_mul_diagonal`: the relation between opposite
  transvections with entries in `R`.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

section CommRing

variable {R K m : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m] [DecidableEq m]
  {ϖ : R} {π : Kˣ} {i j : m}

/-- For a unit `v` of `R` and `x = π ^ k v` with `k ≤ μ_i - μ_j`, the matrix `s u(x) π ^ μ` is
`u(x⁻¹) π ^ (μ + k (e_j - e_i))` up to an element of `GL_m(R)`. Here `s` is the permutation matrix
of the transposition of `i` and `j`, and `u` are the transvections at `(i, j)`. -/
theorem exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq
    (hπ : algebraMap R K ϖ = π) (hij : i ≠ j) {μ : m → ℤ} {k : ℤ} (hk : μ j + k ≤ μ i) (v : Rˣ) :
    ∃ κ ∈ integralGL R K m,
      permutationGL (Equiv.swap i j) * transvectionUnit hij
          (((π ^ k : Kˣ) : K) * algebraMap R K v) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) =
        transvectionUnit hij (((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ)) *
          GeneralLinearGroup.diagonal
            (fun l ↦ π ^ (μ + k • (Pi.single j 1 - Pi.single i 1) : m → ℤ) l) * κ := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  let w : Kˣ := π ^ k * Units.map (algebraMap R K : R →* K) v
  have hw : ((π ^ k : Kˣ) : K) * algebraMap R K v = w := by simp [w]
  have hw' : ((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) = ((w⁻¹ : Kˣ) : K) := by
    simp [w, mul_comm]
  set T := GeneralLinearGroup.map (algebraMap R K)
    (GeneralLinearGroup.diagonal (Pi.mulSingle i (-v⁻¹) * Pi.mulSingle j v))
  set D := GeneralLinearGroup.diagonal fun l ↦ π ^ μ l
  set D' := GeneralLinearGroup.diagonal
    fun l ↦ π ^ (μ + k • (Pi.single j 1 - Pi.single i 1) : m → ℤ) l
  set z := transvectionUnit hij.symm (algebraMap R K (ϖ ^ e * (v⁻¹ : Rˣ)))
  have hTD : T * D' = D' * T := by
    simp only [T, D', map_diagGL, ← map_mul, mul_comm]
  refine ⟨T * z, mul_mem ⟨_, rfl⟩ (transvectionUnit_algebraMap_mem_integralGL _ _), ?_⟩
  rw [hw, hw']
  calc permutationGL (Equiv.swap i j) * transvectionUnit hij (w : K) * D
      = transvectionUnit hij ((w⁻¹ : Kˣ) : K) *
          GeneralLinearGroup.diagonal (Pi.mulSingle i (-w⁻¹) * Pi.mulSingle j w) *
            (transvectionUnit hij.symm ((w⁻¹ : Kˣ) : K) * D) := by
        rw [permutationGL_swap_mul_transvectionUnit, mul_assoc]
    _ = transvectionUnit hij ((w⁻¹ : Kˣ) : K) *
          (GeneralLinearGroup.diagonal (Pi.mulSingle i (-w⁻¹) * Pi.mulSingle j w) * D) * z := by
        rw [← hw', transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow hπ hij.symm μ (d := e)
          (by omega)]
        simp only [D, z, mul_assoc]
    _ = transvectionUnit hij ((w⁻¹ : Kˣ) : K) * D' * (T * z) := by
        rw [diagGL_mulSingle_mul_diagGL_zpow i j μ k v rfl, hTD]
        simp only [mul_assoc]

/-- Let `x = π ^ k w` with `k < 0` for a unit `w` of `R`. Then `u(x) π ^ μ` is a product
`v(ϖ c) π ^ ν κ` with `c ∈ R` and `κ` in `GL_m(R)`, for the transvections `u` at `(i, j)` and `v` at
`(j, i)`. -/
private theorem exists_transvectionUnit_mul_diagonal_eq (hπ : algebraMap R K ϖ = π) (hij : i ≠ j)
    (μ : m → ℤ) {k : ℤ} (hk : k < 0) (v : Rˣ) :
    ∃ ν : m → ℤ, ∃ κ ∈ integralGL R K m, ∃ c : R,
      transvectionUnit hij (((π ^ k : Kˣ) : K) * algebraMap R K v) *
          GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) =
        transvectionUnit hij.symm (algebraMap R K (ϖ * c)) *
          GeneralLinearGroup.diagonal (fun l ↦ π ^ ν l) * κ := by
  by_cases hkμ : μ i ≤ k + μ j
  · -- the transvection can be moved to the right of `π ^ μ`
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkμ)
    refine ⟨μ, _, transvectionUnit_algebraMap_mem_integralGL hij (ϖ ^ d * v), 0, ?_⟩
    rw [transvectionUnit_zpow_mul_algebraMap_mul_diagGL_zpow hπ hij μ (d := d) (by omega)]
    simp
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
  obtain ⟨κ, hκ, h⟩ := exists_permutationGL_swap_mul_transvectionUnit_mul_diagonal_eq hπ hij.symm
    (μ := μ ∘ Equiv.swap j i) (k := k) (by simp; omega) v
  have hc : ((π ^ (-k) : Kˣ) : K) * algebraMap R K (v⁻¹ : Rˣ) =
      algebraMap R K (ϖ * (ϖ ^ r * (v⁻¹ : Rˣ))) := by
    rw [show -k = ((r + 1 : ℕ) : ℤ) by push_cast; omega, zpow_natCast, pow_succ']
    simp [hπ, mul_assoc]
  rw [hc] at h
  refine ⟨μ ∘ Equiv.swap j i + k • (Pi.single i 1 - Pi.single j 1),
    κ * permutationGL (Equiv.swap j i), mul_mem hκ (permutationGL_mem_integralGL _),
    ϖ ^ r * (v⁻¹ : Rˣ), ?_⟩
  rw [← mul_assoc, ← h, ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij.symm]
  simp only [mul_assoc]
  rw [permutationGL_mul_diagGL]
  simp

/-- The relation between opposite transvections with entries in `R`, moved past a diagonal matrix:
if `γ = 1 + a b` is a unit, then `x_{pq}(a) x_{qp}(b) π ^ μ` is `x_{qp}(γ⁻¹ b) x_{pq}(γ a) π ^ μ` up
to an element of `GL_m(R)` which does not depend on `μ`. -/
theorem exists_transvectionUnit_mul_opposite_mul_diagonal {p q : m} (hpq : p ≠ q) {a b : R}
    {γ : Rˣ} (hγ : (γ : R) = 1 + a * b) :
    ∃ κ ∈ integralGL R K m, ∀ μ : m → ℤ,
      transvectionUnit hpq (algebraMap R K a) * (transvectionUnit hpq.symm (algebraMap R K b) *
          GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) =
        transvectionUnit hpq.symm (algebraMap R K ((γ⁻¹ : Rˣ) * b)) *
          (transvectionUnit hpq (algebraMap R K (γ * a)) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) * κ := by
  refine ⟨_, diagonal_unitsMap_mem_integralGL (Pi.mulSingle p γ * Pi.mulSingle q γ⁻¹), fun μ ↦ ?_⟩
  set d : m → Kˣ := fun l ↦ Units.map (algebraMap R K : R →* K)
    ((Pi.mulSingle p γ * Pi.mulSingle q γ⁻¹ : m → Rˣ) l)
  have h := transvectionUnit_mul_opposite hpq (algebraMap R K a) (algebraMap R K b)
    (Units.map (algebraMap R K : R →* K) γ) (by simp [hγ]) d (by simp [d, hpq])
    (by simp [d, hpq.symm]) fun l hlp hlq ↦ by simp [d, hlp, hlq]
  have hconj : GeneralLinearGroup.diagonal d * transvectionUnit hpq
      (((Units.map (algebraMap R K : R →* K) γ)⁻¹ : Kˣ) * algebraMap R K a) =
        transvectionUnit hpq (algebraMap R K (γ * a)) * GeneralLinearGroup.diagonal d := by
    rw [transvectionUnit_mul_diagGL]
    congr 2
    simp [d, hpq, hpq.symm, mul_assoc, mul_comm, ← map_mul]
  have hcomm : GeneralLinearGroup.diagonal d * GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) =
      GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l) * GeneralLinearGroup.diagonal d := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [← mul_assoc, h, mul_assoc (transvectionUnit _ _) (GeneralLinearGroup.diagonal d), hconj]
  simp only [mul_assoc, hcomm]
  simp

end CommRing

/-- **The Iwasawa decomposition relative to a pair `i ≠ j`.** Every matrix is a product `n * z * κ`,
where `n` is upper unitriangular with vanishing entry at `(i, j)`, `κ` lies in `GL_m(R)`, and `z` is
`u(c) ϖ ^ μ` or `v(ϖ c) ϖ ^ μ` with `c ∈ R`. Here `u` and `v` are the transvections at `(i, j)` and
at `(j, i)`. For `j < i` this is the Iwasawa decomposition itself, with `c = 0`. -/
theorem exists_eq_mul_transvectionUnit_mul_diagonal_mul {R K m : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype m]
    [LinearOrder m] {ϖ : R} {π : Kˣ} {i j : m} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) (y : GL m K) :
    ∃ n ∈ upperUnitriangularGroup m K, (n : Matrix m m K) i j = 0 ∧ ∃ μ : m → ℤ,
      ∃ κ ∈ integralGL R K m, ∃ c : R,
        y = n * (transvectionUnit hij (algebraMap R K c) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) * κ ∨
          y = n * (transvectionUnit hij.symm (algebraMap R K (ϖ * c)) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) * κ := by
  obtain ⟨u, hu, μ, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ y
  rcases hij.lt_or_gt with hlt | hlt
  swap
  · exact ⟨u, hu, (UpperUnitriangularGroup.mem_iff.1 hu).isUpperTriangular hlt, μ, κ, hκ, 0,
      .inl (by simp)⟩
  obtain ⟨n, hn, hn0, hun⟩ := UpperUnitriangularGroup.exists_eq_mul_transvectionUnit hlt hu
  refine ⟨n, hn, hn0, ?_⟩
  set z := (u : Matrix m m K) i j
  rw [hun]
  rcases eq_or_ne z 0 with hz | hz
  · exact ⟨μ, κ, hκ, 0, .inl (by simp [hz])⟩
  obtain ⟨k, v, hk⟩ := IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap hϖ
    hπ.symm (Units.mk0 z hz)
  replace hk : z = ((π ^ k : Kˣ) : K) * algebraMap R K v := by
    simpa only [Units.val_mk0, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] using
      congrArg Units.val hk
  by_cases h₀ : 0 ≤ k
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    refine ⟨μ, κ, hκ, ϖ ^ k * v, .inl ?_⟩
    rw [hk]
    simp [hπ, mul_assoc]
  obtain ⟨ν, κ', hκ', c, h⟩ :=
    exists_transvectionUnit_mul_diagonal_eq hπ hij μ (not_le.1 h₀) v
  refine ⟨ν, κ' * κ, mul_mem hκ' hκ, c, .inr ?_⟩
  rw [hk, mul_assoc n, h]
  simp only [mul_assoc]

end HeckeRing.GLn
