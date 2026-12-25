/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Coordinate action and diagonal stabilizers of unitary matrices

`Matrix.UnitaryGroup.toLinearEquiv_apply` describes the linear equivalence associated to a unitary
matrix by its matrix-vector action, and `Matrix.UnitaryGroup.toGL_smul` says that the image of a
unitary matrix in the general linear group acts on vectors by matrix multiplication.
`Matrix.UnitaryGroup.coe_nonsing_inv` says that the matrix inverse of a unitary matrix is its
conjugate transpose, and `Matrix.UnitaryGroup.coe_mul_mul_inv` that conjugation in the unitary group
is conjugation by an invertible matrix, so that it preserves the characteristic polynomial
(`Matrix.UnitaryGroup.charpoly_mul_mul_inv`).
`Matrix.UnitaryGroup.apply_zero_zero_mem_unitary` says that the single entry of a `1 × 1` unitary
matrix is unitary; its inverse is then its conjugate
(`Matrix.UnitaryGroup.apply_zero_zero_inv_eq_star`).
`Matrix.permMatrix_mem_unitary` records that permutation matrices over a possibly noncommutative
star semiring are unitary. Accordingly
`Matrix.permutationUnitary` is `Matrix.permMatrixHom` with values in the unitary matrices.

`Matrix.mem_unitary_iff_conjTranspose` characterizes `unitary (Matrix n n R)` via the conjugate
transpose over any star semiring; over the same semirings
`Matrix.transpose_invOf_eq_map_star_of_mem_unitary` and
`Matrix.map_star_invOf_eq_transpose_of_mem_unitary` say that the transpose of the inverse of a
unitary matrix is its entrywise conjugate, and that the entrywise conjugate of the inverse is its
transpose. Over a commutative star semiring, congruence `F ↦ V * F * Vᵀ` by a unitary matrix keeps
`F * F.map star` scalar (`Matrix.mul_mul_transpose_mul_map_star_mem_range_scalar`, and the
instance `Matrix.fact_mul_mul_transpose_mul_map_star_mem_range_scalar` for the corresponding `Fact`
under `Fact (V ∈ unitary (Matrix n n R))`).
`Matrix.conjTranspose_mul_mul_mem_unitary` transfers unitarity along a possibly rectangular matrix
whose conjugate transpose is a two-sided inverse, and
`Matrix.mul_mem_unitary_of_mul_conjTranspose_eq_conjTranspose_mul` says that a coisometry `V`
after an isometry `Y` with `Y Yᴴ = Vᴴ V` is unitary.
`Matrix.conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg` gives the conjugate-transpose identity
`Bᴴ * (1 + a • B) = -B` for a rescaled difference `B = v • (γ - 1)` when `γᴴ * γ = 1`,
`a * v * v = v`, and `star v = v`; `Matrix.conjTranspose_mul_one_add_smul_eq_neg` descends it to a
matrix `Y` over `O` with `ι Y = v • (γ - 1)` along an injective star-compatible `ι : O → R`.
`Matrix.star_dvd_sub_one_apply_of_mem_unitary` turns a congruence of one row of a unitary
matrix with the row of `1` modulo `p` into the same congruence of the column modulo `star p`.
`Matrix.map_mem_unitary` says that a star-preserving ring homomorphism applied entrywise preserves
unitary matrices, and `Matrix.map_mem_unitary_iff` that an injective one also reflects them;
`Matrix.UnitaryGroup.conj` packages entrywise star conjugation as a multiplicative involution
of `unitaryGroup n R` (compatible with `Unitary.toUnits` via `Matrix.UnitaryGroup.toUnits_conj`).
`Matrix.exists_conj_mem_unitaryGroup_map_star` says that if a matrix `M` is conjugate in
`GL n R` to a unitary matrix, then so is its entrywise conjugate.

`Matrix.UnitaryGroup.detUnitary` is the determinant of a unitary matrix, as a monoid morphism
to the unitary scalars, and `Matrix.UnitaryGroup.det_toUnits` identifies
`GeneralLinearGroup.det (Unitary.toUnits u)` with `Unitary.toUnits (detUnitary u)`.

`Matrix.diagonal_update_one_mem_unitary_iff` says that a diagonal matrix with all diagonal entries
`1` except one is unitary exactly when that entry is. Multiplying one column `j` of a unitary
matrix `A` by `star (det A)` therefore keeps it unitary and makes its determinant
`det A * star (det A) = 1`: this is `Matrix.UnitaryGroup.toSpecialUnitaryAt j A`, a special unitary
matrix with the same columns as `A` away from `j`
(`Matrix.UnitaryGroup.toSpecialUnitaryAt_mulVec_single`).

`Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup` says that a unitary matrix preserves
the Hermitian dot product `star x ⬝ᵥ y`. A product of matrices `M` with `Mᴴ * M = 1` is unitary
(`Matrix.list_prod_mem_unitaryGroup`). A matrix `Q` with `Qᴴ (c • 1) Q = c • 1` for a nonzero
scalar `c` is unitary (`Matrix.mem_unitaryGroup_of_conjTranspose_mul_smul_one_mul`).
Conjugation by a unitary matrix preserves the characteristic polynomial
(`Matrix.charpoly_unitary_conj`) and, in the bundled form `Unitary.conjStarAlgAut` and over any
commutative star semiring, the trace (`Matrix.trace_conjStarAlgAut`).

For a diagonal with distinct entries, two unitary frames give the same conjugate exactly
when their relative frame is diagonal. This is the sign ambiguity for orthogonal frames
and the phase ambiguity for complex unitary frames in Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), §4.1.

`Matrix.conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg` is adapted from
`New.star_smul_sub_one_mul_one_add_smul_eq_neg` in
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
`Matrix.star_dvd_sub_one_apply_of_mem_unitary` is adapted from TauCetiProject/TauCeti#48928 by
sqrt-of-2, after `New.Grading.inclXFin_mem_stdLevel` in
`grh/src/New/UpperBound/Seesaw/GluedLevel.lean` of grh-lean (revision `72fead1`).
`Matrix.exists_conj_mem_unitaryGroup_map_star` is adapted from the proof of
`New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm` in
`src/Lib/Shimura/HeckeTower/HeckeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

universe u v

namespace Matrix.UnitaryGroup

variable {R : Type u} [CommRing R] [StarRing R]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The linear equivalence associated to a unitary matrix acts by matrix-vector
multiplication. -/
@[simp]
theorem toLinearEquiv_apply (U : Matrix.unitaryGroup n R) (x : n → R) :
    Matrix.UnitaryGroup.toLinearEquiv U x = Matrix.toLin' (U : Matrix n n R) x := rfl

/-- The matrix inverse `Matrix.nonsing_inv` of a unitary matrix is its conjugate transpose. -/
@[simp]
theorem coe_nonsing_inv (U : unitaryGroup n R) : (U : Matrix n n R)⁻¹ = star (U : Matrix n n R) :=
  Matrix.inv_eq_left_inv (star_mul_self U)

/-- As a matrix, the conjugate `V U V⁻¹` in the unitary group is the conjugate of `U` by the
invertible matrix `V`. This is the form in which invariants of matrices under conjugation, such as
`Matrix.charpoly_units_conj`, apply to unitary matrices. -/
theorem coe_mul_mul_inv (V U : unitaryGroup n R) :
    ((V * U * V⁻¹ : unitaryGroup n R) : Matrix n n R) =
      (Unitary.toUnits V).val * U * (Unitary.toUnits V).val⁻¹ := by
  rw [← coe_units_inv, ← map_inv, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
    Submonoid.coe_mul, Submonoid.coe_mul]

/-- Conjugation in the unitary group preserves the characteristic polynomial. -/
theorem charpoly_mul_mul_inv (V U : unitaryGroup n R) :
    ((V * U * V⁻¹ : unitaryGroup n R) : Matrix n n R).charpoly = (U : Matrix n n R).charpoly := by
  rw [coe_mul_mul_inv, charpoly_units_conj]

/-- A unitary matrix acts on vectors, through the general linear group, by matrix
multiplication. -/
@[simp]
theorem toGL_smul (A : unitaryGroup n R) (v : n → R) : toGL A • v = (A : Matrix n n R) *ᵥ v :=
  (rfl)

/-- The single entry of a `1 × 1` unitary matrix is unitary. -/
theorem apply_zero_zero_mem_unitary (a : unitaryGroup (Fin 1) R) :
    (a : Matrix (Fin 1) (Fin 1) R) 0 0 ∈ unitary R :=
  Unitary.mem_iff_star_mul_self.2 <| by
    simpa [Matrix.mul_apply] using congrFun (congrFun (UnitaryGroup.star_mul_self a) 0) 0

/-- The inverse of the single entry of a `1 × 1` unitary matrix is its conjugate. -/
theorem apply_zero_zero_inv_eq_star {K : Type*} [Field K] [StarRing K]
    (a : unitaryGroup (Fin 1) K) :
    ((a : Matrix (Fin 1) (Fin 1) K) 0 0)⁻¹ = star ((a : Matrix (Fin 1) (Fin 1) K) 0 0) :=
  inv_eq_of_mul_eq_one_left <| Unitary.star_mul_self_of_mem (apply_zero_zero_mem_unitary a)

end Matrix.UnitaryGroup

namespace Matrix

/-- Over any star semiring, a square matrix belongs to `unitary (Matrix n n R)` if and only if its
conjugate transpose is a two-sided inverse. -/
theorem mem_unitary_iff_conjTranspose {R n : Type*} [Semiring R] [StarRing R]
    [Fintype n] [DecidableEq n] {U : Matrix n n R} :
    U ∈ unitary (Matrix n n R) ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]

/-- The transpose of the inverse of a unitary matrix `V` is the entrywise conjugate of `V`. -/
theorem transpose_invOf_eq_map_star_of_mem_unitary {R n : Type*} [Semiring R] [StarRing R]
    [Fintype n] [DecidableEq n] {V : Matrix n n R} [Invertible V]
    (hV : V ∈ unitary (Matrix n n R)) :
    (⅟V)ᵀ = V.map star := by
  rw [invOf_eq_right_inv (Unitary.mul_star_self_of_mem hV), star_eq_conjTranspose,
    conjTranspose_transpose]

/-- The entrywise conjugate of the inverse of a unitary matrix `V` is the transpose of `V`. -/
theorem map_star_invOf_eq_transpose_of_mem_unitary {R n : Type*} [Semiring R] [StarRing R]
    [Fintype n] [DecidableEq n] {V : Matrix n n R} [Invertible V]
    (hV : V ∈ unitary (Matrix n n R)) :
    (⅟V).map star = Vᵀ := by
  rw [invOf_eq_right_inv (Unitary.mul_star_self_of_mem hV), star_eq_conjTranspose]
  ext i j
  simp

/-- Congruence by a unitary matrix keeps `F * F.map star` scalar: for `G = V * F * Vᵀ`,
`G * G.map star = V * (F * F.map star) * Vᴴ`. -/
theorem mul_mul_transpose_mul_map_star_mem_range_scalar {R n : Type*} [CommSemiring R]
    [StarRing R] [Fintype n] [DecidableEq n] {F V : Matrix n n R}
    (hV : V ∈ unitary (Matrix n n R)) (hF : F * F.map star ∈ Set.range (scalar n)) :
    (V * F * Vᵀ) * (V * F * Vᵀ).map star ∈ Set.range (scalar n) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨d, Eq.symm ?_⟩
  have hVt : Vᵀ * V.map star = 1 := by
    rw [← conjTranspose_transpose, ← transpose_mul, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hV, transpose_one]
  have hmap : (V * F * Vᵀ).map star = V.map star * F.map star * Vᴴ := by
    rw [map_star_eq_map_starRingEnd, Matrix.map_mul, Matrix.map_mul, transpose_map,
      transpose_map_starRingEnd, map_star_eq_map_starRingEnd, map_star_eq_map_starRingEnd]
  calc V * F * Vᵀ * (V * F * Vᵀ).map star = V * (F * F.map star) * Vᴴ := by
        rw [hmap]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ, hVt, Matrix.one_mul]
    _ = scalar n d := by
        rw [← hd, ← scalar_commute d (fun _ ↦ Commute.all _ _) V, Matrix.mul_assoc,
          ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV, Matrix.mul_one]

/-- Congruence by a unitary matrix keeps `F * F.map star` scalar, as an instance on the
corresponding `Fact` for `Fact (V ∈ unitary (Matrix n n R))`. -/
instance fact_mul_mul_transpose_mul_map_star_mem_range_scalar {R n : Type*} [CommSemiring R]
    [StarRing R] [Fintype n] [DecidableEq n] {F V : Matrix n n R}
    [hV : Fact (V ∈ unitary (Matrix n n R))] [hF : Fact (F * F.map star ∈ Set.range (scalar n))] :
    Fact ((V * F * Vᵀ) * (V * F * Vᵀ).map star ∈ Set.range (scalar n)) :=
  ⟨mul_mul_transpose_mul_map_star_mem_range_scalar hV.out hF.out⟩

/-- If the row `k` of a unitary matrix `H` is congruent to the row of `1` modulo `p`, then its
column `k` is congruent to the column of `1` modulo `star p`. -/
theorem star_dvd_sub_one_apply_of_mem_unitary {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {H : Matrix n n R} (hH : H ∈ unitary (Matrix n n R)) {p : R}
    {k : n} (hrow : ∀ j, p ∣ (H - 1) k j) (i : n) : star p ∣ (H - 1) i k := by
  -- The column `k` of `1 - Hᴴ` is minus the conjugate of the row `k` of `H - 1`.
  have hcol (j : n) : star p ∣ (1 - Hᴴ) j k := by
    have h : (1 - Hᴴ) j k = -star ((H - 1) k j) := by
      simp [Matrix.one_apply, eq_comm, apply_ite star]
    obtain ⟨c, hc⟩ := hrow j
    rw [h, hc, star_mul]
    exact (dvd_mul_left _ _).neg_right
  have he : H * (1 - Hᴴ) = H - 1 := by
    rw [mul_sub, mul_one, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hH]
  rw [← he, Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hcol j) _

/-- Conjugation by a possibly rectangular matrix with conjugate-transpose inverse preserves
unitarity over a possibly noncommutative star semiring. -/
theorem conjTranspose_mul_mul_mem_unitary
    {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m n R) (hP : Pᴴ * P = 1) (hP' : P * Pᴴ = 1)
    {X : Matrix m m R} (hX : X ∈ unitary (Matrix m m R)) :
    Pᴴ * X * P ∈ unitary (Matrix n n R) := by
  have hcancel (Y Z : Matrix m m R) :
      (Pᴴ * Y * P) * (Pᴴ * Z * P) = Pᴴ * (Y * Z) * P := by
    calc
      _ = Pᴴ * (Y * (P * Pᴴ) * Z) * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP', Matrix.mul_one]
  rw [mem_unitary_iff_conjTranspose] at hX ⊢
  constructor <;>
    simp only [conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Pᴴ Xᴴ P, hcancel, hX.1, hX.2, Matrix.mul_one, hP]

/-- **A coisometry after an isometry.** If `V` is a coisometry, `V Vᴴ = 1`, and `Y` is an isometry,
`Yᴴ Y = 1`, whose final projection `Y Yᴴ` is the initial projection `Vᴴ V` of `V`, then the square
matrix `V Y` is unitary. The matrices `V` and `Y` may be rectangular. -/
theorem mul_mem_unitary_of_mul_conjTranspose_eq_conjTranspose_mul {R m n : Type*} [Semiring R]
    [StarRing R] [Fintype m] [Fintype n] [DecidableEq m] {V : Matrix m n R}
    {Y : Matrix n m R} (hV : V * Vᴴ = 1) (hY : Yᴴ * Y = 1) (hVY : Y * Yᴴ = Vᴴ * V) :
    V * Y ∈ unitary (Matrix m m R) := by
  rw [mem_unitary_iff_conjTranspose, conjTranspose_mul]
  constructor
  · calc Yᴴ * Vᴴ * (V * Y) = Yᴴ * (Y * Yᴴ) * Y := by rw [hVY]; simp only [Matrix.mul_assoc]
      _ = (Yᴴ * Y) * (Yᴴ * Y) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hY, Matrix.mul_one]
  · calc V * Y * (Yᴴ * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by rw [← hVY]; simp only [Matrix.mul_assoc]
      _ = (V * Vᴴ) * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one]

/-- For a matrix `γ` with `γᴴ * γ = 1` over a commutative star ring `R`, and scalars `a, v : R`
with `a * v * v = v` and `star v = v`, the rescaled difference `B = v • (γ - 1)` satisfies
`Bᴴ * (1 + a • B) = -B`. -/
theorem conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {a v : R} (hav : a * v * v = v) (hv_star : star v = v)
    {γ : Matrix n n R} (hγ : γᴴ * γ = 1) :
    (v • (γ - 1))ᴴ * (1 + a • (v • (γ - 1))) = -(v • (γ - 1)) := by
  have hvav : v * (a * v) = v := by rw [← mul_assoc, mul_comm v a, hav]
  -- Expand `(v • (γᴴ - 1)) * (1 + (a * v) • (γ - 1))` using `γᴴ * γ = 1` and `v * (a * v) = v`.
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hv_star, smul_smul,
    mul_add, mul_one, sub_mul, mul_sub, one_mul, smul_mul_smul_comm, hγ, hvav]
  module

/-- Descent of `Matrix.conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg` along an injective
star-compatible `ι = algebraMap O R`: if `γᴴ * γ = 1`, `ι a * v * v = v`, `star v = v` and
`ι Y = v • (γ - 1)` for a matrix `Y` over `O`, then `Yᴴ * (1 + a • Y) = -Y`. -/
theorem conjTranspose_mul_one_add_smul_eq_neg {O R n : Type*} [CommRing O] [StarRing O]
    [CommRing R] [StarRing R] [Algebra O R] [StarModule O R] [Fintype n] [DecidableEq n]
    (h_inj : Function.Injective (algebraMap O R)) {a : O} {v : R}
    (hav : algebraMap O R a * v * v = v) (hv_star : star v = v) {γ : Matrix n n R}
    (hγ : γᴴ * γ = 1) {Y : Matrix n n O} (hY : Y.map (algebraMap O R) = v • (γ - 1)) :
    Yᴴ * (1 + a • Y) = -Y := by
  have h := conjTranspose_smul_sub_one_mul_one_add_smul_eq_neg hav hv_star hγ
  apply map_injective h_inj
  rw [← hY, algebraMap_smul] at h
  simpa [conjTranspose_map _ algebraMap_star_comm, Matrix.map_mul, Matrix.map_add,
    Matrix.map_smul', Matrix.map_neg] using h

/-- Applying a star-preserving ring homomorphism entrywise preserves unitary matrices. -/
theorem map_mem_unitary {R S n : Type*} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S) (hf : ∀ x, f (star x) = star (f x))
    {M : Matrix n n R} (hM : M ∈ unitary (Matrix n n R)) : M.map f ∈ unitary (Matrix n n S) := by
  rw [mem_unitary_iff_conjTranspose] at hM ⊢
  rw [← conjTranspose_map f hf, ← Matrix.map_mul, ← Matrix.map_mul, hM.1, hM.2,
    Matrix.map_one _ f.map_zero f.map_one]
  exact ⟨rfl, rfl⟩

/-- An injective ring hom `σ : R →+* S` commuting with `star`, applied to the entries of a square
matrix, preserves and reflects unitarity: `M.map σ` is unitary exactly when `M` is. -/
theorem map_mem_unitary_iff {R S n : Type*} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Fintype n] [DecidableEq n] {σ : R →+* S} (hσi : Function.Injective σ)
    (hσ : ∀ x, σ (star x) = star (σ x)) {M : Matrix n n R} :
    M.map σ ∈ unitary (Matrix n n S) ↔ M ∈ unitary (Matrix n n R) := by
  have h1 : (1 : Matrix n n S) = (1 : Matrix n n R).map σ :=
    (Matrix.map_one _ σ.map_zero σ.map_one).symm
  simp only [Unitary.mem_iff, star_eq_conjTranspose, ← conjTranspose_map σ hσ, ← Matrix.map_mul,
    h1, (map_injective hσi).eq_iff]

/-- Entrywise star conjugation on the unitary group `unitaryGroup n R`, packaging
`Matrix.UnitaryGroup.map_star` as a multiplicative involution. -/
def UnitaryGroup.conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] :
    unitaryGroup n R ≃* unitaryGroup n R where
  toFun := UnitaryGroup.map_star
  invFun := UnitaryGroup.map_star
  left_inv u := by ext i j; simp
  right_inv u := by ext i j; simp
  map_mul' u v := by ext i j; simp [Matrix.mul_apply]

theorem UnitaryGroup.conj_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
    (u : unitaryGroup n R) : UnitaryGroup.conj u = UnitaryGroup.map_star u := by
  rfl

@[simp]
theorem UnitaryGroup.coe_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
    (u : unitaryGroup n R) :
    (UnitaryGroup.conj u : Matrix n n R) = (u : Matrix n n R).map (starRingEnd R) :=
  UnitaryGroup.map_star_coe u

@[simp]
theorem UnitaryGroup.conj_symm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] :
    (UnitaryGroup.conj (n := n) (R := R)).symm = UnitaryGroup.conj := by
  ext u i j
  rfl

@[simp]
theorem UnitaryGroup.conj_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
    (u : unitaryGroup n R) :
    UnitaryGroup.conj (UnitaryGroup.conj u) = u := by
  ext i j
  simp

@[simp]
theorem UnitaryGroup.toUnits_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] (u : unitaryGroup n R) :
    Unitary.toUnits (UnitaryGroup.conj u) =
      GeneralLinearGroup.map (starRingEnd R) (Unitary.toUnits u) := by
  ext i j
  simp [Unitary.val_toUnits_apply, starRingEnd_apply]

/-- If `M` is conjugate to a unitary matrix, then so is its entrywise conjugate `M.map star`: if
`u⁻¹ M u` is unitary, then so is `(u.map star)⁻¹ (M.map star) (u.map star)`, the entrywise
conjugate of `u⁻¹ M u`. -/
theorem exists_conj_mem_unitaryGroup_map_star {n α : Type*} [Fintype n] [DecidableEq n]
    [CommRing α] [StarRing α] {M : Matrix n n α}
    (h : ∃ u : GL n α, (↑u⁻¹ : Matrix n n α) * M * (u : Matrix n n α) ∈ unitaryGroup n α) :
    ∃ u : GL n α, (↑u⁻¹ : Matrix n n α) * M.map (starRingEnd α) * (u : Matrix n n α) ∈
      unitaryGroup n α := by
  obtain ⟨u, hu⟩ := h
  refine ⟨GeneralLinearGroup.map (starRingEnd α) u, ?_⟩
  -- `(u.map star)⁻¹ (M.map star) (u.map star)` is the entrywise conjugate of `u⁻¹ M u`, and
  -- entrywise conjugation preserves unitarity (`Matrix.map_star_mem_unitaryGroup_iff`)
  have hmap : (↑(GeneralLinearGroup.map (starRingEnd α) u)⁻¹ : Matrix n n α) *
      M.map (starRingEnd α) * (GeneralLinearGroup.map (starRingEnd α) u : Matrix n n α) =
        ((↑u⁻¹ : Matrix n n α) * M * (u : Matrix n n α)).map (starRingEnd α) := by
    simp [← map_inv, Matrix.map_mul]
  have hstar : (starRingEnd α : α → α) = star := funext starRingEnd_apply
  rw [hmap, hstar]
  exact map_star_mem_unitaryGroup_iff.2 hu

/-- A diagonal matrix whose diagonal entries are all `1` except the `i`-th one is unitary exactly
when its `i`-th diagonal entry is unitary. -/
theorem diagonal_update_one_mem_unitary_iff {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α] [StarRing α] {a : α} {i : n} :
    diagonal (Function.update (1 : n → α) i a) ∈ unitary (Matrix n n α) ↔ a ∈ unitary α := by
  simp [Pi.mem_unitary_iff, Function.forall_update_iff]

/-- A unitary matrix preserves the Hermitian dot product. -/
theorem star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup {n α : Type*} [Fintype n]
    [DecidableEq n] [CommRing α] [StarRing α] {A : Matrix n n α} (hA : A ∈ unitaryGroup n α)
    (x y : n → α) : star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff' (A := A)).mp hA, vecMul_one]

/-- A product of matrices `M` with `Mᴴ * M = 1` is unitary. -/
theorem list_prod_mem_unitaryGroup {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    [StarRing α] {l : List (Matrix n n α)} (hl : ∀ M ∈ l, Mᴴ * M = 1) :
    l.prod ∈ unitaryGroup n α :=
  Submonoid.list_prod_mem _ fun M hM ↦ mem_unitaryGroup_iff'.2 (hl M hM)

/-- A matrix preserving the form `c • 1` for a nonzero scalar `c`, that is with
`Qᴴ (c • 1) Q = c • 1`, is unitary. -/
theorem mem_unitaryGroup_of_conjTranspose_mul_smul_one_mul {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R] [NoZeroDivisors R] {Q : Matrix n n R} {c : R}
    (hc : c ≠ 0) (h : Qᴴ * (c • 1) * Q = c • 1) : Q ∈ unitaryGroup n R := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  exact smul_right_injective _ hc h

/-- Unitary conjugation preserves the characteristic polynomial. -/
theorem charpoly_unitary_conj {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] (A : Matrix n n R) (U : unitaryGroup n R) :
    (star U.val * A * U.val).charpoly = A.charpoly := by
  rw [charpoly_mul_comm (star U.val * A) U.val, ← Matrix.mul_assoc,
    Unitary.mul_star_self_of_mem U.property, Matrix.one_mul]

/-- Conjugation by a unitary matrix preserves the trace. -/
theorem trace_conjStarAlgAut {S R n : Type*} [CommSemiring R] [StarRing R] [Fintype n]
    [DecidableEq n] [SMul S (Matrix n n R)] [IsScalarTower S (Matrix n n R) (Matrix n n R)]
    [SMulCommClass S (Matrix n n R) (Matrix n n R)] (U : unitary (Matrix n n R))
    (X : Matrix n n R) : (Unitary.conjStarAlgAut S _ U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_mul_of_mul_eq_one (Unitary.coe_star_mul_self U)]

namespace UnitaryGroup

variable {R : Type u} [CommRing R] [StarRing R]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The determinant of a unitary matrix, as a unitary scalar (`Matrix.det_of_mem_unitary`). -/
def detUnitary : unitaryGroup n R →* unitary R :=
  (detMonoidHom.comp (unitaryGroup n R).subtype).codRestrict (unitary R) fun A ↦
    det_of_mem_unitary A.property

@[simp]
theorem coe_detUnitary (A : unitaryGroup n R) : (detUnitary A : R) = (A : Matrix n n R).det :=
  (rfl)

/-- The determinant of `Unitary.toUnits u` in `Rˣ` is `Unitary.toUnits (detUnitary u)`. -/
@[simp]
theorem det_toUnits (u : unitaryGroup n R) :
    GeneralLinearGroup.det (Unitary.toUnits u) = Unitary.toUnits (detUnitary u) := by
  ext
  simp [Unitary.val_toUnits_apply]

/-- The unitary matrix `A` with its column `j` multiplied by `star (det A)`. It is unitary, and its
determinant is `det A * star (det A) = 1` since `det A` is a unitary scalar, so it is special
unitary. Its columns other than `j` are those of `A`
(`Matrix.UnitaryGroup.toSpecialUnitaryAt_mulVec_single`). -/
def toSpecialUnitaryAt (j : n) (A : unitaryGroup n R) : specialUnitaryGroup n R :=
  ⟨A.val * diagonal (Function.update 1 j (star (A : Matrix n n R).det)),
    mem_specialUnitaryGroup_iff.2 ⟨mul_mem A.property
      (diagonal_update_one_mem_unitary_iff.2 (Unitary.star_mem (det_of_mem_unitary A.property))), by
        rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ j)]
        simpa using (det_of_mem_unitary A.property).2⟩⟩

theorem coe_toSpecialUnitaryAt (j : n) (A : unitaryGroup n R) :
    (toSpecialUnitaryAt j A : Matrix n n R) =
      A.val * diagonal (Function.update 1 j (star (A : Matrix n n R).det)) :=
  (rfl)

/-- Away from the column `j`, the columns of `toSpecialUnitaryAt j A` are those of `A`. -/
theorem toSpecialUnitaryAt_mulVec_single {j k : n} (hk : k ≠ j) (A : unitaryGroup n R) :
    (toSpecialUnitaryAt j A : Matrix n n R) *ᵥ Pi.single k 1 = A.val *ᵥ Pi.single k 1 := by
  rw [coe_toSpecialUnitaryAt, ← mulVec_mulVec, diagonal_mulVec_single,
    Function.update_of_ne hk, Pi.one_apply, one_mul]

/-- A special unitary matrix is its own correction. -/
@[simp]
theorem toSpecialUnitaryAt_of_det_eq_one (j : n) {A : unitaryGroup n R}
    (hA : (A : Matrix n n R).det = 1) : (toSpecialUnitaryAt j A : Matrix n n R) = A := by
  simp [coe_toSpecialUnitaryAt, hA]

end UnitaryGroup

section SpecialUnitary

variable (n : Type*) (R : Type*) [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The special unitary group `SU(n)` as a subgroup of `Matrix.unitaryGroup n R`. -/
def UnitaryGroup.specialUnitarySubgroup : Subgroup (unitaryGroup n R) :=
  (Matrix.detMonoidHom.comp (Matrix.unitaryGroup n R).subtype).ker

/-- A unitary matrix lies in `specialUnitarySubgroup` iff its determinant is `1`. -/
@[simp]
theorem UnitaryGroup.mem_specialUnitarySubgroup_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] {U : unitaryGroup n R} :
    U ∈ UnitaryGroup.specialUnitarySubgroup n R ↔ (U : Matrix n n R).det = 1 :=
  MonoidHom.mem_ker

end SpecialUnitary

variable {R : Type u} [Semiring R] [StarRing R]
variable {n : Type v} [Fintype n] [DecidableEq n]

/-- A permutation matrix is unitary: its conjugate transpose is the permutation matrix of the
inverse permutation. -/
@[simp]
theorem permMatrix_mem_unitary (σ : Equiv.Perm n) :
    σ.permMatrix R ∈ unitary (Matrix n n R) := by
  simp [Unitary.mem_iff, star_eq_conjTranspose, ← permMatrix_mul]

/-- A permutation as a unitary matrix: `permutationUnitary σ` is the permutation matrix of `σ⁻¹`,
which makes this a homomorphism with Mathlib's convention for multiplication in `Equiv.Perm`. -/
def permutationUnitary : Equiv.Perm n →* unitary (Matrix n n R) :=
  (permMatrixHom (R := R)).codRestrict _ fun σ => by
    rw [permMatrixHom_apply]
    exact permMatrix_mem_unitary σ⁻¹

/-- The matrix underlying `permutationUnitary σ` is the permutation matrix of `σ⁻¹`. -/
@[simp]
theorem coe_permutationUnitary (σ : Equiv.Perm n) :
    (permutationUnitary (R := R) σ : Matrix n n R) = σ⁻¹.permMatrix R :=
  (rfl)

/-- The entries of `permutationUnitary σ`: row `k` has its single entry `1` in column `σ⁻¹ k`. -/
theorem coe_permutationUnitary_apply (σ : Equiv.Perm n) (k i : n) :
    (permutationUnitary (R := R) σ : Matrix n n R) k i = if i = σ⁻¹ k then 1 else 0 := by
  simp [eq_comm]

section DiagonalStabilizer

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [CommSemiring R] [IsLeftCancelMulZero R] [StarRing R]

omit [IsLeftCancelMulZero R] in
/-- A diagonal unitary fixes every diagonal matrix under conjugation. -/
theorem conjStarAlgAut_diagonal_eq_of_isDiag (d : ι → R) (U : unitary (Matrix ι ι R))
    (h : Matrix.IsDiag (U : Matrix ι ι R)) :
    Unitary.conjStarAlgAut ℕ _ U (diagonal d) = diagonal d := by
  have hcomm : Commute (U : Matrix ι ι R) (diagonal d) := by
    rw [← h.diagonal_diag]
    exact Matrix.commute_diagonal _ _
  rw [Unitary.conjStarAlgAut_apply, hcomm.eq]
  simp [Matrix.mul_assoc]

/-- A diagonal with distinct entries has exactly the diagonal unitary frames in its stabilizer. -/
theorem conjStarAlgAut_diagonal_eq_iff {d : ι → R} (hd : Function.Injective d)
    (U : unitary (Matrix ι ι R)) :
    Unitary.conjStarAlgAut ℕ _ U (diagonal d) = diagonal d ↔ Matrix.IsDiag (U : Matrix ι ι R) := by
  refine ⟨fun h ↦ ?_, conjStarAlgAut_diagonal_eq_of_isDiag d U⟩
  rw [Unitary.conjStarAlgAut_apply] at h
  apply TauCeti.isDiag_of_commute_diagonal hd
  calc
    diagonal d * (U : Matrix ι ι R) = (U * diagonal d * (star U : Matrix ι ι R)) * U := by rw [h]
    _ = U * diagonal d := by simp [Matrix.mul_assoc]

/-- Two frames give the same conjugate of a simple diagonal exactly when they differ
by a right diagonal unitary. -/
theorem conjStarAlgAut_diagonal_eq_conjStarAlgAut_iff {d : ι → R} (hd : Function.Injective d)
    (U V : unitary (Matrix ι ι R)) :
    Unitary.conjStarAlgAut ℕ _ U (diagonal d) = Unitary.conjStarAlgAut ℕ _ V (diagonal d) ↔
      Matrix.IsDiag ((star V * U : unitary (Matrix ι ι R)) : Matrix ι ι R) := by
  rw [← conjStarAlgAut_diagonal_eq_iff hd, Unitary.conjStarAlgAut_mul_apply]
  have hV : Unitary.conjStarAlgAut ℕ (Matrix ι ι R) (star V)
      (Unitary.conjStarAlgAut ℕ _ V (diagonal d)) = diagonal d := by
    rw [← Unitary.conjStarAlgAut_mul_apply]
    simp
  conv_rhs => rhs; rw [← hV]
  exact (Unitary.conjStarAlgAut ℕ (Matrix ι ι R) (star V)).injective.eq_iff.symm

end DiagonalStabilizer

end Matrix
