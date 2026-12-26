/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Determinant.Locus
public import TauCeti.RingTheory.FittingIdeal.Basic
public import Mathlib.RingTheory.WittVector.Truncated
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Teichmuller.Determinant
import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# The quadratic cone and two-by-two matrices of determinant `p ^ 2`

Let `R` be a perfect ring of characteristic `p`. A point `(x, y, z)` of the quadratic cone
`x ^ 2 = y z` over `R` gives the matrix
`A = !![p + [x], -[y]; [z], p - [x]]` over the Witt vectors `𝕎 R`, of determinant `p ^ 2`. This file
determines the `2 × 2` matrices `X` over `𝕎 R`, with determinant `p ^ 2` times a unit, that are of
the form `A * g` with `g ∈ GL₂(𝕎 R)`.

Write `X ≡ [X₀] + p [X₁]` modulo `p ^ 2`, entry by entry. Then `X = A * g` for some cone point and
some `g` exactly when the columns of `X₀` and `X₁` together span `R ^ 2`, that is, when the `2 × 2`
minors of the `2 × 4` matrix `[X₀ | X₁]` generate the unit ideal
(`TauCeti.AffineGrassmannian.exists_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top`).
This ideal commutes with base change, so the condition is open. The cone point is then unique
(`TauCeti.AffineGrassmannian.eq_of_quadraticConeMatrix_mul_eq_mul`), but `g` is unique only over
`𝕎 R`, not over the truncated Witt vectors.

The proof goes through the nilpotent matrix `N = !![x, -y; z, -x]`. The matrix `A` divides `X` on
the left exactly when `N * X₀ = 0` and `N * X₁ = X₀`. If the columns of `X₀` and `X₁` span `R ^ 2`,
the congruence `det X ≡ 0` modulo `p ^ 2` provides such an `N`; it satisfies `N ^ 2 = 0`, and since
`R` is reduced its trace and determinant vanish, so it comes from a cone point.

The same statements hold for the truncated Witt vectors of length at least three, because `A`
divides `X` as soon as it does modulo `p ^ 2`
(`TauCeti.AffineGrassmannian.exists_quadraticConeMatrix_mul_eq_iff_truncate`).

The source assumes `p > 2`. With the entry `-[y]`, rather than `[-y]`, this is not needed.

## Main declarations

The names below are in the namespace `TauCeti.AffineGrassmannian`.

* `quadraticCone R`: the triples `(x, y, z)` in `R` with `x ^ 2 = y z`.
* `quadraticConeMatrix p v`: the matrix `A` attached to `v`.
* `teichmullerMinorsIdeal X`: the ideal of `2 × 2` minors of `[X₀ | X₁]`.
* `exists_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top`: the characterization of the
  matrices `A * g`.
* `eq_of_quadraticConeMatrix_mul_eq_mul`: uniqueness of the cone point.
* `exists_truncate_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top`: the
  characterization over truncated Witt vectors.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, B.10–B.11.
-/

public section

open Matrix WittVector

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => WittVector p

variable (R) in
/-- The points over `R` of the quadratic cone: the triples `(x, y, z)` with `x ^ 2 = y z`. -/
def quadraticCone : Set (Fin 3 → R) :=
  {v | v 0 ^ 2 = v 1 * v 2}

@[simp]
theorem mem_quadraticCone {v : Fin 3 → R} : v ∈ quadraticCone R ↔ v 0 ^ 2 = v 1 * v 2 :=
  Iff.rfl

/-- The vertex `(0, 0, 0)` lies on the quadratic cone. -/
theorem zero_mem_quadraticCone : (0 : Fin 3 → R) ∈ quadraticCone R := by
  simp

/-- A ring homomorphism maps the quadratic cone into the quadratic cone. -/
theorem comp_mem_quadraticCone (f : R →+* S) {v : Fin 3 → R} (hv : v ∈ quadraticCone R) :
    f ∘ v ∈ quadraticCone S := by
  simpa using congrArg f hv

/-- The matrix `!![x, -y; z, -x]` attached to a triple `v = (x, y, z)`. It squares to zero exactly
when `v` lies on the quadratic cone
(`TauCeti.AffineGrassmannian.quadraticConeNilpotent_mul_self_eq_zero_iff`). -/
def quadraticConeNilpotent (v : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![v 0, -v 1; v 2, -v 0]

theorem quadraticConeNilpotent_def (v : Fin 3 → R) :
    quadraticConeNilpotent v = !![v 0, -v 1; v 2, -v 0] :=
  (rfl)

/-- A triple is determined by its nilpotent matrix. -/
theorem quadraticConeNilpotent_injective :
    Function.Injective (quadraticConeNilpotent (R := R)) := by
  intro v w h
  have h (i j : Fin 2) := congrFun (congrFun h i) j
  ext i
  fin_cases i
  · simpa [quadraticConeNilpotent_def] using h 0 0
  · simpa [quadraticConeNilpotent_def] using h 0 1
  · simpa [quadraticConeNilpotent_def] using h 1 0

/-- The quadratic cone is the cone of trace zero matrices of square zero. -/
theorem quadraticConeNilpotent_mul_self_eq_zero_iff {v : Fin 3 → R} :
    quadraticConeNilpotent v * quadraticConeNilpotent v = 0 ↔ v ∈ quadraticCone R := by
  have h : quadraticConeNilpotent v * quadraticConeNilpotent v =
      (v 0 ^ 2 - v 1 * v 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadraticConeNilpotent_def] <;> ring
  rw [h, mem_quadraticCone, ← sub_eq_zero (a := v 0 ^ 2)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa using congrFun (congrFun h 0) 0

/-- Over a reduced ring, every `2 × 2` matrix of square zero comes from a point of the quadratic
cone. -/
theorem exists_quadraticConeNilpotent_eq [IsReduced R] {N : Matrix (Fin 2) (Fin 2) R}
    (hN : N * N = 0) : ∃ v ∈ quadraticCone R, quadraticConeNilpotent v = N := by
  have ht : N.trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hN]⟩).eq_zero
  rw [trace_fin_two] at ht
  have h : quadraticConeNilpotent ![N 0 0, -N 0 1, N 1 0] = N := by
    conv_rhs => rw [N.eta_fin_two, eq_neg_of_add_eq_zero_right ht]
    simp [quadraticConeNilpotent_def]
  exact ⟨_, quadraticConeNilpotent_mul_self_eq_zero_iff.mp (by rw [h, hN]), h⟩

variable (p) in
/-- The matrix `!![p + [x], -[y]; [z], p - [x]]` of Witt vectors attached to a triple
`v = (x, y, z)`. -/
noncomputable def quadraticConeMatrix (v : Fin 3 → R) : Matrix (Fin 2) (Fin 2) (𝕎 R) :=
  !![p + teichmuller p (v 0), -teichmuller p (v 1);
    teichmuller p (v 2), p - teichmuller p (v 0)]

theorem quadraticConeMatrix_def (v : Fin 3 → R) :
    quadraticConeMatrix p v = !![p + teichmuller p (v 0), -teichmuller p (v 1);
      teichmuller p (v 2), p - teichmuller p (v 0)] :=
  (rfl)

/-- The vertex of the cone corresponds to the scalar matrix `p`. -/
@[simp]
theorem quadraticConeMatrix_zero :
    quadraticConeMatrix p (0 : Fin 3 → R) = (p : Matrix (Fin 2) (Fin 2) (𝕎 R)) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [quadraticConeMatrix_def, Matrix.natCast_apply]

/-- The matrix attached to a triple is natural in the ring. -/
@[simp]
theorem quadraticConeMatrix_map (f : R →+* S) (v : Fin 3 → R) :
    (quadraticConeMatrix p v).map (WittVector.map f) = quadraticConeMatrix p (f ∘ v) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [quadraticConeMatrix_def, map_teichmuller]

/-- The matrix attached to a point of the quadratic cone has determinant `p ^ 2`. -/
theorem det_quadraticConeMatrix {v : Fin 3 → R} (hv : v ∈ quadraticCone R) :
    (quadraticConeMatrix p v).det = (p : 𝕎 R) ^ 2 := by
  have h : teichmuller p (v 0) ^ 2 = teichmuller p (v 1) * teichmuller p (v 2) := by
    rw [← map_pow, ← map_mul, mem_quadraticCone.mp hv]
  rw [quadraticConeMatrix_def, det_fin_two_of]
  linear_combination -h

/-- The matrix attached to a point of the quadratic cone lies in the determinant locus for
`p ^ 2`. -/
theorem quadraticConeMatrix_mem_detLocus {v : Fin 3 → R} (hv : v ∈ quadraticCone R) :
    quadraticConeMatrix p v ∈ detLocus (Fin 2) (p : 𝕎 R) 2 :=
  mem_detLocus_iff.mpr ⟨1, by rw [det_quadraticConeMatrix hv, Units.val_one, one_mul]⟩

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

section Factorization

variable {v v' : Fin 3 → R} {X : Matrix (Fin 2) (Fin 2) (WittVector p R)}

/-- **Divisibility by the matrix of a cone point.** The matrix `A` of a cone point divides
`X ≡ [X₀] + p [X₁]` on the left exactly when `N * X₀ = 0` and `N * X₁ = X₀`, where `N` is the
nilpotent matrix of the cone point. -/
theorem exists_quadraticConeMatrix_mul_eq_iff_quadraticConeNilpotent_mul_eq
    (hv : v ∈ quadraticCone R) :
    (∃ G, quadraticConeMatrix p v * G = X) ↔
      quadraticConeNilpotent v * X.map (teichmullerCoeff · 0) = 0 ∧
        quadraticConeNilpotent v * X.map (teichmullerCoeff · 1) = X.map (teichmullerCoeff · 0) := by
  have hdet : (quadraticConeMatrix p v).det ∈ nonZeroDivisors (𝕎 R) := by
    rw [det_quadraticConeMatrix hv]
    exact pow_mem p_mem_nonZeroDivisors 2
  -- The two rows of `adj A * X`.
  have h₀ (j : Fin 2) : ((quadraticConeMatrix p v).adjugate * X) 0 j =
      teichmuller p (v 1) * X 1 j - teichmuller p (v 0) * X 0 j + (p : 𝕎 R) * X 0 j := by
    simp only [quadraticConeMatrix_def, adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have h₁ (j : Fin 2) : ((quadraticConeMatrix p v).adjugate * X) 1 j =
      teichmuller p (v 0) * X 1 j - teichmuller p (v 2) * X 0 j + (p : 𝕎 R) * X 1 j := by
    simp only [quadraticConeMatrix_def, adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  rw [exists_mul_eq_iff_forall_det_dvd_adjugate_mul hdet, det_quadraticConeMatrix hv,
    Fin.forall_fin_two]
  simp only [h₀, h₁, p_pow_two_dvd_teichmuller_mul_sub_teichmuller_mul_add_iff,
    ← Matrix.ext_iff, Matrix.mul_apply, Fin.sum_univ_two, map_apply, Fin.forall_fin_two,
    quadraticConeNilpotent_def, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    Matrix.zero_apply]
  grind

/-- If `X = A * G` for the matrix `A` of a triple `v` and an invertible matrix `G`, then no nonzero
row vector kills both `X₀` and `X₁`, where `X ≡ [X₀] + p [X₁]`. -/
theorem eq_zero_of_vecMul_teichmullerCoeff_eq_zero (G : GL (Fin 2) (𝕎 R))
    (hX : quadraticConeMatrix p v * G = X) {w : Fin 2 → R}
    (h₀ : w ᵥ* X.map (teichmullerCoeff · 0) = 0) (h₁ : w ᵥ* X.map (teichmullerCoeff · 1) = 0) :
    w = 0 := by
  -- The row vector `([w₀], -[-w₁])` kills `X`, hence `A`, modulo `p ^ 2`.
  have h (j : Fin 2) :
      (p : 𝕎 R) ^ 2 ∣ (![teichmuller p (w 0), -teichmuller p (-w 1)] ᵥ* X) j := by
    have hj : (![teichmuller p (w 0), -teichmuller p (-w 1)] ᵥ* X) j =
        teichmuller p (w 0) * X 0 j - teichmuller p (-w 1) * X 1 j + (p : 𝕎 R) * 0 := by
      simp [vecMul, dotProduct, sub_eq_add_neg]
    have h₀ := congrFun h₀ j
    have h₁ := congrFun h₁ j
    simp only [vecMul, dotProduct, Fin.sum_univ_two, map_apply, Pi.zero_apply] at h₀ h₁
    rw [hj, p_pow_two_dvd_teichmuller_mul_sub_teichmuller_mul_add_iff,
      teichmullerCoeff_zero (0 : 𝕎 R), zero_coeff]
    exact ⟨by linear_combination h₀, by linear_combination h₁⟩
  have h' (j : Fin 2) : (p : 𝕎 R) ^ 2 ∣
      (![teichmuller p (w 0), -teichmuller p (-w 1)] ᵥ* quadraticConeMatrix p v) j := by
    rw [(Units.eq_mul_inv_iff_mul_eq G).mpr hX, ← vecMul_vecMul, vecMul_eq_sum, Finset.sum_apply]
    exact Finset.dvd_sum fun i _ ↦ (h i).mul_right _
  have hw₀ : (p : 𝕎 R) ^ 2 ∣ teichmuller p (w 0 * v 0) - teichmuller p (-w 1 * v 2) +
      p * teichmuller p (w 0) := by
    convert h' 0 using 1
    rw [map_mul, map_mul]
    simp [quadraticConeMatrix_def, vecMul, dotProduct]
    ring
  have hw₁ : (p : 𝕎 R) ^ 2 ∣ teichmuller p (-w 1 * v 0) - teichmuller p (w 0 * v 1) +
      p * -teichmuller p (-w 1) := by
    convert h' 1 using 1
    rw [map_mul, map_mul]
    simp [quadraticConeMatrix_def, vecMul, dotProduct]
    ring
  have hw₀ := (p_pow_two_dvd_teichmuller_sub_teichmuller_add_iff.mp hw₀).2
  have hw₁ := (p_pow_two_dvd_teichmuller_sub_teichmuller_add_iff.mp hw₁).2
  rw [← constantCoeff_apply, map_neg] at hw₁
  ext i
  fin_cases i
  · simpa using hw₀
  · simpa using hw₁

/-- **Uniqueness of the cone point.** If the matrices `A` and `A'` of two cone points satisfy
`A * G = A' * g` with `g` invertible, the cone points agree. -/
theorem eq_of_quadraticConeMatrix_mul_eq_mul (hv : v ∈ quadraticCone R) (hv' : v' ∈ quadraticCone R)
    {G : Matrix (Fin 2) (Fin 2) (WittVector p R)} (g : GL (Fin 2) (𝕎 R))
    (h : quadraticConeMatrix p v * G = quadraticConeMatrix p v' * g) : v = v' := by
  obtain ⟨h₀, h₁⟩ :=
    (exists_quadraticConeMatrix_mul_eq_iff_quadraticConeNilpotent_mul_eq hv).mp ⟨G, h⟩
  obtain ⟨h₀', h₁'⟩ :=
    (exists_quadraticConeMatrix_mul_eq_iff_quadraticConeNilpotent_mul_eq hv').mp ⟨g, rfl⟩
  -- The rows of the difference of the two nilpotent matrices kill `X₀` and `X₁`.
  have h₀ := (Matrix.sub_mul _ _ _).trans (sub_eq_zero.mpr (h₀.trans h₀'.symm))
  have h₁ := (Matrix.sub_mul _ _ _).trans (sub_eq_zero.mpr (h₁.trans h₁'.symm))
  refine quadraticConeNilpotent_injective (sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_))
  refine congrFun (eq_zero_of_vecMul_teichmullerCoeff_eq_zero (v := v') g rfl
    (w := fun j ↦ (quadraticConeNilpotent v - quadraticConeNilpotent v') i j)
    (funext fun k ↦ ?_) (funext fun k ↦ ?_)) j
  · simpa only [Matrix.mul_apply, vecMul, dotProduct, Matrix.zero_apply, Pi.zero_apply] using
      Matrix.ext_iff.mpr h₀ i k
  · simpa only [Matrix.mul_apply, vecMul, dotProduct, Matrix.zero_apply, Pi.zero_apply] using
      Matrix.ext_iff.mpr h₁ i k

end Factorization

variable {X : Matrix (Fin 2) (Fin 2) (WittVector p R)}

/-- For a matrix `X ≡ [X₀] + p [X₁]` of Witt vectors, the ideal generated by the `2 × 2` minors of
the `2 × 4` matrix `[X₀ | X₁]`. -/
noncomputable def teichmullerMinorsIdeal (X : Matrix (Fin 2) (Fin 2) (𝕎 R)) : Ideal R :=
  (LinearMap.range (fromCols (X.map (teichmullerCoeff · 0))
    (X.map (teichmullerCoeff · 1))).mulVecLin).minorsIdeal 2

theorem teichmullerMinorsIdeal_def (X : Matrix (Fin 2) (Fin 2) (𝕎 R)) :
    teichmullerMinorsIdeal X = (LinearMap.range (fromCols (X.map (teichmullerCoeff · 0))
      (X.map (teichmullerCoeff · 1))).mulVecLin).minorsIdeal 2 :=
  (rfl)

/-- The ideal `teichmullerMinorsIdeal X` is the unit ideal exactly when the columns of `X₀` and `X₁`
span `R ^ 2`, where `X ≡ [X₀] + p [X₁]`. -/
theorem teichmullerMinorsIdeal_eq_top_iff : teichmullerMinorsIdeal X = ⊤ ↔
    Function.Surjective
      (fromCols (X.map (teichmullerCoeff · 0)) (X.map (teichmullerCoeff · 1))).mulVec := by
  rcases subsingleton_or_nontrivial R
  · exact iff_of_true (Subsingleton.elim _ _) (Function.surjective_to_subsingleton _)
  have h := Submodule.minorsIdeal_finrank_eq_top_iff (N := LinearMap.range
    (fromCols (X.map (teichmullerCoeff · 0)) (X.map (teichmullerCoeff · 1))).mulVecLin)
  rwa [Module.finrank_fin_fun, LinearMap.range_eq_top, coe_mulVecLin] at h

/-- The ideal `teichmullerMinorsIdeal` commutes with base change. In particular the matrices with
`teichmullerMinorsIdeal X = ⊤` form an open locus. -/
@[simp]
theorem teichmullerMinorsIdeal_map (f : R →+* S) (X : Matrix (Fin 2) (Fin 2) (𝕎 R)) :
    teichmullerMinorsIdeal (X.map (WittVector.map f)) = (teichmullerMinorsIdeal X).map f := by
  rw [teichmullerMinorsIdeal_def, teichmullerMinorsIdeal_def, ← minorsIdeal_range_map_mulVecLin,
    fromCols_map]
  simp only [map_map, Function.comp_def, map_teichmullerCoeff]

/-- The ideal `teichmullerMinorsIdeal X` depends only on the image of `X` over the truncated Witt
vectors of some length `n ≥ 2`. -/
theorem teichmullerMinorsIdeal_eq_of_map_truncate_eq {n : ℕ} (hn : 2 ≤ n)
    {X Y : Matrix (Fin 2) (Fin 2) (𝕎 R)} (h : X.map (truncate n) = Y.map (truncate n)) :
    teichmullerMinorsIdeal X = teichmullerMinorsIdeal Y := by
  have key (i j : Fin 2) (m : ℕ) (hm : m ≤ 1) :
      (X i j).teichmullerCoeff m = (Y i j).teichmullerCoeff m := by
    refine pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp ((pow_dvd_pow _ hn).trans ?_) m hm
    rw [← Ideal.mem_span_singleton, ← ker_truncate, RingHom.sub_mem_ker_iff]
    exact congr_fun₂ h i j
  have h₀ : X.map (teichmullerCoeff · 0) = Y.map (teichmullerCoeff · 0) :=
    Matrix.ext fun i j ↦ key i j 0 zero_le_one
  have h₁ : X.map (teichmullerCoeff · 1) = Y.map (teichmullerCoeff · 1) :=
    Matrix.ext fun i j ↦ key i j 1 le_rfl
  rw [teichmullerMinorsIdeal_def, teichmullerMinorsIdeal_def, h₀, h₁]

/-- Over a perfect field, if `teichmullerMinorsIdeal X` vanishes, then some nonzero row vector kills
both `X₀` and `X₁`, where `X ≡ [X₀] + p [X₁]`. -/
private theorem exists_vecMul_eq_zero_of_teichmullerMinorsIdeal_eq_bot {K : Type*} [Field K]
    [CharP K p] [PerfectRing K p] {X : Matrix (Fin 2) (Fin 2) (𝕎 K)}
    (hX : teichmullerMinorsIdeal X = ⊥) :
    ∃ w ≠ 0, w ᵥ* X.map (teichmullerCoeff · 0) = 0 ∧ w ᵥ* X.map (teichmullerCoeff · 1) = 0 := by
  rw [teichmullerMinorsIdeal_def, Submodule.minorsIdeal_eq_bot_iff_finrank_lt, range_mulVecLin,
    finrank_span_range_col] at hX
  obtain ⟨w, hw, hw'⟩ := (rank_lt_card_iff_exists_mulVec_eq_zero (fromCols
    (X.map (teichmullerCoeff · 0)) (X.map (teichmullerCoeff · 1)))ᵀ).mp
      (by rwa [rank_transpose, Fintype.card_fin])
  rw [mulVec_transpose, vecMul_fromCols] at hw'
  exact ⟨w, hw, funext fun i ↦ congrFun hw' (.inl i), funext fun i ↦ congrFun hw' (.inr i)⟩

/-- **Matrices in the quadratic cone chart.** A matrix `X ≡ [X₀] + p [X₁]` over `𝕎 R` whose
determinant is `p ^ 2` times a unit is of the form `A * g`, with `A` the matrix of a cone point and
`g` invertible, exactly when the columns of `X₀` and `X₁` span `R ^ 2`. -/
theorem exists_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top
    (hX : X ∈ detLocus (Fin 2) (p : 𝕎 R) 2) :
    (∃ v ∈ quadraticCone R, ∃ g : GL (Fin 2) (𝕎 R), quadraticConeMatrix p v * g = X) ↔
      teichmullerMinorsIdeal X = ⊤ := by
  constructor
  · rintro ⟨v, -, g, hg⟩
    -- Otherwise the minors vanish in a residue field, which is again a perfect ring.
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    let := Ideal.Quotient.field m
    let f := Ideal.Quotient.mk m
    have : CharP (R ⧸ m) p := charP_of_ringHom_of_prime f p
    have : PerfectRing (R ⧸ m) p := hm.isPrime.isRadical.perfectRing_quotient p
    have hY : teichmullerMinorsIdeal (X.map (WittVector.map f)) = ⊥ := by
      rwa [teichmullerMinorsIdeal_map, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    obtain ⟨w, hw, h₀, h₁⟩ := exists_vecMul_eq_zero_of_teichmullerMinorsIdeal_eq_bot hY
    refine hw (eq_zero_of_vecMul_teichmullerCoeff_eq_zero (v := f ∘ v)
      (GeneralLinearGroup.map (WittVector.map f) g) ?_ h₀ h₁)
    rw [← quadraticConeMatrix_map, ← hg, Matrix.map_mul, GeneralLinearGroup.val_map_apply]
  · intro h
    rw [teichmullerMinorsIdeal_eq_top_iff] at h
    obtain ⟨u, hu⟩ := mem_detLocus_iff.mp hX
    obtain ⟨hd, ht⟩ := p_pow_two_dvd_det_fin_two_iff.mp (hu ▸ dvd_mul_left _ _)
    obtain ⟨N, hN₁, hN₀⟩ := exists_mul_eq_and_mul_eq_zero_of_mulVec_surjective hd ht h
    have : IsReduced R := isReduced_of_perfectRing R p
    -- `N ^ 2` kills `X₀` and `X₁`, whose columns span.
    obtain ⟨v, hv, rfl⟩ := exists_quadraticConeNilpotent_eq (N := N) <| by
      obtain ⟨T, hT⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
      rw [← Matrix.mul_one (N * N), ← hT, ← Matrix.mul_assoc, mul_fromCols, Matrix.mul_assoc,
        Matrix.mul_assoc, hN₀, hN₁, hN₀, Matrix.mul_zero, fromCols_zero, Matrix.zero_mul]
    obtain ⟨G, hG⟩ :=
      (exists_quadraticConeMatrix_mul_eq_iff_quadraticConeNilpotent_mul_eq hv).mpr ⟨hN₀, hN₁⟩
    exact ⟨v, hv, GeneralLinearGroup.mk'' G (isUnit_det_of_mul_mem_detLocus p_mem_nonZeroDivisors
      (quadraticConeMatrix_mem_detLocus hv) (hG ▸ hX)), hG⟩

section Truncated

variable {n : ℕ}

/-- The matrix of a cone point divides `X` on the left as soon as it does over the truncated Witt
vectors of some length `n ≥ 2`. -/
theorem exists_quadraticConeMatrix_mul_eq_iff_truncate {v : Fin 3 → R} (hv : v ∈ quadraticCone R)
    (hn : 2 ≤ n) : (∃ G, quadraticConeMatrix p v * G = X) ↔
      ∃ G, (quadraticConeMatrix p v).map (truncate n) * G = X.map (truncate n) :=
  exists_mul_eq_iff_exists_map_mul_eq (truncate_surjective p n R) (ker_truncate n).le hn
    (quadraticConeMatrix_mem_detLocus hv)

/-- **Matrices in the quadratic cone chart, over truncated Witt vectors.** Let `n > 2` and let
`X ≡ [X₀] + p [X₁]` be a matrix over `𝕎 R` whose image over the truncated Witt vectors of length `n`
has determinant `p ^ 2` times a unit. This image is of the form `A * g`, with `A` the matrix of a
cone point and `g` invertible, exactly when the columns of `X₀` and `X₁` span `R ^ 2`. -/
theorem exists_truncate_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top (hn : 2 < n)
    (hX : X.map (truncate n) ∈ detLocus (Fin 2) (p : TruncatedWittVector p n R) 2) :
    (∃ v ∈ quadraticCone R, ∃ g : GL (Fin 2) (TruncatedWittVector p n R),
      (quadraticConeMatrix p v).map (truncate n) * g = X.map (truncate n)) ↔
        teichmullerMinorsIdeal X = ⊤ := by
  rw [← map_natCast (truncate (p := p) (R := R) n), map_mem_detLocus_iff (truncate_surjective p n R)
    (ker_truncate n).le p_mem_jacobson hn] at hX
  rw [← exists_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top hX]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨G, hG⟩ := (exists_quadraticConeMatrix_mul_eq_iff_truncate hv hn.le).mpr ⟨_, hg⟩
    exact ⟨GeneralLinearGroup.mk'' G (isUnit_det_of_mul_mem_detLocus p_mem_nonZeroDivisors
      (quadraticConeMatrix_mem_detLocus hv) (hG ▸ hX)), hG⟩
  · exact ⟨GeneralLinearGroup.map (truncate n) g, by
      rw [← hg, Matrix.map_mul, GeneralLinearGroup.val_map_apply]⟩

/-- **Uniqueness of the cone point, over truncated Witt vectors.** If the matrices `A` and `A'` of
two cone points satisfy `A * G = A' * g`, with `g` invertible, over the truncated Witt vectors of
some length `n ≥ 2`, the cone points agree. For `n = 3` the matrix `G` need not be determined by
`g`. -/
theorem eq_of_truncate_quadraticConeMatrix_mul_eq_mul (hn : 2 ≤ n) {v v' : Fin 3 → R}
    (hv : v ∈ quadraticCone R) (hv' : v' ∈ quadraticCone R)
    {G : Matrix (Fin 2) (Fin 2) (TruncatedWittVector p n R)}
    (g : GL (Fin 2) (TruncatedWittVector p n R))
    (h : (quadraticConeMatrix p v).map (truncate n) * G =
      (quadraticConeMatrix p v').map (truncate n) * g) : v = v' := by
  obtain ⟨G', hG'⟩ := (exists_quadraticConeMatrix_mul_eq_iff_truncate hv hn).mpr
    ⟨G * (g⁻¹ : GL (Fin 2) (TruncatedWittVector p n R)).val, by
      rw [← Matrix.mul_assoc, h, Units.mul_inv_cancel_right]⟩
  exact eq_of_quadraticConeMatrix_mul_eq_mul hv hv' 1 (hG'.trans (Matrix.mul_one _).symm)

end Truncated

end TauCeti.AffineGrassmannian
