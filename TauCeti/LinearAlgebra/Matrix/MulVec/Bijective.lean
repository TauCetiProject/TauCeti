/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Rectangular matrices acting bijectively

A rectangular matrix `M : Matrix m n R` over a semiring acts bijectively on vectors exactly when it
has a two-sided inverse `N : Matrix n m R`, with `M * N = 1` and `N * M = 1`
(`Matrix.mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one`). Applying a ring homomorphism to
the entries preserves the two identities, so it preserves bijectivity
(`Matrix.mulVec_map_bijective`).

A weaker condition suffices: if `M * N` and `N * M` are both invertible square matrices for some
`N`, then `M` acts bijectively
(`Matrix.mulVec_bijective_of_isUnit_mul_of_isUnit_mul`). This is the form in which invertibility
of a matrix is lifted from a quotient ring: there `N` is a lift of an inverse of the reduction of
`M`, and the two products are square matrices reducing to the identity. No square matrix and no
determinant of `M` itself is involved, so the index types need not be identified.

Over a field, a matrix between index types of the same size acts bijectively as soon as it acts
injectively (`Matrix.mulVec_injective_iff_bijective_of_card_eq`).

If the basis vectors carry degrees and a matrix only joins basis vectors of equal degrees, then so
does every two-sided inverse of it
(`Matrix.eq_of_mul_eq_one_of_mul_eq_one_of_apply_ne_zero`). Finally, a map between finitely
supported functions on finite types is bijective exactly when a matrix computing it on coordinates
acts bijectively (`Matrix.bijective_iff_mulVec_bijective_of_equivFunOnFinite`).

## Main results

* `Matrix.mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one`: a matrix acts bijectively
  exactly when it has a two-sided inverse.
* `Matrix.mulVec_map_bijective`: a ring homomorphism applied to the entries preserves
  bijectivity.
* `Matrix.mulVec_bijective_of_isUnit_mul_of_isUnit_mul`: a matrix `M` acts bijectively when
  `M * N` and `N * M` are invertible for some `N`.
* `Matrix.mulVec_injective_iff_bijective_of_card_eq`: over a field, a matrix between index types
  of the same size acts bijectively exactly when it acts injectively.
* `Matrix.mulVec_injective_of_vecMul_injective`: over a commutative ring, a matrix with at most as
  many columns as rows acts injectively on column vectors if it does so on row vectors.
* `Matrix.eq_of_mul_eq_one_of_mul_eq_one_of_apply_ne_zero`: a two-sided inverse of a matrix
  joining only basis vectors of equal degrees again joins only basis vectors of equal degrees.
* `Matrix.bijective_iff_mulVec_bijective_of_equivFunOnFinite`: a map between finitely supported
  functions computed by a matrix is bijective exactly when the matrix acts bijectively.
-/

public section

namespace Matrix

variable {m n : Type*}

/-- **A rectangular matrix acts bijectively exactly when it has a two-sided inverse.** -/
theorem mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [Semiring R] {M : Matrix m n R} :
    Function.Bijective M.mulVec ↔ ∃ N : Matrix n m R, M * N = 1 ∧ N * M = 1 := by
  refine ⟨fun h => ?_, fun ⟨N, hMN, hNM⟩ => ⟨fun v w hvw => ?_, fun v => ⟨N *ᵥ v, ?_⟩⟩⟩
  · obtain ⟨N, hMN⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.2
    refine ⟨N, hMN, ext_of_mulVec_single fun i => h.1 ?_⟩
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hMN, Matrix.one_mul, Matrix.one_mulVec]
  · simpa [mulVec_mulVec, hNM] using congrArg (N *ᵥ ·) hvw
  · rw [mulVec_mulVec, hMN, one_mulVec]

/-- An invertible square matrix over a semiring acts bijectively on column vectors. -/
theorem mulVec_bijective_of_isUnit [Fintype n] [DecidableEq n] {R : Type*} [Semiring R]
    {M : Matrix n n R} (h : IsUnit M) : Function.Bijective M.mulVec := by
  obtain ⟨P, rfl⟩ := h
  exact mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.mpr ⟨_, P.val_inv, P.inv_val⟩

/-- **A ring homomorphism applied to the entries preserves bijectivity.** If `M` acts
bijectively, so does the matrix of the images of its entries under `f`. -/
theorem mulVec_map_bijective [Finite m] [Fintype n] {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {M : Matrix m n R} (hM : Function.Bijective M.mulVec) :
    Function.Bijective (M.map f).mulVec := by
  classical
  cases nonempty_fintype m
  obtain ⟨N, hMN, hNM⟩ := mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.mp hM
  refine mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.mpr ⟨N.map f, ?_, ?_⟩
  · rw [← Matrix.map_mul, hMN, Matrix.map_one _ f.map_zero f.map_one]
  · rw [← Matrix.map_mul, hNM, Matrix.map_one _ f.map_zero f.map_one]

/-- **Invertible products make a matrix act bijectively.** If `M * N` and `N * M` are both
invertible square matrices, then `M` acts bijectively: `N (M N)⁻¹` is a right inverse of `M` and
`(N M)⁻¹ N` a left inverse. -/
theorem mulVec_bijective_of_isUnit_mul_of_isUnit_mul [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [Semiring R] {M : Matrix m n R} {N : Matrix n m R}
    (hMN : IsUnit (M * N)) (hNM : IsUnit (N * M)) :
    Function.Bijective M.mulVec := by
  obtain ⟨B, hB⟩ := hMN.exists_right_inv
  obtain ⟨A, hA⟩ := hNM.exists_left_inv
  refine ⟨fun v w hvw => ?_, fun v => ⟨N *ᵥ (B *ᵥ v), ?_⟩⟩
  · have h := congrArg (fun u => A *ᵥ (N *ᵥ u)) hvw
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hA, one_mulVec] using h
  · rw [mulVec_mulVec, mulVec_mulVec, hB, one_mulVec]

/-- **Over a field, a matrix between index types of the same size acts bijectively exactly when it
acts injectively.** -/
theorem mulVec_injective_iff_bijective_of_card_eq [Fintype m] [Fintype n] {K : Type*} [Field K]
    {M : Matrix m n K} (hcard : Fintype.card m = Fintype.card n) :
    Function.Injective M.mulVec ↔ Function.Bijective M.mulVec := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  -- Injective and surjective agree for a linear map between spaces of equal dimension.
  rw [← coe_mulVecLin] at h ⊢
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hcard])).1 h

/-- **Injectivity on row vectors gives injectivity on column vectors.** Over a commutative ring, a
matrix with at most as many columns as rows that acts injectively on row vectors acts injectively
on column vectors. The hypotheses force it to be square, unless the ring is trivial. -/
theorem mulVec_injective_of_vecMul_injective [Fintype m] [Fintype n] {R : Type*} [CommRing R]
    {M : Matrix m n R} (hcard : Fintype.card n ≤ Fintype.card m)
    (hM : Function.Injective fun v ↦ v ᵥ* M) : Function.Injective M.mulVec := by
  classical
  nontriviality R
  let e := Fintype.equivOfCardEq (hcard.antisymm (card_le_of_injective R M.vecMulLinear hM))
  have hN : (M.submatrix e id).Nonsingular :=
    .of_linearIndependent_row <| vecMul_injective_iff.1 fun v w hvw ↦ by
      simp only [submatrix_vecMul_equiv, Function.comp_id] at hvw
      exact e.symm.surjective.injective_comp_right (hM hvw)
  refine fun v w hvw ↦ mulVec_injective_iff.2 hN.linearIndependent_col ?_
  rw [← Equiv.coe_refl, submatrix_mulVec_equiv, submatrix_mulVec_equiv]
  exact congrArg (fun x ↦ (x ∘ e)) hvw

/-- **A two-sided inverse of a matrix joining only equal degrees joins only equal degrees.** Give
the indices of `m` and `n` degrees `gm` and `gn`. If every nonzero entry `A i j` has
`gm i = gn j`, and `N` is a two-sided inverse of `A`, then every nonzero entry `N j i` has
`gn j = gm i`. -/
theorem eq_of_mul_eq_one_of_mul_eq_one_of_apply_ne_zero [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {ι R : Type*} [Semiring R] {gm : m → ι} {gn : n → ι} {A : Matrix m n R}
    (hA : ∀ i j, A i j ≠ 0 → gm i = gn j) {N : Matrix n m R} (hAN : A * N = 1)
    (hNA : N * A = 1) {j : n} {i : m} (hN : N j i ≠ 0) : gn j = gm i := by
  classical
  -- The truncation `T` of `N` to the entries joining equal degrees is again a right inverse of
  -- `A`, so it is `N`.
  set T : Matrix n m R := of fun j i => if gn j = gm i then N j i else 0 with hT
  have hAT : A * T = 1 := by
    ext i i'
    have hterm : ∀ j, A i j * T j i' = if gm i = gm i' then A i j * N j i' else 0 := by
      intro j
      by_cases hij : A i j = 0
      · simp [hij]
      · simp [hT, hA i j hij]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => hterm j]
    split_ifs with h
    · rw [← Matrix.mul_apply, hAN]
    · rw [Finset.sum_const_zero, one_apply_ne fun hii' => h (congrArg gm hii')]
  have hTN : T = N := by rw [← Matrix.one_mul T, ← hNA, Matrix.mul_assoc, hAT, Matrix.mul_one]
  have hTji : T j i ≠ 0 := by rwa [hTN]
  by_contra hne
  exact hTji (by simp [hT, hne])

/-- **A map computed by a matrix is bijective exactly when the matrix acts bijectively.** A map
`F` between finitely supported functions on finite types which, read on coordinates through
`Finsupp.equivFunOnFinite`, is multiplication by `M`, is bijective exactly when `M` acts
bijectively. -/
theorem bijective_iff_mulVec_bijective_of_equivFunOnFinite {σ τ S : Type*} [Fintype σ] [Finite τ]
    [Semiring S] {F : (σ →₀ S) → τ →₀ S} {M : Matrix τ σ S}
    (hF : ∀ v w, F (Finsupp.equivFunOnFinite.symm v) w = (M *ᵥ v) w) :
    Function.Bijective F ↔ Function.Bijective M.mulVec := by
  have h : F = Finsupp.equivFunOnFinite.symm ∘ M.mulVec ∘ Finsupp.equivFunOnFinite := by
    funext c
    ext w
    simpa using hF (Finsupp.equivFunOnFinite c) w
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

end Matrix
