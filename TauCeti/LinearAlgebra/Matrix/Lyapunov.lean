/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
public import TauCeti.LinearAlgebra.Matrix.OfReal
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The Lyapunov operator on matrices

For a square matrix `A` over a commutative star ring, the Lyapunov operator is the map
`X ↦ A * X + X * Aᴴ`. It is the Sylvester map `Matrix.sylvesterMap A (-Aᴴ)`, and it is used in
that form here; `A * X + X * Aᴴ = C` is the (continuous-time) Lyapunov equation.

Over an algebraically closed field with a star operation the spectrum of `-Aᴴ` is the set of the
`-star ν` for `ν` in the spectrum of `A`, so the Lyapunov operator is bijective exactly when
`μ + star ν ≠ 0` for all spectral values `μ` and `ν` of `A`. When the operator is injective, the
solution of the Lyapunov equation with a Hermitian right side is Hermitian, since its conjugate
transpose solves the same equation.

## Main results

* `Matrix.sylvesterMap_neg_conjTranspose_apply`: the Lyapunov operator sends `X` to
  `A * X + X * Aᴴ`.
* `Matrix.bijective_sylvesterMap_neg_conjTranspose_iff`: over an algebraically closed field with
  a star operation, the Lyapunov operator of `A` is bijective if and only if `μ + star ν ≠ 0` for
  all `μ` and `ν` in the spectrum of `A`.
* `Matrix.isHermitian_of_lyapunov`: if the Lyapunov operator of `A` is injective, `C` is Hermitian
  and `A * X + X * Aᴴ = C`, then `X` is Hermitian.
* `Matrix.lyapunov_smul_one_sub_of_star_eq_neg`: if `star s = -s`, the shifted matrix
  `s • 1 - A` satisfies the control and observation identities.
* `Matrix.lyapunov_submatrix_of_diagonal`: common diagonal solutions pass to principal submatrices.
* `Matrix.transpose_mul_add_mul_eq_of_mul_eq_mul`: if `M * B = D * M`, congruence by `M` carries
  the operator `R ↦ Dᵀ * R + R * D` to `X ↦ Bᵀ * X + X * B`.
* `TauCeti.Matrix.map_lyapunov_iff`: injective maps that preserve addition, multiplication and
  the star operation preserve and reflect the adjoint Lyapunov equation.
* `TauCeti.Matrix.map_ofReal_lyapunov_iff`: complexification preserves and reflects the
  real equation `Aᵀ P + P A = -Q`.
* `Matrix.star_dotProduct_lyapunov_mulVec`: for `D v = μ v`, the exact value of
  `vᴴ (Dᴴ X + X D) v` is `(μ + star μ) (vᴴ X v)`.
* `Matrix.re_star_dotProduct_lyapunov_mulVec`: for `D v = μ v`, the real part of
  `vᴴ (Dᴴ X + X D) v` equals `2 Re(μ) Re(vᴴ X v)`.
* `Matrix.PosSemidef.re_neg_of_lyapunov`: strict decrease of a positive semidefinite form
  on an eigenvector forces the eigenvalue into the open left half-plane.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996: §15.2.1, p. 316.
* G. W. Stewart, J.-G. Sun, *Matrix Perturbation Theory*, Academic Press, 1990: Corollary V.1.4,
  p. 223.
-/

public section

open scoped Matrix

namespace Matrix

variable {n R : Type*} [Fintype n]

section CommRing

variable [CommRing R] [StarRing R]

/-- The Lyapunov operator `sylvesterMap A (-Aᴴ)` sends `X` to `A * X + X * Aᴴ`. -/
theorem sylvesterMap_neg_conjTranspose_apply (A X : Matrix n n R) :
    sylvesterMap A (-Aᴴ) X = A * X + X * Aᴴ := by
  rw [sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add]

/-- If the Lyapunov operator `X ↦ A * X + X * Aᴴ` is injective, then a solution `X` of the
Lyapunov equation `A * X + X * Aᴴ = C` with a Hermitian right side `C` is Hermitian: its
conjugate transpose solves the same equation. -/
theorem isHermitian_of_lyapunov {A X C : Matrix n n R}
    (hA : Function.Injective (sylvesterMap A (-Aᴴ))) (hC : C.IsHermitian)
    (hX : A * X + X * Aᴴ = C) : X.IsHermitian := by
  have hXH : A * Xᴴ + Xᴴ * Aᴴ = C := by
    simpa [conjTranspose_add, conjTranspose_mul, hC.eq, add_comm] using
      congrArg conjTranspose hX
  exact hA (by simp only [sylvesterMap_neg_conjTranspose_apply, hXH, hX])

/-- For a skew-adjoint scalar `s`, the shift terms cancel in both Lyapunov equations
for the pencil `s • 1 - A`. -/
theorem lyapunov_smul_one_sub_of_star_eq_neg {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq n]
    {A P Q : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {s : R}
    (hs : star s = -s)
    (hc : A * P + P * Aᴴ + B * Bᴴ = 0) (ho : Aᴴ * Q + Q * A + Cᴴ * C = 0) :
    (s • (1 : Matrix n n R) - A) * P + P * (s • (1 : Matrix n n R) - A)ᴴ = B * Bᴴ ∧
    (s • (1 : Matrix n n R) - A)ᴴ * Q + Q * (s • (1 : Matrix n n R) - A) = Cᴴ * C := by
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hs, neg_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rw [eq_neg_of_add_eq_zero_right hc]
    abel
  · rw [eq_neg_of_add_eq_zero_right ho]
    abel

end CommRing

/-- Restrict a common diagonal solution of the two Lyapunov equations to a principal
submatrix. The state indices can be repeated because the diagonal factors collapse
each sum over the state space to a single entry. -/
theorem lyapunov_submatrix_of_diagonal {S m p r : Type*} [Semiring S] [StarRing S]
    [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {A : Matrix n n S} {B : Matrix n m S} {C : Matrix p n S} (e : r → n) {d : n → S}
    (hc : A * diagonal d + diagonal d * Aᴴ + B * Bᴴ = 0)
    (ho : Aᴴ * diagonal d + diagonal d * A + Cᴴ * C = 0) :
    A.submatrix e e * diagonal (d ∘ e) + diagonal (d ∘ e) * (A.submatrix e e)ᴴ +
      B.submatrix e id * (B.submatrix e id)ᴴ = 0 ∧
    (A.submatrix e e)ᴴ * diagonal (d ∘ e) + diagonal (d ∘ e) * A.submatrix e e +
      (C.submatrix id e)ᴴ * C.submatrix id e = 0 := by
  constructor <;> ext i j : 1 <;>
    [have h := congrFun (congrFun hc (e i)) (e j); have h := congrFun (congrFun ho (e i)) (e j)] <;>
    rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul] at h ⊢ <;>
    simpa only [conjTranspose_apply, Matrix.mul_apply, submatrix_apply, Function.comp_apply,
      id_eq, Matrix.zero_apply] using h

/-- The Lyapunov operator `X ↦ Bᵀ * X + X * B` transported along a matrix `M` intertwining `B`
with `D`: if `M * B = D * M`, then congruence by `M` carries `Dᵀ * R + R * D` to
`Bᵀ * (Mᵀ * R * M) + (Mᵀ * R * M) * B`. -/
theorem transpose_mul_add_mul_eq_of_mul_eq_mul {m α : Type*} [Fintype m]
    [NonUnitalCommSemiring α] {B : Matrix n n α} {D R : Matrix m m α} {M : Matrix m n α}
    (h : M * B = D * M) :
    Bᵀ * (Mᵀ * R * M) + Mᵀ * R * M * B = Mᵀ * (Dᵀ * R + R * D) * M := by
  have h₁ : Bᵀ * Mᵀ = Mᵀ * Dᵀ := by rw [← transpose_mul, h, transpose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᵀ, h₁, h, Matrix.mul_assoc]

/-- Applying a star-preserving injective ring map entrywise preserves and reflects
the Lyapunov equation. Neither ring needs a unit or associative multiplication. -/
theorem _root_.TauCeti.Matrix.map_lyapunov_iff {S F : Type*}
    [NonUnitalNonAssocRing R] [Star R] [NonUnitalNonAssocRing S] [Star S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) (hf : Function.Injective f)
    (hstar : Function.Semiconj f star star) {A P Q : Matrix n n R} :
    (A.map f)ᴴ * P.map f + P.map f * A.map f = -(Q.map f) ↔ Aᴴ * P + P * A = -Q := by
  have hinj : Function.Injective (fun M : Matrix n n R ↦ M.map f) :=
    _root_.Matrix.map_injective hf
  rw [← hinj.eq_iff]
  simp only [_root_.Matrix.map_add f (_root_.map_add f), _root_.Matrix.map_mul,
    _root_.Matrix.conjTranspose_map f hstar, _root_.Matrix.map_neg f (_root_.map_neg f)]

/-- Complexification takes the real Lyapunov equation to the adjoint equation and reflects
solutions, with no symmetry or stability assumptions. -/
theorem _root_.TauCeti.Matrix.map_ofReal_lyapunov_iff {A P Q : Matrix n n ℝ} :
    (A.map ((↑) : ℝ → ℂ))ᴴ * P.map ((↑) : ℝ → ℂ) +
      P.map ((↑) : ℝ → ℂ) * A.map ((↑) : ℝ → ℂ) + Q.map ((↑) : ℝ → ℂ) = 0 ↔
        Aᵀ * P + P * A = -Q := by
  rw [add_eq_zero_iff_eq_neg, ← _root_.Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact TauCeti.Matrix.map_lyapunov_iff Complex.ofRealHom Complex.ofRealHom.injective
    (fun x ↦ (Complex.conj_ofReal x).symm) (A := A) (P := P) (Q := Q)

/-- On an eigenvector of `D`, the Lyapunov form of `X` is its quadratic form scaled
by `μ + star μ`. The matrix `X` need not be Hermitian. -/
theorem star_dotProduct_lyapunov_mulVec [NonUnitalCommSemiring R] [StarRing R]
    {D : Matrix n n R} {v : n → R} {μ : R} (X : Matrix n n R) (hv : D *ᵥ v = μ • v) :
    star v ⬝ᵥ (Dᴴ * X + X * D) *ᵥ v = (μ + star μ) * (star v ⬝ᵥ X *ᵥ v) := by
  -- StarMul.toStarModule needs a CommMonoid. Without a unit, use commutativity
  -- directly for the star and scalar identities.
  let _ : StarModule R R := ⟨star_mul'⟩
  let _ : SMulCommClass R R R := ⟨mul_left_comm⟩
  rw [add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mul_mulVec]
  simp only [← mulVec_mulVec, hv, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [← _root_.add_mul, add_comm (star μ) μ]

section RCLike

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {D : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}

/-- On an eigenvector of `D` the Lyapunov form scales the real part of the quadratic form
of `X` by `2 * RCLike.re μ`. The weight `X` need not be Hermitian. -/
theorem re_star_dotProduct_lyapunov_mulVec (X : Matrix n n 𝕜) (hv : D *ᵥ v = μ • v) :
    RCLike.re (star v ⬝ᵥ (Dᴴ * X + X * D) *ᵥ v) =
      2 * RCLike.re μ * RCLike.re (star v ⬝ᵥ X *ᵥ v) := by
  rw [star_dotProduct_lyapunov_mulVec X hv, RCLike.star_def, RCLike.add_conj,
    ← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]

/-- If a positive semidefinite form decreases strictly on an eigenvector, the eigenvalue
has negative real part. -/
theorem PosSemidef.re_neg_of_lyapunov {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hv : D *ᵥ v = μ • v)
    (h : RCLike.re (star v ⬝ᵥ (Dᴴ * X + X * D) *ᵥ v) < 0) : RCLike.re μ < 0 := by
  rw [re_star_dotProduct_lyapunov_mulVec X hv] at h
  have hx := (RCLike.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).1
  exact neg_of_mul_neg_right (neg_of_mul_neg_left h hx) zero_le_two

end RCLike

variable {K : Type*} [Field K] [IsAlgClosed K] [StarRing K] [DecidableEq n]

/-- **Unique solvability of the Lyapunov equation.** Over an algebraically closed field with a
star operation, the Lyapunov operator `X ↦ A * X + X * Aᴴ` is bijective if and only if
`μ + star ν ≠ 0` for all `μ` and `ν` in the spectrum of `A`. -/
theorem bijective_sylvesterMap_neg_conjTranspose_iff (A : Matrix n n K) :
    Function.Bijective (sylvesterMap A (-Aᴴ)) ↔
      ∀ μ ∈ spectrum K A, ∀ ν ∈ spectrum K A, μ + star ν ≠ 0 := by
  rw [bijective_sylvesterMap_iff, ← spectrum.neg_eq, ← star_eq_conjTranspose, spectrum.map_star,
    Set.disjoint_left]
  refine ⟨fun h μ hμ ν hν hμν ↦ h hμ ?_, fun h μ hμ hμ' ↦ ?_⟩
  · simp only [Set.mem_neg, Set.mem_star, eq_neg_of_add_eq_zero_left hμν, neg_neg, star_star]
    exact hν
  · simp only [Set.mem_neg, Set.mem_star] at hμ'
    exact h μ hμ _ hμ' (by rw [star_star, add_neg_cancel])

end Matrix
