/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Singular values of Hadamard products

For rectangular matrices `A` and `B` of the same shape over `ℝ` or `ℂ`, with singular values
`s₀ ≥ s₁ ≥ ⋯` (indexed by `ℕ`, and zero from the smaller dimension on), the Hadamard product
`A ⊙ B` satisfies

`∑_{i < k} sᵢ(A ⊙ B) ≤ ∑_{i < k} sᵢ(A) sᵢ(B)` for every `k`.

## Main results

* `Matrix.sum_singularValues_hadamard_le`: the bound on the Ky Fan sums of a Hadamard product.

## Implementation notes

Horn and Johnson derive the inequality from a stronger one, which involves the ordered diagonal
entries of `(A Aᴴ)^(1/2)` and `(Aᴴ A)^(1/2)`. Here it is proved directly. By Ky Fan's maximum
principle the left side is bounded by the sums `∑ₗ ⟪uₗ, (A ⊙ B) vₗ⟫` over orthonormal families of
at most `k` vectors. Inserting the singular expansions of `A` and `B` writes such a sum as a
combination of the products `sᵢ(A) sⱼ(B)`, and Bessel's inequality shows that the moduli of the
coefficients are bounded by weights with row and column sums at most `1` and total mass at most `k`.
The estimate `LinearMap.sum_singularValues_mul_singularValues_mul_le` for such weights finishes.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 5.5.4, p. 334.
-/

public section

open Module Finset
open scoped ComplexConjugate InnerProductSpace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

namespace Matrix

variable {m n ι κ κ' : Type*} [Fintype m] [Fintype n]

section Weight

variable [Fintype ι]

/-- The squared moduli of `∑ᵣ conj (uₗ r) xᵢ(r) zⱼ(r)`, summed over `l`. -/
private noncomputable def hadamardWeight (u : ι → EuclideanSpace 𝕜 m) (x : κ → EuclideanSpace 𝕜 m)
    (z : κ' → EuclideanSpace 𝕜 m) (i : κ) (j : κ') : ℝ :=
  ∑ l, ‖∑ r, conj (u l r) * (x i r * z j r)‖ ^ 2

/-- `hadamardWeight u x z` is symmetric in the families `x` and `z`. -/
private lemma hadamardWeight_swap (u : ι → EuclideanSpace 𝕜 m) (x : κ → EuclideanSpace 𝕜 m)
    (z : κ' → EuclideanSpace 𝕜 m) (i : κ) (j : κ') :
    hadamardWeight u x z i j = hadamardWeight u z x j i := by
  simp only [hadamardWeight, mul_comm (x i _)]

/-- Bessel's inequality for a family `z`, at the vector with the coordinates `u r * conj (x r)`. -/
private lemma sum_sq_norm_sum_mul_le [Fintype κ'] {z : κ' → EuclideanSpace 𝕜 m}
    (hz : ∀ w, ∑ j, ‖⟪z j, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (u x : EuclideanSpace 𝕜 m) :
    ∑ j, ‖∑ r, conj (u r) * (x r * z j r)‖ ^ 2 ≤ ∑ r, ‖u r‖ ^ 2 * ‖x r‖ ^ 2 := by
  have h := hz (WithLp.toLp 2 fun r ↦ u r * conj (x r))
  simp only [EuclideanSpace.norm_sq_eq, norm_mul, RCLike.norm_conj, mul_pow] at h
  refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) h
  rw [← RCLike.norm_conj, map_sum, PiLp.inner_apply]
  simp only [map_mul, RCLike.conj_conj, RCLike.inner_apply, mul_assoc]

/-- Bessel's inequality for a family `x`, at a vector of the standard basis. -/
private lemma sum_sq_norm_apply_le {x : ι → EuclideanSpace 𝕜 m}
    (hx : ∀ w, ∑ i, ‖⟪x i, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (r : m) : ∑ i, ‖x i r‖ ^ 2 ≤ 1 := by
  classical
  simpa [EuclideanSpace.inner_single_right] using hx (EuclideanSpace.single r 1)

/-- If `z` satisfies Bessel's inequality, the rows of `hadamardWeight u x z` have sum at most
`∑ l, ∑ r, ‖u l r‖ ^ 2 * ‖x i r‖ ^ 2`. -/
private lemma sum_hadamardWeight_le_sum_sum [Fintype κ'] {z : κ' → EuclideanSpace 𝕜 m}
    (hz : ∀ w, ∑ j, ‖⟪z j, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (u : ι → EuclideanSpace 𝕜 m)
    (x : κ → EuclideanSpace 𝕜 m) (i : κ) :
    ∑ j, hadamardWeight u x z i j ≤ ∑ l, ∑ r, ‖u l r‖ ^ 2 * ‖x i r‖ ^ 2 := by
  simp only [hadamardWeight]
  rw [sum_comm]
  exact sum_le_sum fun l _ ↦ sum_sq_norm_sum_mul_le hz (u l) (x i)

/-- If `u` and `z` satisfy Bessel's inequality, the rows of `hadamardWeight u x z` have sum at most
`‖x i‖ ^ 2`. -/
private lemma sum_hadamardWeight_le [Fintype κ'] {u : ι → EuclideanSpace 𝕜 m}
    {z : κ' → EuclideanSpace 𝕜 m}
    (hu : ∀ w, ∑ l, ‖⟪u l, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (hz : ∀ w, ∑ j, ‖⟪z j, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2)
    (x : κ → EuclideanSpace 𝕜 m) (i : κ) : ∑ j, hadamardWeight u x z i j ≤ ‖x i‖ ^ 2 := by
  calc ∑ j, hadamardWeight u x z i j
      ≤ ∑ l, ∑ r, ‖u l r‖ ^ 2 * ‖x i r‖ ^ 2 := sum_hadamardWeight_le_sum_sum hz u x i
    _ = ∑ r, (∑ l, ‖u l r‖ ^ 2) * ‖x i r‖ ^ 2 := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ r, ‖x i r‖ ^ 2 :=
        sum_le_sum fun r _ ↦ mul_le_of_le_one_left (sq_nonneg _) (sum_sq_norm_apply_le hu r)
    _ = ‖x i‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm

/-- If `x` and `z` satisfy Bessel's inequality, the total mass of `hadamardWeight u x z` is at most
`∑ l, ‖u l‖ ^ 2`. -/
private lemma sum_sum_hadamardWeight_le [Fintype κ] [Fintype κ'] {x : κ → EuclideanSpace 𝕜 m}
    {z : κ' → EuclideanSpace 𝕜 m} (hx : ∀ w, ∑ i, ‖⟪x i, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hz : ∀ w, ∑ j, ‖⟪z j, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2) (u : ι → EuclideanSpace 𝕜 m) :
    ∑ i, ∑ j, hadamardWeight u x z i j ≤ ∑ l, ‖u l‖ ^ 2 := by
  calc ∑ i, ∑ j, hadamardWeight u x z i j
      ≤ ∑ i, ∑ l, ∑ r, ‖u l r‖ ^ 2 * ‖x i r‖ ^ 2 :=
        sum_le_sum fun i _ ↦ sum_hadamardWeight_le_sum_sum hz u x i
    _ = ∑ l, ∑ r, ‖u l r‖ ^ 2 * ∑ i, ‖x i r‖ ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ l, ‖u l‖ ^ 2 := by
        refine sum_le_sum fun l _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_le_sum fun r _ ↦
          mul_le_of_le_one_right (sq_nonneg _) (sum_sq_norm_apply_le hx r)

end Weight

variable [DecidableEq n]

/-- The singular expansion of the entries of a matrix. -/
private lemma apply_eq_sum_singularValues_mul (A : Matrix m n 𝕜) (r : m) (c : n) :
    A r c = ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)), (A.toEuclideanLin.singularValues i : 𝕜) *
      (A.toEuclideanLin.leftSingularVector i r *
        conj (A.toEuclideanLin.rightSingularBasis i c)) := by
  have h := congr($(A.toEuclideanLin.apply_eq_sum_singularValues_smul
    (EuclideanSpace.single c 1)) r)
  simpa [EuclideanSpace.inner_single_right, RCLike.real_smul_eq_coe_mul,
    mul_comm (conj ((A.toEuclideanLin.rightSingularBasis _) c))] using h

/-- The singular expansion of the form `⟪u, (A ⊙ B) v⟫`. -/
private lemma inner_toEuclideanLin_hadamard (A B : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 m)
    (v : EuclideanSpace 𝕜 n) :
    ⟪u, (A ⊙ B).toEuclideanLin v⟫_𝕜 =
      ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)), ∑ j : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)),
        ((A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues j : ℝ) : 𝕜) *
          ((∑ r, conj (u r) * (A.toEuclideanLin.leftSingularVector i r *
              B.toEuclideanLin.leftSingularVector j r)) *
            conj (∑ c, conj (v c) * (A.toEuclideanLin.rightSingularBasis i c *
              B.toEuclideanLin.rightSingularBasis j c))) := by
  -- Both sides are the sum of the same terms over `r`, `c`, `i` and `j`.
  let f (p : m × n) (q : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) × Fin (finrank 𝕜 _)) : 𝕜 :=
    (A.toEuclideanLin.singularValues q.1 * B.toEuclideanLin.singularValues q.2) *
      (conj (u p.1) * (A.toEuclideanLin.leftSingularVector q.1 p.1 *
          B.toEuclideanLin.leftSingularVector q.2 p.1) *
        (v p.2 * (conj (A.toEuclideanLin.rightSingularBasis q.1 p.2) *
          conj (B.toEuclideanLin.rightSingularBasis q.2 p.2))))
  calc ⟪u, (A ⊙ B).toEuclideanLin v⟫_𝕜
      = ∑ p, ∑ q, f p q := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct,
          hadamard_apply, Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun c _ ↦ ?_
        rw [apply_eq_sum_singularValues_mul A, apply_eq_sum_singularValues_mul B, sum_mul_sum]
        simp only [sum_mul, f]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    _ = ∑ q, ∑ p, f p q := sum_comm
    _ = _ := by
        simp only [f, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.ofReal_mul, map_sum, sum_mul_sum]
        simp only [mul_sum, map_mul, RCLike.conj_conj]

/-- The expansion step of `Matrix.sum_singularValues_hadamard_le`: a sum of forms
`⟪uₗ, (A ⊙ B) vₗ⟫` is at most the sum of the products of singular values weighted by the averages
of the weights that the families `u` and `v` place on the pairs of left and of right singular
vectors. -/
private lemma norm_sum_inner_toEuclideanLin_hadamard_le [Fintype ι] (A B : Matrix m n 𝕜)
    (u : ι → EuclideanSpace 𝕜 m) (v : ι → EuclideanSpace 𝕜 n) :
    ‖∑ l, ⟪u l, (A ⊙ B).toEuclideanLin (v l)⟫_𝕜‖ ≤
      ∑ i : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)), ∑ j : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)),
        A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues j *
          ((hadamardWeight u A.toEuclideanLin.leftSingularVector
              B.toEuclideanLin.leftSingularVector i j +
            hadamardWeight v A.toEuclideanLin.rightSingularBasis
              B.toEuclideanLin.rightSingularBasis i j) / 2) := by
  simp_rw [inner_toEuclideanLin_hadamard]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  have hσ := mul_nonneg (A.toEuclideanLin.singularValues_nonneg i)
    (B.toEuclideanLin.singularValues_nonneg j)
  rw [← mul_sum, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hσ]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hσ
  simp only [hadamardWeight, ← sum_add_distrib, sum_div]
  refine sum_le_sum fun l _ ↦ ?_
  rw [norm_mul, RCLike.norm_conj, le_div_iff₀ two_pos, mul_comm _ (2 : ℝ), ← mul_assoc]
  exact two_mul_le_add_sq _ _

/-- **Singular values of a Hadamard product.** For matrices `A` and `B` of the same shape over `ℝ`
or `ℂ` and every `k`, the sum of the `k` largest singular values of the Hadamard product `A ⊙ B` is
at most the sum of the products of the `k` largest singular values of `A` and `B`, taken in
decreasing order: `∑_{i < k} sᵢ(A ⊙ B) ≤ ∑_{i < k} sᵢ(A) sᵢ(B)`. -/
theorem sum_singularValues_hadamard_le (A B : Matrix m n 𝕜) (k : ℕ) :
    ∑ i ∈ range k, (A ⊙ B).toEuclideanLin.singularValues i ≤
      ∑ i ∈ range k, A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i := by
  rw [← LinearMap.kyFanSum_def, LinearMap.kyFanSum_le_iff]
  intro p hp u v hu hv
  -- Bessel's inequality for the families and for the singular vectors.
  have hu' (w) : ∑ l, ‖⟪u l, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2 := hu.sum_inner_products_le w
  have hv' (w) : ∑ l, ‖⟪v l, w⟫_𝕜‖ ^ 2 ≤ ‖w‖ ^ 2 := hv.sum_inner_products_le w
  have hx := A.toEuclideanLin.sum_norm_inner_leftSingularVector_sq_le
  have hz := B.toEuclideanLin.sum_norm_inner_leftSingularVector_sq_le
  have hy (w) := (A.toEuclideanLin.rightSingularBasis.sum_sq_norm_inner_right w).le
  have hw (w) := (B.toEuclideanLin.rightSingularBasis.sum_sq_norm_inner_right w).le
  refine (norm_sum_inner_toEuclideanLin_hadamard_le A B u v).trans
    (LinearMap.sum_singularValues_mul_singularValues_mul_le _ _
      (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_)
  · simp only [hadamardWeight]
    positivity
  · have h₁ := (sum_hadamardWeight_le hu' hz _ i).trans (pow_le_one₀ (norm_nonneg _)
      (A.toEuclideanLin.norm_leftSingularVector_le_one i))
    have h₂ := sum_hadamardWeight_le hv' hw A.toEuclideanLin.rightSingularBasis i
    rw [OrthonormalBasis.norm_eq_one, one_pow] at h₂
    rw [← sum_div, sum_add_distrib]
    linarith
  · have h₁ := (sum_hadamardWeight_le hu' hx _ j).trans (pow_le_one₀ (norm_nonneg _)
      (B.toEuclideanLin.norm_leftSingularVector_le_one j))
    have h₂ := sum_hadamardWeight_le hv' hy B.toEuclideanLin.rightSingularBasis j
    rw [OrthonormalBasis.norm_eq_one, one_pow] at h₂
    simp only [hadamardWeight_swap _ B.toEuclideanLin.leftSingularVector,
      hadamardWeight_swap _ B.toEuclideanLin.rightSingularBasis] at h₁ h₂
    rw [← sum_div, sum_add_distrib]
    linarith
  · have h₁ := sum_sum_hadamardWeight_le hx hz u
    have h₂ := sum_sum_hadamardWeight_le hy hw v
    simp only [hu.1, hv.1, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_one] at h₁ h₂
    simp only [← sum_div, sum_add_distrib]
    have : (p : ℝ) ≤ k := mod_cast hp
    linarith

end Matrix
