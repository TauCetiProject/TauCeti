/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.MoorePenrose
import TauCeti.LinearAlgebra.Matrix.MoorePenrose
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Moore–Penrose inverse of a full-rank factorization

If `A = F * G` where `F : Matrix m k 𝕜` has full column rank and `G : Matrix k n 𝕜` has full row
rank (both of rank `Fintype.card k`), then the Gram matrices `Fᴴ * F` and `G * Gᴴ` are invertible
and MacDuffee's formula gives the Moore–Penrose inverse

```text
(F G)⁺ = Gᴴ (G Gᴴ)⁻¹ (Fᴴ F)⁻¹ Fᴴ = G⁺ F⁺.
```

## Main results

* `Matrix.moorePenroseInverse_mul_eq_mul_moorePenroseInverse_of_rank_eq_card`:
  `(F * G)⁺ = G⁺ * F⁺` for a full-rank factorization.
* `Matrix.moorePenroseInverse_mul_of_rank_eq_card`: MacDuffee's formula.

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapter 1, Section 6, Theorem 5.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype k] [DecidableEq k]

open scoped ComplexOrder

/-- For a full-rank factorization `F * G` the Moore–Penrose inverse reverses the product:
`(F * G)⁺ = G⁺ * F⁺`. -/
theorem moorePenroseInverse_mul_eq_mul_moorePenroseInverse_of_rank_eq_card {F : Matrix m k 𝕜}
    {G : Matrix k n 𝕜}
    (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    (F * G).moorePenroseInverse = G.moorePenroseInverse * F.moorePenroseInverse := by
  have hFF : F.moorePenroseInverse * F = 1 :=
    moorePenroseInverse_mul_eq_one ((isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF)
  have hGG : G * G.moorePenroseInverse = 1 :=
    mul_moorePenroseInverse_eq_one ((isUnit_mul_conjTranspose_self_iff_rank_eq_card G).mpr hG)
  have h₁ : F * G * (G.moorePenroseInverse * F.moorePenroseInverse) =
      F * F.moorePenroseInverse := by
    calc _ = F * (G * G.moorePenroseInverse) * F.moorePenroseInverse := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGG, Matrix.mul_one]
  have h₂ : G.moorePenroseInverse * F.moorePenroseInverse * (F * G) =
      G.moorePenroseInverse * G := by
    calc _ = G.moorePenroseInverse * (F.moorePenroseInverse * F) * G := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFF, Matrix.mul_one]
  refine (eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_).symm
  · rw [h₁, ← Matrix.mul_assoc, mul_moorePenroseInverse_mul_self]
  · rw [h₂, ← Matrix.mul_assoc, moorePenroseInverse_mul_self_mul]
  · rw [h₁]
    exact isHermitian_mul_moorePenroseInverse F
  · rw [h₂]
    exact isHermitian_moorePenroseInverse_mul G

/-- **MacDuffee's formula.** For a full-rank factorization `F * G`, with `F` of full column rank
and `G` of full row rank, `(F * G)⁺ = Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ`. -/
theorem moorePenroseInverse_mul_of_rank_eq_card {F : Matrix m k 𝕜} {G : Matrix k n 𝕜}
    (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    (F * G).moorePenroseInverse = Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ := by
  have h := isMoorePenroseInverse_of_eq_mul (A := F * G) rfl hF hG
  exact (eq_moorePenroseInverse_of_penrose h.mul_mul_self h.mul_mul_self' h.isHermitian_mul
    h.isHermitian_mul').symm

end Matrix
