/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.MoorePenrose
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank

/-!
# The Moore–Penrose inverse of a full-rank factorization

If `A = F * G` where `F : Matrix m k 𝕜` has full column rank and `G : Matrix k n 𝕜` has full row
rank (both of rank `Fintype.card k`), then the Gram matrices `Fᴴ * F` and `G * Gᴴ` are invertible
and MacDuffee's formula gives the Moore–Penrose inverse

```text
(F G)⁺ = Gᴴ (G Gᴴ)⁻¹ (Fᴴ F)⁻¹ Fᴴ = G⁺ F⁺.
```

## Main results

* `Matrix.moorePenroseInverse_mul_of_rank_eq`: MacDuffee's formula.
* `Matrix.moorePenroseInverse_mul_eq_mul_moorePenroseInverse_of_rank_eq`:
  `(F * G)⁺ = G⁺ * F⁺` for a full-rank factorization.

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapter 1, Section 6, Theorem 5.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype k] [DecidableEq k]

open scoped ComplexOrder

/-- **MacDuffee's formula.** For a full-rank factorization `F * G`, with `F` of full column rank
and `G` of full row rank, `(F * G)⁺ = Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ`. -/
theorem moorePenroseInverse_mul_of_rank_eq {F : Matrix m k 𝕜} {G : Matrix k n 𝕜}
    (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    (F * G).moorePenroseInverse = Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ := by
  have hP1 : G * Gᴴ * (G * Gᴴ)⁻¹ = 1 := mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_mul_conjTranspose_self_iff_rank_eq_card G).mpr hG))
  have hQ1 : (Fᴴ * F)⁻¹ * (Fᴴ * F) = 1 := nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF))
  have hPh := (isHermitian_mul_conjTranspose_self G).inv
  have hQh := (isHermitian_conjTranspose_mul_self F).inv
  generalize (G * Gᴴ)⁻¹ = P at hP1 hPh ⊢
  generalize (Fᴴ * F)⁻¹ = Q at hQ1 hQh ⊢
  have hAD : F * G * (Gᴴ * P * Q * Fᴴ) = F * Q * Fᴴ :=
    calc _ = F * (G * Gᴴ * P) * Q * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP1, Matrix.mul_one]
  have hDA : Gᴴ * P * Q * Fᴴ * (F * G) = Gᴴ * P * G :=
    calc _ = Gᴴ * P * (Q * (Fᴴ * F)) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ1, Matrix.mul_one]
  refine (eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_).symm
  · rw [hAD]
    calc F * Q * Fᴴ * (F * G) = F * (Q * (Fᴴ * F)) * G := by simp only [Matrix.mul_assoc]
      _ = F * G := by rw [hQ1, Matrix.mul_one]
  · rw [hDA]
    calc Gᴴ * P * G * (Gᴴ * P * Q * Fᴴ) = Gᴴ * P * (G * Gᴴ * P) * Q * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Gᴴ * P * Q * Fᴴ := by rw [hP1, Matrix.mul_one]
  · rw [hAD]
    exact isHermitian_mul_mul_conjTranspose F hQh
  · rw [hDA]
    exact isHermitian_conjTranspose_mul_mul G hPh

/-- For a full-rank factorization `F * G` the Moore–Penrose inverse reverses the product:
`(F * G)⁺ = G⁺ * F⁺`. -/
theorem moorePenroseInverse_mul_eq_mul_moorePenroseInverse_of_rank_eq {F : Matrix m k 𝕜}
    {G : Matrix k n 𝕜}
    (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    (F * G).moorePenroseInverse = G.moorePenroseInverse * F.moorePenroseInverse := by
  rw [moorePenroseInverse_mul_of_rank_eq hF hG,
    moorePenroseInverse_eq_conjTranspose_mul_inv
      ((isUnit_mul_conjTranspose_self_iff_rank_eq_card G).mpr hG),
    moorePenroseInverse_eq_inv_mul_conjTranspose
      ((isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF)]
  simp only [Matrix.mul_assoc]

end Matrix
