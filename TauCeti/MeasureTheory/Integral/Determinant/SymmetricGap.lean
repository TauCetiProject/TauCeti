/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
public import TauCeti.MeasureTheory.Integral.MeanPrimitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.MeasureTheory.Integral.Determinant.DeBruijn
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# De Bruijn's formula off a symmetric interval

Let `u₀, …, uₘ₋₁` be even differentiable functions on the line, integrable together with their
derivatives, and integrate the determinant of the `2m` functions `u'ᵢ`, `uᵢ` at `2m` points times
`pf [sign(xᵢ - xⱼ) / 2]` over the points off a symmetric interval `(-s, s)`. De Bruijn's formula
gives a Pfaffian of size `2m`, and the parity of the functions reduces it to a determinant of size
`m`: up to a constant that does not depend on the functions or on `s`, the integral is
`det [∫_{|x| ≥ s} uᵢ uⱼ]`.

The reason is that the mean primitive `(ε f)(x) = ½ ∫ sign(x - y) f(y) dy` of an odd function `f`
does not change outside `(-s, s)` when `f` is set to zero in `(-s, s)`
(`TauCeti.meanPrimitive_indicator_compl_Ioo_of_odd`): no boundary term appears, and
`ε (1_{|y| ≥ s} u') = u` at the points `|x| ≥ s`.

For the even Hermite functions this is Gaudin's formula for the probability that the Gaussian
orthogonal ensemble has no eigenvalue in `(-s, s)`.

## Main results

* `TauCeti.integral_det_mul_pfaffian_sign_compl_Ioo`: de Bruijn's formula off a symmetric interval.

## References

* M. Gaudin, *Sur la loi limite de l'espacement des valeurs propres d'une matrice aléatoire*,
  Nucl. Phys. 25 (1961), 447–458.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
-/

public section

open MeasureTheory Matrix Set
open scoped Pointwise

namespace TauCeti

variable {m : ℕ} {u u' : Fin m → ℝ → ℝ}

/-- The entries of de Bruijn's matrix, as integrals against mean primitives. -/
private theorem integral_prod_mul_sign_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2)
        ((volume.restrict B).prod (volume.restrict B)) ∧
      ∫ p : ℝ × ℝ, f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2
        ∂(volume.restrict B).prod (volume.restrict B) =
        ∫ x in B, f x * meanPrimitive (B.indicator g) x := by
  have hi : Integrable (fun p : ℝ × ℝ ↦ f p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * g p.2)
      ((volume.restrict B).prod (volume.restrict B)) := by
    refine ((hf.restrict (s := B)).mul_prod (hg.restrict (s := B))).bdd_mul
      measurable_sign_sub_div_two.aestronglyMeasurable
      (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using abs_sign_div_two_le (p.1 - p.2))
      |>.congr (.of_forall fun p ↦ ?_)
    ring
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [mul_assoc]
  rw [integral_const_mul, meanPrimitive_def]
  simp only [← indicator_mul_right B fun y ↦ (SignType.sign (x - y) : ℝ) / 2]
  rw [integral_indicator hB]

/-- The congruence of the canonical skew matrix by `diag(M, 1)`. -/
private theorem fromBlocks_mul_J_mul_transpose (M : Matrix (Fin m) (Fin m) ℝ) :
    fromBlocks M 0 0 1 * J (Fin m) ℝ * (fromBlocks M 0 0 1)ᵀ = fromBlocks 0 (-M) Mᵀ 0 := by
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- **The matrix of the skew form off a symmetric interval.** For even functions `uᵢ` with
derivatives `u'ᵢ`, the skew form `∫∫ f(x) ½ sign(x - y) g(y)` over the points off `(-s, s)` has in
the functions `u'ᵢ`, `uᵢ` the matrix `D J Dᵀ` with `D = diag([∫_{|x| ≥ s} uᵢ uⱼ], 1)`. -/
private theorem of_integral_sumElim_eq (hd : ∀ i x, HasDerivAt (u i) (u' i x) x)
    (hu : ∀ i, Integrable (u i)) (hu' : ∀ i, Integrable (u' i)) (he : ∀ i, (u i).Even)
    (s : ℝ) :
    (of fun i k : Fin m ⊕ Fin m ↦ ∫ p : ℝ × ℝ,
        Sum.elim u' u i p.1 * ((SignType.sign (p.1 - p.2) : ℝ) / 2) * Sum.elim u' u k p.2
          ∂(volume.restrict (Ioo (-s) s)ᶜ).prod (volume.restrict (Ioo (-s) s)ᶜ)) =
      fromBlocks (of fun i j ↦ ∫ x in (Ioo (-s) s)ᶜ, u i x * u j x) 0 0 1 * J (Fin m) ℝ *
        (fromBlocks (of fun i j ↦ ∫ x in (Ioo (-s) s)ᶜ, u i x * u j x) 0 0 1)ᵀ := by
  set B : Set ℝ := (Ioo (-s) s)ᶜ with hB
  have hBm : MeasurableSet B := measurableSet_Ioo.compl
  have hBs : -B = B := by rw [hB, compl_neg, neg_Ioo, neg_neg]
  have ho (i : Fin m) : (u' i).Odd := fun x ↦ by
    rw [← (hd i (-x)).deriv, ← (hd i x).deriv]
    exact deriv_neg_eq_neg_of_eventually_even (.of_forall (he i))
  -- Off the interval, the mean primitive of the cut-off derivative is the function itself.
  have hmean (i : Fin m) {x : ℝ} (hx : x ∈ B) : meanPrimitive (B.indicator (u' i)) x = u i x := by
    have hx' : s ≤ |x| := not_lt.1 fun h ↦ hx (abs_lt.1 h)
    rw [meanPrimitive_indicator_compl_Ioo_of_odd (hu' i) (ho i) hx',
      meanPrimitive_eq_of_hasDerivAt (hd i) (hu' i) (hu i)]
  have hright (f : ℝ → ℝ) (i : Fin m) : ∫ x in B, f x * meanPrimitive (B.indicator (u' i)) x =
      ∫ x in B, f x * u i x :=
    setIntegral_congr_fun hBm fun x hx ↦ by simp only [hmean i hx]
  rw [fromBlocks_mul_J_mul_transpose]
  ext i k
  rcases i with i | i <;> rcases k with k | k <;>
    simp only [of_apply, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, Matrix.zero_apply,
      Matrix.neg_apply]
  · -- an odd function times an even one
    rw [(integral_prod_mul_sign_mul (hu' i) (hu' k) hBm).2, hright]
    exact setIntegral_eq_zero_of_odd hBs (.of_forall fun x ↦ by rw [ho i x, he k x, neg_mul])
  · -- the transposed entry, by skewness
    have hskew := congrFun₂ (transpose_of_integral_mul_mul_eq_neg (μ := volume.restrict B)
      ![u' i, u k] sign_sub_div_two_swap) 1 0
    simp only [transpose_apply, Matrix.neg_apply, of_apply, cons_val_zero, cons_val_one] at hskew
    rw [hskew, (integral_prod_mul_sign_mul (hu k) (hu' i) hBm).2, hright]
    simp only [mul_comm (u k _)]
  · rw [(integral_prod_mul_sign_mul (hu i) (hu' k) hBm).2, hright]
    simp only [mul_comm (u i _)]
  · -- the mean primitive of an even function is odd
    rw [(integral_prod_mul_sign_mul (hu i) (hu k) hBm).2]
    refine setIntegral_eq_zero_of_odd hBs (.of_forall fun x ↦ ?_)
    rw [he i x, meanPrimitive_apply_neg (c := 1) fun y ↦ ?_]
    · ring
    · have hy : -y ∈ B ↔ y ∈ B := by rw [← Set.mem_neg, hBs]
      by_cases h : y ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (hy.2 h), he k y, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hy.1 h), mul_zero]

/-- **De Bruijn's formula off a symmetric interval.** Let `uᵢ`, `i < m`, be even functions with
derivatives `u'ᵢ`, both integrable, and number the `2m` functions `u'ᵢ`, `uᵢ` by `e`. The integral
of their determinant at `2m` points times `pf [sign(xᵢ - xⱼ) / 2]`, over the points off the interval
`(-s, s)`, is a constant times `det [∫_{|x| ≥ s} uᵢ uⱼ]`. The constant, `(2m)!` times the Pfaffian
of the renumbered canonical skew matrix, depends only on `m` and `e`. -/
theorem integral_det_mul_pfaffian_sign_compl_Ioo (hd : ∀ i x, HasDerivAt (u i) (u' i x) x)
    (hu : ∀ i, Integrable (u i)) (hu' : ∀ i, Integrable (u' i)) (he : ∀ i, (u i).Even) (s : ℝ)
    (e : Fin (2 * m) ≃ Fin m ⊕ Fin m) :
    ∫ x : Fin (2 * m) → ℝ, (of fun i j ↦ Sum.elim u' u (e i) (x j)).det *
        (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2).pfaffian
        ∂Measure.pi (fun _ ↦ volume.restrict (Ioo (-s) s)ᶜ) =
      (2 * m).factorial * ((J (Fin m) ℝ).submatrix e e).pfaffian *
        (of fun i j ↦ ∫ x in (Ioo (-s) s)ᶜ, u i x * u j x).det := by
  have hint (i : Fin m ⊕ Fin m) : Integrable (Sum.elim u' u i) := by
    rcases i with i | i
    exacts [hu' i, hu i]
  rw [integral_det_mul_pfaffian (φ := fun i ↦ Sum.elim u' u (e i))
    (S := fun x y ↦ (SignType.sign (x - y) : ℝ) / 2) sign_sub_div_two_swap fun i k _ ↦
      (integral_prod_mul_sign_mul (hint _) (hint _) measurableSet_Ioo.compl).1]
  set D := fromBlocks (of fun i j ↦ ∫ x in (Ioo (-s) s)ᶜ, u i x * u j x) 0 0
    (1 : Matrix (Fin m) (Fin m) ℝ) with hD
  have hsub := congrArg (fun A ↦ A.submatrix e e) (of_integral_sumElim_eq hd hu hu' he s)
  rw [← hD, ← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _,
    ← transpose_submatrix] at hsub
  have hpf := pfaffian_mul_mul_transpose (D.submatrix e e) ((J (Fin m) ℝ).submatrix e e)
    (by rw [transpose_submatrix, J_transpose, submatrix_neg]; rfl) fun i ↦ J_apply_self _ _ _
  rw [← hsub, det_submatrix_equiv_self, hD, det_fromBlocks_zero₂₁, det_one, mul_one] at hpf
  rw [mul_assoc, mul_comm (pfaffian _) (det _)]
  exact congrArg _ hpf

end TauCeti
