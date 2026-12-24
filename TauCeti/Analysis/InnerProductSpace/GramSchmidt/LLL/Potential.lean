/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.InnerProductSpace.Gram.Integral
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.GramDet
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Swap

/-!
# The exchange step and the potential of the LLL algorithm

The reduction algorithm of Lenstra, Lenstra and Lovász exchanges two adjacent vectors `cⱼ`, `cₖ` of
a family `c` in a real inner product space when the Lovász condition fails at `(j, k)`. With the
Gram–Schmidt residuals `c*ᵢ` and the coefficients `μᵢⱼ`, the new residual at `j` is
`c*ₖ + μₖⱼ c*ⱼ`. The potential `∏ᵢ ‖c*ᵢ‖ ^ (2 (n - 1 - i))`, the product of the Gram determinants
of the proper initial segments of `c`, drops by a factor below `3/4` at such an exchange when `c`
is linearly independent. For such a family with integral Gram matrix it is at least `1`.

## Main definitions

* `InnerProductSpace.lllPotential b`: the potential of the family `b : Fin n → E`.

## Main results

* `InnerProductSpace.gramSchmidt_comp_swap_left` and
  `InnerProductSpace.norm_gramSchmidt_comp_swap_left_sq`: the residual at `j` after the exchange
  and its squared length.
* `InnerProductSpace.lllPotential_eq_prod_det_gram`: the potential as a product of Gram
  determinants.
* `InnerProductSpace.lllPotential_nonneg`, `LinearIndependent.lllPotential_pos` and
  `InnerProductSpace.lllPotential_le_prod_norm_pow`: the signs of the potential and its bound
  `∏ᵢ ‖bᵢ‖ ^ (2 (n - 1 - i))`.
* `InnerProductSpace.lllPotential_comp_swap_mul`: the effect of an exchange on the potential.
* `LinearIndependent.lllPotential_comp_swap_lt`: the decrease of the potential at a violated Lovász
  condition for a linearly independent family.
* `LinearIndependent.one_le_lllPotential`: the lower bound `1` for linearly independent families
  with integral Gram matrices.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, Lemmas 16.13, 16.15 and 16.16,
  pp. 481–483.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534: (1.22)–(1.25), pp. 520–522.
-/

public section

open Finset

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Swap

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- After the exchange of the adjacent vectors `c j` and `c k`, the Gram–Schmidt residual at `j` is
`c*ₖ + μₖⱼ c*ⱼ`. -/
theorem gramSchmidt_comp_swap_left (c : ι → E) {j k : ι} (hjk : j ⋖ k) :
    gramSchmidt ℝ (c ∘ Equiv.swap j k) j =
      gramSchmidt ℝ c k + lllCoefficient c k j • gramSchmidt ℝ c j := by
  rw [gramSchmidt_comp_swap_left_eq_add_starProjection c hjk, Submodule.starProjection_singleton,
    lllCoefficient_def, real_inner_comm, RCLike.ofReal_real_eq_id, id]

/-- After the exchange of the adjacent vectors `c j` and `c k`, the squared length of the
Gram–Schmidt residual at `j` is `‖c*ₖ‖² + μₖⱼ² ‖c*ⱼ‖²`. -/
theorem norm_gramSchmidt_comp_swap_left_sq (c : ι → E) {j k : ι} (hjk : j ⋖ k) :
    ‖gramSchmidt ℝ (c ∘ Equiv.swap j k) j‖ ^ 2 =
      ‖gramSchmidt ℝ c k‖ ^ 2 + lllCoefficient c k j ^ 2 * ‖gramSchmidt ℝ c j‖ ^ 2 := by
  rw [gramSchmidt_comp_swap_left c hjk, norm_add_sq_real, real_inner_smul_right,
    gramSchmidt_orthogonal ℝ c hjk.lt.ne', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end Swap

variable {n : ℕ}

/-- The potential `∏ᵢ ‖b*ᵢ‖ ^ (2 (n - 1 - i))` of a family `b : Fin n → E`, where
`b*ᵢ = gramSchmidt ℝ b i`. It is the product of the Gram determinants of the proper initial segments
of `b`, and equals `1` for `n ≤ 1`. -/
noncomputable def lllPotential (b : Fin n → E) : ℝ :=
  ∏ i : Fin n, ‖gramSchmidt ℝ b i‖ ^ (2 * (n - 1 - (i : ℕ)))

theorem lllPotential_def (b : Fin n → E) :
    lllPotential b = ∏ i : Fin n, ‖gramSchmidt ℝ b i‖ ^ (2 * (n - 1 - (i : ℕ))) := (rfl)

/-- The potential is nonnegative. -/
theorem lllPotential_nonneg (b : Fin n → E) : 0 ≤ lllPotential b := by
  rw [lllPotential_def]
  positivity

/-- The potential of a linearly independent family is positive. -/
theorem _root_.LinearIndependent.lllPotential_pos {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    0 < lllPotential b := by
  rw [lllPotential_def]
  exact prod_pos fun i _ ↦ pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i hb)) _

/-- The potential is at most the product obtained by replacing the Gram–Schmidt residuals by the
vectors themselves. -/
theorem lllPotential_le_prod_norm_pow (b : Fin n → E) :
    lllPotential b ≤ ∏ i : Fin n, ‖b i‖ ^ (2 * (n - 1 - (i : ℕ))) := by
  rw [lllPotential_def]
  gcongr
  exact TauCeti.norm_gramSchmidt_le_norm

/-- The potential is the product of the Gram determinants of the proper initial segments
`b₀, …, b_(m-1)`, `m < n`. The empty segment contributes the factor `1`. -/
theorem lllPotential_eq_prod_det_gram (b : Fin n → E) :
    lllPotential b = ∏ m : Fin n, (Matrix.gram ℝ (b ∘ Fin.castLE m.is_lt.le)).det := by
  -- The Gram determinant of a segment is the product of its squared Gram–Schmidt lengths.
  have hdet (m : Fin n) : (Matrix.gram ℝ (b ∘ Fin.castLE m.is_lt.le)).det =
      ∏ i ∈ Iio m, ‖gramSchmidt ℝ b i‖ ^ 2 := by
    let e : Fin m ≤i Fin n := ⟨(Fin.castLEOrderEmb m.is_lt.le).ltEmbedding, fun i l hl ↦
      ⟨⟨l, hl.trans i.is_lt⟩, rfl⟩⟩
    rw [Matrix.det_gram_eq_prod_norm_gramSchmidt_sq, RCLike.ofReal_real_eq_id, id,
      ← Fin.prod_castLE_eq_prod_Iio m (fun i ↦ ‖gramSchmidt ℝ b i‖ ^ 2)]
    exact prod_congr rfl fun i _ ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (e.gramSchmidt_comp b i)
  simp_rw [hdet]
  rw [lllPotential_def, prod_comm' (t' := univ) (s' := fun i ↦ Ioi i) (by simp)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_const, Fin.card_Ioi, pow_mul]

/-- The effect on the potential of exchanging the adjacent vectors `c j` and `c k`: if the old
residual at `j` is nonzero, the potential is multiplied by the ratio of the squared lengths of
the new and old residuals at `j`.
The identity is stated without division and holds for every family. -/
theorem lllPotential_comp_swap_mul (c : Fin n → E) {j k : Fin n} (hjk : j.val + 1 = k.val) :
    lllPotential (c ∘ Equiv.swap j k) * ‖gramSchmidt ℝ c j‖ ^ 2 =
      lllPotential c * ‖gramSchmidt ℝ (c ∘ Equiv.swap j k) j‖ ^ 2 := by
  have hcov : j ⋖ k := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hjk)
  have hk : k ∈ univ.erase j := mem_erase.mpr ⟨hcov.lt.ne', mem_univ k⟩
  have hexp : 2 * (n - 1 - (j : ℕ)) = 2 * (n - 1 - (k : ℕ)) + 2 := by omega
  have hrest : ∏ i ∈ (univ.erase j).erase k,
      ‖gramSchmidt ℝ (c ∘ Equiv.swap j k) i‖ ^ (2 * (n - 1 - (i : ℕ))) =
        ∏ i ∈ (univ.erase j).erase k, ‖gramSchmidt ℝ c i‖ ^ (2 * (n - 1 - (i : ℕ))) :=
    prod_congr rfl fun i hi ↦ by
      rw [gramSchmidt_comp_swap_of_ne c hcov (ne_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase hi)]
  have hmul := congrArg (· ^ (2 * (n - 1 - (k : ℕ))))
    (norm_gramSchmidt_comp_swap_mul (𝕜 := ℝ) c hcov)
  simp only [mul_pow] at hmul
  simp only [lllPotential_def]
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ hk,
    ← mul_prod_erase univ (fun i ↦ ‖gramSchmidt ℝ c i‖ ^ _) (mem_univ j),
    ← mul_prod_erase _ (fun i ↦ ‖gramSchmidt ℝ c i‖ ^ _) hk, hrest, hexp, pow_add, pow_add]
  linear_combination (‖gramSchmidt ℝ (c ∘ Equiv.swap j k) j‖ ^ 2 * ‖gramSchmidt ℝ c j‖ ^ 2 *
    ∏ i ∈ (univ.erase j).erase k, ‖gramSchmidt ℝ c i‖ ^ (2 * (n - 1 - (i : ℕ)))) * hmul

/-- **Decrease of the potential**: exchanging two adjacent vectors of a linearly independent family
at which the Lovász condition fails multiplies the potential by a factor below `3/4`. -/
theorem _root_.LinearIndependent.lllPotential_comp_swap_lt {c : Fin n → E}
    (hc : LinearIndependent ℝ c) {j k : Fin n}
    (hjk : j.val + 1 = k.val)
    (hviol : ‖gramSchmidt ℝ c k‖ ^ 2 <
      (3 / 4 - lllCoefficient c k j ^ 2) * ‖gramSchmidt ℝ c j‖ ^ 2) :
    lllPotential (c ∘ Equiv.swap j k) < 3 / 4 * lllPotential c := by
  have hsq := norm_gramSchmidt_comp_swap_left_sq c
    (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hjk))
  refine lt_of_mul_lt_mul_right ?_ (sq_nonneg ‖gramSchmidt ℝ c j‖)
  rw [lllPotential_comp_swap_mul c hjk, mul_right_comm, mul_comm (3 / 4 * _)]
  exact mul_lt_mul_of_pos_left (by linarith) hc.lllPotential_pos

/-- The potential of a linearly independent family with integral Gram matrix is at least `1`. -/
theorem _root_.LinearIndependent.one_le_lllPotential {b : Fin n → E} (hb : LinearIndependent ℝ b)
    (hint : ∀ i j, ∃ z : ℤ, inner ℝ (b i) (b j) = z) : 1 ≤ lllPotential b := by
  choose G hG using hint
  rw [lllPotential_eq_prod_det_gram]
  refine one_le_prod₀ fun m _ ↦ ?_
  have hgram : ((Matrix.of G).submatrix (Fin.castLE m.is_lt.le) (Fin.castLE m.is_lt.le)).map
      (Int.castRingHom ℝ) = Matrix.gram ℝ (b ∘ Fin.castLE m.is_lt.le) := by
    ext i j
    simp [Matrix.gram_apply, hG]
  have hdet := Matrix.one_le_det_of_map_eq_gram hgram
    (hb.comp _ (Fin.castLE_injective m.is_lt.le))
  rw [← hgram, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
  exact_mod_cast hdet

end InnerProductSpace
