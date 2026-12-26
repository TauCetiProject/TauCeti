/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Hilbert–Schmidt energy and the Hilbert–Schmidt norm

For a bounded operator `T : E →L[𝕜] F` between Hilbert spaces and a Hilbert basis `(bᵢ)` of the
source, the **Hilbert–Schmidt energy** is the unconditional sum `E_b(T) = ∑' i, ‖T bᵢ‖ₑ²` in
`ℝ≥0∞`. Working in `ℝ≥0∞` means that no summability hypothesis is ever needed: an operator that is
not Hilbert–Schmidt simply has energy `∞`, and iterated sums may be exchanged freely.

Expanding each column `T bᵢ` in a Hilbert basis `(cⱼ)` of the target by Parseval writes the energy
as the double sum `∑' i, ∑' j, ‖⟪cⱼ, T bᵢ⟫‖ₑ²`. Exchanging the two sums identifies it with the
energy of the adjoint, `E_b(T) = E_c(T†)`. The same exchange computes `E_b(T)` as `∑' n, ‖T eₙ‖ₑ²`
in every family `(eₙ)` that satisfies Parseval's identity `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²`; such a family need
not be orthonormal, and it may contain zero vectors. In particular `E_b(T)` does not depend on the
basis `b`. Its square root therefore defines a basis-free **Hilbert–Schmidt norm**
`‖T‖_HS`, which is invariant under taking adjoints and homogeneous under scalar multiplication. For
operators of finite energy it dominates the operator norm and satisfies the two-sided ideal
inequality `‖A T B‖_HS ≤ ‖A‖ ‖T‖_HS ‖B‖`; an operator of infinite energy has `‖T‖_HS = 0`. The
square root of the energy satisfies the triangle inequality, by Minkowski's inequality for
unconditional sums in `ℝ≥0∞`, so the Hilbert–Schmidt norm is subadditive on operators of finite
energy. On a finite-dimensional source the energy is the square of the Frobenius seminorm
`TauCeti.UnitarilyInvariantSeminorm.frobenius`.

These are the norm estimates behind the Hilbert–Schmidt class of operators: its identification with
`ℓ²` families of columns, and the compactness of Hilbert–Schmidt operators.

## Main definitions

* `ContinuousLinearMap.hilbertSchmidtEnergy T b`: the energy `∑' i, ‖T bᵢ‖ₑ²` in `ℝ≥0∞`.
* `ContinuousLinearMap.hilbertSchmidtNorm T`: the Hilbert–Schmidt norm `√(E_b(T)).toReal`,
  computed in any Hilbert basis `b` of the source.

## Main results

* `ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum`: the Parseval expansion
  `E_b(T) = ∑' i, ∑' j, ‖⟪cⱼ, T bᵢ⟫‖ₑ²`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_adjoint`: `E_c(T†) = E_b(T)`.
* `ContinuousLinearMap.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy`: `∑' n, ‖T eₙ‖ₑ² = E_b(T)` for
  every family `(eₙ)` that satisfies Parseval's identity.
* `ContinuousLinearMap.hilbertSchmidtEnergy_indep`: the energy is independent of the basis.
* `ContinuousLinearMap.enorm_sq_le_hilbertSchmidtEnergy`: `‖T‖ₑ² ≤ E_b(T)`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left` and
  `ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right`: one-sided ideal bounds for the energy.
* `ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le`: `E(A T B) ≤ ‖A‖ₑ² E(T) ‖B‖ₑ²`.
* `ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le`: the triangle inequality
  `E_b(S + T)^(1/2) ≤ E_b(S)^(1/2) + E_b(T)^(1/2)`.
* `ContinuousLinearMap.tsum_enorm_apply_mul_enorm_apply_le`: Cauchy–Schwarz for two operators on a
  common source, `∑ᵢ ‖A cᵢ‖ ‖B cᵢ‖ ≤ E_c(A)^(1/2) E_c(B)^(1/2)`.
* `ContinuousLinearMap.hasSum_sq_norm_apply_of_hasSum_sq_norm_inner` and
  `ContinuousLinearMap.hasSum_sq_norm_apply`: for an operator of finite energy,
  `∑ₙ ‖T eₙ‖² = ‖T‖_HS²` as a real `HasSum`, for a family `(eₙ)` that satisfies Parseval's identity
  and for a Hilbert basis.
* `ContinuousLinearMap.hilbertSchmidtEnergy_smul` and `ContinuousLinearMap.hilbertSchmidtNorm_smul`:
  homogeneity, `E_b(c • T) = ‖c‖ₑ² E_b(T)` and `‖c • T‖_HS = ‖c‖ ‖T‖_HS`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_rankOne` and
  `ContinuousLinearMap.hilbertSchmidtNorm_rankOne`: the rank-one operator
  `InnerProductSpace.rankOne 𝕜 x y = ⟪y, ·⟫ • x` has energy `‖x‖ₑ² ‖y‖ₑ²` and Hilbert–Schmidt
  norm `‖x‖ ‖y‖`.
* `ContinuousLinearMap.hilbertSchmidtNorm_rankOneDivNormSq`: the normalized rank-one operator
  `TauCeti.rankOneDivNormSq 𝕜 y x = ‖x‖⁻² ⟪x, ·⟫ • y` has Hilbert–Schmidt norm `‖y‖ / ‖x‖`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_id` and `ContinuousLinearMap.hilbertSchmidtNorm_id`:
  the identity has energy `#ι` in a Hilbert basis indexed by `ι`, and in finite dimension
  Hilbert–Schmidt norm `√(finrank 𝕜 E)`.
* `ContinuousLinearMap.hilbertSchmidtNorm_adjoint`: `‖T†‖_HS = ‖T‖_HS`, for every operator.
* `ContinuousLinearMap.hilbertSchmidtNorm_add_le`: `‖S + T‖_HS ≤ ‖S‖_HS + ‖T‖_HS` when `S` has
  finite energy.
* `ContinuousLinearMap.norm_le_hilbertSchmidtNorm` and
  `ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le`: domination of the operator norm and the
  two-sided ideal inequality for the Hilbert–Schmidt norm of a finite-energy operator.
* `ContinuousLinearMap.hilbertSchmidtNorm_comp_le_left` and
  `ContinuousLinearMap.hilbertSchmidtNorm_comp_le_right`: the one-sided ideal inequalities
  `‖A T‖_HS ≤ ‖A‖ ‖T‖_HS` and `‖T B‖_HS ≤ ‖T‖_HS ‖B‖` for a finite-energy operator `T`.
* `ContinuousLinearMap.tsum_enorm_sq_apply_le_hilbertSchmidtEnergy`: for an orthonormal family
  `v`, `∑' i, ‖T (v i)‖ₑ² ≤ E_b(T)`, for every operator `T`.
* `ContinuousLinearMap.sum_sq_norm_apply_le_sq_hilbertSchmidtNorm`: for a finite orthonormal
  family `v`, `∑ i, ‖T (v i)‖² ≤ ‖T‖_HS²` when `T` has finite energy.
* `ContinuousLinearMap.sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm`: for a finite
  orthonormal family `v` indexed by `κ`, `∑ i, ‖T (v i)‖ ≤ √(card κ) ‖T‖_HS` when `T` has finite
  energy.
* `ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius`: on a finite-dimensional
  source, `E_b(T) = ‖T‖_F²`.
* `ContinuousLinearMap.hilbertSchmidtNorm_eq_frobenius` and
  `ContinuousLinearMap.continuous_hilbertSchmidtNorm`: on a finite-dimensional source,
  `‖T‖_HS = ‖T‖_F`, and the Hilbert–Schmidt norm is continuous for the operator norm.
* `ContinuousLinearMap.sq_hilbertSchmidtNorm_sub_adjoint`: for an operator `A` on a
  finite-dimensional space, `‖A - A†‖_HS² = 2 ‖A‖_HS² - 2 Re tr (A²)`.
* `ContinuousLinearMap.hilbertSchmidtEnergy_two_inv_smul_add_adjoint_le` and
  `ContinuousLinearMap.hilbertSchmidtNorm_two_inv_smul_add_adjoint_le`: the self-adjoint part
  `(S + S†) / 2` has at most the energy of `S`, and at most its Hilbert–Schmidt norm when `S` has
  finite energy.
* `ContinuousLinearMap.hilbertSchmidtEnergy_ne_top`: an operator with a finite-dimensional source
  has finite energy.
* `ContinuousLinearMap.hilbertSchmidtNorm_add_le_of_finiteDimensional`,
  `ContinuousLinearMap.hilbertSchmidtNorm_comp_le_left_of_finiteDimensional`,
  `ContinuousLinearMap.hilbertSchmidtNorm_comp_le_right_of_finiteDimensional` and
  `ContinuousLinearMap.hilbertSchmidtNorm_two_inv_smul_add_adjoint_le_of_finiteDimensional`: the
  triangle, one-sided ideal and self-adjoint part inequalities with no finiteness hypothesis, on a
  finite-dimensional source.
* `ContinuousLinearMap.sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm` and
  `ContinuousLinearMap.hilbertSchmidtNorm_le_sqrt_finrank_mul_norm`: on a finite-dimensional
  source, `‖T‖_HS² ≤ d ‖T‖²`, that is `‖T‖_HS ≤ √d ‖T‖`, with `d` the dimension of the source;
  so `‖T‖_HS ≤ c ‖T‖` for `c ≥ d`
  (`ContinuousLinearMap.hilbertSchmidtNorm_le_mul_norm_of_finrank_le`).

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Section VI.6.
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Section 2.
-/

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F G H ι ι' κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **Hilbert–Schmidt energy** `E_b(T) = ∑' i, ‖T bᵢ‖ₑ²` of a bounded operator `T` relative to
a Hilbert basis `(bᵢ)` of its source. It takes values in `ℝ≥0∞`, and is finite exactly for the
Hilbert–Schmidt operators. It does not depend on `b`, see `hilbertSchmidtEnergy_indep`. -/
noncomputable def hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) : ℝ≥0∞ :=
  ∑' i, ‖T (b i)‖ₑ ^ 2

theorem hilbertSchmidtEnergy_def (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtEnergy b = ∑' i, ‖T (b i)‖ₑ ^ 2 :=
  (rfl)

/-- **Parseval expansion of the Hilbert–Schmidt energy.** Expanding each column `T bᵢ` in a
Hilbert basis `(cⱼ)` of the target gives `E_b(T) = ∑' i, ∑' j, ‖⟪cⱼ, T bᵢ⟫‖ₑ²`. -/
theorem hilbertSchmidtEnergy_eq_tsum_tsum (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    T.hilbertSchmidtEnergy b = ∑' i, ∑' j, ‖⟪c j, T (b i)⟫_𝕜‖ₑ ^ 2 := by
  simp only [hilbertSchmidtEnergy_def, c.tsum_eNorm_inner_sq]

@[simp]
theorem hilbertSchmidtEnergy_zero (b : HilbertBasis ι 𝕜 E) :
    (0 : E →L[𝕜] F).hilbertSchmidtEnergy b = 0 := by
  simp [hilbertSchmidtEnergy_def]

/-- The energy is homogeneous of degree two: `E_b(c • T) = ‖c‖ₑ² E_b(T)`. -/
@[simp]
theorem hilbertSchmidtEnergy_smul (c : 𝕜) (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (c • T).hilbertSchmidtEnergy b = ‖c‖ₑ ^ 2 * T.hilbertSchmidtEnergy b := by
  simp [hilbertSchmidtEnergy_def, eNorm_smul, mul_pow, ENNReal.tsum_mul_left]

/-- Negating an operator preserves its Hilbert–Schmidt energy in any Hilbert basis. -/
@[simp]
theorem hilbertSchmidtEnergy_neg (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (-T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b := by
  rw [← neg_one_smul 𝕜 T]
  simp only [hilbertSchmidtEnergy_smul, eNorm_neg, eNorm_one, one_pow, one_mul]

/-- **Rank-one operators.** The Hilbert–Schmidt energy of `rankOne 𝕜 x y = ⟪y, ·⟫ • x` is
`‖x‖ₑ² ‖y‖ₑ²` in every Hilbert basis of the source. -/
@[simp]
theorem hilbertSchmidtEnergy_rankOne (x : F) (y : E) (b : HilbertBasis ι 𝕜 E) :
    (InnerProductSpace.rankOne 𝕜 x y).hilbertSchmidtEnergy b = ‖x‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_def, ← b.tsum_eNorm_inner_sq y, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [InnerProductSpace.rankOne_apply, eNorm_smul, mul_pow, mul_comm, ← ofReal_norm ⟪y, b i⟫_𝕜,
    norm_inner_symm, ofReal_norm]

/-- The Hilbert–Schmidt energy of the identity is the cardinality of the Hilbert basis. -/
@[simp]
theorem hilbertSchmidtEnergy_id (b : HilbertBasis ι 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E).hilbertSchmidtEnergy b = ENat.card ι := by
  have h1 (i : ι) : ‖b i‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
  simp [hilbertSchmidtEnergy_def, h1]

/-- Composition on the left with a bounded operator scales the energy by at most `‖A‖ₑ²`. -/
theorem hilbertSchmidtEnergy_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    (A ∘L T).hilbertSchmidtEnergy b ≤ ‖A‖ₑ ^ 2 * T.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def, ← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun i ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (A.le_opENorm _) 2

/-- **Triangle inequality for the Hilbert–Schmidt energy.** The square root of the energy is
subadditive: `E_b(S + T)^(1/2) ≤ E_b(S)^(1/2) + E_b(T)^(1/2)`, with no finiteness assumption. -/
theorem rpow_hilbertSchmidtEnergy_add_le (S T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (S + T).hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≤
      S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) + T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) := by
  have h := ENNReal.Lp_add_le_tsum (fun i ↦ ‖S (b i)‖ₑ) (fun i ↦ ‖T (b i)‖ₑ) one_le_two
  simp only [ENNReal.rpow_two] at h
  refine le_trans ?_ h
  gcongr
  exact _root_.tsum_le_tsum fun i ↦ by gcongr; exact eNorm_add_le _ _

/-- **Cauchy–Schwarz for Hilbert–Schmidt columns.** For operators `A`, `B` on a common source and a
Hilbert basis `(cᵢ)` of it, `∑ᵢ ‖A cᵢ‖ ‖B cᵢ‖ ≤ E_c(A)^(1/2) E_c(B)^(1/2)` in `ℝ≥0∞`. -/
theorem tsum_enorm_apply_mul_enorm_apply_le (A : E →L[𝕜] F) (B : E →L[𝕜] G)
    (c : HilbertBasis ι 𝕜 E) :
    ∑' i, ‖A (c i)‖ₑ * ‖B (c i)‖ₑ ≤
      A.hilbertSchmidtEnergy c ^ (1 / 2 : ℝ) * B.hilbertSchmidtEnergy c ^ (1 / 2 : ℝ) := by
  simpa [hilbertSchmidtEnergy_def, ENNReal.rpow_two] using
    ENNReal.inner_le_Lp_mul_Lq_tsum (fun i ↦ ‖A (c i)‖ₑ) (fun i ↦ ‖B (c i)‖ₑ)
      Real.HolderConjugate.two_two

/-- For operators `A`, `B` of finite Hilbert–Schmidt energy on a common source, the products
`‖A cᵢ‖ ‖B cᵢ‖` along a Hilbert basis are summable. -/
theorem summable_norm_apply_mul_norm_apply (A : E →L[𝕜] F) (B : E →L[𝕜] G) (c : HilbertBasis ι 𝕜 E)
    (hA : A.hilbertSchmidtEnergy c ≠ ∞) (hB : B.hilbertSchmidtEnergy c ≠ ∞) :
    Summable fun i ↦ ‖A (c i)‖ * ‖B (c i)‖ := by
  have hne : ∑' i, ‖A (c i)‖ₑ * ‖B (c i)‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp [hA]) (by simp [hB]))
      (tsum_enorm_apply_mul_enorm_apply_le A B c)
  simpa using ENNReal.summable_toReal hne

/-- Embedding the target into its completion does not change the energy. -/
@[simp]
theorem hilbertSchmidtEnergy_toComplL_comp (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ((UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L
      T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b := by
  simp [hilbertSchmidtEnergy_def]

section AdjointEnergy

variable [CompleteSpace E] [CompleteSpace F]

/-- **Adjoint energy swap.** For Hilbert bases `(bᵢ)` of the source and `(cⱼ)` of the target, the
energy of `T†` relative to `c` equals the energy of `T` relative to `b`: both are the double sum
`∑ ‖⟪cⱼ, T bᵢ⟫‖ₑ²`, summed in the two possible orders. -/
theorem hilbertSchmidtEnergy_adjoint (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    (adjoint T).hilbertSchmidtEnergy c = T.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_eq_tsum_tsum _ c b, hilbertSchmidtEnergy_eq_tsum_tsum _ b c,
    _root_.tsum_comm]
  simp_rw [adjoint_inner_right, ← ofReal_norm, norm_inner_symm]

/-- The self-adjoint part `(S + S†) / 2` of an operator has at most its Hilbert–Schmidt energy, with
no finiteness assumption. -/
theorem hilbertSchmidtEnergy_two_inv_smul_add_adjoint_le (S : E →L[𝕜] E)
    (b : HilbertBasis ι 𝕜 E) :
    ((2⁻¹ : 𝕜) • (S + adjoint S)).hilbertSchmidtEnergy b ≤ S.hilbertSchmidtEnergy b := by
  rw [← ENNReal.rpow_le_rpow_iff (z := 1 / 2) (by positivity), smul_add]
  refine (rpow_hilbertSchmidtEnergy_add_le _ _ b).trans_eq ?_
  have h2 : ‖(2⁻¹ : 𝕜)‖ₑ = 2⁻¹ := by simp [← ofReal_norm]
  rw [hilbertSchmidtEnergy_smul, hilbertSchmidtEnergy_smul, hilbertSchmidtEnergy_adjoint S b b, h2,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← add_mul, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  norm_num [ENNReal.inv_two_add_inv_two]

end AdjointEnergy

/-- **The Hilbert–Schmidt energy in a Parseval family.** If `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²` for every `x`,
then `∑' n, ‖T eₙ‖ₑ²` is the Hilbert–Schmidt energy of `T`. The family `(eₙ)` need not be
orthonormal: an orthonormal basis padded by zeros is an example. The target need not be complete. -/
theorem tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    {e : κ → E} (he : ∀ x, HasSum (fun n ↦ ‖⟪e n, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)) :
    ∑' n, ‖T (e n)‖ₑ ^ 2 = T.hilbertSchmidtEnergy b := by
  have := b.completeSpace
  -- Replace the target by its completion, which is complete.
  rw [← hilbertSchmidtEnergy_toComplL_comp T b]
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  set T' := (UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L T with hT'
  have he' (x : E) : ∑' n, ‖⟪e n, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (he x).summable, (he x).tsum_eq]
  calc ∑' n, ‖T (e n)‖ₑ ^ 2 = ∑' n, ∑' j, ‖⟪c j, T' (e n)⟫_𝕜‖ₑ ^ 2 := by
        simp [c.tsum_eNorm_inner_sq, hT']
    _ = ∑' j, ∑' n, ‖⟪e n, adjoint T' (c j)⟫_𝕜‖ₑ ^ 2 := by
        rw [_root_.tsum_comm]
        simp_rw [adjoint_inner_right, ← ofReal_norm, norm_inner_symm]
    _ = T'.hilbertSchmidtEnergy b := by
        simp_rw [he', ← hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_adjoint _ b c]

/-- **Basis independence of the Hilbert–Schmidt energy.** Any two Hilbert bases of the source give
the same energy. The target need not be complete. -/
theorem hilbertSchmidtEnergy_indep (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (b' : HilbertBasis ι' 𝕜 E) :
    T.hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b' := by
  rw [hilbertSchmidtEnergy_def, T.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy b'
    b.hasSum_norm_inner_sq]

/-- Composition on the right with a bounded operator scales the energy by at most `‖B‖ₑ²`. The
two energies may be computed in Hilbert bases of different spaces. -/
theorem hilbertSchmidtEnergy_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    (T ∘L B).hilbertSchmidtEnergy b ≤ T.hilbertSchmidtEnergy c * ‖B‖ₑ ^ 2 := by
  have := b.completeSpace
  have := c.completeSpace
  rw [← hilbertSchmidtEnergy_toComplL_comp (T ∘L B) b, ← hilbertSchmidtEnergy_toComplL_comp T c,
    ← comp_assoc]
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion G)
  rw [← hilbertSchmidtEnergy_adjoint _ b d, ← hilbertSchmidtEnergy_adjoint _ c d, adjoint_comp,
    mul_comm, ← LinearIsometryEquiv.eNorm_map adjoint B]
  exact hilbertSchmidtEnergy_comp_le_left _ _ d

/-- **Two-sided ideal inequality for the energy.** `E_b(A T B) ≤ ‖A‖ₑ² E_c(T) ‖B‖ₑ²`, where `b`
and `c` are Hilbert bases of the sources of `B` and `T`. -/
theorem hilbertSchmidtEnergy_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    (A ∘L T ∘L B).hilbertSchmidtEnergy b ≤
      ‖A‖ₑ ^ 2 * T.hilbertSchmidtEnergy c * ‖B‖ₑ ^ 2 := by
  rw [mul_assoc]
  grw [hilbertSchmidtEnergy_comp_le_left A _ b, hilbertSchmidtEnergy_comp_le_right T B b c]

/-- **Hilbert–Schmidt domination of the operator norm**, in energy form: `‖T‖ₑ² ≤ E_b(T)`. -/
theorem enorm_sq_le_hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ‖T‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b := by
  have := b.completeSpace
  rw [← eNorm_toComplL_comp T, ← hilbertSchmidtEnergy_toComplL_comp T b]
  generalize (UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L T = T
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  -- `‖T x‖ₑ² = ∑' j, ‖⟪T† cⱼ, x⟫‖ₑ² ≤ (∑' j, ‖T† cⱼ‖ₑ²) ‖x‖ₑ² = E_c(T†) ‖x‖ₑ²`.
  have key (x : E) : ‖T x‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b * ‖x‖ₑ ^ 2 := by
    rw [← hilbertSchmidtEnergy_adjoint T b c, hilbertSchmidtEnergy_def, ← ENNReal.tsum_mul_right,
      ← c.tsum_eNorm_inner_sq]
    refine _root_.tsum_le_tsum fun j ↦ ?_
    rw [← adjoint_inner_left, ← mul_pow]
    exact pow_le_pow_left₀ zero_le (eNorm_inner_le_eNorm _ _) 2
  set M := T.hilbertSchmidtEnergy b ^ (2⁻¹ : ℝ)
  have hM : M ^ 2 = T.hilbertSchmidtEnergy b := ENNReal.rpow_inv_natCast_pow two_ne_zero _
  rw [← hM]
  refine pow_le_pow_left₀ zero_le (T.opENorm_le_bound fun x ↦ ?_) 2
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, hM]
  exact key x

/-- On a finite-dimensional source, the Hilbert–Schmidt energy is the square of the Frobenius
seminorm `TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem hilbertSchmidtEnergy_eq_ofReal_sq_frobenius [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtEnergy b =
      ENNReal.ofReal (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F T.toLinearMap ^ 2) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  let e := stdOrthonormalBasis 𝕜 E
  rw [hilbertSchmidtEnergy_indep T b e.toHilbertBasis, hilbertSchmidtEnergy_def,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, tsum_fintype]
  simp [e.coe_toHilbertBasis, ENNReal.ofReal_pow]

/-- An operator with a finite-dimensional source has finite Hilbert–Schmidt energy. -/
theorem hilbertSchmidtEnergy_ne_top [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) : T.hilbertSchmidtEnergy b ≠ ∞ := by
  rw [hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
  exact ENNReal.ofReal_ne_top

section Norm

variable [CompleteSpace E]

/-- The **Hilbert–Schmidt norm** `‖T‖_HS = √(E_b(T)).toReal` of a bounded operator, computed in a
Hilbert basis `b` of the source chosen once and for all; by `hilbertSchmidtNorm_eq_sqrt` any Hilbert
basis gives the same value. It is meaningful for operators of finite energy: an operator of
infinite energy has Hilbert–Schmidt norm `0`. -/
noncomputable def hilbertSchmidtNorm (T : E →L[𝕜] F) : ℝ :=
  √(T.hilbertSchmidtEnergy (exists_hilbertBasis 𝕜 E).choose_spec.choose).toReal

/-- The Hilbert–Schmidt norm may be computed in any Hilbert basis of the source. -/
theorem hilbertSchmidtNorm_eq_sqrt (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm = √(T.hilbertSchmidtEnergy b).toReal := by
  rw [hilbertSchmidtNorm, hilbertSchmidtEnergy_indep T _ b]

/-- The Hilbert–Schmidt norm is the real value of the square root `E_b(T)^(1/2)` of the energy,
computed in any Hilbert basis of the source. -/
theorem hilbertSchmidtNorm_eq_toReal_rpow (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm = (T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)).toReal := by
  rw [T.hilbertSchmidtNorm_eq_sqrt b, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

/-- Embedding the target into its completion does not change the Hilbert–Schmidt norm. -/
@[simp]
theorem hilbertSchmidtNorm_toComplL_comp (T : E →L[𝕜] F) :
    ((UniformSpace.Completion.toComplL : F →L[𝕜] UniformSpace.Completion F) ∘L
      T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_toComplL_comp]

theorem hilbertSchmidtNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ T.hilbertSchmidtNorm :=
  Real.sqrt_nonneg _

/-- The square of the Hilbert–Schmidt norm is the real value of the energy. -/
theorem sq_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    T.hilbertSchmidtNorm ^ 2 = (T.hilbertSchmidtEnergy b).toReal := by
  rw [T.hilbertSchmidtNorm_eq_sqrt b, Real.sq_sqrt ENNReal.toReal_nonneg]

omit [CompleteSpace E] in
/-- In a finite orthonormal basis, the squared Hilbert–Schmidt norm is the sum of squared
output norms. Completeness is supplied by the finite basis. -/
theorem sq_hilbertSchmidtNorm_eq_sum [Fintype ι] (T : E →L[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) :
    letI := b.toBasis.finiteDimensional_of_finite
    letI := FiniteDimensional.completeSpace 𝕜 E
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  let := b.toBasis.finiteDimensional_of_finite
  let := FiniteDimensional.completeSpace 𝕜 E
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis, hilbertSchmidtEnergy_def, tsum_fintype]
  simp [ENNReal.toReal_sum, ENNReal.toReal_pow]

omit [CompleteSpace E] in
/-- On a finite-dimensional source, the Hilbert–Schmidt norm is the Frobenius seminorm
`TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem hilbertSchmidtNorm_eq_frobenius [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    T.hilbertSchmidtNorm = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F T.toLinearMap := by
  let := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [T.hilbertSchmidtNorm_eq_sqrt b, T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (apply_nonneg _ _)]

omit [CompleteSpace E] in
/-- On a finite-dimensional source, the Hilbert–Schmidt norm is continuous for the operator
norm. -/
@[fun_prop]
theorem continuous_hilbertSchmidtNorm [FiniteDimensional 𝕜 E] :
    letI := FiniteDimensional.completeSpace 𝕜 E
    Continuous fun T : E →L[𝕜] F ↦ T.hilbertSchmidtNorm := by
  let := FiniteDimensional.completeSpace 𝕜 E
  have h (T : E →L[𝕜] F) :
      T.hilbertSchmidtNorm = √(∑ i, ‖T (stdOrthonormalBasis 𝕜 E i)‖ ^ 2) := by
    rw [← T.sq_hilbertSchmidtNorm_eq_sum, Real.sqrt_sq T.hilbertSchmidtNorm_nonneg]
  simp only [h]
  fun_prop

/-- For an operator of finite energy, the square of the Hilbert–Schmidt norm recovers the energy
without loss. -/
theorem ofReal_sq_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    ENNReal.ofReal (T.hilbertSchmidtNorm ^ 2) = T.hilbertSchmidtEnergy b := by
  rw [T.sq_hilbertSchmidtNorm b, ENNReal.ofReal_toReal h]

/-- For an operator of finite energy and a family `(eₙ)` with `∑ₙ |⟪eₙ, x⟫|² = ‖x‖²` for every `x`,
the squared norms `‖T eₙ‖²` sum in `ℝ` to the squared Hilbert–Schmidt norm. -/
theorem hasSum_sq_norm_apply_of_hasSum_sq_norm_inner (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) {e : κ → E}
    (he : ∀ x, HasSum (fun n ↦ ‖⟪e n, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)) :
    HasSum (fun n ↦ ‖T (e n)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  rw [← T.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy b he] at h
  rw [T.sq_hilbertSchmidtNorm b, ← T.tsum_enorm_sq_apply_eq_hilbertSchmidtEnergy b he]
  simpa using CompleteLattice.summable.hasSum.toReal h

/-- For an operator of finite energy, the squared column norms `‖T bᵢ‖²` sum in `ℝ` to the
squared Hilbert–Schmidt norm. -/
theorem hasSum_sq_norm_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    HasSum (fun i ↦ ‖T (b i)‖ ^ 2) (T.hilbertSchmidtNorm ^ 2) :=
  T.hasSum_sq_norm_apply_of_hasSum_sq_norm_inner b h b.hasSum_norm_inner_sq

@[simp]
theorem hilbertSchmidtNorm_zero : (0 : E →L[𝕜] F).hilbertSchmidtNorm = 0 := by
  simp [hilbertSchmidtNorm]

/-- **Homogeneity of the Hilbert–Schmidt norm.** `‖c • T‖_HS = ‖c‖ ‖T‖_HS`, for every operator. -/
@[simp]
theorem hilbertSchmidtNorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).hilbertSchmidtNorm = ‖c‖ * T.hilbertSchmidtNorm := by
  simp [hilbertSchmidtNorm, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- Negating an operator preserves its Hilbert–Schmidt norm. -/
@[simp]
theorem hilbertSchmidtNorm_neg (T : E →L[𝕜] F) :
    (-T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt (-T) b, hilbertSchmidtNorm_eq_sqrt T b, hilbertSchmidtEnergy_neg]

/-- **Rank-one operators.** The Hilbert–Schmidt norm of `rankOne 𝕜 x y = ⟪y, ·⟫ • x` is
`‖x‖ ‖y‖`. -/
@[simp]
theorem hilbertSchmidtNorm_rankOne (x : F) (y : E) :
    (InnerProductSpace.rankOne 𝕜 x y).hilbertSchmidtNorm = ‖x‖ * ‖y‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtEnergy_rankOne, ← mul_pow,
    ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm,
    Real.sqrt_sq (by positivity)]

/-- **Normalized rank-one operators.** The Hilbert–Schmidt norm of
`TauCeti.rankOneDivNormSq 𝕜 y x = ‖x‖⁻² ⟪x, ·⟫ • y` is `‖y‖ / ‖x‖`, equal to its operator norm
(`TauCeti.norm_rankOneDivNormSq`). Both sides are `0` for `x = 0`. -/
@[simp]
theorem hilbertSchmidtNorm_rankOneDivNormSq (y : F) (x : E) :
    (TauCeti.rankOneDivNormSq 𝕜 y x).hilbertSchmidtNorm = ‖y‖ / ‖x‖ := by
  rw [← TauCeti.norm_rankOneDivNormSq (𝕜 := 𝕜), TauCeti.rankOneDivNormSq_def,
    hilbertSchmidtNorm_smul, hilbertSchmidtNorm_rankOne, norm_smul, InnerProductSpace.norm_rankOne]

/-- In finite dimension the identity has Hilbert–Schmidt norm `√(finrank 𝕜 E)`. (Completeness is
automatic in finite dimension, `FiniteDimensional.completeSpace`, but is not an instance.) -/
@[simp]
theorem hilbertSchmidtNorm_id [FiniteDimensional 𝕜 E] :
    (ContinuousLinearMap.id 𝕜 E).hilbertSchmidtNorm = √(Module.finrank 𝕜 E) := by
  rw [hilbertSchmidtNorm_eq_sqrt _ (stdOrthonormalBasis 𝕜 E).toHilbertBasis,
    hilbertSchmidtEnergy_id]
  simp

/-- **Triangle inequality for the Hilbert–Schmidt norm.** If `S` has finite energy, then
`‖S + T‖_HS ≤ ‖S‖_HS + ‖T‖_HS`. If `T` has infinite energy, so does `S + T`, whose
Hilbert–Schmidt norm is then `0` by convention. -/
theorem hilbertSchmidtNorm_add_le (S T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (hS : S.hilbertSchmidtEnergy b ≠ ∞) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  simp only [hilbertSchmidtNorm_eq_toReal_rpow _ b]
  have hS' : S.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS
  refine ENNReal.toReal_le_add_of_top_imp_top (rpow_hilbertSchmidtEnergy_add_le S T b)
    (absurd · hS') (not_imp_not.1 fun hST ↦ ?_)
  -- `T = (S + T) + (-S)`, so `T` has finite energy when `S + T` does.
  have h1 := rpow_hilbertSchmidtEnergy_add_le (S + T) (-S) b
  rw [add_neg_cancel_comm, hilbertSchmidtEnergy_neg] at h1
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hST, hS'⟩) h1

/-- **Triangle inequality for the Hilbert–Schmidt norm** on a finite-dimensional source, where every
operator has finite energy: `‖S + T‖_HS ≤ ‖S‖_HS + ‖T‖_HS`. -/
theorem hilbertSchmidtNorm_add_le_of_finiteDimensional [FiniteDimensional 𝕜 E] (S T : E →L[𝕜] F) :
    (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact hilbertSchmidtNorm_add_le S T b (S.hilbertSchmidtEnergy_ne_top b)

/-- **Hilbert–Schmidt domination of the operator norm.** An operator of finite energy satisfies
`‖T‖ ≤ ‖T‖_HS`. -/
theorem norm_le_hilbertSchmidtNorm (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (h : T.hilbertSchmidtEnergy b ≠ ∞) : ‖T‖ ≤ T.hilbertSchmidtNorm := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg T) T.hilbertSchmidtNorm_nonneg two_ne_zero,
    T.sq_hilbertSchmidtNorm b, ← toReal_eNorm, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono h (T.enorm_sq_le_hilbertSchmidtEnergy b)

/-- **Bessel's inequality for the columns of an operator.** For an orthonormal family `v` and any
operator `T`, `∑' i, ‖T (v i)‖ₑ² ≤ E_b(T)` in `ℝ≥0∞`, with no finiteness hypothesis. -/
theorem tsum_enorm_sq_apply_le_hilbertSchmidtEnergy (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    {v : κ → E} (hv : Orthonormal 𝕜 v) :
    ∑' i, ‖T (v i)‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b := by
  -- Extend the range of `v` to a Hilbert basis `c`; the columns `T (v i)` are among its columns.
  obtain ⟨w, c, hw, hc⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  let f : κ → w := fun i ↦ ⟨v i, hw ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j hij ↦
    hv.linearIndependent.injective (congrArg Subtype.val hij)
  rw [hilbertSchmidtEnergy_indep T b c, hilbertSchmidtEnergy_def, hc]
  exact tsum_comp_le_tsum_of_injective hf (fun x : w ↦ ‖T x‖ₑ ^ 2)

/-- **Bessel's inequality for the columns of a Hilbert–Schmidt operator.** For a finite orthonormal
family `v` and an operator `T` of finite energy, `∑ i, ‖T (v i)‖² ≤ ‖T‖_HS²`. -/
theorem sum_sq_norm_apply_le_sq_hilbertSchmidtNorm [Fintype κ] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) {v : κ → E}
    (hv : Orthonormal 𝕜 v) :
    ∑ i, ‖T (v i)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b]
  simpa [tsum_fintype, ENNReal.toReal_sum, ENNReal.toReal_pow] using
    ENNReal.toReal_mono h (T.tsum_enorm_sq_apply_le_hilbertSchmidtEnergy b hv)

/-- **Cauchy–Schwarz for the columns of a Hilbert–Schmidt operator.** For a finite orthonormal
family `v` indexed by `κ` and an operator `T` of finite energy,
`∑ i, ‖T (v i)‖ ≤ √(card κ) ‖T‖_HS`. -/
theorem sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm [Fintype κ] (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) {v : κ → E}
    (hv : Orthonormal 𝕜 v) :
    ∑ i, ‖T (v i)‖ ≤ √(Fintype.card κ) * T.hilbertSchmidtNorm := by
  have hsq := T.sum_sq_norm_apply_le_sq_hilbertSchmidtNorm b h hv
  have hsum : (∑ i, ‖T (v i)‖) ^ 2 ≤ Fintype.card κ * T.hilbertSchmidtNorm ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
    rw [Finset.card_univ]
    gcongr
  rw [← Real.sqrt_sq T.hilbertSchmidtNorm_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hsum

/-- An energy bound `E_b(S) ≤ r² E_c(T)`, with `T` of finite energy, gives the Hilbert–Schmidt
norm bound `‖S‖_HS ≤ r ‖T‖_HS`. -/
private theorem hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le [CompleteSpace F]
    (S : E →L[𝕜] H) (T : F →L[𝕜] G) (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F)
    (r : NNReal) (h : T.hilbertSchmidtEnergy c ≠ ∞)
    (hle : S.hilbertSchmidtEnergy b ≤ (r : ℝ≥0∞) ^ 2 * T.hilbertSchmidtEnergy c) :
    S.hilbertSchmidtNorm ≤ r * T.hilbertSchmidtNorm := by
  have hfin : (r : ℝ≥0∞) ^ 2 * T.hilbertSchmidtEnergy c ≠ ∞ := by
    simp [ENNReal.mul_eq_top, h]
  rw [← pow_le_pow_iff_left₀ S.hilbertSchmidtNorm_nonneg
    (by have := T.hilbertSchmidtNorm_nonneg; positivity) two_ne_zero,
    S.sq_hilbertSchmidtNorm b, mul_pow, T.sq_hilbertSchmidtNorm c]
  convert ENNReal.toReal_mono hfin hle using 1
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- **Left ideal inequality for the Hilbert–Schmidt norm.** If `T` has finite energy, then
`‖A T‖_HS ≤ ‖A‖ ‖T‖_HS`. -/
theorem hilbertSchmidtNorm_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (h : T.hilbertSchmidtEnergy b ≠ ∞) :
    (A ∘L T).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm :=
  hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b b ‖A‖₊ h
    (by simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_le_left A T b)

/-- **Left ideal inequality for the Hilbert–Schmidt norm** on a finite-dimensional source, where
every operator has finite energy: `‖A T‖_HS ≤ ‖A‖ ‖T‖_HS`. -/
theorem hilbertSchmidtNorm_comp_le_left_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact hilbertSchmidtNorm_comp_le_left A T b (T.hilbertSchmidtEnergy_ne_top b)

/-- On a finite-dimensional source, the Hilbert–Schmidt norm is controlled by the operator norm:
`‖T‖_HS² ≤ d ‖T‖²`, where `d` is the dimension of the source. -/
theorem sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.hilbertSchmidtNorm ^ 2 ≤ Module.finrank 𝕜 E * ‖T‖ ^ 2 := by
  have h := T.hilbertSchmidtNorm_comp_le_left_of_finiteDimensional (ContinuousLinearMap.id 𝕜 E)
  rw [T.comp_id, hilbertSchmidtNorm_id] at h
  refine (pow_le_pow_left₀ T.hilbertSchmidtNorm_nonneg h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

/-- On a finite-dimensional source, `‖T‖_HS ≤ √d ‖T‖`, where `d` is the dimension of the
source. -/
theorem hilbertSchmidtNorm_le_sqrt_finrank_mul_norm [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.hilbertSchmidtNorm ≤ √(Module.finrank 𝕜 E) * ‖T‖ := by
  rw [← Real.sqrt_sq (norm_nonneg T), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le T.sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm

/-- On a finite-dimensional source, `‖T‖_HS ≤ c ‖T‖` for every `c` at least the dimension `d` of
the source, since `√d ≤ d`. -/
theorem hilbertSchmidtNorm_le_mul_norm_of_finrank_le [FiniteDimensional 𝕜 E] {c : ℝ}
    (hc : Module.finrank 𝕜 E ≤ c) (T : E →L[𝕜] F) : T.hilbertSchmidtNorm ≤ c * ‖T‖ := by
  have hd : (Module.finrank 𝕜 E : ℝ) ≤ (Module.finrank 𝕜 E : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have hc₀ : 0 ≤ c := (Nat.cast_nonneg _).trans hc
  refine T.hilbertSchmidtNorm_le_sqrt_finrank_mul_norm.trans ?_
  gcongr
  exact Real.sqrt_le_iff.2 ⟨hc₀, by nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Module.finrank 𝕜 E)]⟩

section CompleteTarget

variable [CompleteSpace F]

/-- **Adjoint invariance of the Hilbert–Schmidt norm.** `‖T†‖_HS = ‖T‖_HS`. -/
@[simp]
theorem hilbertSchmidtNorm_adjoint (T : E →L[𝕜] F) :
    (adjoint T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [hilbertSchmidtNorm_eq_sqrt _ c, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_adjoint T b c]

/-- The self-adjoint part `(S + S†) / 2` of an operator `S` of finite energy has at most its
Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_two_inv_smul_add_adjoint_le (S : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E)
    (hS : S.hilbertSchmidtEnergy b ≠ ∞) :
    ((2⁻¹ : 𝕜) • (S + adjoint S)).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm := by
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b]
  exact Real.sqrt_le_sqrt
    (ENNReal.toReal_mono hS (S.hilbertSchmidtEnergy_two_inv_smul_add_adjoint_le b))

/-- The self-adjoint part `(S + S†) / 2` of an operator on a finite-dimensional space has at most
its Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_two_inv_smul_add_adjoint_le_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (S : E →L[𝕜] E) :
    ((2⁻¹ : 𝕜) • (S + adjoint S)).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact S.hilbertSchmidtNorm_two_inv_smul_add_adjoint_le b (S.hilbertSchmidtEnergy_ne_top b)

omit [CompleteSpace E] in
open TauCeti.UnitarilyInvariantSeminorm in
/-- **The Hilbert–Schmidt norm of the skew-adjoint difference `A - A†`.** For `A` on a
finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ`,
`‖A - A†‖_HS² = 2 ‖A‖_HS² - 2 Re tr (A²)`. The difference `A - A†` is twice the skew-adjoint part
of `A`. -/
theorem sq_hilbertSchmidtNorm_sub_adjoint [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    (A - adjoint A).hilbertSchmidtNorm ^ 2 =
      2 * A.hilbertSchmidtNorm ^ 2 - 2 * RCLike.re (LinearMap.trace 𝕜 E (A ∘L A).toLinearMap) := by
  let := FiniteDimensional.completeSpace 𝕜 E
  -- The squared Frobenius seminorm expands along `A - A† = -A† + A`.
  rw [hilbertSchmidtNorm_eq_frobenius, hilbertSchmidtNorm_eq_frobenius, sub_eq_neg_add,
    toLinearMap_add, toLinearMap_neg, ← adjoint_toLinearMap, sq_frobenius_add]
  simp only [map_neg_eq_map, frobenius_adjoint, map_neg, LinearMap.adjoint_adjoint,
    LinearMap.neg_comp, toLinearMap_comp]
  ring

/-- **Two-sided ideal inequality for the Hilbert–Schmidt norm.** If `T` has finite energy, then
`‖A T B‖_HS ≤ ‖A‖ ‖T‖_HS ‖B‖`. -/
theorem hilbertSchmidtNorm_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G)
    (B : E →L[𝕜] F) (c : HilbertBasis ι' 𝕜 F) (h : T.hilbertSchmidtEnergy c ≠ ∞) :
    (A ∘L T ∘L B).hilbertSchmidtNorm ≤ ‖A‖ * T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [mul_right_comm]
  refine hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b c (‖A‖₊ * ‖B‖₊) h ?_
  rw [ENNReal.coe_mul, mul_pow, mul_right_comm]
  simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_comp_le A T B b c

/-- **Right ideal inequality for the Hilbert–Schmidt norm.** If `T` has finite energy, then
`‖T B‖_HS ≤ ‖T‖_HS ‖B‖`. -/
theorem hilbertSchmidtNorm_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F)
    (c : HilbertBasis ι' 𝕜 F) (h : T.hilbertSchmidtEnergy c ≠ ∞) :
    (T ∘L B).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [mul_comm]
  refine hilbertSchmidtNorm_le_of_hilbertSchmidtEnergy_le _ T b c ‖B‖₊ h ?_
  rw [mul_comm]
  simpa [eNorm_eq_nnNorm] using hilbertSchmidtEnergy_comp_le_right T B b c

/-- **Right ideal inequality for the Hilbert–Schmidt norm** when the source of `T` is
finite-dimensional, so that `T` has finite energy: `‖T B‖_HS ≤ ‖T‖_HS ‖B‖`. -/
theorem hilbertSchmidtNorm_comp_le_right_of_finiteDimensional [FiniteDimensional 𝕜 F]
    (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  exact hilbertSchmidtNorm_comp_le_right T B c (T.hilbertSchmidtEnergy_ne_top c)

end CompleteTarget

end Norm

end ContinuousLinearMap
