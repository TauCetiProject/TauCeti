/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# The norm of an exterior power of a linear map

For a linear map `A : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces, the
operator norm of `⋀ᵏA = exteriorPower.map k A` on Mathlib's inner product spaces `⋀[ℝ]^k E` and
`⋀[ℝ]^k F` is the product `∏_{i < k} σᵢ(A)` of the `k` largest singular values of `A`. Both sides
are `1` at `k = 0`, and both vanish once `k` exceeds the rank of `A`.

The right singular basis `(vᵢ)` of `A` induces the orthonormal basis `v_{i₁} ∧ ⋯ ∧ v_{iₖ}` of
`⋀[ℝ]^k E`, indexed by the `k`-subsets `i₁ < ⋯ < iₖ`. Since `⟪A vᵢ, A vⱼ⟫ = σᵢ² ⟪vᵢ, vⱼ⟫`, the
images `⋀ᵏA (v_{i₁} ∧ ⋯ ∧ v_{iₖ})` are pairwise orthogonal with norm `σ_{i₁} ⋯ σ_{iₖ}`, so `⋀ᵏA`
stretches each basis vector by such a product and the largest stretch is the product of the
first `k` singular values.

Together with the submultiplicativity `‖⋀ᵏ(A B)‖ ≤ ‖⋀ᵏA‖ ‖⋀ᵏB‖`, this turns products of singular
values into operator norms: it is the form in which multiplicative singular value inequalities
and the products of matrices in the Oseledets theorem use exterior powers.

## Main results

* `LinearMap.norm_exteriorPower_map_eq_prod_singularValues`: `‖⋀ᵏA‖ = ∏_{i < k} σᵢ(A)`.
* `LinearMap.norm_exteriorPower_map_comp_le`: `‖⋀ᵏ(A B)‖ ≤ ‖⋀ᵏA‖ ‖⋀ᵏB‖`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, proof of
  Theorem IV.2.5.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, proof of 9.H.1.
-/

public section

noncomputable section

open Module Finset exteriorPower
open scoped RealInnerProductSpace

namespace LinearMap

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The images under `⋀ᵏA` of the basis of `⋀[ℝ]^k E` induced by the right singular basis of `A`
are orthogonal, the image of `v_{i₁} ∧ ⋯ ∧ v_{iₖ}` having squared norm `σ_{i₁}² ⋯ σ_{iₖ}²`. -/
private theorem inner_map_rightSingularBasis_exteriorPower (A : E →ₗ[ℝ] F) {k : ℕ}
    (s t : Set.powersetCard (Fin (finrank ℝ E)) k) :
    ⟪map k A (A.rightSingularBasis.exteriorPower k s),
        map k A (A.rightSingularBasis.exteriorPower k t)⟫ =
      (∏ j, A.singularValues (Set.powersetCard.ofFinEmbEquiv.symm s j) ^ 2) *
        if s = t then 1 else 0 := by
  rw [← (A.rightSingularBasis.exteriorPower k).inner_eq_ite s t]
  simp only [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    basis_apply, ιMulti_family, map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_apply]
  rw [OrthonormalBasis.coe_toBasis, ← Matrix.det_mul_row]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply, A.inner_apply_rightSingularBasis, RCLike.ofReal_real_eq_id, id_eq]

/-- In the basis of `⋀[ℝ]^k E` induced by the right singular basis of `A`, `‖⋀ᵏA x‖²` is the
sum of the squared coordinates of `x` weighted by the squared singular value products. -/
private theorem norm_map_sq_eq_sum (A : E →ₗ[ℝ] F) {k : ℕ} (x : ⋀[ℝ]^k E) :
    ‖map k A x‖ ^ 2 = ∑ s : Set.powersetCard (Fin (finrank ℝ E)) k,
      (∏ j, A.singularValues (Set.powersetCard.ofFinEmbEquiv.symm s j) ^ 2) *
        ⟪A.rightSingularBasis.exteriorPower k s, x⟫ ^ 2 := by
  conv_lhs => rw [← (A.rightSingularBasis.exteriorPower k).sum_repr' x]
  simp_rw [← real_inner_self_eq_norm_sq, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_map_rightSingularBasis_exteriorPower,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  refine sum_congr rfl fun s _ ↦ ?_
  ring

/-- **The norm of an exterior power.** For a linear map `A` between finite-dimensional real inner
product spaces, the operator norm of `⋀ᵏA` on `⋀[ℝ]^k` is the product of the `k` largest singular
values of `A`. Both sides are `1` for `k = 0` and `0` for `k` beyond the rank of `A`. -/
theorem norm_exteriorPower_map_eq_prod_singularValues (A : E →ₗ[ℝ] F) (k : ℕ) :
    ‖toContinuousLinearMap (map k A)‖ = ∏ i ∈ Finset.range k, A.singularValues i := by
  set b := A.rightSingularBasis.exteriorPower k
  have hM : 0 ≤ ∏ i ∈ Finset.range k, A.singularValues i :=
    prod_nonneg fun i _ ↦ A.singularValues_nonneg i
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_) ?_
  · -- Each weight `σ_{i₁}² ⋯ σ_{iₖ}²` is at most `σ₀² ⋯ σ_{k-1}²`, since `iⱼ ≥ j`.
    have hle (s : Set.powersetCard (Fin (finrank ℝ E)) k) :
        ∏ j, A.singularValues (Set.powersetCard.ofFinEmbEquiv.symm s j) ^ 2 ≤
          (∏ i ∈ Finset.range k, A.singularValues i) ^ 2 := by
      have hf (j : Fin k) : (j : ℕ) ≤ Set.powersetCard.ofFinEmbEquiv.symm s j := by
        obtain ⟨j, hj⟩ := j
        induction j with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          exact (ih (by omega)).trans_lt
            ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (a := ⟨i, by omega⟩)
              (b := ⟨i + 1, hj⟩) (Nat.lt_succ_self i))
      rw [← prod_pow, ← Fin.prod_univ_eq_prod_range (fun i ↦ A.singularValues i ^ 2)]
      exact prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ A.sq_singularValues_antitone (hf j)
    rw [coe_toContinuousLinearMap', ← pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg hM (norm_nonneg x)) two_ne_zero, mul_pow, norm_map_sq_eq_sum,
      ← b.sum_sq_inner_right x, mul_sum]
    exact sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hle s) (sq_nonneg _)
  · rcases lt_or_ge (finrank ℝ E) k with hk | hk
    · -- Beyond the dimension of `E` the product has the factor `σ_{dim E} = 0`.
      rw [prod_eq_zero (Finset.mem_range.2 hk) (A.singularValues_of_finrank_le le_rfl)]
      exact ContinuousLinearMap.opNorm_nonneg _
    -- The wedge `v₀ ∧ ⋯ ∧ v_{k-1}` of the first `k` right singular vectors attains the bound.
    set s₀ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)
    have h := inner_map_rightSingularBasis_exteriorPower A s₀ s₀
    simp only [↓reduceIte, mul_one, real_inner_self_eq_norm_sq, s₀, Equiv.symm_apply_apply,
      Fin.coe_castLEOrderEmb, Fin.val_castLE] at h
    rw [prod_pow, Fin.prod_univ_eq_prod_range (fun i ↦ A.singularValues i)] at h
    have hle := (toContinuousLinearMap (map k A)).le_opNorm (b s₀)
    rw [b.norm_eq_one, mul_one, coe_toContinuousLinearMap'] at hle
    refine le_trans (le_of_eq ?_) hle
    exact ((pow_left_inj₀ (norm_nonneg _) hM two_ne_zero).1 h).symm

/-- **Submultiplicativity of exterior powers.** `‖⋀ᵏ(A B)‖ ≤ ‖⋀ᵏA‖ ‖⋀ᵏB‖`. -/
theorem norm_exteriorPower_map_comp_le (A : F →ₗ[ℝ] G) (B : E →ₗ[ℝ] F) (k : ℕ) :
    ‖toContinuousLinearMap (map k (A ∘ₗ B))‖ ≤
      ‖toContinuousLinearMap (map k A)‖ * ‖toContinuousLinearMap (map k B)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (ContinuousLinearMap.opNorm_nonneg _)) fun x ↦ ?_
  have hA := (toContinuousLinearMap (map k A)).le_opNorm (map k B x)
  have hB := (toContinuousLinearMap (map k B)).le_opNorm x
  rw [coe_toContinuousLinearMap'] at hA hB
  rw [coe_toContinuousLinearMap', exteriorPower.map_comp, comp_apply, mul_assoc]
  exact hA.trans (mul_le_mul_of_nonneg_left hB (ContinuousLinearMap.opNorm_nonneg _))

end LinearMap
