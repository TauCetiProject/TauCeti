/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.WTensor
public import TauCeti.LinearAlgebra.Tensor.TopBorderRank
public import TauCeti.LinearAlgebra.Tensor.Tucker
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The `W`-type tensor of rank three and border rank two

For two families `a p, b p` of vectors, one pair for each party `p`, the `W`-type tensor
`wTensorOf a b` is the sum over the parties `q` of the product with `b q` at the party `q` and
`a p` at every other party `p`; for three parties it is
`b₀ ⊗ a₁ ⊗ a₂ + a₀ ⊗ b₁ ⊗ a₂ + a₀ ⊗ a₁ ⊗ b₂`.

It is the standard example of a tensor whose best approximation of low rank does not exist. On
three parties, with `a p, b p` linearly independent at each party, it has tensor rank three:
matrices sending `a p, b p` to the first two standard basis vectors, exchanged at the last party,
restrict it to the tensor `TauCeti.CoordTensor.wTensor` of multiplication in the dual numbers,
of tensor rank three, and it is a sum of three products by definition. On the other hand, for any
number of parties, `∏ p, (a p + X b p) - ∏ p, a p` is `X` times `wTensorOf a b` up to `X²`: an
approximate decomposition of degree one with two terms. Hence its border rank is two, and over a
topological field in which `0` is not isolated, such as `ℝ` or `ℂ`, it is a limit of tensors of
rank at most two. As the tensors of rank at most one form a closed set, its topological border
rank is two, and it has no nearest tensor of rank at most two for the squared Frobenius distance.

## Main definitions

* `TauCeti.wTensorOf`: the `W`-type tensor of two families of vectors.

## Main results

* `TauCeti.isRankLE_wTensorOf`: `wTensorOf a b` is a sum of one product for each party.
* `TauCeti.kroneckerPi_mulVec_wTensorOf`: matrices acting on each party act on `a` and `b`.
* `TauCeti.hasBorderDecomposition_wTensorOf`: the approximate decomposition of degree one with
  two terms, for at least one party.
* `TauCeti.wTensor_restrictLE_wTensorOf`: on three parties with linearly independent pairs,
  `TauCeti.CoordTensor.wTensor` is a restriction of `wTensorOf a b`.
* `TauCeti.tensorRank_wTensorOf`, `TauCeti.not_isRankLE_two_wTensorOf`: tensor rank three.
* `TauCeti.borderRank_wTensorOf`: border rank two.
* `TauCeti.wTensorOf_mem_closure_setOf_isRankLE_two`, `TauCeti.topBorderRank_wTensorOf`: the
  tensor is a limit of tensors of rank at most two, and its topological border rank is two.
* `TauCeti.not_exists_isMinOn_sqDist_wTensorOf`: it has no best approximation of rank at most
  two.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Lemma 3.42, p. 67, (9.10), p. 254, and Lemma 9.11, p. 255.
* L.-H. Lim, *Tensors in computations*, Acta Numerica 30 (2021), 555–764: (3.43), p. 620.
* V. de Silva and L.-H. Lim, *Tensor rank and the ill-posedness of the best low-rank
  approximation problem*, SIAM J. Matrix Anal. Appl. 30 (2008), 1084–1127.
-/

public section

open Finset Matrix Polynomial
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

section CommSemiring

variable {F : Type*} [CommSemiring F]

/-- The `W`-type tensor of two families `a, b` of vectors: the sum over the parties `q` of the
product with `b q` at the party `q` and `a p` at every other party `p`. -/
def wTensorOf (a b : ∀ p, Fin (n p) → F) : (∀ p, Fin (n p)) → F :=
  fun x ↦ ∑ q, ∏ p, if p = q then b p (x p) else a p (x p)

/-- Unfolding `wTensorOf`. -/
theorem wTensorOf_apply (a b : ∀ p, Fin (n p) → F) (x : ∀ p, Fin (n p)) :
    wTensorOf a b x = ∑ q, ∏ p, if p = q then b p (x p) else a p (x p) :=
  (rfl)

/-- The term of `wTensorOf a b` at the party `q` is `b q` times the product of the `a p` over
the other parties. -/
theorem wTensorOf_apply_eq_sum_mul_prod_erase (a b : ∀ p, Fin (n p) → F)
    (x : ∀ p, Fin (n p)) :
    wTensorOf a b x = ∑ q, b q (x q) * ∏ p ∈ univ.erase q, a p (x p) := by
  rw [wTensorOf_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ q), ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun p hp ↦ ite_eq_right (ne_of_mem_erase hp))

/-- The `W`-type tensor is a sum of one product for each party. -/
theorem isRankLE_wTensorOf (a b : ∀ p, Fin (n p) → F) :
    IsRankLE (Fintype.card ι) (wTensorOf a b) :=
  isRankLE_iff_hasDecomposition.2 <|
    CoordTensor.hasDecomposition_card (t := ⟨n, wTensorOf a b⟩)
      (fun p y q ↦ if p = q then b p y else a p y) (funext fun x ↦ wTensorOf_apply a b x)

/-- Matrices `M p` acting on the parties send the `W`-type tensor of `a, b` to the `W`-type
tensor of the images `M p *ᵥ a p, M p *ᵥ b p`. -/
theorem kroneckerPi_mulVec_wTensorOf {m : ι → ℕ} (M : ∀ p, Matrix (Fin (m p)) (Fin (n p)) F)
    (a b : ∀ p, Fin (n p) → F) :
    kroneckerPi M *ᵥ wTensorOf a b = wTensorOf (fun p ↦ M p *ᵥ a p) (fun p ↦ M p *ᵥ b p) := by
  have hsum : wTensorOf a b =
      ∑ q, fun x : ∀ p, Fin (n p) ↦ ∏ p, (if p = q then b p else a p) (x p) := by
    funext x
    rw [wTensorOf_apply, Finset.sum_apply]
    exact sum_congr rfl fun q _ ↦ prod_congr rfl fun p _ ↦
      (apply_ite (fun f : Fin (n p) → F ↦ f (x p)) _ _ _).symm
  rw [hsum, mulVec_sum]
  funext x
  simp only [kroneckerPi_mulVec_prod, Finset.sum_apply, wTensorOf_apply,
    apply_ite (fun f : Fin (n _) → F ↦ M _ *ᵥ f)]
  exact sum_congr rfl fun q _ ↦ prod_congr rfl fun p _ ↦
    apply_ite (fun f : Fin (m p) → F ↦ f (x p)) _ _ _

end CommSemiring

section CommRing

variable {F : Type*} [CommRing F]

/-- **The approximate decomposition**: with at least one party, the `W`-type tensor has an
approximate decomposition of degree one with two terms, from
`∏ p, (a p + X b p) - ∏ p, a p = X wTensorOf a b + O(X²)`. -/
theorem hasBorderDecomposition_wTensorOf [Nonempty ι] (a b : ∀ p, Fin (n p) → F) :
    (⟨n, wTensorOf a b⟩ : CoordTensor F ι).HasBorderDecomposition 1 2 := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  refine CoordTensor.hasBorderDecomposition_iff.2
    ⟨fun p y ↦ ![C (a p y) + X * C (b p y), if p = p₀ then -C (a p y) else C (a p y)],
      fun x ↦ ?_⟩
  -- The second term is `-∏ p, C (a p (x p))`.
  have h₂ : ∏ p, (if p = p₀ then -C (a p (x p)) else C (a p (x p))) =
      -∏ p, C (a p (x p)) := by
    rw [← mul_prod_erase univ _ (mem_univ p₀), ← mul_prod_erase univ (fun p ↦ C (a p (x p)))
      (mem_univ p₀), ite_eq_left rfl, neg_mul,
      prod_congr rfl fun p hp ↦ ite_eq_right (ne_of_mem_erase hp)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₂, ← sub_eq_add_neg]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · -- The coefficient of `X` is the value at `0` of the derivative.
    have hd : (∏ p, (C (a p (x p)) + X * C (b p (x p)))).coeff 1 =
        (derivative (∏ p, (C (a p (x p)) + X * C (b p (x p))))).coeff 0 := by
      rw [coeff_derivative]
      simp
    rw [coeff_sub, hd, derivative_prod_finset, ← map_prod, coeff_C, ite_eq_right one_ne_zero,
      sub_zero, finsetSum_coeff]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, one_mul, mul_zero,
      coeff_zero_eq_eval_zero, eval_prod, eval_add, eval_C, eval_mul, eval_X, zero_mul,
      zero_add, add_zero]
    rw [wTensorOf_apply_eq_sum_mul_prod_erase]
    exact sum_congr rfl fun q _ ↦ mul_comm _ _
  · rw [Nat.lt_one_iff.1 hj, coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod]
    simp

/-- The `W`-type tensor has border rank at most two. -/
theorem borderRank_wTensorOf_le (a b : ∀ p, Fin (n p) → F) :
    (⟨n, wTensorOf a b⟩ : CoordTensor F ι).borderRank ≤ 2 := by
  cases isEmpty_or_nonempty ι
  · -- With no party, the tensor is the empty sum `0`, a sum of no products.
    have h : IsRankLE 0 (wTensorOf a b) := by simpa using isRankLE_wTensorOf a b
    refine (CoordTensor.borderRank_le_tensorRank _).trans ?_
    rw [CoordTensor.tensorRank_def]
    exact (Nat.sInf_le (isRankLE_iff_hasDecomposition.1 h)).trans (Nat.zero_le 2)
  · exact (hasBorderDecomposition_wTensorOf a b).borderRank_le

end CommRing

section Field

variable {F : Type*} [Field F] {n : Fin 3 → ℕ}

/-- **Restriction to the dual numbers tensor**: on three parties, if `a p, b p` are linearly
independent at every party, then `TauCeti.CoordTensor.wTensor` is a restriction of
`wTensorOf a b`, by matrices sending `a p, b p` to the first two standard basis vectors,
exchanged at the last party. -/
theorem wTensor_restrictLE_wTensorOf (a b : ∀ p, Fin (n p) → F)
    (hab : ∀ p, LinearIndependent F ![a p, b p]) :
    (CoordTensor.wTensor F).restrictLE ⟨n, wTensorOf a b⟩ := by
  -- The images of `a p` and `b p`: the standard basis vectors `e₀, e₁`, exchanged at party `2`.
  let u (p : Fin 3) (y : Fin ((CoordTensor.wTensor F).dim p)) : F :=
    if (y : ℕ) = if p = 2 then 1 else 0 then 1 else 0
  let v (p : Fin 3) (y : Fin ((CoordTensor.wTensor F).dim p)) : F :=
    if (y : ℕ) = if p = 2 then 0 else 1 then 1 else 0
  -- A left inverse of `![a p, b p]`, followed by `![u p, v p]`.
  have hM (p : Fin 3) : ∃ M : Matrix (Fin ((CoordTensor.wTensor F).dim p)) (Fin (n p)) F,
      M *ᵥ a p = u p ∧ M *ᵥ b p = v p := by
    obtain ⟨g, hg⟩ := (Fintype.linearCombination F ![a p, b p]).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hab p).fintypeLinearCombination_injective)
    have hgi (i : Fin 2) : g (![a p, b p] i) = Pi.single i 1 := by
      rw [← one_smul F (![a p, b p] i), ← Fintype.linearCombination_apply_single,
        ← LinearMap.comp_apply, hg, LinearMap.id_apply]
    refine ⟨LinearMap.toMatrix' (Fintype.linearCombination F ![u p, v p] ∘ₗ g), ?_, ?_⟩
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
      simpa using congrArg (Fintype.linearCombination F ![u p, v p]) (hgi 0)
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
      simpa using congrArg (Fintype.linearCombination F ![u p, v p]) (hgi 1)
  choose M hMa hMb using hM
  refine CoordTensor.restrictLE_iff.2 ⟨M, ?_⟩
  rw [kroneckerPi_mulVec_wTensorOf]
  simp only [hMa, hMb]
  funext x
  have h0 : (x 0 : ℕ) < 2 := by simpa using (x 0).isLt
  have h1 : (x 1 : ℕ) < 2 := by simpa using (x 1).isLt
  have h2 : (x 2 : ℕ) < 2 := by simpa using (x 2).isLt
  rw [CoordTensor.coeff_wTensor, wTensorOf_apply]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, u, v]
  generalize (x 0 : ℕ) = i at h0 ⊢
  generalize (x 1 : ℕ) = j at h1 ⊢
  generalize (x 2 : ℕ) = k at h2 ⊢
  interval_cases i <;> interval_cases j <;> interval_cases k <;> simp

/-- **Rank three** (Hackbusch, Lemma 3.42): on three parties, if `a p, b p` are linearly
independent at every party, the `W`-type tensor has tensor rank three. -/
theorem tensorRank_wTensorOf (a b : ∀ p, Fin (n p) → F)
    (hab : ∀ p, LinearIndependent F ![a p, b p]) :
    (⟨n, wTensorOf a b⟩ : CoordTensor F (Fin 3)).tensorRank = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using (isRankLE_iff_tensorRank_le _ _).1 (isRankLE_wTensorOf a b)
  · exact (CoordTensor.tensorRank_wTensor F).symm.le.trans
      (CoordTensor.tensorRank_le_of_restrictLE (wTensor_restrictLE_wTensorOf a b hab))

/-- On three parties, if `a p, b p` are linearly independent at every party, the `W`-type tensor
is not a sum of two products. -/
theorem not_isRankLE_two_wTensorOf (a b : ∀ p, Fin (n p) → F)
    (hab : ∀ p, LinearIndependent F ![a p, b p]) : ¬ IsRankLE 2 (wTensorOf a b) := by
  rw [isRankLE_iff_tensorRank_le, tensorRank_wTensorOf a b hab]
  omega

/-- **Border rank two**: on three parties, if `a p, b p` are linearly independent at every party,
the `W`-type tensor has border rank two. -/
theorem borderRank_wTensorOf (a b : ∀ p, Fin (n p) → F)
    (hab : ∀ p, LinearIndependent F ![a p, b p]) :
    (⟨n, wTensorOf a b⟩ : CoordTensor F (Fin 3)).borderRank = 2 := by
  refine le_antisymm (borderRank_wTensorOf_le a b) ?_
  exact (CoordTensor.borderRank_wTensor F).symm.le.trans
    (CoordTensor.borderRank_le_of_restrictLE (wTensor_restrictLE_wTensorOf a b hab))

end Field

section Topological

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalSemiring F]
  [(𝓝[≠] (0 : F)).NeBot]

/-- **A limit of tensors of rank two**: over a topological field in which `0` is not isolated,
with at least one party, the `W`-type tensor of any two families `a, b` is a limit of tensors of
rank at most two. -/
theorem wTensorOf_mem_closure_setOf_isRankLE_two [Nonempty ι]
    (a b : ∀ p, Fin (n p) → F) : wTensorOf a b ∈ closure {S | IsRankLE 2 S} :=
  (hasBorderDecomposition_wTensorOf a b).mem_closure_setOf_isRankLE

/-- **Topological border rank two** (Hackbusch, Lemma 9.11): over a Hausdorff topological field in
which `0` is not isolated, such as `ℝ` or `ℂ`, on three parties with `a p, b p` linearly
independent at every party, the `W`-type tensor has topological border rank two. -/
theorem topBorderRank_wTensorOf [T2Space F] {n : Fin 3 → ℕ} (a b : ∀ p, Fin (n p) → F)
    (hab : ∀ p, LinearIndependent F ![a p, b p]) : topBorderRank (wTensorOf a b) = 2 := by
  refine le_antisymm (topBorderRank_le_iff.2 (wTensorOf_mem_closure_setOf_isRankLE_two a b)) ?_
  by_contra! h
  -- The tensors of rank at most one form a closed set, so the tensor would be of rank one.
  rw [Nat.lt_succ_iff, topBorderRank_le_iff, isClosed_setOf_isRankLE_one.closure_eq] at h
  exact not_isRankLE_two_wTensorOf a b hab (IsRankLE.mono h one_le_two)

end Topological

/-- **No best approximation of rank two**: over a nontrivially normed field, such as `ℝ` or `ℂ`,
on three parties with `a p, b p` linearly independent at every party, no tensor of rank at most
two is nearest to the `W`-type tensor for the squared Frobenius distance. -/
theorem not_exists_isMinOn_sqDist_wTensorOf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : Fin 3 → ℕ} (a b : ∀ p, Fin (n p) → 𝕜) (hab : ∀ p, LinearIndependent 𝕜 ![a p, b p]) :
    ¬ ∃ u ∈ {S | IsRankLE 2 S}, IsMinOn (sqDist (wTensorOf a b)) {S | IsRankLE 2 S} u := by
  rintro ⟨u, hu, hmin⟩
  -- The distance to `u` is at most the distance to every limit of tensors of rank two.
  have hcl : closure {S | IsRankLE 2 S} ⊆
      {S | sqDist (wTensorOf a b) u ≤ sqDist (wTensorOf a b) S} :=
    closure_minimal (fun S hS ↦ hmin hS) (isClosed_le continuous_const (continuous_sqDist _))
  have h0 := hcl (wTensorOf_mem_closure_setOf_isRankLE_two a b)
  rw [Set.mem_ofPred_eq, sqDist_self] at h0
  have hu' := sqDist_eq_zero_iff.1 (h0.antisymm (sqDist_nonneg _ _))
  exact not_isRankLE_two_wTensorOf a b hab (hu' ▸ hu)

end TauCeti
