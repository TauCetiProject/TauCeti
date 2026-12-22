/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.L2
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Diagonal
import Mathlib.Tactic.LinearCombination

/-!
# Atomic traces on infinite alphabets

Let `ι` be a linearly ordered alphabet of positive and negative letters, possibly infinite, with
absolutely summable weights `p ∈ ℓ¹(ι, 𝕜)`, `𝕜 = ℝ` or `ℂ`. The product density `D^(⊗ n)`, the
diagonal operator multiplying a word `w` by `∏ i, p (w i)`, is then a trace-class operator on
`ℓ²(Fin n → ι, 𝕜)`. This file studies the functional

`x ↦ Tr (ρ(x) * D^(⊗ n))`

on the type-A Hecke algebra on `n` strands, where `ρ` is the signed checked representation by
bounded operators (`TauCeti.TypeAHeckeAlgebra.l2SignedChecked`). On a finite alphabet it is the
atomic trace `TauCeti.TypeAHeckeAlgebra.atomicTrace`.

The density commutes with the action of the Hecke algebra, so the functional is tracial. It is
positive for nonnegative weights and a real parameter. If the weights sum to `1` and the right
slice of the R-matrix is scalar, that is, if

`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑' c > b, p c = q * z` for every letter `b`,

it satisfies the Markov rule and is the restriction of the Ocneanu trace with parameter `z`.

## Main definitions

* `TauCeti.l2ProductDensity`: the product density as a bounded operator on `ℓ²`.
* `TauCeti.TypeAHeckeAlgebra.l2AtomicTrace`: the atomic trace of summable weights.

## Main results

* `TauCeti.l2ProductDensity_mem_traceClass`: the product density is trace class.
* `TauCeti.TypeAHeckeAlgebra.hasSum_l2AtomicTrace`: the atomic trace as the sum over all words of
  the diagonal coefficients times the weights.
* `TauCeti.TypeAHeckeAlgebra.l2AtomicTrace_eq_atomicTrace`: agreement with the atomic trace of a
  finite alphabet.
* `TauCeti.TypeAHeckeAlgebra.l2AtomicTrace_mul_comm`: the trace property.
* `TauCeti.TypeAHeckeAlgebra.l2AtomicTrace_star_mul_self_nonneg`: positivity.
* `TauCeti.TypeAHeckeAlgebra.l2AtomicTrace_eq_ocneanuTrace`: under the slice condition, the
  atomic trace is the Ocneanu trace.

## References

* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the signed product model.
-/

public section

open Finsupp TauCeti.OperatorIdealFamily
open scoped lp ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {n : ℕ}

/-- The weights of the letters are absolutely summable. -/
private theorem summable_norm_weight (p : ℓ^1(ι, 𝕜)) : Summable fun a ↦ ‖p a‖ := by
  simpa using (lp.memℓp p).summable (by simp)

/-- The products of the weights of the letters are absolutely summable over the words. -/
private theorem summable_norm_prod (p : ℓ^1(ι, 𝕜)) (n : ℕ) :
    Summable fun w : Fin n → ι ↦ ‖∏ i, p (w i)‖ :=
  summable_norm_prod_of_summable_norm fun _ ↦ summable_norm_weight p

/-- The product density `D^(⊗ n)` of summable weights `p`, as a bounded operator on
`ℓ²(Fin n → ι, 𝕜)`: it multiplies the coefficient of a word `w` by `∏ i, p (w i)`. -/
noncomputable def l2ProductDensity (n : ℕ) (p : ℓ^1(ι, 𝕜)) :
    ℓ²(Fin n → ι, 𝕜) →L[𝕜] ℓ²(Fin n → ι, 𝕜) :=
  lp.diagonalCLM ⟨fun w ↦ ∏ i, p (w i),
    (memℓp_gen (p := 1) (by simpa using summable_norm_prod p n)).of_exponent_ge le_top⟩

/-- The product density multiplies the coefficient of a word by the weights of its letters. -/
@[simp]
theorem l2ProductDensity_apply (p : ℓ^1(ι, 𝕜)) (v : ℓ²(Fin n → ι, 𝕜)) (w : Fin n → ι) :
    l2ProductDensity n p v w = (∏ i, p (w i)) * v w := by
  simp [l2ProductDensity]

/-- The product density on `ℓ²` extends the one on finitely supported vectors. -/
@[simp]
theorem l2ProductDensity_toLp (p : ℓ^1(ι, 𝕜)) (f : (Fin n → ι) →₀ 𝕜) :
    l2ProductDensity n p (toLp 2 f) = toLp 2 (productDensity p f) := by
  ext w
  simp

/-- The product density of summable weights is trace class. -/
theorem l2ProductDensity_mem_traceClass (p : ℓ^1(ι, 𝕜)) :
    l2ProductDensity n p ∈ ((traceClass 𝕜).operatorGauge
      ℓ²(Fin n → ι, 𝕜) ℓ²(Fin n → ι, 𝕜)).finiteSubmodule :=
  (lp.diagonalCLM_mem_traceClass_iff _).2 (summable_norm_prod p n)

namespace TypeAHeckeAlgebra

variable [LinearOrder ι] (pos : ι → Prop) [DecidablePred pos] (q : 𝕜ˣ)

/-- The matrix coefficients of the representation on `ℓ²` in the orthonormal basis of words are
those of the algebraic representation. -/
theorem inner_single_l2SignedChecked_single (x : TypeAHeckeAlgebra 𝕜 q n) (u w : Fin n → ι) :
    ⟪lp.single 2 u (1 : 𝕜), l2SignedChecked pos q x (lp.single 2 w 1)⟫_𝕜 =
      signedChecked pos q x (single w 1) u := by
  classical
  rw [lp.inner_single_left, ← toLp_single, l2SignedChecked_toLp, toLp_apply]
  simp

/-- The product density commutes with the action of the Hecke algebra on `ℓ²`. -/
theorem commute_l2ProductDensity_l2SignedChecked (p : ℓ^1(ι, 𝕜)) (x : TypeAHeckeAlgebra 𝕜 q n) :
    Commute (l2ProductDensity n p) (l2SignedChecked pos q x) := by
  refine lp.ext_continuousLinearMap_toLp (by simp) fun f ↦ ?_
  have h := congr($((commute_productDensity_signedChecked pos q p x).eq) f)
  simp only [mul_apply_eq_comp] at h
  simp only [mul_apply_eq_comp, l2ProductDensity_toLp, l2SignedChecked_toLp, h]

/-- The weighted action of an element of the Hecke algebra is trace class. -/
private theorem mul_l2ProductDensity_mem_traceClass (p : ℓ^1(ι, 𝕜))
    (x : TypeAHeckeAlgebra 𝕜 q n) :
    l2SignedChecked pos q x * l2ProductDensity n p ∈ ((traceClass 𝕜).operatorGauge
      ℓ²(Fin n → ι, 𝕜) ℓ²(Fin n → ι, 𝕜)).finiteSubmodule :=
  mul_left_mem_finiteSubmodule _ (l2ProductDensity_mem_traceClass p)

/-- The atomic trace `x ↦ Tr (ρ(x) * D^(⊗ n))` on the Hecke algebra on `n` strands, for summable
weights `p` on a possibly infinite alphabet: `ρ` is the signed checked representation on `ℓ²` and
`D^(⊗ n)` is the product density of `p`. -/
noncomputable def l2AtomicTrace (p : ℓ^1(ι, 𝕜)) (n : ℕ) : TypeAHeckeAlgebra 𝕜 q n →ₗ[𝕜] 𝕜 where
  toFun x := (l2SignedChecked pos q x * l2ProductDensity n p).trace
  map_add' x y := by
    rw [map_add, add_mul, ContinuousLinearMap.trace_add
      (mul_l2ProductDensity_mem_traceClass pos q p x)
      (mul_l2ProductDensity_mem_traceClass pos q p y)]
  map_smul' c x := by simp

variable (p : ℓ^1(ι, 𝕜))

/-- The atomic trace is the trace of the action weighted by the product density. -/
theorem l2AtomicTrace_apply (x : TypeAHeckeAlgebra 𝕜 q n) :
    l2AtomicTrace pos q p n x = (l2SignedChecked pos q x * l2ProductDensity n p).trace := (rfl)

/-- **The atomic trace as a sum over words**: it is the sum of the diagonal coefficients times the
weights of the words. -/
theorem hasSum_l2AtomicTrace (x : TypeAHeckeAlgebra 𝕜 q n) :
    HasSum (fun w : Fin n → ι ↦ signedChecked pos q x (single w 1) w * ∏ i, p (w i))
      (l2AtomicTrace pos q p n x) := by
  classical
  refine (ContinuousLinearMap.hasSum_inner_apply_trace
    (default : HilbertBasis (Fin n → ι) 𝕜 ℓ²(Fin n → ι, 𝕜))
    (mul_l2ProductDensity_mem_traceClass pos q p x)).congr_fun fun w ↦ ?_
  have hw : l2ProductDensity n p (lp.single 2 w 1) = (∏ i, p (w i)) • lp.single 2 w 1 := by
    rw [← toLp_single, l2ProductDensity_toLp, productDensity_single_one, toLp_smul]
  rw [HilbertBasis.default_apply, mul_apply_eq_comp, hw, map_smul, inner_smul_right,
    inner_single_l2SignedChecked_single, mul_comm]

/-- On a finite alphabet the trace on `ℓ²` is the atomic trace. -/
theorem l2AtomicTrace_eq_atomicTrace [Finite ι] :
    l2AtomicTrace pos q p n = atomicTrace pos q p n := by
  have := Fintype.ofFinite ι
  ext x
  rw [atomicTrace_eq_sum]
  exact (hasSum_l2AtomicTrace pos q p x).unique (hasSum_fintype _)

/-- The atomic trace is tracial. -/
theorem l2AtomicTrace_mul_comm (x y : TypeAHeckeAlgebra 𝕜 q n) :
    l2AtomicTrace pos q p n (x * y) = l2AtomicTrace pos q p n (y * x) := by
  have h := ContinuousLinearMap.trace_comp_comm (l2SignedChecked pos q x)
    (mul_l2ProductDensity_mem_traceClass pos q p y)
  simp only [← ContinuousLinearMap.mul_def] at h
  rw [l2AtomicTrace_apply, l2AtomicTrace_apply, map_mul, map_mul, mul_assoc, h, mul_assoc,
    (commute_l2ProductDensity_l2SignedChecked pos q p x).eq, mul_assoc]

/-- The atomic trace of `1` is the `n`-th power of the total weight. -/
@[simp]
theorem l2AtomicTrace_one : l2AtomicTrace pos q p n 1 = (∑' a, p a) ^ n := by
  have hp := summable_norm_weight p
  refine (hasSum_l2AtomicTrace pos q p 1).unique ?_
  simpa using hasSum_prod_of_summable_norm (ι := Fin n) (fun _ ↦ hp.of_norm.hasSum) fun _ ↦ hp

/-- Adding an uncrossed last strand multiplies the atomic trace by the total weight. -/
@[simp]
theorem l2AtomicTrace_strandIncl (x : TypeAHeckeAlgebra 𝕜 q n) :
    l2AtomicTrace pos q p (n + 1) (strandIncl 𝕜 q n x) =
      l2AtomicTrace pos q p n x * ∑' a, p a := by
  have hp := summable_norm_weight p
  have hx := hasSum_l2AtomicTrace pos q p x
  have h := ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) ↦ ι)).hasSum_iff.2
    (hasSum_l2AtomicTrace pos q p (strandIncl 𝕜 q n x))
  refine h.unique ((hx.mul hp.of_norm.hasSum
    (summable_mul_of_summable_norm hx.summable.norm hp)).congr_fun fun w ↦ ?_)
  simp [Fin.snocEquiv, signedChecked_strandIncl_single_snoc_apply_snoc, Fin.prod_univ_castSucc,
    mul_assoc]

/-- The right slice of the R-matrix: summing the diagonal coefficient of the last crossing against
the weight of the last letter. -/
private theorem hasSum_slice (b : ι) :
    HasSum (fun c ↦ (if b = c then (if pos c then (q : 𝕜) ^ 2 else -1)
      else if b < c then (q : 𝕜) ^ 2 - 1 else 0) * p c)
      ((if pos b then (q : 𝕜) ^ 2 else -1) * p b +
        ((q : 𝕜) ^ 2 - 1) * ∑' c : Set.Ioi b, p c) := by
  have hp := (summable_norm_weight p).of_norm
  refine ((hasSum_ite_eq b _).add ((hasSum_subtype_iff_indicator.1
    (hp.subtype (· ∈ Set.Ioi b)).hasSum).mul_left ((q : 𝕜) ^ 2 - 1))).congr_fun fun c ↦ ?_
  rcases lt_trichotomy b c with h | rfl | h
  · simp [h.ne, h.ne', h]
  · simp
  · simp [h.ne, h.ne', h.not_gt]

/-- **The Markov rule for the atomic trace.** If the right slice
`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑' c > b, p c` equals `q * z` for every
letter `b`, then multiplying by the generator `T n` that adds the new last strand multiplies the
atomic trace by `z`. -/
theorem l2AtomicTrace_strandIncl_mul_T_last {z : 𝕜}
    (hz : ∀ b, (if pos b then (q : 𝕜) ^ 2 else -1) * p b +
      ((q : 𝕜) ^ 2 - 1) * ∑' c : Set.Ioi b, p c = q * z) (x : TypeAHeckeAlgebra 𝕜 q (n + 1)) :
    l2AtomicTrace pos q p (n + 2) (strandIncl 𝕜 q (n + 1) x * T q (Fin.last n)) =
      z * l2AtomicTrace pos q p (n + 1) x := by
  have h := ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 2) ↦ ι)).hasSum_iff.2
    (hasSum_l2AtomicTrace pos q p (strandIncl 𝕜 q (n + 1) x * T q (Fin.last n)))
  -- Sum over the last letter first; the slice condition evaluates this inner sum.
  refine (h.prod_fiberwise fun w ↦ ?_).unique ((hasSum_l2AtomicTrace pos q p x).mul_left z)
  have hs := (hasSum_slice pos q p (w (Fin.last n))).mul_left
    (((q⁻¹ : 𝕜ˣ) : 𝕜) * signedChecked pos q x (single w 1) w * ∏ i, p (w i))
  rw [hz] at hs
  convert hs using 1
  · ext c
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Fin.snocEquiv, Equiv.coe_fn_mk, signedChecked_strandIncl_mul_T_last_single_snoc_apply,
      Fin.prod_univ_castSucc (n := n + 1), Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · linear_combination
      -(z * signedChecked pos q x (single w 1) w * ∏ i, p (w i)) * q.inv_mul

/-- **The atomic trace is the Ocneanu trace.** If the weights sum to `1` and the right slice
`(if pos b then q ^ 2 else -1) * p b + (q ^ 2 - 1) * ∑' c > b, p c` equals `q * z` for every
letter `b`, then on the Hecke algebra on any number of strands the atomic trace is the Ocneanu
trace with parameter `z`, along the embedding into the infinite type-A Hecke algebra. -/
theorem l2AtomicTrace_eq_ocneanuTrace {z : 𝕜} (hp : ∑' a, p a = 1)
    (hz : ∀ b, (if pos b then (q : 𝕜) ^ 2 else -1) * p b +
      ((q : 𝕜) ^ 2 - 1) * ∑' c : Set.Ioi b, p c = q * z) (x : TypeAHeckeAlgebra 𝕜 q n) :
    l2AtomicTrace pos q p n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace 𝕜 q z (toInfinite 𝕜 q n x) :=
  eq_ocneanuTrace_toInfinite (l2AtomicTrace pos q p) (by simp)
    (fun _ _ ↦ by rw [l2AtomicTrace_strandIncl, hp, mul_one])
    (fun _ ↦ l2AtomicTrace_mul_comm pos q p)
    (fun _ ↦ l2AtomicTrace_strandIncl_mul_T_last pos q p hz) n x

open scoped ComplexOrder in
/-- **Positivity of atomic traces.** For a self-adjoint (real) parameter and nonnegative summable
weights, the atomic trace of `star x * x` is nonnegative. -/
theorem l2AtomicTrace_star_mul_self_nonneg [Fact (IsSelfAdjoint (q : 𝕜))] (hp : ∀ a, 0 ≤ p a)
    (x : TypeAHeckeAlgebra 𝕜 q n) : 0 ≤ l2AtomicTrace pos q p n (star x * x) := by
  classical
  refine (hasSum_l2AtomicTrace pos q p (star x * x)).nonneg fun w ↦
    mul_nonneg ?_ (Finset.prod_nonneg fun i _ ↦ hp (w i))
  rw [← inner_single_l2SignedChecked_single, map_mul, l2SignedChecked_star, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  positivity

end TypeAHeckeAlgebra

end TauCeti
