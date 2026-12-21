/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.GroupTheory.Perm.DomMulAct
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Algebra.Order.Antidiag.Prod
import TauCeti.Algebra.Order.Antidiag.Tendsto
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Multi-index coefficients of formal multilinear series

A formal multilinear series `p` on `ι → 𝕜`, for a finite type `ι`, has degree-`k` terms
`p k (fun _ ↦ z)` which are homogeneous polynomials of degree `k` in the coordinates `z i`. This
file defines their coefficients, indexed by multi-indices `α : ι → ℕ`:
`p.mvCoeff α` is the sum of `p (∑ i, α i)` over the tuples of standard basis vectors in which each
basis vector `Pi.single i 1` occurs exactly `α i` times. Every ordering of the basis vectors is
counted, so no symmetry of the multilinear maps `p k` is needed. The name avoids Mathlib's
one-variable `FormalMultilinearSeries.coeff`.

These are the coefficients through which a power series in several variables is handled
coordinate by coordinate, as in transcendence proofs by auxiliary functions in several variables.

## Main definitions and results

* `FormalMultilinearSeries.mvCoeff`: the multi-index coefficient of a formal multilinear series,
  together with `FormalMultilinearSeries.mvCoeff_sum`,
  `ContinuousLinearMap.mvCoeff_compFormalMultilinearSeries`, and
  `FormalMultilinearSeries.mvCoeff_constFormalMultilinearSeries`.
* `FormalMultilinearSeries.apply_eq_sum_mvCoeff`: the degree-`k` term is
  `∑ α ∈ univ.piAntidiag k, (∏ i, z i ^ α i) • p.mvCoeff α`.
* `FormalMultilinearSeries.prod_factorial_smul_mvCoeff`: factorial permutation-counting formula
  relating `(∏ i, (α i)!) • p.mvCoeff α` to the sum over `Equiv.Perm (Fin k)`.
* `FormalMultilinearSeries.partialSum_eq_sum_mvCoeff`,
  `FormalMultilinearSeries.norm_apply_le_sum_mvCoeff_mul_prod_pow`,
  `FormalMultilinearSeries.norm_partialSum_le_sum_mvCoeff_mul_prod_pow`,
  `FormalMultilinearSeries.norm_apply_le_sum_mvCoeff`, and
  `FormalMultilinearSeries.norm_partialSum_le_sum_mvCoeff`: multi-index expansion of partial
  sums and pointwise / closed-polydisc norm bounds on homogeneous terms and partial sums.
* `FormalMultilinearSeries.sum_norm_mvCoeff_le` and
  `FormalMultilinearSeries.exists_mvCoeff_eq_and_norm_le`: the coefficients of total degree `k`
  have norms summing to at most `(card ι) ^ k * ‖p k‖`, and conversely any coefficient family `c`
  is realized by a formal multilinear series with `‖p k‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖c α‖`.
* `FormalMultilinearSeries.mvCoeff_compContinuousLinearMap_eq_zero`: vanishing of all
  coefficients of a fixed total degree is preserved under precomposition by a continuous linear
  map.
* `TauCeti.norm_prod_pow_smul_le`, `TauCeti.summable_norm_prod_pow_smul_of_le`,
  `FormalMultilinearSeries.summable_norm_mvCoeff_mul_pow`, and
  `FormalMultilinearSeries.summable_norm_prod_pow_smul_mvCoeff`: normal summability at radius `ρ`
  implies absolute summability on `‖y‖ ≤ ρ`, and the multi-index series converges
  normally and absolutely wherever the operator-norm bounds `(card ι) ^ k * ‖p k‖ * ρ ^ k` are
  summable.
* `TauCeti.summable_norm_shift` and `TauCeti.hasSum_monomial_shift`: shifting
  coefficients by any multi-index preserves normal summability and extracts a monomial from a
  series.
* `TauCeti.summable_norm_sum_Iic_smul_mul_pow` and
  `TauCeti.hasSum_prod_pow_smul_sum_Iic_smul`: Cauchy convolution over `Finset.Iic` preserves
  normal summability and evaluates the product of two absolutely summable multi-index power series.
* `TauCeti.hasSum_prod_pow_mul_choose_mul_prod_pow`: the binomial expansion of
  `∏ p, (z (c p) + w)` as a finite multi-index power series in `z`, and
  `TauCeti.norm_prod_neg_one_pow_mul_choose_le`: the coefficients of `∏ p, (z (c p) - 1)`, for
  `c : Fin k → Fin m`, have norm at most `2 ^ k`.
* `HasFPowerSeriesOnBall.hasSum_mvCoeff`: a function with a power series is the sum of its
  multi-index series wherever the operator-norm bounds `(card ι) ^ k * ‖p k‖ * ‖z‖ ^ k` are
  summable.
* `TauCeti.exists_hasFPowerSeriesOnBall_of_hasSum` and
  `TauCeti.exists_hasFPowerSeriesOnBall_tsum`: conversely, a normally convergent multi-index
  series has a formal multilinear power series on the polydisc whose multi-index coefficients are
  the given ones.
* `HasFPowerSeriesAt.mvCoeff_eq_zero_of_eventuallyEq_zero`,
  `TauCeti.eq_zero_of_tsum_prod_pow_smul_eventuallyEq_zero`, and
  `TauCeti.eq_zero_of_forall_mem_ball_tsum_prod_pow_smul_eq_zero`: the identity theorem in
  coefficient form, so that the coefficients only depend on the function
  (`HasFPowerSeriesAt.mvCoeff_eq_of_eventuallyEq`); two normally convergent series that agree on
  a polydisc have the same coefficients (`TauCeti.eq_of_forall_mem_ball_tsum_prod_pow_smul_eq`).

## References

Multi-index coefficients of formal multilinear series, under the name `coeff`, are also part of
Michail Karatarakis's formalization of Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`,
commit `1d51891b5b`, `Mathlib/NumberTheory/Transcendental/Baker/MultiIndex.lean`, Apache 2.0).
The exponent shift follows `Mathlib/NumberTheory/Transcendental/Baker/CoordinateDivision.lean`
from the same formalization at commit `1d51891b5be7ceeca95b4583cad39e0681c5e453`.
-/

public section

open Filter Finset Topology
open scoped NNReal ENNReal Nat

namespace FormalMultilinearSeries

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open Classical in
/-- The **multi-index coefficient** of a formal multilinear series `p` on `ι → 𝕜` at `α : ι → ℕ`:
the sum of `p (∑ i, α i)` over all tuples of standard basis vectors in which `Pi.single i 1`
occurs exactly `α i` times. It is the coefficient of `∏ i, z i ^ α i` in the homogeneous term
`p (∑ i, α i) (fun _ ↦ z)` (`FormalMultilinearSeries.apply_eq_sum_mvCoeff`). -/
noncomputable def mvCoeff (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) : F :=
  ∑ a ∈ univ.filter (fun a : Fin (∑ i, α i) → ι ↦ ∀ i, Fintype.card {j // a j = i} = α i),
    p (∑ i, α i) (fun j ↦ Pi.single (a j) 1)

/-- The multi-index coefficient as a sum over tuples of basis vectors, at any degree `k` equal
to the total degree `∑ i, α i`. -/
theorem mvCoeff_eq_sum [DecidableEq ι] (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    {α : ι → ℕ} {k : ℕ} (hk : ∑ i, α i = k) :
    p.mvCoeff α = ∑ a ∈ univ.filter (fun a : Fin k → ι ↦ ∀ i, Fintype.card {j // a j = i} = α i),
      p k (fun j ↦ Pi.single (a j) 1) := by
  subst hk
  unfold mvCoeff
  -- The definition uses classical decidability; `congr!` identifies it with `DecidableEq ι`.
  congr!

@[simp]
theorem mvCoeff_zero (α : ι → ℕ) : (0 : FormalMultilinearSeries 𝕜 (ι → 𝕜) F).mvCoeff α = 0 := by
  classical
  simp [mvCoeff_eq_sum _ rfl]

@[simp]
theorem mvCoeff_add (p q : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (p + q).mvCoeff α = p.mvCoeff α + q.mvCoeff α := by
  classical
  simp [mvCoeff_eq_sum _ rfl, sum_add_distrib]

@[simp]
theorem mvCoeff_smul (c : 𝕜) (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (c • p).mvCoeff α = c • p.mvCoeff α := by
  classical
  simp [mvCoeff_eq_sum _ rfl, smul_sum]

@[simp]
theorem mvCoeff_neg (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (-p).mvCoeff α = -p.mvCoeff α := by
  classical
  simp [mvCoeff_eq_sum _ rfl]

@[simp]
theorem mvCoeff_sub (p q : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (p - q).mvCoeff α = p.mvCoeff α - q.mvCoeff α := by
  classical
  simp [mvCoeff_eq_sum _ rfl, sum_sub_distrib]

/-- Multi-index coefficients distribute over finite sums of formal multilinear series. -/
@[simp]
theorem mvCoeff_sum {κ : Type*} (s : Finset κ)
    (p : κ → FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (∑ j ∈ s, p j).mvCoeff α = ∑ j ∈ s, (p j).mvCoeff α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [sum_insert h, ih]

/-- The coefficient of the zero multi-index is the constant term `p 0`, evaluated at the empty
tuple. -/
theorem mvCoeff_zero_eq_apply (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    (v : Fin 0 → ι → 𝕜) : p.mvCoeff 0 = p 0 v := by
  classical
  rw [mvCoeff_eq_sum p (k := 0) (by simp)]
  simp [Subsingleton.elim _ v]

/-- Postcomposing a formal multilinear series with a continuous linear map applies that map to each
multi-index coefficient. -/
@[simp]
theorem _root_.ContinuousLinearMap.mvCoeff_compFormalMultilinearSeries
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (g : F →L[𝕜] G) (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (α : ι → ℕ) :
    (g.compFormalMultilinearSeries p).mvCoeff α = g (p.mvCoeff α) := by
  classical
  simp [mvCoeff_eq_sum _ rfl, map_sum]

/-- The multi-index coefficient at `α` is the sum over the tuples `a : Fin k → ι` whose
coordinate counts are `α`, for `α` of total degree `k`. -/
private theorem mvCoeff_eq_sum_fiber [DecidableEq ι] (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    {k : ℕ} {α : ι → ℕ} (hα : α ∈ univ.piAntidiag k) :
    p.mvCoeff α = ∑ a : Fin k → ι with (fun i ↦ Fintype.card {j // a j = i}) = α,
      p k (fun j ↦ Pi.single (a j) 1) := by
  simp_rw [mvCoeff_eq_sum p (mem_piAntidiag.1 hα).1, funext_iff]

/-- **The degree-`k` term in multi-index form**: `p k (fun _ ↦ z)` is the polynomial
`∑ α, (∏ i, z i ^ α i) • p.mvCoeff α` over the multi-indices of total degree `k`. -/
theorem apply_eq_sum_mvCoeff [DecidableEq ι] (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (k : ℕ)
    (z : ι → 𝕜) :
    p k (fun _ ↦ z) = ∑ α ∈ univ.piAntidiag k, (∏ i, z i ^ α i) • p.mvCoeff α := by
  -- Expand every argument in the standard basis, then group the tuples by coordinate counts.
  have hcount (a : Fin k → ι) : (fun i ↦ Fintype.card {j // a j = i}) ∈ univ.piAntidiag k := by
    simpa [mem_piAntidiag] using Fintype.sum_fiberwise' a (fun _ ↦ (1 : ℕ))
  have hz : (fun _ : Fin k ↦ z) = fun _ ↦ ∑ i, z i • Pi.single i (1 : 𝕜) :=
    funext fun _ ↦ pi_eq_sum_univ' z
  rw [hz, (p k).map_sum, ← sum_fiberwise_of_maps_to (fun a _ ↦ hcount a)]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [mvCoeff_eq_sum_fiber p hα, smul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [(p k).map_smul_univ, ← (mem_filter.1 ha).2]
  congr 1
  simpa using (Fintype.prod_fiberwise' a z).symm

/-- **Factorial counting formula for multi-index coefficients**: for any tuple of coordinate
indices `v : Fin k → ι` whose coordinate counts are `α`, `(∏ i, (α i)!) • p.mvCoeff α` equals
the sum of `p k` over all permutations of the basis tuple `fun j ↦ Pi.single (v j) 1`. -/
theorem prod_factorial_smul_mvCoeff [DecidableEq ι]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) {k : ℕ} {α : ι → ℕ}
    (v : Fin k → ι) (hv : ∀ i, Fintype.card {j // v j = i} = α i) :
    (∏ i, (α i)!) • p.mvCoeff α =
      ∑ σ : Equiv.Perm (Fin k), p k (fun j ↦ Pi.single (v (σ j)) 1) := by
  have hk : ∑ i, α i = k := by
    simpa [hv] using Fintype.sum_fiberwise' v (fun _ ↦ (1 : ℕ))
  rw [p.mvCoeff_eq_sum hk]
  let S : Finset (Fin k → ι) :=
    univ.filter fun a : Fin k → ι ↦ ∀ i, Fintype.card {j // a j = i} = α i
  have hmaps (σ : Equiv.Perm (Fin k)) : v ∘ σ ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    intro i
    rw [← hv i]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  rw [← sum_fiberwise_of_maps_to (fun σ _ ↦ hmaps σ), smul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha' : ∀ i, Fintype.card {j // a j = i} = α i := (mem_filter.1 ha).2
  have hterm : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin k) ↦ v ∘ σ = a),
        p k (fun j ↦ Pi.single (v (σ j)) 1) =
      (#(univ.filter fun σ : Equiv.Perm (Fin k) ↦ v ∘ σ = a)) •
        p k (fun j ↦ Pi.single (a j) 1) := by
    rw [← sum_const]
    refine sum_congr rfl fun σ hσ ↦ ?_
    have hσ' : v ∘ σ = a := (mem_filter.1 hσ).2
    simp_rw [← Function.comp_apply (f := v) (g := σ), hσ']
  rw [hterm]
  congr 1
  -- Right-multiplying by a permutation sending `a` to `v` bijects the fiber with the stabilizer.
  let σ₀ : Equiv.Perm (Fin k) :=
    Equiv.ofFiberEquiv fun i ↦ Fintype.equivOfCardEq ((ha' i).trans (hv i).symm)
  have hσ₀ : v ∘ σ₀ = a := funext fun j ↦ Equiv.ofFiberEquiv_map _ j
  have hbij : {σ : Equiv.Perm (Fin k) // v ∘ σ = a} ≃ {τ : Equiv.Perm (Fin k) // v ∘ τ = v} :=
    Equiv.subtypeEquiv (Equiv.mulRight σ₀⁻¹) fun σ ↦ by
      constructor <;> intro h <;> ext j
      · simpa [Equiv.Perm.coe_mul, ← hσ₀] using congrFun h (σ₀⁻¹ j)
      · have hj := congrFun h (σ₀ j)
        simpa [Equiv.Perm.coe_mul, ← congrFun hσ₀ j] using hj
  rw [← Fintype.card_subtype, Fintype.card_congr hbij, DomMulAct.stabilizer_card v]
  exact prod_congr rfl fun i _ ↦ by rw [hv i]

end NormedField

end FormalMultilinearSeries

namespace TauCeti

/-- If `‖y‖ ≤ ρ`, then the multi-index monomial `(∏ i, y i ^ α i) • v` has norm at most
`‖v‖ * ρ ^ (∑ i, α i)`. -/
theorem norm_prod_pow_smul_le {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} [Fintype ι]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {y : ι → 𝕜} {ρ : ℝ}
    (hy : ‖y‖ ≤ ρ) (α : ι → ℕ) (v : F) :
    ‖(∏ i, y i ^ α i) • v‖ ≤ ‖v‖ * ρ ^ (∑ i, α i) := by
  rw [norm_smul, norm_prod, mul_comm, ← prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y i).trans hy) _

/-- On the closed polydisc `‖y‖ ≤ ρ`, normal summability of a multi-index family `d` at radius `ρ`
implies absolute summability of `(∏ i, y i ^ β i) • d β`. -/
theorem summable_norm_prod_pow_smul_of_le {𝕜 : Type*} [NormedField 𝕜] {ι : Type*}
    [Fintype ι] {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {d : (ι → ℕ) → F} {ρ : ℝ} {y : ι → 𝕜}
    (hd : Summable fun β : ι → ℕ ↦ ‖d β‖ * ρ ^ (∑ i, β i)) (hy : ‖y‖ ≤ ρ) :
    Summable fun β : ι → ℕ ↦ ‖(∏ i, y i ^ β i) • d β‖ :=
  hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun β ↦ norm_prod_pow_smul_le hy β (d β)

/-- Shifting a normally summable multi-index coefficient family by a multi-index `s`
preserves normal summability at every positive radius. Only the real-valued norm of the
coefficients is used. -/
theorem summable_norm_shift {ι F : Type*} [Fintype ι] [Norm F]
    {c : (ι → ℕ) → F} {r : ℝ} (hr : 0 < r) (s : ι → ℕ)
    (hc : Summable fun α : ι → ℕ ↦ ‖c α‖ * r ^ (∑ j, α j)) :
    Summable fun α : ι → ℕ ↦ ‖c (α + s)‖ * r ^ (∑ j, α j) := by
  have h := (hc.comp_injective (add_left_injective s)).mul_left (r ^ (∑ j, s j))⁻¹
  refine h.congr fun α ↦ ?_
  simp only [Function.comp_apply, Pi.add_apply, sum_add_distrib, pow_add]
  field_simp

/-- A multi-index series whose coefficients vanish outside the upper cone of `s` is
obtained by multiplying the series with coefficients shifted by `s` by the monomial
`∏ j, y j ^ s j`. The commutative monoid of scalars acts distributively on the target,
and each fixed-scalar map is continuous. -/
theorem hasSum_monomial_shift {𝕜 ι F : Type*} [CommMonoid 𝕜] [Fintype ι]
    [AddCommMonoid F] [TopologicalSpace F] [DistribMulAction 𝕜 F]
    [ContinuousConstSMul 𝕜 F] {c : (ι → ℕ) → F}
    (s : ι → ℕ) (hzero : ∀ α, ¬ s ≤ α → c α = 0) {y : ι → 𝕜} {a : F}
    (h : HasSum (fun α : ι → ℕ ↦ (∏ j, y j ^ α j) • c (α + s)) a) :
    HasSum (fun α : ι → ℕ ↦ (∏ j, y j ^ α j) • c α) ((∏ j, y j ^ s j) • a) := by
  have hrange : Set.range (fun β : ι → ℕ ↦ β + s) = Set.Ici s := by
    simpa using (Set.range_add_eq_image_Ici (f := id) (k := s))
  refine (Function.Injective.hasSum_iff (add_left_injective s) (fun α hα ↦ ?_)).1 ?_
  · rw [hrange] at hα
    simp [hzero α hα]
  · refine (h.const_smul (∏ j, y j ^ s j)).congr_fun fun α ↦ ?_
    simp only [Function.comp_apply, Pi.add_apply, pow_add, prod_mul_distrib, smul_smul]
    rw [mul_comm]

/-- Normal summability at radius `ρ` is preserved under Cauchy convolution over `Finset.Iic`. -/
theorem summable_norm_sum_Iic_smul_mul_pow {ι A G : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddGroup A] [SeminormedAddCommGroup G] [SMulZeroClass A G] [IsBoundedSMul A G]
    {a : (ι → ℕ) → A} {b : (ι → ℕ) → G} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : Summable fun β : ι → ℕ ↦ ‖a β‖ * ρ ^ (∑ i, β i))
    (hb : Summable fun γ : ι → ℕ ↦ ‖b γ‖ * ρ ^ (∑ i, γ i)) :
    Summable fun ν : ι → ℕ ↦ ‖∑ β ∈ Iic ν, a β • b (ν - β)‖ * ρ ^ (∑ i, ν i) :=
  summable_norm_sum_smul_Iic_mul ha hb (fun _ ↦ by positivity) fun β γ ↦ by
    simp_rw [Pi.add_apply, sum_add_distrib, pow_add]
    exact le_rfl

/-- **Cauchy product of absolutely summable multi-index power series**: if `(∏ i, y i ^ β i) • a β`
and `(∏ i, y i ^ γ i) • b γ` are summable in norm and have sums `u` and `v`, then the convolved
series `(∏ i, y i ^ ν i) • ∑ β ∈ Iic ν, a β • b (ν - β)` has sum `u • v`. No completeness
assumption on `F` is needed. -/
theorem hasSum_prod_pow_smul_sum_Iic_smul {𝕜 ι A F : Type*} [CommMonoid 𝕜] [Fintype ι]
    [DecidableEq ι] [SeminormedRing A] [SeminormedAddCommGroup F] [SMul 𝕜 A]
    [DistribMulAction 𝕜 F] [Module A F] [IsBoundedSMul A F] [IsScalarTower 𝕜 A F]
    [SMulCommClass 𝕜 A F]
    {a : (ι → ℕ) → A} {b : (ι → ℕ) → F} {y : ι → 𝕜} {u : A} {v : F}
    (hu : HasSum (fun β : ι → ℕ ↦ (∏ i, y i ^ β i) • a β) u)
    (hv : HasSum (fun γ : ι → ℕ ↦ (∏ i, y i ^ γ i) • b γ) v)
    (hu_norm : Summable fun β : ι → ℕ ↦ ‖(∏ i, y i ^ β i) • a β‖)
    (hv_norm : Summable fun γ : ι → ℕ ↦ ‖(∏ i, y i ^ γ i) • b γ‖) :
    HasSum (fun ν : ι → ℕ ↦ (∏ i, y i ^ ν i) • ∑ β ∈ Iic ν, a β • b (ν - β)) (u • v) := by
  convert hu.sum_smul_Iic_of_summable_norm hv hu_norm hv_norm using 1
  funext ν
  rw [smul_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  have hpow : (∏ i, y i ^ β i) * (∏ i, y i ^ (ν - β) i) = ∏ i, y i ^ ν i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by
      rw [← pow_add, Pi.sub_apply, add_tsub_cancel_of_le (mem_Iic.1 hβ i)]
  rw [smul_assoc (∏ i, y i ^ β i) (a β), ← smul_comm (∏ i, y i ^ (ν - β) i) (a β),
    smul_smul, hpow]

/-- **The binomial expansion of `∏ p, (z (c p) + w)`.** For a map `c : Fin k → Fin m`, with
`n j = #{p | c p = j}` points over `j`, the product `∏ p, (z (c p) + w)` is the finite multi-index
power series `∑ a, (∏ j, w ^ (n j - a j) * C(n j, a j)) * ∏ j, z j ^ a j`. -/
theorem hasSum_prod_pow_mul_choose_mul_prod_pow {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {m k : ℕ} (c : Fin k → Fin m) (z : Fin m → R) (w : R) :
    HasSum (fun a : Fin m → ℕ ↦
      (∏ j, w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : R)) *
        ∏ j, z j ^ a j)
      (∏ p, (z (c p) + w)) := by
  have hprod : ∏ p, (z (c p) + w) = ∏ j, (z j + w) ^ #{p | c p = j} := by
    rw [← prod_fiberwise' univ c fun j ↦ z j + w]
    exact prod_congr rfl fun j _ ↦ prod_const _
  have hterm (a : Fin m → ℕ) :
      (∏ j, w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : R)) *
        ∏ j, z j ^ a j =
      ∏ j, z j ^ a j * w ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : R) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, hprod, add_pow, prod_univ_sum]
  refine hasSum_sum_of_ne_finset_zero fun a ha ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j, a j ∉ range (#{p | c p = j} + 1) := by
    simpa [Fintype.mem_piFinset] using ha
  refine prod_eq_zero (mem_univ j) ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- The coefficients `∏ j, (-1) ^ (n j - a j) * C(n j, a j)` of `∏ p, (z (c p) - 1)`, with
`n j = #{p | c p = j}`, have norm at most `2 ^ k`: their absolute values are coefficients of
`∏ p, (z (c p) + 1)`, which sum to `2 ^ k`. -/
theorem norm_prod_neg_one_pow_mul_choose_le {R : Type*} [NormedCommRing R] [NormOneClass R]
    {m k : ℕ} (c : Fin k → Fin m) (a : Fin m → ℕ) :
    ‖∏ j, (-1 : R) ^ (#{p | c p = j} - a j) * ((#{p | c p = j}).choose (a j) : R)‖ ≤ 2 ^ k := by
  have h := le_hasSum (hasSum_prod_pow_mul_choose_mul_prod_pow (R := ℝ) c 1 1) a
    fun _ _ ↦ by
      simp only [Pi.one_apply, one_pow, mul_one, prod_const_one]
      positivity
  simp only [Pi.one_apply, one_pow, one_mul, mul_one, prod_const_one] at h
  norm_num at h
  refine (Finset.norm_prod_le _ _).trans (le_trans (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun j _ ↦ (norm_mul_le _ _).trans ?_) h)
  calc ‖(-1 : R) ^ (#{p | c p = j} - a j)‖ * ‖((#{p | c p = j}).choose (a j) : R)‖
      ≤ 1 * (((#{p | c p = j}).choose (a j) : ℕ) : ℝ) := by
        gcongr
        · exact (norm_pow_le _ _).trans (by simp)
        · simpa using Nat.norm_cast_le (α := R) _
    _ = _ := one_mul _

end TauCeti

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace FormalMultilinearSeries

/-- The Taylor partial sum `p.partialSum T z` expanded in multi-index monomials of total degree
less than `T`. -/
theorem partialSum_eq_sum_mvCoeff [DecidableEq ι]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (T : ℕ) (z : ι → 𝕜) :
    p.partialSum T z =
      ∑ k ∈ range T, ∑ α ∈ univ.piAntidiag k, (∏ i, z i ^ α i) • p.mvCoeff α := by
  simp_rw [FormalMultilinearSeries.partialSum, p.apply_eq_sum_mvCoeff]

/-- Pointwise multi-index norm bound on a homogeneous term:
`‖p k (fun _ ↦ z)‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ∏ i, ‖z i‖ ^ α i`. -/
theorem norm_apply_le_sum_mvCoeff_mul_prod_pow [DecidableEq ι]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (k : ℕ) (z : ι → 𝕜) :
    ‖p k (fun _ ↦ z)‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ∏ i, ‖z i‖ ^ α i := by
  rw [p.apply_eq_sum_mvCoeff]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun α _ ↦ ?_)
  rw [norm_smul, norm_prod, mul_comm]
  simp_rw [norm_pow]

/-- Pointwise multi-index norm bound on the partial sum of degree `< T`:
`‖p.partialSum T z‖ ≤ ∑ k ∈ range T, ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ∏ i, ‖z i‖ ^ α i`. -/
theorem norm_partialSum_le_sum_mvCoeff_mul_prod_pow [DecidableEq ι]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (T : ℕ) (z : ι → 𝕜) :
    ‖p.partialSum T z‖ ≤
      ∑ k ∈ range T, ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ∏ i, ‖z i‖ ^ α i := by
  rw [FormalMultilinearSeries.partialSum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ p.norm_apply_le_sum_mvCoeff_mul_prod_pow k z)

/-- On the closed polydisc `‖z‖ ≤ r`, the homogeneous term `p k (fun _ ↦ z)` has norm at most
`∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * r ^ k`. -/
theorem norm_apply_le_sum_mvCoeff [DecidableEq ι]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (k : ℕ) {z : ι → 𝕜} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖p k (fun _ ↦ z)‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * r ^ k := by
  rw [p.apply_eq_sum_mvCoeff]
  refine (norm_sum_le _ _).trans (sum_le_sum fun α hα ↦ ?_)
  rw [← (mem_piAntidiag.1 hα).1]
  exact TauCeti.norm_prod_pow_smul_le hz α (p.mvCoeff α)

/-- On a closed polydisc `‖z‖ ≤ r`, the partial sum of degree `< T` is bounded in norm by
`∑ k ∈ range T, ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * r ^ k`. -/
theorem norm_partialSum_le_sum_mvCoeff [DecidableEq ι] (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    (T : ℕ) {r : ℝ} {z : ι → 𝕜} (hz : ‖z‖ ≤ r) :
    ‖p.partialSum T z‖ ≤
      ∑ k ∈ range T, ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * r ^ k :=
  (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ p.norm_apply_le_sum_mvCoeff k hz)

end FormalMultilinearSeries

end NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace FormalMultilinearSeries

/-- The multi-index coefficient of `constFormalMultilinearSeries 𝕜 (ι → 𝕜) c` is `c` at `0` and `0`
at every nonzero multi-index. -/
@[simp]
theorem mvCoeff_constFormalMultilinearSeries (c : F) (α : ι → ℕ) :
    (constFormalMultilinearSeries 𝕜 (ι → 𝕜) c).mvCoeff α = if α = 0 then c else 0 := by
  classical
  split_ifs with hα
  · subst hα
    simp [mvCoeff_zero_eq_apply (v := 0)]
  · have hsum : ∑ i, α i ≠ 0 := fun h0 ↦
      hα (funext fun i ↦ Finset.sum_eq_zero_iff.1 h0 i (mem_univ i))
    rw [mvCoeff_eq_sum _ rfl]
    simp [constFormalMultilinearSeries_apply_of_ne_zero hsum]

/-- The multi-index coefficients of total degree `k` have norms summing to at most
`(card ι) ^ k * ‖p k‖`. -/
theorem sum_norm_mvCoeff_le [DecidableEq ι] (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    (k : ℕ) : ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ ≤ Fintype.card ι ^ k * ‖p k‖ := by
  have hcount (a : Fin k → ι) : (fun i ↦ Fintype.card {j // a j = i}) ∈ univ.piAntidiag k := by
    simpa [mem_piAntidiag] using Fintype.sum_fiberwise' a (fun _ ↦ (1 : ℕ))
  have hterm (a : Fin k → ι) : ‖p k (fun j ↦ Pi.single (a j) (1 : 𝕜))‖ ≤ ‖p k‖ := by
    simpa [Pi.norm_single] using (p k).le_opNorm fun j ↦ Pi.single (a j) (1 : 𝕜)
  calc ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖
      ≤ ∑ α ∈ univ.piAntidiag k,
          ∑ a : Fin k → ι with (fun i ↦ Fintype.card {j // a j = i}) = α, ‖p k‖ := by
        refine sum_le_sum fun α hα ↦ ?_
        rw [mvCoeff_eq_sum_fiber p hα]
        exact (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ hterm a)
    _ = Fintype.card ι ^ k * ‖p k‖ := by
        rw [sum_fiberwise_of_maps_to (fun a _ ↦ hcount a)]
        simp

/-- **Normal convergence of the multi-index coefficients**: if `0 ≤ ρ` and the operator-norm bounds
`(card ι) ^ k * ‖p k‖ * ρ ^ k` are summable, then `‖p.mvCoeff α‖ * ρ ^ (∑ i, α i)` is summable
over all multi-indices `α`. -/
theorem summable_norm_mvCoeff_mul_pow (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : Summable fun k ↦ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ρ ^ k) :
    Summable fun α : ι → ℕ ↦ ‖p.mvCoeff α‖ * ρ ^ (∑ i, α i) := by
  classical
  have hdeg (k : ℕ) : ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ρ ^ (∑ i, α i) ≤
      (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ρ ^ k := by
    calc ∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖ * ρ ^ (∑ i, α i)
        = (∑ α ∈ univ.piAntidiag k, ‖p.mvCoeff α‖) * ρ ^ k := by
          rw [sum_mul]
          exact sum_congr rfl fun α hα ↦ by rw [(mem_piAntidiag.1 hα).1]
      _ ≤ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ρ ^ k := by
          gcongr
          exact_mod_cast sum_norm_mvCoeff_le p k
  -- A finite sum splits by total degree, and each degree is bounded by its weighted term.
  refine summable_of_sum_le (c := ∑' k, (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ρ ^ k)
    (fun _ ↦ by positivity) fun s ↦ ?_
  rw [← sum_fiberwise_of_maps_to (g := fun α ↦ ∑ i, α i) (t := s.image (fun α ↦ ∑ i, α i))
    (fun α hα ↦ mem_image_of_mem _ hα)]
  refine (sum_le_sum fun k _ ↦ ?_).trans (h.sum_le_tsum _ fun _ _ ↦ by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) fun _ _ _ ↦ by positivity).trans (hdeg k)
  exact mem_piAntidiag.2 ⟨(mem_filter.1 hα).2, by simp⟩

/-- **Absolute convergence of the multi-index series**: if the operator-norm bounds
`(card ι) ^ k * ‖p k‖ * ‖z‖ ^ k` are summable, then the multi-index series
`∑ α, (∏ i, z i ^ α i) • p.mvCoeff α` converges absolutely. -/
theorem summable_norm_prod_pow_smul_mvCoeff (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F)
    {z : ι → 𝕜} (h : Summable fun k ↦ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ‖z‖ ^ k) :
    Summable fun α : ι → ℕ ↦ ‖(∏ i, z i ^ α i) • p.mvCoeff α‖ :=
  TauCeti.summable_norm_prod_pow_smul_of_le
    (p.summable_norm_mvCoeff_mul_pow (norm_nonneg z) h) le_rfl

omit [Fintype ι] in
/-- The continuous `k`-multilinear map `(m₁, …, mₖ) ↦ (∏ j, mⱼ (g j)) • v` realizing one ordered
monomial of degree `k`. -/
private noncomputable def monomialMultilinearMap {k : ℕ} (g : Fin k → ι) (v : F) :
    (ι → 𝕜) [×k]→L[𝕜] F :=
  (ContinuousMultilinearMap.mkPiRing 𝕜 (Fin k) v).compContinuousLinearMap
    fun j ↦ ContinuousLinearMap.proj (g j)

private theorem norm_monomialMultilinearMap_le {k : ℕ} (g : Fin k → ι) (v : F) :
    ‖monomialMultilinearMap (𝕜 := 𝕜) g v‖ ≤ ‖v‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg v) fun m ↦ by
    simp only [monomialMultilinearMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.mkPiRing_apply]
    rw [norm_smul, norm_prod, mul_comm]
    gcongr with j
    exact norm_le_pi_norm (m j) (g j)

omit [Fintype ι] in
private theorem monomialMultilinearMap_basis [DecidableEq ι] {k : ℕ} (g a : Fin k → ι) (v : F) :
    monomialMultilinearMap g v (fun j ↦ Pi.single (a j) (1 : 𝕜)) = if a = g then v else 0 := by
  simp only [monomialMultilinearMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply, ContinuousMultilinearMap.mkPiRing_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ j), zero_smul]
    simp [hj.symm]

open Classical in
/-- Formal multilinear series realizing a prescribed family of multi-index coefficients `c` by
picking one coordinate ordering per multi-index in each total degree `k`. Kept private because
off-diagonal multilinear values depend on the chosen ordering; only `mvCoeff` and the diagonal
evaluation are canonical. -/
private noncomputable def ofMvCoeff (c : (ι → ℕ) → F) :
    FormalMultilinearSeries 𝕜 (ι → 𝕜) F := fun k ↦
  ∑ α ∈ univ.piAntidiag k,
    if hα : ∑ i, α i = k then
      monomialMultilinearMap
        (TauCeti.exists_forall_card_filter_eq (α := Fin k)
          (hα.trans (Fintype.card_fin k).symm)).choose (c α)
    else 0

open Classical in
private theorem norm_ofMvCoeff_le (c : (ι → ℕ) → F) (k : ℕ) :
    ‖ofMvCoeff (𝕜 := 𝕜) c k‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖c α‖ := by
  unfold ofMvCoeff
  refine (norm_sum_le _ _).trans (sum_le_sum fun α hα ↦ ?_)
  rw [dite_eq_left_of_eq_true (eq_true (mem_piAntidiag.1 hα).1)]
  exact norm_monomialMultilinearMap_le _ _

open Classical in
private theorem mvCoeff_ofMvCoeff (c : (ι → ℕ) → F) (β : ι → ℕ) :
    (ofMvCoeff (𝕜 := 𝕜) c).mvCoeff β = c β := by
  set k := ∑ i, β i with hk_def
  let S := univ.filter fun a : Fin k → ι ↦ ∀ i, Fintype.card {j // a j = i} = β i
  rw [mvCoeff_eq_sum _ hk_def.symm]
  simp only [ofMvCoeff, _root_.sum_apply]
  rw [sum_comm]
  have hterm (α : ι → ℕ) (hα : α ∈ univ.piAntidiag k) :
      (∑ x ∈ S, (if h : ∑ i, α i = k then
        monomialMultilinearMap (𝕜 := 𝕜)
          (TauCeti.exists_forall_card_filter_eq (α := Fin k)
            (h.trans (Fintype.card_fin k).symm)).choose (c α)
      else 0) (fun j ↦ Pi.single (x j) (1 : 𝕜))) = if α = β then c α else 0 := by
    have hαk : ∑ i, α i = k := (mem_piAntidiag.1 hα).1
    have hcard : ∑ i, α i = Fintype.card (Fin k) := hαk.trans (Fintype.card_fin k).symm
    have hg := (TauCeti.exists_forall_card_filter_eq (α := Fin k) hcard).choose_spec
    simp_rw [dite_eq_left_of_eq_true (eq_true hαk), monomialMultilinearMap_basis]
    have hmem : (TauCeti.exists_forall_card_filter_eq (α := Fin k) hcard).choose ∈ S ↔ α = β := by
      simp [S, Fintype.card_subtype, hg, funext_iff]
    simp [hmem]
  rw [sum_congr rfl hterm]
  have hβ : β ∈ univ.piAntidiag k := mem_piAntidiag.2 ⟨hk_def.symm, by simp⟩
  simp [hβ]

/-- Any family of multi-index coefficients `c : (ι → ℕ) → F` is realized by a formal multilinear
series `p` with `p.mvCoeff = c` and degree-`k` operator norm bounded by
`∑ α ∈ univ.piAntidiag k, ‖c α‖`. -/
theorem exists_mvCoeff_eq_and_norm_le [DecidableEq ι] (c : (ι → ℕ) → F) :
    ∃ p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F,
      (∀ α, p.mvCoeff α = c α) ∧ ∀ k, ‖p k‖ ≤ ∑ α ∈ univ.piAntidiag k, ‖c α‖ :=
  ⟨ofMvCoeff c, mvCoeff_ofMvCoeff c, fun k ↦ by convert norm_ofMvCoeff_le (𝕜 := 𝕜) c k⟩

/-- Composing a formal multilinear series on the right with a continuous linear map preserves
vanishing of all multi-index coefficients in any fixed total degree `k`. -/
theorem mvCoeff_compContinuousLinearMap_eq_zero {κ : Type*} [Fintype κ]
    (p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F) (A : (κ → 𝕜) →L[𝕜] (ι → 𝕜)) {k : ℕ}
    (h : ∀ α : ι → ℕ, ∑ i, α i = k → p.mvCoeff α = 0) :
    ∀ β : κ → ℕ, ∑ j, β j = k → (p.compContinuousLinearMap A).mvCoeff β = 0 := by
  classical
  intro β hβ
  refine TauCeti.eq_zero_of_forall_sum_prod_pow_smul_eq_zero (fun z : κ → 𝕜 ↦ ?_)
    (mem_piAntidiag.2 ⟨hβ, by simp⟩)
  rw [← apply_eq_sum_mvCoeff, compContinuousLinearMap_apply, Function.comp_def,
    apply_eq_sum_mvCoeff]
  exact sum_eq_zero fun α hα ↦ by simp [h α (mem_piAntidiag.1 hα).1]

end FormalMultilinearSeries

namespace HasFPowerSeriesOnBall

open FormalMultilinearSeries

/-- **An analytic function is the sum of its multi-index series**: if `f` has the power series
`p` on a ball about `x`, then `f (x + z)` is the sum of `(∏ i, z i ^ α i) • p.mvCoeff α` over all
multi-indices `α`, for `z` in the ball at which the operator-norm bounds
`(card ι) ^ k * ‖p k‖ * ‖z‖ ^ k` are summable. The sum is then absolutely convergent
(`FormalMultilinearSeries.summable_norm_prod_pow_smul_mvCoeff`). -/
theorem hasSum_mvCoeff {f : (ι → 𝕜) → F} {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F}
    {x : ι → 𝕜} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r) {z : ι → 𝕜}
    (hz : z ∈ Metric.eball (0 : ι → 𝕜) r)
    (h : Summable fun k ↦ (Fintype.card ι : ℝ) ^ k * ‖p k‖ * ‖z‖ ^ k) :
    HasSum (fun α : ι → ℕ ↦ (∏ i, z i ^ α i) • p.mvCoeff α) (f (x + z)) := by
  classical
  -- The multi-indices of total degree `< K` exhaust all multi-indices as `K` grows, and a sum
  -- over them can be taken degree by degree.
  refine hasSum_of_subseq_of_summable (p.summable_norm_prod_pow_smul_mvCoeff h)
    TauCeti.tendsto_biUnion_range_piAntidiag ?_
  simp_rw [sum_biUnion (univ.pairwiseDisjoint_piAntidiag _), ← apply_eq_sum_mvCoeff]
  exact (hf.hasSum hz).tendsto_sum_nat

end HasFPowerSeriesOnBall

namespace HasFPowerSeriesAt

open FormalMultilinearSeries

/-- **The identity theorem in coefficient form**: if `f` has the power series `p` at `x` and
vanishes near `x`, then every multi-index coefficient of `p` is zero. -/
theorem mvCoeff_eq_zero_of_eventuallyEq_zero {f : (ι → 𝕜) → F}
    {p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} (hf : HasFPowerSeriesAt f p x)
    (h0 : f =ᶠ[𝓝 x] 0) (α : ι → ℕ) : p.mvCoeff α = 0 := by
  classical
  have h := (hf.congr h0).apply_eq_zero (∑ i, α i)
  exact TauCeti.eq_zero_of_forall_sum_prod_pow_smul_eq_zero
    (fun z ↦ by rw [← apply_eq_sum_mvCoeff, h]) (mem_piAntidiag.2 ⟨rfl, by simp⟩)

/-- Power series of two functions that agree near `x` have the same multi-index coefficients. In
particular the multi-index coefficients of a power series of `f` at `x` depend only on `f`. -/
theorem mvCoeff_eq_of_eventuallyEq {f g : (ι → 𝕜) → F}
    {p q : FormalMultilinearSeries 𝕜 (ι → 𝕜) F} {x : ι → 𝕜} (hf : HasFPowerSeriesAt f p x)
    (hg : HasFPowerSeriesAt g q x) (hfg : f =ᶠ[𝓝 x] g) (α : ι → ℕ) :
    p.mvCoeff α = q.mvCoeff α := by
  rw [← sub_eq_zero, ← mvCoeff_sub]
  exact (hf.sub hg).mvCoeff_eq_zero_of_eventuallyEq_zero
    (hfg.mono fun y hy ↦ by simp [hy]) α

end HasFPowerSeriesAt

namespace TauCeti

open FormalMultilinearSeries

/-- **Power series from a normally convergent multi-index expansion**: if `c` is normally summable
at radius `r > 0` and `(∏ i, y i ^ α i) • c α` has sum `f (x + y)` on the open polydisc `‖y‖ < r`,
then `f` has a formal multilinear power series on the ball of radius `r` about `x` whose
multi-index coefficients are `c`. No completeness assumption on `F` is needed. -/
theorem exists_hasFPowerSeriesOnBall_of_hasSum {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    {c : (ι → ℕ) → F} {r : ℝ≥0} (hr : 0 < r)
    (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (r : ℝ) ^ (∑ i, α i))
    (hf : ∀ y : ι → 𝕜, ‖y‖ < r → HasSum (fun α : ι → ℕ ↦ (∏ i, y i ^ α i) • c α) (f (x + y))) :
    ∃ p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F,
      HasFPowerSeriesOnBall f p x r ∧ ∀ α, p.mvCoeff α = c α := by
  classical
  let p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F := ofMvCoeff c
  have hpc : ∀ α, p.mvCoeff α = c α := mvCoeff_ofMvCoeff c
  -- Group the weighted coefficient norms by total degree to bound `p.radius` below by `r`.
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable
    refine summable_of_sum_le (c := ∑' α, ‖c α‖ * (r : ℝ) ^ (∑ i, α i))
      (fun _ ↦ by positivity) fun t ↦ ?_
    have ht : ∑ k ∈ t, ‖p k‖ * (r : ℝ) ^ k ≤
        ∑ k ∈ t, ∑ α ∈ univ.piAntidiag k, ‖c α‖ * (r : ℝ) ^ (∑ i, α i) := by
      refine sum_le_sum fun k _ ↦ ?_
      calc ‖p k‖ * (r : ℝ) ^ k
          ≤ (∑ α ∈ univ.piAntidiag k, ‖c α‖) * (r : ℝ) ^ k := by
            gcongr; exact norm_ofMvCoeff_le c k
        _ = ∑ α ∈ univ.piAntidiag k, ‖c α‖ * (r : ℝ) ^ (∑ i, α i) := by
            rw [sum_mul]
            exact sum_congr rfl fun α hα ↦ by rw [(mem_piAntidiag.1 hα).1]
    rw [← sum_biUnion (univ.pairwiseDisjoint_piAntidiag _)] at ht
    exact ht.trans (hsum.sum_le_tsum _ fun _ _ ↦ by positivity)
  refine ⟨p, ⟨hrad, ENNReal.coe_pos.2 hr, fun {y} hy ↦ ?_⟩, hpc⟩
  have hynorm : ‖y‖ < (r : ℝ) := by
    have h : ‖y‖₊ < r := by
      simpa only [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] using hy
    exact_mod_cast h
  -- Sum the given expansion fiberwise by total degree; each fiber is finite.
  refine ((sigmaPiAntidiagUnivEquiv ι ℕ).hasSum_iff.2 (hf y hynorm)).sigma fun k ↦ ?_
  rw [p.apply_eq_sum_mvCoeff k y]
  simp_rw [hpc, ← sum_coe_sort (univ.piAntidiag k)]
  exact hasSum_fintype _

/-- **A normally convergent multi-index series has a power series on the polydisc**, whose
multi-index coefficients are the given ones. -/
theorem exists_hasFPowerSeriesOnBall_tsum [CompleteSpace F] (c : (ι → ℕ) → F) {r : ℝ≥0}
    (hr : 0 < r) (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (r : ℝ) ^ (∑ i, α i)) :
    ∃ p : FormalMultilinearSeries 𝕜 (ι → 𝕜) F,
      HasFPowerSeriesOnBall (fun z : ι → 𝕜 ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α) p 0 r ∧
        ∀ α, p.mvCoeff α = c α := by
  refine exists_hasFPowerSeriesOnBall_of_hasSum hr hsum fun y hy ↦ ?_
  simpa only [zero_add] using (summable_norm_prod_pow_smul_of_le hsum hy.le).of_norm.hasSum

/-- **Uniqueness of normally convergent multi-index series**: if a multi-index series converges
normally on a polydisc of positive radius and vanishes near the origin (in particular if it
vanishes on the polydisc), then all its coefficients are zero. -/
theorem eq_zero_of_tsum_prod_pow_smul_eventuallyEq_zero [CompleteSpace F]
    {c : (ι → ℕ) → F} {r : ℝ≥0} (hr : 0 < r)
    (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (r : ℝ) ^ (∑ i, α i))
    (h0 : (fun z : ι → 𝕜 ↦ ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α) =ᶠ[𝓝 0] 0)
    (α : ι → ℕ) : c α = 0 := by
  obtain ⟨p, hp, hpc⟩ := exists_hasFPowerSeriesOnBall_tsum (𝕜 := 𝕜) c hr hsum
  rw [← hpc α]
  exact hp.hasFPowerSeriesAt.mvCoeff_eq_zero_of_eventuallyEq_zero h0 α

/-- **Identity theorem on a polydisc**: if `‖c α‖ * r ^ (∑ i, α i)` is summable for some `r > 0`
and `∑' α, (∏ i, z i ^ α i) • c α = 0` for all `z` in the open polydisc `Metric.ball 0 r`, then
every coefficient `c α` is zero. -/
theorem eq_zero_of_forall_mem_ball_tsum_prod_pow_smul_eq_zero [CompleteSpace F]
    {c : (ι → ℕ) → F} {r : ℝ≥0} (hr : 0 < r)
    (hsum : Summable fun α : ι → ℕ ↦ ‖c α‖ * (r : ℝ) ^ (∑ i, α i))
    (h0 : ∀ z ∈ Metric.ball (0 : ι → 𝕜) r, ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α = 0)
    (α : ι → ℕ) : c α = 0 :=
  eq_zero_of_tsum_prod_pow_smul_eventuallyEq_zero hr hsum
    (eventually_of_mem (Metric.ball_mem_nhds 0 hr) h0) α

/-- **Identity theorem on a polydisc, for two series**: if `‖c α‖ * r ^ (∑ i, α i)` and
`‖d α‖ * r ^ (∑ i, α i)` are summable for some `r > 0` and the series
`∑' α, (∏ i, z i ^ α i) • c α` and `∑' α, (∏ i, z i ^ α i) • d α` agree at every `z` in the open
polydisc `Metric.ball 0 r`, then `c = d`. -/
theorem eq_of_forall_mem_ball_tsum_prod_pow_smul_eq [CompleteSpace F]
    {c d : (ι → ℕ) → F} {r : ℝ≥0} (hr : 0 < r)
    (hc : Summable fun α : ι → ℕ ↦ ‖c α‖ * (r : ℝ) ^ (∑ i, α i))
    (hd : Summable fun α : ι → ℕ ↦ ‖d α‖ * (r : ℝ) ^ (∑ i, α i))
    (h : ∀ z ∈ Metric.ball (0 : ι → 𝕜) r,
      ∑' α : ι → ℕ, (∏ i, z i ^ α i) • c α = ∑' α : ι → ℕ, (∏ i, z i ^ α i) • d α) :
    c = d := by
  funext α
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_ball_tsum_prod_pow_smul_eq_zero (𝕜 := 𝕜)
    (c := c - d) hr ((hc.add hd).of_nonneg_of_le (fun _ ↦ by positivity) fun β ↦ ?_)
    (fun z hz ↦ ?_) α)
  · rw [Pi.sub_apply, ← add_mul]
    gcongr
    exact norm_sub_le _ _
  · have hz' : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz).le
    simp only [Pi.sub_apply, smul_sub]
    rw [(summable_norm_prod_pow_smul_of_le hc hz').of_norm.tsum_sub
      (summable_norm_prod_pow_smul_of_le hd hz').of_norm, h z hz, sub_self]

end TauCeti
