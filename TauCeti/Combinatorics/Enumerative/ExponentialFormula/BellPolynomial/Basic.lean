/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.Enumerative.Bell.Finpartition
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Order.Partition.Equiv
import TauCeti.Order.Partition.Insert
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Partial and complete Bell polynomials and the Faa di Bruno formula

The partial Bell polynomial `B_{n,k}(x₁, x₂, …)` is the sum, over the partitions `P` of the
`n`-element set `Fin n` into `k` blocks, of `∏_{B ∈ P} x_{#B}`. Here the variables are those of
`MvPolynomial ℕ R`, the variable `X m` standing for `xₘ`; the variable `X 0` does not occur. The
complete Bell polynomial is `Yₙ = ∑_{k ≤ n} B_{n,k}`.

Over every commutative semiring, the exponential coefficients `n! [tⁿ] gᵏ` of the powers of a
power series `g` without constant term are `k! B_{n,k}(g₁, g₂, …)`, where `gₘ = m! [tᵐ] g`. Over
every commutative ring this gives the formal Faa di Bruno formula for the composite `f(g)`.

## Main definitions

* `MvPolynomial.partialBell R n k`: the partial Bell polynomial `B_{n,k}`.
* `MvPolynomial.completeBell R n`: the complete Bell polynomial `Yₙ`.

## Main results

* `MvPolynomial.sum_finpartition_prod_X_eq_partialBell`: the sum over the partitions of any
  finite set `s` into `k` blocks is `B_{#s,k}`.
* `MvPolynomial.partialBell_eq_sum_partition`, `MvPolynomial.completeBell_eq_sum_partition`: the
  multinomial formula: `B_{n,k}` is the sum over the partitions `p` of the number `n` into `k`
  parts of `Multiset.bell p.parts` times `∏_{i ∈ p} xᵢ`, and `Yₙ` is the same sum over all
  partitions of `n`.
* `MvPolynomial.partialBell_zero_zero`, `MvPolynomial.partialBell_succ_zero`,
  `MvPolynomial.partialBell_zero_succ`, `MvPolynomial.partialBell_eq_zero_of_lt`,
  `MvPolynomial.partialBell_one_right`, `MvPolynomial.partialBell_self`: the boundary values,
  `B_{n,1} = xₙ` for `n ≥ 1` and `B_{n,n} = x₁ⁿ`.
* `MvPolynomial.vars_partialBell`: `B_{n,k}` involves only `x₁, …, x_{n-k+1}`.
* `MvPolynomial.map_partialBell`, `MvPolynomial.map_completeBell`: `B_{n,k}` and `Yₙ` commute
  with changes of coefficients.
* `MvPolynomial.isHomogeneous_partialBell`, `MvPolynomial.isWeightedHomogeneous_partialBell`:
  `B_{n,k}` is homogeneous of degree `k`, and of weight `n` when `xᵢ` has weight `i`.
* `MvPolynomial.eval_partialBell_mul_pow`:
  `B_{n,k}(a b x₁, a b² x₂, …) = aᵏ bⁿ B_{n,k}(x₁, x₂, …)`.
* `MvPolynomial.partialBell_succ_succ`: `B_{n+1,k+1} = ∑ᵣ (n choose r) x_{r+1} B_{n-r,k}`.
* `MvPolynomial.eval_completeBell`: `Yₙ(c)` is the block-product sum `TauCeti.blockProductSum c n`.
* `MvPolynomial.completeBell_succ`: `Y_{n+1} = ∑ₖ (n choose k) x_{k+1} Y_{n-k}`.
* `MvPolynomial.eval_completeBell_add`: `Yₙ(x + y) = ∑ₖ (n choose k) Yₖ(x) Y_{n-k}(y)`.
* `MvPolynomial.factorial_smul_egf_partialBell`, `MvPolynomial.egf_completeBell`: over a
  `ℚ`-algebra, with `G = ∑_{m ≥ 1} xₘ tᵐ/m!`, the exponential generating functions of the Bell
  polynomials are `∑ₙ B_{n,k} tⁿ/n! = Gᵏ/k!` and `∑ₙ Yₙ tⁿ/n! = exp G`.
* `PowerSeries.factorial_mul_coeff_pow`: if `g(0) = 0`, then `n! [tⁿ] gᵏ = k! B_{n,k}(g₁, g₂, …)`.
* `PowerSeries.factorial_mul_coeff_subst`: the Faa di Bruno formula: if `g(0) = 0`, then
  `n! [tⁿ] f(g) = ∑ₖ k! [tᵏ] f · B_{n,k}(g₁, g₂, …)`.
* `PowerSeries.eval_partialBell_add_C`: the value of `B_{n,k}` at the exponential coefficients of a
  power series does not depend on the constant coefficient.

## References

* L. Comtet, *Advanced Combinatorics*, revised and enlarged edition, Reidel, 1974, §3.3, [3a'],
  p. 133, Theorem 3.3A and [3b]–[3e], p. 134, p. 135, and Theorem 3.4A, [4c], p. 137.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Definition 11.2,
  (11.2), p. 412, Theorem 11.2, (11.10)–(11.11), pp. 414–415, and Theorem 11.4, (11.18), p. 420.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, (1.7), p. 16, and (1.10)–(1.11), p. 17.

The proofs of `partialBell_succ_succ` and `completeBell_succ` are adapted
from B. Braams, `lean-COMB`, `COMB/Bell/Finpartition.lean` and `COMB/Bell/Polynomial.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset

namespace MvPolynomial

section Bell

variable (R : Type*) [CommSemiring R]

/-- The partial Bell polynomial `B_{n,k}(x₁, x₂, …)`: the sum over the partitions of `Fin n`
into `k` blocks of the product of `x_{#B}` over the blocks `B` (Pitman, (1.7), p. 16). -/
noncomputable def partialBell (n k : ℕ) : MvPolynomial ℕ R :=
  ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, X #B

/-- The defining sum of `partialBell`. -/
theorem partialBell_def (n k : ℕ) :
    partialBell R n k =
      ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, X #B :=
  (rfl)

/-- The complete Bell polynomial `Yₙ = ∑_{k ≤ n} B_{n,k}` (Comtet, [3c], p. 134). -/
noncomputable def completeBell (n : ℕ) : MvPolynomial ℕ R :=
  ∑ k ∈ range (n + 1), partialBell R n k

/-- The defining sum of `completeBell`. -/
theorem completeBell_def (n : ℕ) :
    completeBell R n = ∑ k ∈ range (n + 1), partialBell R n k :=
  (rfl)

/-- The value of `B_{n,k}` at `c` is the sum over the partitions of `Fin n` into `k` blocks of
`∏_B c #B`. -/
theorem eval_partialBell (c : ℕ → R) (n k : ℕ) :
    eval c (partialBell R n k) =
      ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  simp only [partialBell_def, map_sum, map_prod, eval_X]

/-- **Relabelling**: for every finite set `s`, the sum over the partitions of `s` into `k` blocks
of `∏ x_{#B}` is `B_{#s,k}`. -/
theorem sum_finpartition_prod_X_eq_partialBell {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P ↦ P.parts.card = k),
        ∏ B ∈ P.parts, (X B.card : MvPolynomial ℕ R) = partialBell R s.card k := by
  rw [sum_finpartition_card_parts_eq_prod_eq_sum_fin, partialBell_def]

/-- **The multinomial formula** (Comtet, Theorem 3.3A, [3d]–[3e], p. 134; Charalambides,
Definition 11.2, (11.2), p. 412): `B_{n,k}` is the sum over the partitions `p` of the number `n`
into `k` parts of `Multiset.bell p.parts` times `∏_{i ∈ p} xᵢ`. -/
theorem partialBell_eq_sum_partition (n k : ℕ) :
    partialBell R n k = ∑ p : n.Partition with p.parts.card = k,
      C (p.parts.bell : R) * (p.parts.map X).prod := by
  have h := sum_finpartition_map_card_parts_eq_sum_partition (univ : Finset (Fin n))
    fun m ↦ if m.card = k then (m.map (X : ℕ → MvPolynomial ℕ R)).prod else 0
  rw [card_univ, Fintype.card_fin] at h
  simp only [Multiset.card_map, card_val, Multiset.map_map, Function.comp_def,
    prod_map_val, smul_ite, smul_zero, nsmul_eq_mul, ← map_natCast C] at h
  rw [partialBell_def, sum_filter, sum_filter, h]

/-- **The multinomial formula for complete Bell polynomials**: `Yₙ` is the sum over all partitions
`p` of the number `n` of `Multiset.bell p.parts` times `∏_{i ∈ p} xᵢ`. -/
theorem completeBell_eq_sum_partition (n : ℕ) :
    completeBell R n = ∑ p : n.Partition, C (p.parts.bell : R) * (p.parts.map X).prod := by
  simp_rw [completeBell_def, partialBell_eq_sum_partition]
  exact sum_fiberwise_of_maps_to
    (fun p _ ↦ mem_range.2 (Nat.lt_succ_of_le p.card_parts_le)) _

/-- `B_{n+1,0} = 0`: a nonempty set has no partition into zero blocks. -/
@[simp]
theorem partialBell_succ_zero (n : ℕ) : partialBell R (n + 1) 0 = 0 := by
  rw [partialBell_def]
  refine Finset.sum_eq_zero fun P hP => ?_
  have h2 := (Finset.mem_filter.mp hP).2
  rw [Finset.card_eq_zero, Finpartition.parts_eq_empty_iff] at h2
  exact absurd h2 Finset.univ_nonempty.ne_empty

/-- `B_{n,k} = 0` for `n < k`: an `n`-element set has no partition into more than `n` blocks. -/
theorem partialBell_eq_zero_of_lt {n k : ℕ} (h : n < k) : partialBell R n k = 0 := by
  rw [partialBell_def]
  refine Finset.sum_eq_zero fun P hP => ?_
  have h1 := P.card_parts_le_card
  have h2 := (Finset.mem_filter.mp hP).2
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-- `B_{0,k+1} = 0`: the empty set has no partition into a positive number of blocks. -/
@[simp]
theorem partialBell_zero_succ (k : ℕ) : partialBell R 0 (k + 1) = 0 :=
  partialBell_eq_zero_of_lt R k.succ_pos

/-- `B_{n,1} = xₙ` for `n ≥ 1` (Comtet, p. 135). For `n = 0` instead `B_{0,1} = 0`. -/
theorem partialBell_one_right {n : ℕ} (hn : 1 ≤ n) : partialBell R n 1 = X n := by
  have hne : (univ : Finset (Fin n)) ≠ ⊥ :=
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)).ne_empty
  rw [partialBell_def, sum_eq_single (⊤ : Finpartition (univ : Finset (Fin n)))]
  · simp [Finpartition.parts_top hne]
  · intro P hP hne'
    exact absurd ((Finpartition.card_parts_eq_one_iff hne).1 (mem_filter.mp hP).2) hne'
  · simp [Finpartition.parts_top hne]

/-- `B_{n,n} = x₁ⁿ` (Comtet, p. 135): the only partition of `Fin n` into `n` blocks is the
partition into singletons. -/
theorem partialBell_self (n : ℕ) : partialBell R n n = X 1 ^ n := by
  have hbot : (⊥ : Finpartition (univ : Finset (Fin n))).parts.card = n := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  rw [partialBell_def, Finset.sum_eq_single (⊥ : Finpartition (univ : Finset (Fin n)))]
  · rw [Finset.prod_congr rfl fun B hB =>
      by rw [Finpartition.eq_bot_iff_forall_card_eq_one.1 rfl B hB], Finset.prod_const, hbot]
  · intro P hP hne
    exact absurd (Finpartition.eq_of_le_of_card_parts_le bot_le
      (by rw [hbot, (mem_filter.mp hP).2])).symm hne
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩)).elim

/-- `B_{0,0} = 1`: the empty set has exactly one partition, into zero blocks. -/
@[simp]
theorem partialBell_zero_zero : partialBell R 0 0 = 1 := by
  simpa using partialBell_self R 0

/-- `B_{n,k}` involves only `x₁, …, x_{n-k+1}`: a block of a partition of an `n`-element set into
`k` blocks has between `1` and `n - k + 1` elements. -/
theorem vars_partialBell (n k : ℕ) : (partialBell R n k).vars ⊆ Icc 1 (n + 1 - k) := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.2 fun P hP ↦ (vars_prod _).trans
    (biUnion_subset.2 fun B hB ↦ vars_X_subset.trans (singleton_subset_iff.2 ?_)))
  have hk := (mem_filter.mp hP).2
  have hpos := card_pos.mpr (P.nonempty_of_mem_parts hB)
  have hsize := single_le_sum_of_canonicallyOrdered (f := fun C ↦ #C - 1) hB
  have hcard := P.card_parts_le_card
  rw [P.sum_card_sub_one] at hsize
  rw [card_univ, Fintype.card_fin] at hsize hcard
  rw [mem_Icc]
  omega

/-- The value of `B_{n,k}` at `c` depends only on `c 1, …, c (n - k + 1)`, the values at the
variables that can occur (`MvPolynomial.vars_partialBell`). -/
theorem eval_partialBell_congr {c d : ℕ → R} (n k : ℕ) (h : ∀ m ∈ Icc 1 (n + 1 - k), c m = d m) :
    eval c (partialBell R n k) = eval d (partialBell R n k) :=
  eval₂Hom_congr' rfl (fun m hm _ ↦ h m (vars_partialBell R n k hm)) rfl

/-- The partial Bell polynomial `B_{n,k}` commutes with changes of coefficients: `map f` sends
`B_{n,k}` over `R` to `B_{n,k}` over `S`. -/
@[simp]
theorem map_partialBell {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) :
    map f (partialBell R n k) = partialBell S n k := by
  simp [partialBell_def]

/-- **Homogeneity** (Comtet, Theorem 3.3A, p. 134): `B_{n,k}` is homogeneous of degree `k`. -/
theorem isHomogeneous_partialBell (n k : ℕ) : (partialBell R n k).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun P hP => ?_
  simpa only [← Finset.prod_coe_sort P.parts, Fintype.card_coe, (Finset.mem_filter.mp hP).2] using
    isHomogeneous_prod_X (R := R) (fun B : P.parts => B.val.card)

/-- **Weight** (Comtet, Theorem 3.3A, p. 134): `B_{n,k}` is weighted homogeneous of weight `n`
when `xᵢ` has weight `i`. -/
theorem isWeightedHomogeneous_partialBell (n k : ℕ) :
    (partialBell R n k).IsWeightedHomogeneous (fun i : ℕ ↦ i) n := by
  refine IsWeightedHomogeneous.sum _ _ _ fun P _ => ?_
  have := IsWeightedHomogeneous.prod P.parts (fun B => (X B.card : MvPolynomial ℕ R))
    (fun B => B.card) (w := fun i : ℕ => i) (fun B _ => isWeightedHomogeneous_X R _ _)
  simpa [P.sum_card_parts] using this

/-- **Scaling** (Comtet, p. 135): `B_{n,k}(a b x₁, a b² x₂, …) = aᵏ bⁿ B_{n,k}(x₁, x₂, …)`. -/
theorem eval_partialBell_mul_pow (a b : R) (x : ℕ → R) (n k : ℕ) :
    eval (fun i ↦ a * b ^ i * x i) (partialBell R n k) =
      a ^ k * b ^ n * eval x (partialBell R n k) := by
  have hs : (fun i ↦ a * b ^ i * x i) = a • fun i ↦ b ^ i * x i := by
    funext i
    simp [mul_assoc]
  have hw := (isWeightedHomogeneous_partialBell R n k).aeval_pow_mul b x
  simp only [aeval_eq_eval] at hw
  rw [hs, (isHomogeneous_partialBell R n k).eval_smul, hw, mul_assoc]

/-- **The recurrence** (Charalambides, Theorem 11.2(b), (11.11), pp. 414–415):
`B_{n+1,k+1} = ∑ᵣ (n choose r) x_{r+1} B_{n-r,k}`; here `r + 1` is the size of the block containing
the last element. -/
theorem partialBell_succ_succ (n k : ℕ) :
    partialBell R (n + 1) (k + 1) =
      ∑ r ∈ range (n + 1), C (n.choose r : R) * X (r + 1) * partialBell R (n - r) k := by
  have ha : n ∉ range n := notMem_range_self
  have hrel := sum_finpartition_prod_X_eq_partialBell R (insert n (range n)) (k + 1)
  rw [card_insert_of_notMem ha, card_range] at hrel
  rw [← hrel, sum_filter]
  refine (sum_finpartition_insert_eq_sum_powerset ha
    (fun T ↦ if #T = k + 1 then ∏ B ∈ T, (X #B : MvPolynomial ℕ R) else 0)).trans ?_
  -- The partitions whose block through `n` is `insert n (range n \ u)`.
  have hu : ∀ u ∈ (range n).powerset, ∑ P : Finpartition u,
      (if #(insert (insert n (range n \ u)) P.parts) = k + 1 then
        ∏ B ∈ insert (insert n (range n \ u)) P.parts, (X #B : MvPolynomial ℕ R) else 0) =
      X (n - #u + 1) * partialBell R #u k := by
    intro u hu
    have hus : u ⊆ range n := mem_powerset.mp hu
    have hP := Finpartition.insert_sdiff_notMem_parts ha hus
    rw [← sum_finpartition_prod_X_eq_partialBell, sum_filter, mul_sum]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [card_insert_of_notMem (hP P), prod_insert (hP P),
      card_insert_of_notMem (fun h ↦ ha (mem_sdiff.mp h).1), card_sdiff_of_subset hus, card_range]
    simp only [Nat.add_right_cancel_iff, mul_ite, mul_zero]
  rw [sum_congr rfl hu, sum_powerset_apply_card
    (fun m ↦ (X (n - m + 1) : MvPolynomial ℕ R) * partialBell R m k), card_range,
    ← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hrn, Nat.choose_symm hrn]
  simp only [nsmul_eq_mul, map_natCast, mul_assoc]

/-- The complete Bell polynomial evaluated at `c` is the block-product sum of `c`, the sum over
all partitions of `Fin n` of `∏_B c #B`. -/
theorem eval_completeBell (c : ℕ → R) (n : ℕ) :
    eval c (completeBell R n) = TauCeti.blockProductSum c n := by
  rw [TauCeti.blockProductSum_def, sum_finpartition_eq_sum_range_card_parts, card_univ,
    Fintype.card_fin]
  simp only [completeBell_def, map_sum, eval_partialBell]

/-- `Y₀ = 1`. -/
@[simp]
theorem completeBell_zero : completeBell R 0 = 1 := by
  simp [completeBell_def]

/-- The complete Bell polynomial `Yₙ` commutes with changes of coefficients: `map f` sends `Yₙ`
over `R` to `Yₙ` over `S`. -/
@[simp]
theorem map_completeBell {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) :
    map f (completeBell R n) = completeBell S n := by
  simp [completeBell_def]

/-- **The recurrence of the complete Bell polynomials** (Charalambides, Theorem 11.2(a), (11.10),
pp. 414–415): `Y_{n+1} = ∑ₖ (n choose k) x_{k+1} Y_{n-k}`. -/
theorem completeBell_succ (n : ℕ) :
    completeBell R (n + 1) =
      ∑ r ∈ range (n + 1), C (n.choose r : R) * X (r + 1) * completeBell R (n - r) := by
  rw [completeBell_def, sum_range_succ', partialBell_succ_zero, add_zero]
  simp_rw [partialBell_succ_succ, completeBell_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  refine (sum_subset (range_subset_range.mpr (by omega)) fun j _ hj ↦ ?_).symm
  simp only [mem_range, not_lt] at hj
  rw [partialBell_eq_zero_of_lt R (by omega), mul_zero]

/-- **The binomial convolution**: `Yₙ(x + y) = ∑ₖ (n choose k) Yₖ(x) Y_{n-k}(y)`. -/
theorem eval_completeBell_add (x y : ℕ → R) (n : ℕ) :
    eval (x + y) (completeBell R n) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * eval x (completeBell R k) *
        eval y (completeBell R (n - k)) := by
  -- The recurrence of `completeBell_succ`, evaluated, as a Hurwitz convolution.
  have hY (w : ℕ → R) (m : ℕ) : eval w (completeBell R (m + 1)) =
      TauCeti.hurwitzMul (fun j ↦ w (j + 1)) (fun j ↦ eval w (completeBell R j)) m := by
    simp only [completeBell_succ, TauCeti.hurwitzMul_eq_sum_cast, map_sum, map_mul, eval_X,
      map_natCast]
  set a : ℕ → R := fun m ↦ eval x (completeBell R m)
  set b : ℕ → R := fun m ↦ eval y (completeBell R m)
  -- The Hurwitz product `a * b` satisfies the recurrence of `completeBell_succ` for `x + y`,
  -- since the shift is a derivation for the Hurwitz product.
  have hc (m : ℕ) : TauCeti.hurwitzMul a b (m + 1) =
      TauCeti.hurwitzMul (fun j ↦ (x + y) (j + 1)) (TauCeti.hurwitzMul a b) m := by
    have ha : (fun j ↦ a (j + 1)) = TauCeti.hurwitzMul (fun j ↦ x (j + 1)) a :=
      funext (hY x)
    have hb : (fun j ↦ b (j + 1)) = TauCeti.hurwitzMul (fun j ↦ y (j + 1)) b :=
      funext (hY y)
    have hxy : (fun j ↦ (x + y) (j + 1)) = (fun j ↦ x (j + 1)) + fun j ↦ y (j + 1) := rfl
    rw [TauCeti.hurwitzMul_succ, ha, hb, hxy, TauCeti.hurwitzMul_add_left, Pi.add_apply,
      TauCeti.hurwitzMul_assoc, ← TauCeti.hurwitzMul_assoc a,
      TauCeti.hurwitzMul_comm a (fun j ↦ y (j + 1)), TauCeti.hurwitzMul_assoc]
  rw [← TauCeti.hurwitzMul_eq_sum_cast a b]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [a, b]
    · rw [hY, hc, TauCeti.hurwitzMul_def, TauCeti.hurwitzMul_def]
      exact sum_congr rfl fun j _ ↦ by rw [ih (n - j) (by omega)]

end Bell

section ExponentialGeneratingFunction

open TauCeti
open scoped Nat

/-- `B_{n,k}` is its own value at the sequence `0, X 1, X 2, …`, since blocks are nonempty. -/
private theorem eval_ite_X_partialBell (R : Type*) [CommSemiring R] (n k : ℕ) :
    eval (fun m ↦ if m = 0 then 0 else X m) (partialBell (MvPolynomial ℕ R) n k) =
      partialBell R n k := by
  rw [eval_partialBell, partialBell_def]
  exact sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦
    ite_eq_right (P.nonempty_of_mem_parts hB).card_ne_zero

/-- **The columns of the partial Bell polynomials, evaluated.** If `c 0 = 0`, the exponential
generating function of the values `B_{n,k}(c₁, c₂, …)` is `(∑ₘ cₘ tᵐ/m!)ᵏ/k!`. -/
theorem factorial_smul_egf_eval_partialBell {R : Type*} [CommSemiring R] [Algebra ℚ R]
    (c : ℕ → R) (hc : c 0 = 0) (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ eval c (partialBell R n k)) = egf c ^ k := by
  rw [← PowerSeries.egf_factorial_mul_coeff (egf c ^ k), ← egf_smul, egf_inj]
  ext n
  rw [factorial_mul_coeff_egf_pow c hc, ← eval_partialBell, Pi.smul_apply, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul]

/-- **The columns of the partial Bell polynomials** (Comtet, [3a'], p. 133): over a `ℚ`-algebra,
`∑ₙ B_{n,k} tⁿ/n! = (∑_{m ≥ 1} xₘ tᵐ/m!)ᵏ/k!`. -/
theorem factorial_smul_egf_partialBell (R : Type*) [CommSemiring R] [Algebra ℚ R] (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ partialBell R n k) =
      egf (fun m ↦ if m = 0 then 0 else (X m : MvPolynomial ℕ R)) ^ k := by
  rw [← factorial_smul_egf_eval_partialBell _ (by simp)]
  simp only [eval_ite_X_partialBell]

/-- **The exponential generating function of the complete Bell polynomials** (Comtet, [3b],
p. 134): over a `ℚ`-algebra, `∑ₙ Yₙ tⁿ/n! = exp (∑_{m ≥ 1} xₘ tᵐ/m!)`. The evaluated form is
`TauCeti.egf_blockProductSum`, by `MvPolynomial.eval_completeBell`. -/
theorem egf_completeBell (R : Type*) [CommRing R] [Algebra ℚ R] :
    egf (completeBell R) = (PowerSeries.exp (MvPolynomial ℕ R)).subst
      (egf fun m ↦ if m = 0 then 0 else (X m : MvPolynomial ℕ R)) := by
  rw [← egf_blockProductSum _ (by simp), egf_inj]
  ext n : 1
  simp only [← eval_completeBell, completeBell_def, map_sum, eval_ite_X_partialBell]

end ExponentialGeneratingFunction

end MvPolynomial

namespace PowerSeries

/-- **Powers** (Comtet, [3a'], p. 133; Pitman, (1.10), p. 17), over every commutative semiring:
if `g(0) = 0`, then `n! [tⁿ] gᵏ = k! B_{n,k}(g₁, g₂, …)` with `gₘ = m! [tᵐ] g`. -/
theorem factorial_mul_coeff_pow {R : Type*} [CommSemiring R] {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (n k : ℕ) :
    (n.factorial : R) * coeff n (g ^ k) =
      (k.factorial : R) *
        MvPolynomial.eval (fun m ↦ (m.factorial : R) * coeff m g)
          (MvPolynomial.partialBell R n k) := by
  rw [MvPolynomial.eval_partialBell]
  exact factorial_mul_coeff_pow_eq_sum_finpartition hg n k

/-- **The Faa di Bruno formula** (Comtet, Theorem 3.4A, [4c], p. 137; Charalambides,
Theorem 11.4, (11.18), p. 420), over every commutative ring: with `fₖ = k! [tᵏ] f` and
`gₘ = m! [tᵐ] g`, if `g(0) = 0`, then `hₙ = ∑ₖ fₖ B_{n,k}(g₁, g₂, …)` for `h = f(g)`. -/
theorem factorial_mul_coeff_subst {R : Type*} [CommRing R] (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (n : ℕ) :
    (n.factorial : R) * coeff n (f.subst g) =
      ∑ k ∈ range (n + 1), (k.factorial : R) * coeff k f *
        MvPolynomial.eval (fun m ↦ (m.factorial : R) * coeff m g)
          (MvPolynomial.partialBell R n k) := by
  simp only [MvPolynomial.eval_partialBell]
  exact factorial_mul_coeff_subst_eq_sum_finpartition f hg n

/-- The value of `B_{n,k}` at the exponential coefficients `m! [tᵐ] u` of a power series `u` does
not depend on the constant coefficient of `u`. -/
theorem eval_partialBell_add_C {R : Type*} [CommSemiring R] (u : R⟦X⟧) (c : R) (n k : ℕ) :
    MvPolynomial.eval (fun m ↦ (m.factorial : R) * coeff m (u + C c))
        (MvPolynomial.partialBell R n k) =
      MvPolynomial.eval (fun m ↦ (m.factorial : R) * coeff m u)
        (MvPolynomial.partialBell R n k) :=
  MvPolynomial.eval_partialBell_congr R n k fun m hm ↦ by
    rw [map_add, coeff_C_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hm).1), add_zero]

end PowerSeries
