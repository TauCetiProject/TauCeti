/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.Insert
import TauCeti.RingTheory.PowerSeries.Substitution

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
* `MvPolynomial.partialBell_zero_zero`, `MvPolynomial.partialBell_succ_zero`,
  `MvPolynomial.partialBell_zero_succ`, `MvPolynomial.partialBell_eq_zero_of_lt`,
  `MvPolynomial.partialBell_one_right`, `MvPolynomial.partialBell_self`: the boundary values,
  `B_{n,1} = xₙ` for `n ≥ 1` and `B_{n,n} = x₁ⁿ`.
* `MvPolynomial.vars_partialBell`: `B_{n,k}` involves only `x₁, …, x_{n-k+1}`.
* `MvPolynomial.map_partialBell`: `B_{n,k}` commutes with changes of coefficients.
* `MvPolynomial.isHomogeneous_partialBell`, `MvPolynomial.isWeightedHomogeneous_partialBell`:
  `B_{n,k}` is homogeneous of degree `k`, and of weight `n` when `xᵢ` has weight `i`.
* `MvPolynomial.eval_partialBell_mul_pow`:
  `B_{n,k}(a b x₁, a b² x₂, …) = aᵏ bⁿ B_{n,k}(x₁, x₂, …)`.
* `MvPolynomial.partialBell_succ_succ`: `B_{n+1,k+1} = ∑ᵣ (n choose r) x_{r+1} B_{n-r,k}`.
* `MvPolynomial.eval_completeBell`: `Yₙ(c)` is the block-product sum `TauCeti.blockProductSum c n`.
* `MvPolynomial.completeBell_succ`: `Y_{n+1} = ∑ₖ (n choose k) x_{k+1} Y_{n-k}`.
* `MvPolynomial.eval_completeBell_add`: `Yₙ(x + y) = ∑ₖ (n choose k) Yₖ(x) Y_{n-k}(y)`.
* `PowerSeries.factorial_mul_coeff_pow`: if `g(0) = 0`, then `n! [tⁿ] gᵏ = k! B_{n,k}(g₁, g₂, …)`.
* `PowerSeries.factorial_mul_coeff_subst`: the Faa di Bruno formula: if `g(0) = 0`, then
  `n! [tⁿ] f(g) = ∑ₖ k! [tᵏ] f · B_{n,k}(g₁, g₂, …)`.

## References

* L. Comtet, *Advanced Combinatorics*, revised and enlarged edition, Reidel, 1974, §3.3, [3a'],
  p. 133, Theorem 3.3A and [3c], p. 134, p. 135, and Theorem 3.4A, [4c], p. 137.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 11.2,
  (11.10)–(11.11), pp. 414–415, and Theorem 11.4, (11.18), p. 420.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, (1.7), p. 16, and (1.10)–(1.11), p. 17.

The recurrence by the block of the last element and the proofs of the boundary values are adapted
from B. Braams, `lean-COMB`, `COMB/Bell/Polynomial.lean` and `COMB/Bell/FaaDiBruno.lean`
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
  -- Transport along an enumeration `f : Fin #s → α` of `s`.
  obtain ⟨n, f, hf, rfl⟩ : ∃ (n : ℕ) (f : Fin n → α), Function.Injective f ∧ univ.image f = s :=
    ⟨#s, Subtype.val ∘ s.equivFin.symm, Subtype.val_injective.comp s.equivFin.symm.injective, by
      rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val]⟩
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin, partialBell_def, sum_filter,
    sum_filter]
  refine Fintype.sum_bijective _ (Finpartition.comap_bijective_of_injOn hf.injOn) _ _ fun P ↦ ?_
  rw [Finpartition.card_parts_comap, Finpartition.prod_parts_comap]
  refine if_congr Iff.rfl (prod_congr rfl fun C hC ↦ ?_) rfl
  rw [← card_image_of_injective _ hf, Finpartition.image_filter_mem_of_mem_parts hC]

/-- `B_{0,0} = 1`: the empty set has exactly one partition, into zero blocks. -/
@[simp]
theorem partialBell_zero_zero : partialBell R 0 0 = 1 := by
  have h : ∀ P : Finpartition (univ : Finset (Fin 0)), P.parts = ∅ := fun P =>
    Finpartition.parts_eq_empty_iff.mpr (by simp)
  rw [partialBell_def, Finset.sum_eq_single (⊥ : Finpartition (univ : Finset (Fin 0)))]
  · simp [h]
  · exact fun P _ hP => absurd (Finpartition.ext (by rw [h, h])) hP
  · simp [h]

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
  simp at h1
  omega

/-- `B_{0,k+1} = 0`: the empty set has no partition into a positive number of blocks. -/
@[simp]
theorem partialBell_zero_succ (k : ℕ) : partialBell R 0 (k + 1) = 0 :=
  partialBell_eq_zero_of_lt R k.succ_pos

/-- `B_{n,1} = xₙ` for `n ≥ 1` (Comtet, p. 135). For `n = 0` instead `B_{0,1} = 0`. -/
theorem partialBell_one_right {n : ℕ} (hn : 1 ≤ n) : partialBell R n 1 = X n := by
  have hne : (univ : Finset (Fin n)) ≠ ⊥ :=
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)).ne_empty
  have key : ∀ P : Finpartition (univ : Finset (Fin n)), P.parts.card = 1 → P.parts = {univ} := by
    intro P hP
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hP
    have := P.sup_parts
    rw [ha, Finset.sup_singleton, id] at this
    rw [ha, this]
  rw [partialBell_def, Finset.sum_eq_single (Finpartition.indiscrete hne)]
  · simp [Finpartition.indiscrete]
  · intro P hP hne'
    exact absurd (Finpartition.ext (key P (Finset.mem_filter.mp hP).2)) hne'
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finpartition.indiscrete]⟩) h

/-- `B_{n,n} = x₁ⁿ` (Comtet, p. 135): the only partition of `Fin n` into `n` blocks is the
partition into singletons. -/
theorem partialBell_self (n : ℕ) : partialBell R n n = X 1 ^ n := by
  have key : ∀ P : Finpartition (univ : Finset (Fin n)), P.parts.card = n →
      ∀ B ∈ P.parts, B.card = 1 := by
    intro P hP
    have hpos : ∀ B ∈ P.parts, 1 ≤ B.card := fun B hB =>
      Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    have h1 : ∑ B ∈ P.parts, 1 = ∑ B ∈ P.parts, B.card := by
      rw [P.sum_card_parts]
      simp [hP]
    exact fun B hB => ((Finset.sum_eq_sum_iff_of_le hpos).mp h1 B hB).symm
  have hbot : (⊥ : Finpartition (univ : Finset (Fin n))).parts.card = n := by
    simp
  rw [partialBell_def, Finset.sum_eq_single (⊥ : Finpartition (univ : Finset (Fin n)))]
  · rw [Finset.prod_congr rfl fun B hB => by rw [key ⊥ hbot B hB], Finset.prod_const, hbot]
  · intro P hP hne
    refine absurd (le_antisymm ?_ bot_le) hne
    intro B hB
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (key P (Finset.mem_filter.mp hP).2 B hB)
    exact ⟨{a}, Finpartition.mem_bot_iff.mpr ⟨a, mem_univ a, rfl⟩, le_rfl⟩
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩)).elim

/-- `B_{n,k}` involves only `x₁, …, x_{n-k+1}`: a block of a partition of an `n`-element set into
`k` blocks has between `1` and `n - k + 1` elements. -/
theorem vars_partialBell (n k : ℕ) : (partialBell R n k).vars ⊆ Icc 1 (n + 1 - k) := by
  refine (vars_sum_subset _ _).trans (biUnion_subset.2 fun P hP ↦ (vars_prod _).trans
    (biUnion_subset.2 fun B hB ↦ vars_X_subset.trans (singleton_subset_iff.2 ?_)))
  have hk := (mem_filter.mp hP).2
  have hpos : ∀ C ∈ P.parts, 1 ≤ #C := fun C hC ↦ card_pos.mpr (P.nonempty_of_mem_parts hC)
  have hsum := P.sum_card_parts
  rw [← add_sum_erase _ _ hB, card_univ, Fintype.card_fin] at hsum
  have hrest := card_nsmul_le_sum (P.parts.erase B) (fun C ↦ #C) 1 fun C hC ↦
    hpos C (mem_of_mem_erase hC)
  rw [smul_eq_mul, mul_one, card_erase_of_mem hB, hk] at hrest
  have := hpos B hB
  rw [mem_Icc]
  omega

/-- The Bell polynomials commute with changes of coefficients. -/
@[simp]
theorem map_partialBell {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) :
    map f (partialBell R n k) = partialBell S n k := by
  simp [partialBell_def]

/-- **Homogeneity** (Comtet, Theorem 3.3A, p. 134): `B_{n,k}` is homogeneous of degree `k`. -/
theorem isHomogeneous_partialBell (n k : ℕ) : (partialBell R n k).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun P hP => ?_
  have := IsHomogeneous.prod P.parts (fun B => (X B.card : MvPolynomial ℕ R)) (fun _ => 1)
    (fun B _ => isHomogeneous_X R _)
  simpa [(Finset.mem_filter.mp hP).2] using this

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
  simp only [eval_partialBell, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, P.sum_card_parts, (Finset.mem_filter.mp hP).2]
  simp

/-- **The recurrence** (Charalambides, Theorem 11.2(b), (11.11), pp. 414–415), by removing the
block of the last element: `B_{n+1,k+1} = ∑ᵣ (n choose r) x_{r+1} B_{n-r,k}`. -/
theorem partialBell_succ_succ (n k : ℕ) :
    partialBell R (n + 1) (k + 1) =
      ∑ r ∈ range (n + 1), C (n.choose r : R) * X (r + 1) * partialBell R (n - r) k := by
  have ha : n ∉ range n := notMem_range_self
  have hrel := sum_finpartition_prod_X_eq_partialBell R (insert n (range n)) (k + 1)
  rw [card_insert_of_notMem ha, card_range] at hrel
  rw [← hrel, sum_filter]
  refine (Finpartition.sum_insert_eq_sum_powerset ha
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
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hrn, Nat.choose_symm hrn, nsmul_eq_mul,
    ← map_natCast (C (σ := ℕ)), mul_assoc]

/-- The complete Bell polynomial evaluated at `c` is the block-product sum of `c`, the sum over
all partitions of `Fin n` of `∏_B c #B`. -/
theorem eval_completeBell (c : ℕ → R) (n : ℕ) :
    eval c (completeBell R n) = TauCeti.blockProductSum c n := by
  simp only [completeBell_def, map_sum, eval_partialBell, TauCeti.blockProductSum_def]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun P : Finpartition (univ : Finset (Fin n)) => P.parts.card) (t := range (n + 1))]
  intro P _
  simpa [Nat.lt_succ_iff] using P.card_parts_le_card

/-- `Y₀ = 1`. -/
@[simp]
theorem completeBell_zero : completeBell R 0 = 1 := by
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
  induction k generalizing n with
  | zero =>
    rcases n with _ | n
    · simp
    · simp [coeff_one]
  | succ k ih =>
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff, hg]
    -- Differentiate `g ^ (k + 1)` and expand the product `g ^ k * g'` by `factorial_mul_coeff_mul`.
    have hd : (fun m ↦ (m.factorial : R) * coeff m (d⁄dX g)) =
        fun m ↦ ((m + 1).factorial : R) * coeff (m + 1) g := by
      ext m
      rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    have hpow : ((n + 1).factorial : R) * coeff (n + 1) (g ^ (k + 1)) =
        (k + 1 : R) * ((n.factorial : R) * coeff n (g ^ k * d⁄dX g)) := by
      have h := coeff_derivative (g ^ (k + 1)) n
      rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, ← map_natCast (C (R := R)),
        coeff_C_mul] at h
      calc ((n + 1).factorial : R) * coeff (n + 1) (g ^ (k + 1))
          = (n.factorial : R) * (coeff (n + 1) (g ^ (k + 1)) * (n + 1)) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
        _ = _ := by
            rw [← h]
            push_cast
            ring
    rw [hpow, factorial_mul_coeff_mul, hd, TauCeti.hurwitzMul_comm,
      TauCeti.hurwitzMul_eq_sum_cast, MvPolynomial.partialBell_succ_succ, map_sum, mul_sum,
      mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [ih, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_succ]
    ring

/-- **The Faa di Bruno formula** (Comtet, Theorem 3.4A, [4c], p. 137; Charalambides,
Theorem 11.4, (11.18), p. 420), over every commutative ring: with `fₖ = k! [tᵏ] f` and
`gₘ = m! [tᵐ] g`, if `g(0) = 0`, then `hₙ = ∑ₖ fₖ B_{n,k}(g₁, g₂, …)` for `h = f(g)`. -/
theorem factorial_mul_coeff_subst {R : Type*} [CommRing R] (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (n : ℕ) :
    (n.factorial : R) * coeff n (f.subst g) =
      ∑ k ∈ range (n + 1), (k.factorial : R) * coeff k f *
        MvPolynomial.eval (fun m ↦ (m.factorial : R) * coeff m g)
          (MvPolynomial.partialBell R n k) := by
  rw [coeff_subst_eq_sum_range f hg, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_left_comm, factorial_mul_coeff_pow hg, mul_left_comm, mul_assoc]

end PowerSeries
