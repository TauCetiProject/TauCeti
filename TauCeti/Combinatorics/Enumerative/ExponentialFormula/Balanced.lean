/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import Mathlib.Data.Finset.Sum
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.Surjection
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The exponential formula for balanced partitions

Let the points of a finite set `α` be coloured by `p : α → κ`, with `r` colours and exactly `n`
points of each colour. A set partition of `α` is *balanced* when each of its blocks has as many
points of one colour as of any other. For `α = Fin r × Fin n`, coloured by the first coordinate,
the balanced partitions are Stanley's `r`-partitions. For `α = Fin n ⊕ Fin n` they are the
partitions of the rows and columns of an `n × n` matrix in which every block has as many rows as
columns.

This file proves the compositional and the exponential formula for balanced partitions. The size of
a block `B` is measured by its number of points of one fixed colour `j₀`, and the factorials `n!` of
the exponential formula become `n!^r`. If `c 0 = 0` and `h(n)` is the sum over the balanced
partitions `P` of `f #P.parts * ∏ B ∈ P.parts, c #{a ∈ B | p a = j₀}`, then
`∑ h(n) Xⁿ / n!^r` is the composite of `∑ f(k) Xᵏ / k!` with `∑ c(m) Xᵐ / m!^r`.

As for the partitions of an uncoloured set, the proof goes through ordered partitions. A map
`f : α → ι` is balanced when every fibre has equally many points of each colour. The balanced maps
whose fibres have the sizes `d : ι → ℕ` in each colour are counted by the `r`th power of the
multinomial coefficient of `d`, which is also the factor with which `∏ᵢ cᵢ(dᵢ)` enters the
coefficient of a product of the series `∑ cᵢ(m) Xᵐ / m!^r`.

## Main declarations

* `TauCeti.powFactorialEGF`: the series `∑ aₙ Xⁿ / n!^r`.
* `TauCeti.factorial_pow_mul_coeff_prod_powFactorialEGF`: the coefficients of a finite product of
  these series.
* `TauCeti.sum_balanced_prod_eq_factorial_pow_mul_coeff_prod`: the sum over the balanced maps
  `f : α → ι` of the products of the weights of their fibres.
* `TauCeti.factorial_pow_mul_coeff_powFactorialEGF_pow`: the balanced partitions into `k` blocks.
* `TauCeti.sum_balanced_finpartition_mul_prod_eq_factorial_pow_mul_coeff_subst`: the compositional
  formula for the balanced partitions of a coloured set.
* `TauCeti.powFactorialEGF_sum_balanced_finpartition_eq_subst`,
  `TauCeti.powFactorialEGF_sum_balanced_finpartition_eq_exp`: the compositional and the exponential
  formula for `r`-partitions.
* `TauCeti.powFactorialEGF_card_balanced_finpartition`: the number of `r`-partitions.
* `TauCeti.sum_finpartition_toLeft_toRight_mul_prod_eq_factorial_sq_mul_coeff_subst`,
  `TauCeti.powFactorialEGF_two_sum_finpartition_toLeft_toRight_eq_exp`: the case of two colours, for
  the partitions of a disjoint union.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5: Example 5.5.2(d),
  Theorem 5.5.4 and Corollary 5.5.5, in the case of the `r`-partitions.
* The statements of the compositional and the exponential formula are adapted from
  `IsExponentialStructure.denomEGF_eq_subst` and `IsExponentialStructure.denomEGF_eq_exp_subst` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`, specialized with
  `denomSeq_rPartition` in `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`, of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). The series `∑ aₙ Xⁿ / n!^r` generalizes
  `sqFactorialSeries` in `EnumerativeCombinatorics/Definitions.lean` there. The proofs are
  different: there the elements of an exponential structure are counted by type.
-/

public section

namespace TauCeti

open Finset PowerSeries
open scoped Nat

variable {R : Type*}

section Series

variable [Semiring R] [Algebra ℚ R]

/-- The generating function `∑ aₙ Xⁿ / n!^r` of a sequence `a` with values in a `ℚ`-algebra. It is
the exponential generating function for `r = 1`. -/
noncomputable def powFactorialEGF (r : ℕ) (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / (n ! : ℚ) ^ r) * a n

@[simp]
theorem coeff_powFactorialEGF (r : ℕ) (a : ℕ → R) (n : ℕ) :
    coeff n (powFactorialEGF r a) = algebraMap ℚ R (1 / (n ! : ℚ) ^ r) * a n := by
  simp [powFactorialEGF]

@[simp]
theorem constantCoeff_powFactorialEGF (r : ℕ) (a : ℕ → R) :
    constantCoeff (powFactorialEGF r a) = a 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The sequence is recovered from its generating function: `n!^r [Xⁿ] ∑ aₘ Xᵐ / m!^r = aₙ`. -/
theorem factorial_pow_mul_coeff_powFactorialEGF (r : ℕ) (a : ℕ → R) (n : ℕ) :
    (n ! : R) ^ r * coeff n (powFactorialEGF r a) = a n := by
  rw [coeff_powFactorialEGF, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_pow, ← map_mul,
    mul_one_div_cancel (by positivity), map_one, one_mul]

/-- Every power series `f` over a `ℚ`-algebra is the series `∑ aₙ Xⁿ / n!^r` of the sequence
`aₙ = n!^r [Xⁿ] f`. -/
theorem _root_.PowerSeries.powFactorialEGF_factorial_pow_mul_coeff (f : R⟦X⟧) (r : ℕ) :
    powFactorialEGF r (fun n => (n ! : R) ^ r * coeff n f) = f := by
  ext n
  rw [coeff_powFactorialEGF, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_pow, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul]

/-- A sequence is determined by its generating function `∑ aₙ Xⁿ / n!^r`. -/
theorem powFactorialEGF_injective (r : ℕ) :
    Function.Injective (powFactorialEGF r : (ℕ → R) → R⟦X⟧) := fun a b h =>
  funext fun n => by
    rw [← factorial_pow_mul_coeff_powFactorialEGF r a n, h,
      factorial_pow_mul_coeff_powFactorialEGF]

@[simp]
theorem powFactorialEGF_inj {r : ℕ} {a b : ℕ → R} :
    powFactorialEGF r a = powFactorialEGF r b ↔ a = b :=
  (powFactorialEGF_injective r).eq_iff

/-- For `r = 0` the series is the ordinary generating function. -/
@[simp]
theorem powFactorialEGF_zero_left (a : ℕ → R) : powFactorialEGF 0 a = PowerSeries.mk a := by
  ext n
  simp

/-- For `r = 1` the series is the exponential generating function. -/
@[simp]
theorem powFactorialEGF_one_left (a : ℕ → R) : powFactorialEGF 1 a = egf a := by
  ext n
  simp

@[simp]
theorem powFactorialEGF_zero_right (r : ℕ) : powFactorialEGF r (0 : ℕ → R) = 0 := by
  ext n
  simp

@[simp]
theorem powFactorialEGF_add (r : ℕ) (a b : ℕ → R) :
    powFactorialEGF r (a + b) = powFactorialEGF r a + powFactorialEGF r b := by
  ext n
  simp [mul_add]

@[simp]
theorem powFactorialEGF_smul {S : Type*} [Semiring S] [Module S R] [SMulCommClass S R R] (r : ℕ)
    (s : S) (a : ℕ → R) : powFactorialEGF r (s • a) = s • powFactorialEGF r a := by
  ext n
  simp [mul_smul_comm]

/-- A ring homomorphism between `ℚ`-algebras maps the series of a sequence to that of the image
sequence. -/
@[simp]
theorem _root_.RingHom.map_powFactorialEGF {S : Type*} [Semiring S] [Algebra ℚ S] (f : R →+* S)
    (r : ℕ) (a : ℕ → R) : map f (powFactorialEGF r a) = powFactorialEGF r fun n => f (a n) := by
  ext n
  rw [coeff_map, coeff_powFactorialEGF, coeff_powFactorialEGF, map_mul, RingHom.map_rat_algebraMap]

end Series

section Partition

variable [CommSemiring R] [Algebra ℚ R]

/-- The coefficients of a finite product of series `∑ cᵢ(m) Xᵐ / m!^r`: `n!^r` times the coefficient
of `Xⁿ` is the sum, over the functions `d : ι → ℕ` with sum `n`, of the `r`th power of the
multinomial coefficient of `d` times `∏ᵢ cᵢ(dᵢ)`. -/
theorem factorial_pow_mul_coeff_prod_powFactorialEGF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (c : ι → ℕ → R) (n : ℕ) :
    (n ! : R) ^ r * coeff n (∏ i, powFactorialEGF r (c i)) =
      ∑ d ∈ piAntidiag univ n, (Nat.multinomial univ d : R) ^ r * ∏ i, c i (d i) := by
  rw [coeff_prod, mul_sum]
  refine sum_bij' (fun l _ => l) (fun d _ => Finsupp.equivFunOnFinite.symm d)
    (fun l hl => by simpa using hl) (fun d hd => by simpa using hd) (fun l _ => by ext; simp)
    (fun d _ => by simp) fun l hl => ?_
  have hl : ∑ i, l i = n := (mem_finsuppAntidiag.1 hl).1
  simp only [coeff_powFactorialEGF, prod_mul_distrib, ← map_prod, ← mul_assoc]
  congr 1
  -- What is left is the formula for the multinomial coefficient, in `ℚ`.
  rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_pow, ← map_pow,
    ← map_mul, ← hl, ← Nat.multinomial_spec]
  congr 1
  push_cast
  rw [prod_div_distrib, prod_pow, prod_const_one, mul_pow]
  have : ∏ i, ((l i)! : ℚ) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  field_simp

variable {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- **Balanced maps.** Let `p : α → κ` colour `α` with `n` points of each colour, and let `j₀` be a
colour. The sum over the maps `f : α → ι` whose fibres have equally many points of each colour of
the products `∏ᵢ cᵢ(dᵢ)`, where `dᵢ` is the number of points of colour `j₀` in the fibre over `i`,
is `n!^#κ` times the coefficient of `Xⁿ` in the product of the series `∑ cᵢ(m) Xᵐ / m!^#κ`. -/
theorem sum_balanced_prod_eq_factorial_pow_mul_coeff_prod (p : α → κ) {n : ℕ}
    (hp : ∀ j, #{a | p a = j} = n) (j₀ : κ) (c : ι → ℕ → R) :
    ∑ f : α → ι with ∀ i j j', #{a | f a = i ∧ p a = j} = #{a | f a = i ∧ p a = j'},
        ∏ i, c i #{a | f a = i ∧ p a = j₀} =
      (n ! : R) ^ Fintype.card κ * coeff n (∏ i, powFactorialEGF (Fintype.card κ) (c i)) := by
  rw [factorial_pow_mul_coeff_prod_powFactorialEGF,
    ← sum_fiberwise_of_maps_to (t := piAntidiag univ n)
      (g := fun f i => #{a | f a = i ∧ p a = j₀}) fun f _ => ?_]
  · -- The balanced maps with fibre sizes `d` in the colour `j₀` have them in every colour.
    refine sum_congr rfl fun d hd => ?_
    have hset (f : α → ι) :
        ((∀ i j j', #{a | f a = i ∧ p a = j} = #{a | f a = i ∧ p a = j'}) ∧
          (fun i => #{a | f a = i ∧ p a = j₀}) = d) ↔
          ∀ j i, #{a | p a = j ∧ f a = i} = d i := by
      simp only [funext_iff, and_comm (b := f _ = _)]
      exact ⟨fun h j i => (h.1 i j j₀).trans (h.2 i),
        fun h => ⟨fun i j j' => (h j i).trans (h j' i).symm, fun i => h j₀ i⟩⟩
    rw [sum_congr rfl (g := fun _ => ∏ i, c i (d i)) fun f hf => prod_congr rfl fun i _ => by
        rw [← (mem_filter.1 hf).2], filter_filter, filter_congr fun f _ => hset f, sum_const,
      card_filter_forall_card_filter_and_eq_prod_multinomial p fun j => by
        rw [hp, (mem_piAntidiag.1 hd).1],
      prod_const, card_univ, nsmul_eq_mul, Nat.cast_pow]
  · rw [mem_piAntidiag]
    refine ⟨?_, fun _ _ => mem_univ _⟩
    rw [← hp j₀, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
    simp only [filter_filter, and_comm]

/-- **The exponential formula for balanced partitions with `k` blocks.** Let `p : α → κ` colour `α`
with `n` points of each colour, let `j₀` be a colour and let `c 0 = 0`. Then `n!^#κ` times the
coefficient of `Xⁿ` in the `k`th power of `∑ c(m) Xᵐ / m!^#κ` is `k!` times the sum, over the
partitions `P` of `α` into `k` blocks that each have equally many points of every colour, of the
products over the blocks `B` of `c` at the number of points of colour `j₀` in `B`. -/
theorem factorial_pow_mul_coeff_powFactorialEGF_pow (p : α → κ) {n : ℕ}
    (hp : ∀ j, #{a | p a = j} = n) (j₀ : κ) (c : ℕ → R) (hc : c 0 = 0) (k : ℕ) :
    (n ! : R) ^ Fintype.card κ * coeff n (powFactorialEGF (Fintype.card κ) c ^ k) =
      k ! * ∑ P : Finpartition (univ : Finset α) with
        #P.parts = k ∧ ∀ B ∈ P.parts, ∀ j j', #{a ∈ B | p a = j} = #{a ∈ B | p a = j'},
          ∏ B ∈ P.parts, c #{a ∈ B | p a = j₀} := by
  -- The weight of a block, with the value `0` when it is not balanced.
  let w (B : Finset α) : R := if ∀ j j', #{a ∈ B | p a = j} = #{a ∈ B | p a = j'} then
    c #{a ∈ B | p a = j₀} else 0
  have h := Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber (ι := Fin k) w
    (by simp [w, hc])
  have h' := sum_balanced_prod_eq_factorial_pow_mul_coeff_prod p hp j₀ fun _ : Fin k => c
  rw [Fintype.card_fin] at h
  rw [prod_const, card_univ, Fintype.card_fin] at h'
  calc (n ! : R) ^ Fintype.card κ * coeff n (powFactorialEGF (Fintype.card κ) c ^ k)
      = ∑ f : α → Fin k, ∏ i, w {a | f a = i} := by
        rw [← h', sum_filter]
        refine sum_congr rfl fun f _ => ?_
        simp only [w, prod_ite_zero, filter_filter, mem_univ, forall_const]
        split_ifs <;> rfl
    _ = k ! * ∑ P : Finpartition (univ : Finset α) with #P.parts = k, ∏ B ∈ P.parts, w B :=
        h.symm
    _ = _ := by
        rw [← filter_filter, sum_filter (∀ B ∈ Finpartition.parts ·, _)]
        refine congrArg _ (sum_congr rfl fun P _ => ?_)
        simp only [w, prod_ite_zero]
        split_ifs <;> rfl

end Partition

section Subst

variable [CommRing R] [Algebra ℚ R]

section Coloured

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- **The compositional formula for balanced partitions.** Let `p : α → κ` colour `α` with `n`
points of each colour, let `j₀` be a colour and let `c 0 = 0`. The sum, over the partitions `P` of
`α` whose blocks each have equally many points of every colour, of `f #P.parts` times the product
over the blocks `B` of `c` at the number of points of colour `j₀` in `B` is `n!^#κ` times the
coefficient of `Xⁿ` in the composite of `∑ f(k) Xᵏ / k!` with `∑ c(m) Xᵐ / m!^#κ`. -/
theorem sum_balanced_finpartition_mul_prod_eq_factorial_pow_mul_coeff_subst (p : α → κ) {n : ℕ}
    (hp : ∀ j, #{a | p a = j} = n) (j₀ : κ) (f c : ℕ → R) (hc : c 0 = 0) :
    ∑ P : Finpartition (univ : Finset α) with
        ∀ B ∈ P.parts, ∀ j j', #{a ∈ B | p a = j} = #{a ∈ B | p a = j'},
          f #P.parts * ∏ B ∈ P.parts, c #{a ∈ B | p a = j₀} =
      (n ! : R) ^ Fintype.card κ *
        coeff n ((egf f).subst (powFactorialEGF (Fintype.card κ) c)) := by
  have hn : n < #(univ : Finset α) + 1 := by
    rw [← hp j₀]
    exact Nat.lt_succ_of_le (card_le_card (filter_subset _ _))
  rw [sum_filter, sum_finpartition_eq_sum_range_card_parts,
    coeff_subst_eq_sum_range_of_lt _ (by simp [hc]) hn, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_left_comm, factorial_pow_mul_coeff_powFactorialEGF_pow p hp j₀ c hc,
    ← mul_assoc, mul_comm _ (k ! : R), factorial_mul_coeff_egf, mul_sum, ← sum_filter,
    filter_filter]
  exact sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2.1]

end Coloured

/-- **The compositional formula for `r`-partitions** (Stanley, *Enumerative Combinatorics*, vol. 2,
Theorem 5.5.4 for Example 5.5.2(d)). Call a partition of `Fin r × Fin n` balanced when each of its
blocks has equally many points in every slice `{j} × Fin n`, and let `c 0 = 0`. For every slice
`j₀`, the series `∑ h(n) Xⁿ / n!^r` of the sums `h(n)`, over the balanced partitions `P` of
`Fin r × Fin n`, of `f #P.parts` times the product over the blocks of `c` at the number of points
in the slice `j₀` is the composite of `∑ f(k) Xᵏ / k!` with `∑ c(m) Xᵐ / m!^r`. -/
theorem powFactorialEGF_sum_balanced_finpartition_eq_subst {r : ℕ} (j₀ : Fin r) (f c : ℕ → R)
    (hc : c 0 = 0) :
    powFactorialEGF r (fun n => ∑ P : Finpartition (univ : Finset (Fin r × Fin n)) with
        ∀ B ∈ P.parts, ∀ j j', #{x ∈ B | x.1 = j} = #{x ∈ B | x.1 = j'},
          f #P.parts * ∏ B ∈ P.parts, c #{x ∈ B | x.1 = j₀}) =
      (egf f).subst (powFactorialEGF r c) := by
  have hslice (n : ℕ) (j : Fin r) : #{x : Fin r × Fin n | x.1 = j} = n := by
    rw [card_filter, Fintype.sum_prod_type, sum_eq_single j (by simp +contextual) (by simp)]
    simp
  rw [← powFactorialEGF_factorial_pow_mul_coeff ((egf f).subst (powFactorialEGF r c)) r]
  congr 1
  funext n
  have h := sum_balanced_finpartition_mul_prod_eq_factorial_pow_mul_coeff_subst Prod.fst
    (hslice n) j₀ f c hc
  rw [Fintype.card_fin] at h
  -- The two filters differ only in the instance deciding the condition.
  exact (sum_congr (by ext P; simp only [mem_filter]) fun _ _ => rfl).trans h

/-- **The exponential formula for `r`-partitions** (Stanley, *Enumerative Combinatorics*, vol. 2,
Corollary 5.5.5 for Example 5.5.2(d)). Let `c 0 = 0`. For every slice `j₀`, the series
`∑ h(n) Xⁿ / n!^r` of the sums `h(n)`, over the partitions of `Fin r × Fin n` whose blocks have
equally many points in every slice `{j} × Fin n`, of the product over the blocks of `c` at the
number of points in the slice `j₀` is the exponential of `∑ c(m) Xᵐ / m!^r`. -/
theorem powFactorialEGF_sum_balanced_finpartition_eq_exp {r : ℕ} (j₀ : Fin r) (c : ℕ → R)
    (hc : c 0 = 0) :
    powFactorialEGF r (fun n => ∑ P : Finpartition (univ : Finset (Fin r × Fin n)) with
        ∀ B ∈ P.parts, ∀ j j', #{x ∈ B | x.1 = j} = #{x ∈ B | x.1 = j'},
          ∏ B ∈ P.parts, c #{x ∈ B | x.1 = j₀}) =
      (exp R).subst (powFactorialEGF r c) := by
  simpa [← egf_one] using powFactorialEGF_sum_balanced_finpartition_eq_subst j₀ 1 c hc

/-- **The number of `r`-partitions.** For `r ≠ 0`, let `q(n)` be the number of partitions of
`Fin r × Fin n` whose blocks have equally many points in every slice `{j} × Fin n`. Then
`∑ q(n) Xⁿ / n!^r` is the exponential of `∑_{m ≥ 1} Xᵐ / m!^r`. -/
theorem powFactorialEGF_card_balanced_finpartition (r : ℕ) [NeZero r] :
    powFactorialEGF r (fun n => (#{P : Finpartition (univ : Finset (Fin r × Fin n)) |
        ∀ B ∈ P.parts, ∀ j j', #{x ∈ B | x.1 = j} = #{x ∈ B | x.1 = j'}} : R)) =
      (exp R).subst (powFactorialEGF r fun m => if m = 0 then 0 else 1) := by
  rw [← powFactorialEGF_sum_balanced_finpartition_eq_exp (0 : Fin r) _ (by simp)]
  congr 1
  funext n
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [Nat.cast_one, prod_eq_one]
  intro B hB
  -- A block has a point in some slice, so it has one in the slice `0`.
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
  rw [ite_eq_right]
  rw [(mem_filter.1 hP).2 B hB 0 x.1]
  exact (card_pos.2 ⟨x, by simpa using hx⟩).ne'

section Sum

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The compositional formula for two colours.** Let `α` and `β` have `n` elements each and let
`c 0 = 0`. The sum, over the partitions `P` of `α ⊕ β` whose blocks have as many points in `α` as in
`β`, of `f #P.parts` times the product over the blocks `B` of `c #B.toLeft` is `n!²` times the
coefficient of `Xⁿ` in the composite of `∑ f(k) Xᵏ / k!` with `∑ c(m) Xᵐ / m!²`. -/
theorem sum_finpartition_toLeft_toRight_mul_prod_eq_factorial_sq_mul_coeff_subst {n : ℕ}
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (f c : ℕ → R) (hc : c 0 = 0) :
    ∑ P : Finpartition (univ : Finset (α ⊕ β)) with ∀ B ∈ P.parts, #B.toLeft = #B.toRight,
        f #P.parts * ∏ B ∈ P.parts, c #B.toLeft =
      (n ! : R) ^ 2 * coeff n ((egf f).subst (powFactorialEGF 2 c)) := by
  have hl (B : Finset (α ⊕ β)) : #{x ∈ B | x.isLeft = true} = #B.toLeft := by
    rw [← card_map (.inl : α ↪ α ⊕ β)]
    congr 1
    ext (x | x) <;> simp
  have hr (B : Finset (α ⊕ β)) : #{x ∈ B | x.isLeft = false} = #B.toRight := by
    rw [← card_map (.inr : β ↪ α ⊕ β)]
    congr 1
    ext (x | x) <;> simp
  have h := sum_balanced_finpartition_mul_prod_eq_factorial_pow_mul_coeff_subst
    (Sum.isLeft : α ⊕ β → Bool) (n := n)
    (Bool.forall_bool.2 ⟨by rw [hr, toRight_univ, card_univ, hβ],
      by rw [hl, toLeft_univ, card_univ, hα]⟩) true f c hc
  rw [Fintype.card_bool] at h
  refine Eq.trans (sum_congr ?_ fun P _ => by simp only [hl]) h
  ext P
  simp only [mem_filter, mem_univ, true_and, Bool.forall_bool, hl, hr, and_true]
  exact forall₂_congr fun B _ => ⟨fun h => ⟨h.symm, h⟩, fun h => h.2⟩

/-- **The exponential formula for two colours.** Let `c 0 = 0`. The series `∑ h(n) Xⁿ / n!²` of the
sums `h(n)`, over the partitions of `Fin n ⊕ Fin n` whose blocks have as many points in the first
summand as in the second, of the product over the blocks `B` of `c #B.toLeft` is the exponential of
`∑ c(m) Xᵐ / m!²`. -/
theorem powFactorialEGF_two_sum_finpartition_toLeft_toRight_eq_exp (c : ℕ → R) (hc : c 0 = 0) :
    powFactorialEGF 2 (fun n => ∑ P : Finpartition (univ : Finset (Fin n ⊕ Fin n)) with
        ∀ B ∈ P.parts, #B.toLeft = #B.toRight, ∏ B ∈ P.parts, c #B.toLeft) =
      (exp R).subst (powFactorialEGF 2 c) := by
  rw [← powFactorialEGF_factorial_pow_mul_coeff ((exp R).subst (powFactorialEGF 2 c)) 2, ← egf_one]
  congr 1
  funext n
  rw [← sum_finpartition_toLeft_toRight_mul_prod_eq_factorial_sq_mul_coeff_subst
    (Fintype.card_fin n) (Fintype.card_fin n) 1 c hc]
  simp

end Sum

end Subst

end TauCeti
