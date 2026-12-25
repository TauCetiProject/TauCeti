/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.PowerSeries.Borel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.MarkedPart
import TauCeti.Order.Partition.Surjection
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trigonometric

/-!
# The exponential formula

The exponential generating function of a sequence `a : ℕ → R` with values in a `ℚ`-algebra is
the formal power series `egf a = ∑ aₙ Xⁿ / n!`. For a weight `c : ℕ → R` on block sizes, the
block-product sum `blockProductSum c n` is the sum, over all set partitions `P` of `Fin n`, of
`∏ B ∈ P.parts, c #B`.

The exponential formula expresses the block-product sum through the exponential generating
function `C = egf c`, provided `c 0 = 0`: the partitions with exactly `k` blocks contribute
`n! [Xⁿ] C^k / k!`, and `egf (blockProductSum c) = exp C`, where the exponential of a series
with constant coefficient `0` is the substitution `(PowerSeries.exp R).subst C`. Choosing the
weights counts labelled structures that split uniquely into connected pieces on the blocks of a
set partition, such as set partitions themselves, permutations by their cycles, or graphs by
their connected components.

The proof goes through ordered partitions. For power series `gᵢ` over any commutative semiring,
`n! [Xⁿ] ∏ᵢ gᵢ` is the sum over all maps `f : Fin n → ι` of `∏ᵢ mᵢ! [X^mᵢ] gᵢ` with
`mᵢ = #(f⁻¹ {i})` (`PowerSeries.factorial_mul_coeff_prod`), a consequence of the Leibniz rule.
For `gᵢ = egf cᵢ` this is the labelled product of exponential generating functions. When the
`gᵢ` have no constant term, only surjective maps contribute, and a surjection onto `Fin k` is a
partition into `k` blocks with one of its `k!` labellings
(`Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber`); this gives `n! [Xⁿ] gᵏ`
(`PowerSeries.factorial_mul_coeff_pow_eq_sum_finpartition`).

Weighting a partition also by a function `f` of its number of blocks gives the compositional
formula: the sums of `f #P.parts * ∏ B ∈ P.parts, c #B` have the exponential generating function
`(egf f)(egf c)`. The exponential formula is the case `f = 1`.

The derivative form `n h(n) = ∑ₖ (n choose k) k c(k) h(n - k)` of the exponential formula, for
`h = blockProductSum c`, holds over every commutative semiring and is proved combinatorially:
weighting each block `B` of a partition by `#B` and splitting it off leaves a partition of the
complement of `B` (`Finset.sum_finpartition_sum_parts`), and the sum over the partitions of a
finite set depends only on its size (`Finset.sum_finpartition_prod_eq_blockProductSum`).

## Main declarations

* `TauCeti.egf`: the exponential generating function of a sequence. It is linear
  (`TauCeti.egf_add`, `TauCeti.egf_smul`), commutes with ring homomorphisms of `ℚ`-algebras
  (`RingHom.map_egf`), sends the constant sequence `1` to
  `PowerSeries.exp` (`TauCeti.egf_one`), and sends the binomial convolution `TauCeti.hurwitzMul`
  of two sequences to the product of their exponential generating functions
  (`TauCeti.egf_mul_egf`); in particular `egf b = egf a * exp` exactly when
  `b n = ∑ₖ (n choose k) a k` for all `n` (`TauCeti.egf_eq_egf_mul_exp_iff`).
  Every power series is the exponential generating function of one sequence
  (`PowerSeries.egf_factorial_mul_coeff`), and multiplication by `X`, the operator `X · d/dX` and
  rescaling act on the sequence by `TauCeti.X_mul_egf`, `TauCeti.X_mul_derivative_egf` and
  `TauCeti.rescale_egf`.
  It also expresses `exp (r X)` (`TauCeti.rescale_exp_eq_egf`), `PowerSeries.cos`
  (`TauCeti.cos_eq_egf`), `exp X + exp (-X)` (`TauCeti.exp_add_rescale_neg_one_exp_eq_egf`) and
  `PowerSeries.log` (`TauCeti.log_eq_egf`) as exponential generating functions.
* `TauCeti.blockProductSum`: the sum over the set partitions of `Fin n` of the products of the
  weights of the block sizes.
* `PowerSeries.factorial_mul_coeff_prod`: over any commutative semiring, `n! [Xⁿ] ∏ᵢ gᵢ` is the
  sum over the maps `f : Fin n → ι` of `∏ᵢ mᵢ! [X^mᵢ] gᵢ` with `mᵢ = #(f⁻¹ {i})`.
* `PowerSeries.factorial_mul_coeff_pow_eq_sum_finpartition`: if `g(0) = 0`, then `n! [Xⁿ] gᵏ`
  is `k!` times the sum, over the partitions of `Fin n` into `k` blocks, of `∏_B #B! [X^#B] g`.
* `TauCeti.factorial_mul_coeff_prod_egf`: `n! [Xⁿ] ∏ᵢ egf (cᵢ)` is the sum over the maps
  `f : Fin n → ι` of `∏ᵢ cᵢ #(f⁻¹ {i})`.
* `TauCeti.factorial_mul_coeff_egf_pow`: if `c 0 = 0`, then `n! [Xⁿ] (egf c)^k` is `k!` times the
  sum over the partitions of `Fin n` into `k` blocks of `∏ B, c #B`.
* `Finset.factorial_card_mul_coeff_egf_pow`: the same on a finite set `s`: if `c 0 = 0`, then
  `(#s)! [X^#s] (egf c)^k` is `k!` times the sum over the partitions of `s` into `k` blocks of
  `∏ B, c #B`.
* `Finset.sum_finpartition_prod_eq_of_smul_egf_eq_pow`: if `c 0 = 0` and `k! egf a = (egf c)^k`,
  then the sum over the partitions of `s` into `k` blocks of `∏ B, c #B` is `a #s`.
* `Finset.sum_finpartition_prod_eq_blockProductSum`: on a finite set `s`, the sum over the
  partitions of `s` of `∏ B, c #B` is `blockProductSum c #s`.
* `Finset.sum_finpartition_mul_prod_eq_factorial_mul_coeff_subst`,
  `TauCeti.egf_sum_finpartition_eq_subst`: the compositional formula. If `g 0 = 0`, the sums over
  the partitions `P` of an `n`-element set of `f #P.parts * ∏ B, g #B` have the exponential
  generating function `(egf f)(egf g)`.
* `TauCeti.egf_blockProductSum`: the exponential formula, its case `f = 1`:
  `egf (blockProductSum c) = exp (egf c)` for `c 0 = 0`.
* `TauCeti.mul_blockProductSum`: the derivative form of the exponential formula,
  `n h(n) = ∑ₖ (n choose k) k c(k) h(n - k)` for `h = blockProductSum c`.
* `TauCeti.factorial_smul_egf_eq_pow`: the recurrence `a(n+1, k+1) = a(n, k) + c n a(n, k+1)`
  with unit initial entry and zero remaining boundary gives column series `Lᵏ / k!` when
  `L(0) = 0` and `(1 - c X) L' = 1`.
* `TauCeti.egf_sum_mul_pow_eq_exp`: from columns to rows. If `L` has no constant term and
  `k! ∑ₙ a(n, k) Xⁿ / n! = Lᵏ` for every `k`, then
  `∑ₙ (∑_{k ≤ n} a(n, k) yᵏ) Xⁿ / n! = exp (y L)`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Theorem II.1, pp. 100–104.
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994,
  Theorem 3.4.1, p. 81, and Theorem 3.10.1, p. 87.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Theorem 5.1.4 and its proof, p. 3.
* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/ExponentialFormula/CompositionalFormula.lean`, from which the
  compositional formula `TauCeti.egf_sum_finpartition_eq_subst` is adapted.
* B. Braams, `lean-COMB`, file `COMB/Stirling/GeneratingFunction.lean`,
  <https://github.com/bjbraams/lean-COMB>, from which `TauCeti.egf_sum_mul_pow_eq_exp` and
  the unsigned case of `TauCeti.factorial_smul_egf_eq_pow` are adapted.
-/

public section

namespace TauCeti

open Finset PowerSeries
open scoped Nat

variable {R : Type*}

section Semiring

variable [Semiring R] [Algebra ℚ R]

/-- The exponential generating function `∑ aₙ Xⁿ / n!` of a sequence `a` with values in a
`ℚ`-algebra. -/
noncomputable def egf (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / n !) * a n

@[simp]
theorem coeff_egf (a : ℕ → R) (n : ℕ) : coeff n (egf a) = algebraMap ℚ R (1 / n !) * a n := by
  simp [egf]

@[simp]
theorem constantCoeff_egf (a : ℕ → R) : constantCoeff (egf a) = a 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- The sequence is recovered from its exponential generating function: `n! [Xⁿ] egf a = aₙ`. -/
theorem factorial_mul_coeff_egf (a : ℕ → R) (n : ℕ) : (n ! : R) * coeff n (egf a) = a n := by
  rw [coeff_egf, ← mul_assoc, Nat.natCast_factorial_mul_algebraMap_one_div, one_mul]

/-- A sequence is determined by its exponential generating function. -/
theorem egf_injective : Function.Injective (egf : (ℕ → R) → R⟦X⟧) := fun a b h =>
  funext fun n => by rw [← factorial_mul_coeff_egf a n, h, factorial_mul_coeff_egf]

@[simp]
theorem egf_inj {a b : ℕ → R} : egf a = egf b ↔ a = b :=
  egf_injective.eq_iff

@[simp]
theorem egf_zero : egf (0 : ℕ → R) = 0 := by
  ext n
  simp

@[simp]
theorem egf_add (a b : ℕ → R) : egf (a + b) = egf a + egf b := by
  ext n
  simp [mul_add]

@[simp]
theorem egf_smul {S : Type*} [Semiring S] [Module S R] [SMulCommClass S R R] (s : S)
    (a : ℕ → R) : egf (s • a) = s • egf a := by
  ext n
  simp [mul_smul_comm]

/-- Every power series `f` over a `ℚ`-algebra is the exponential generating function of the
sequence `n! [Xⁿ] f`. -/
theorem _root_.PowerSeries.egf_factorial_mul_coeff (f : R⟦X⟧) :
    egf (fun n => (n ! : R) * coeff n f) = f := by
  ext n
  rw [coeff_egf, ← mul_assoc, Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]

/-- Multiplying an exponential generating function by `X` sends the sequence `aₙ` to `n aₙ₋₁`,
with value `0` at `n = 0`. -/
theorem X_mul_egf (a : ℕ → R) : X * egf a = egf fun n => n * a (n - 1) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_egf, coeff_egf, Nat.algebraMap_one_div_factorial_eq_mul,
      Nat.add_sub_cancel, Nat.cast_succ, mul_assoc]

/-- A ring homomorphism between `ℚ`-algebras maps the exponential generating function of a
sequence to that of the image sequence. -/
@[simp]
theorem _root_.RingHom.map_egf {S : Type*} [Semiring S] [Algebra ℚ S] (f : R →+* S) (a : ℕ → R) :
    map f (egf a) = egf fun n => f (a n) := by
  ext n
  rw [coeff_map, coeff_egf, coeff_egf, map_mul, RingHom.map_rat_algebraMap]

/-- **Products of exponential generating functions.** The product `egf a * egf b` is the
exponential generating function of the binomial convolution `hurwitzMul a b` of `a` and `b`. -/
theorem egf_mul_egf (a b : ℕ → R) : egf a * egf b = egf (hurwitzMul a b) := by
  ext n
  rw [coeff_mul, coeff_egf, hurwitzMul_eq_sum_antidiagonal, mul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have hC : ((i + j).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i)).ne'
  have h : (1 / (i + j)! : ℚ) * ((i + j).choose i : ℕ) = 1 / i ! * (1 / j !) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.choose_symm_add]
    push_cast
    field_simp
  have h' : algebraMap ℚ R (1 / (i + j)!) * ((i + j).choose i : R) =
      algebraMap ℚ R (1 / i !) * algebraMap ℚ R (1 / j !) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, h, map_mul]
  dsimp only
  -- `algebraMap ℚ R` is central, so the scalars move to the front.
  have hcomm : algebraMap ℚ R (1 / i !) * a i * (algebraMap ℚ R (1 / j !) * b j) =
      algebraMap ℚ R (1 / i !) * algebraMap ℚ R (1 / j !) * (a i * b j) := by
    rw [mul_assoc, Algebra.left_comm, ← mul_assoc]
  rw [nsmul_eq_mul, coeff_egf, coeff_egf, hcomm, ← h', mul_assoc]

end Semiring

section Ring

variable [Ring R] [Algebra ℚ R]

/-- The exponential generating function of the constant sequence `1` is `PowerSeries.exp`. -/
@[simp]
theorem egf_one : egf (1 : ℕ → R) = exp R := by
  ext n
  simp

/-- **Binomial inversion, exponential form.** `egf b = egf a * exp R`, that is `B(x) = A(x) eˣ`,
if and only if `b n = ∑ₖ (n choose k) a k` for all `n`. -/
theorem egf_eq_egf_mul_exp_iff (a b : ℕ → R) :
    egf b = egf a * exp R ↔ ∀ n, b n = ∑ k ∈ range (n + 1), n.choose k • a k := by
  rw [← egf_one, egf_mul_egf, egf_inj, funext_iff]
  simp [hurwitzMul_def]

/-- The cosine series is the exponential generating function of `1, 0, -1, 0, 1, 0, …`. -/
theorem cos_eq_egf : cos R = egf fun n => if Even n then ((-1) ^ (n / 2) : R) else 0 := by
  ext n
  by_cases hn : Even n <;> simp [hn, div_eq_mul_inv, mul_comm]

end Ring

/-- The exponential series `exp (r X)` is the exponential generating function of the powers
of `r`. -/
theorem rescale_exp_eq_egf [CommRing R] [Algebra ℚ R] (r : R) :
    rescale r (exp R) = egf fun n => r ^ n := by
  ext n
  rw [coeff_rescale, coeff_exp, coeff_egf, mul_comm]

/-- The series `exp X + exp (-X)`, twice the hyperbolic cosine, is the exponential generating
function of `2, 0, 2, 0, …`. -/
theorem exp_add_rescale_neg_one_exp_eq_egf [CommRing R] [Algebra ℚ R] :
    exp R + rescale (-1) (exp R) = egf fun n => if Even n then (2 : R) else 0 := by
  rw [rescale_exp_eq_egf, ← egf_one, ← egf_add, egf_inj]
  funext n
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn.neg_one_pow, hn, one_add_one_eq_two]
  · simp [hn.neg_one_pow, Nat.not_even_iff_odd.2 hn]

/-- The series `log (1 + X)` is the exponential generating function of `0, 1, -1, 2, -6, …`, the
sequence with the value `(-1) ^ (n - 1) (n - 1)!` at `n ≥ 1`. -/
theorem log_eq_egf [CommRing R] [Algebra ℚ R] :
    log R = egf fun n => if n = 0 then 0 else (-1) ^ (n - 1) * ((n - 1)! : R) := by
  ext (_ | n)
  · simp
  · have h : ((-1) ^ (n + 1 + 1) / (n + 1 : ℕ) : ℚ) = 1 / (n + 1)! * ((-1) ^ n * n !) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    simp only [coeff_log, coeff_egf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, h]
    simp

section CommSemiring

variable [CommSemiring R] [Algebra ℚ R]

/-- Differentiating an exponential generating function shifts the sequence. -/
@[simp]
theorem derivative_egf (a : ℕ → R) : d⁄dX (egf a) = egf fun n => a (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, mul_right_comm,
    ← Nat.algebraMap_one_div_factorial_eq_mul]

/-- The Euler operator `X · d/dX` multiplies the `n`th term of the sequence of an exponential
generating function by `n`. -/
theorem X_mul_derivative_egf (a : ℕ → R) : X * d⁄dX (egf a) = egf fun n => n * a n := by
  rw [derivative_egf, X_mul_egf]
  congr 1
  ext n
  cases n <;> simp

/-- Rescaling the variable of an exponential generating function by `c` multiplies the `n`th term
of the sequence by `cⁿ`. -/
theorem rescale_egf (c : R) (a : ℕ → R) : rescale c (egf a) = egf fun n => c ^ n * a n := by
  ext n
  rw [coeff_rescale, coeff_egf, coeff_egf, mul_left_comm]

omit [Algebra ℚ R] in
/-- **Labelled products of power series.** For a finite family `g` of power series, `n!` times
the coefficient of `Xⁿ` in `∏ᵢ gᵢ` is the sum over all maps `f : Fin n → ι` of
`∏ᵢ mᵢ! [X^mᵢ] gᵢ` with `mᵢ = #f⁻¹ {i}`: the maps `f` are the ordered partitions of `Fin n` into
possibly empty blocks indexed by `ι`. -/
theorem _root_.PowerSeries.factorial_mul_coeff_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → R⟦X⟧) (n : ℕ) :
    (n ! : R) * coeff n (∏ i, g i) =
      ∑ f : Fin n → ι, ∏ i, ((#{j | f j = i})! : R) * coeff #{j | f j = i} (g i) := by
  induction n generalizing g with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, map_prod]
  | succ n ih =>
    -- `g' a` differentiates the factor labelled `a`, which adds one point to its block.
    set g' : ι → ι → R⟦X⟧ := fun a i => if a = i then d⁄dX (g i) else g i
    have hg' (a i : ι) (m : ℕ) : (m ! : R) * coeff m (g' a i) =
        ((m + if a = i then 1 else 0)! : R) * coeff (m + if a = i then 1 else 0) (g i) := by
      by_cases h : a = i
      · simp only [g', h, ite_true, coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ]
        ring
      · simp [g', h]
    have hsum : ∑ f : Fin (n + 1) → ι, ∏ i, ((#{j | f j = i})! : R) * coeff #{j | f j = i} (g i) =
        ∑ a, ∑ h : Fin n → ι, ∏ i, ((#{j | h j = i})! : R) * coeff #{j | h j = i} (g' a i) := by
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun h _ => prod_congr rfl fun i _ => ?_
      -- `Fin.cons a h` sends one more point to `a` than `h` does.
      have hc : #{j | (Fin.consEquiv fun _ => ι) (a, h) j = i} =
          #{j | h j = i} + if a = i then 1 else 0 := by
        rw [Fin.card_filter_univ_succ']
        simp [add_comm]
      rw [hg', hc]
    have hderiv : d⁄dX (∏ i, g i) = ∑ a, ∏ i, g' a i := by
      rw [Derivation.leibniz_prod]
      refine sum_congr rfl fun a _ => ?_
      simp only [g', eq_comm (a := a), prod_ite_eq_mul_prod_erase (mem_univ a), smul_eq_mul]
      exact mul_comm _ _
    rw [hsum, ← sum_congr rfl fun a _ => ih (g' a), ← mul_sum, ← map_sum, ← hderiv,
      coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

omit [Algebra ℚ R] in
/-- **Powers of power series without constant term.** If `g(0) = 0`, then `n!` times the
coefficient of `Xⁿ` in `gᵏ` is `k!` times the sum, over the partitions `P` of `Fin n` into
exactly `k` blocks, of `∏ B ∈ P.parts, gₘ` with `m = #B` and `gₘ = m! [Xᵐ] g`. -/
theorem _root_.PowerSeries.factorial_mul_coeff_pow_eq_sum_finpartition {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (n k : ℕ) :
    (n ! : R) * coeff n (g ^ k) =
      k ! * ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k,
        ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g := by
  have h := Finpartition.factorial_mul_sum_prod_parts_eq_sum_prod_fiber (ι := Fin k)
    (fun B : Finset (Fin n) => ((#B)! : R) * coeff #B g) (by simpa using hg)
  rw [Fintype.card_fin] at h
  rw [h, ← PowerSeries.factorial_mul_coeff_prod, prod_const, card_univ, Fintype.card_fin]

/-- **Labelled products of exponential generating functions.** For a finite family `c` of
sequences, `n!` times the coefficient of `Xⁿ` in `∏ᵢ egf (cᵢ)` is the sum over all maps
`f : Fin n → ι` of `∏ᵢ cᵢ (#f⁻¹ {i})`: the maps `f` are the ordered partitions of `Fin n` into
possibly empty blocks indexed by `ι`. -/
theorem factorial_mul_coeff_prod_egf {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ → R)
    (n : ℕ) :
    (n ! : R) * coeff n (∏ i, egf (c i)) = ∑ f : Fin n → ι, ∏ i, c i #{j | f j = i} := by
  simp only [PowerSeries.factorial_mul_coeff_prod, factorial_mul_coeff_egf]

/-- **The exponential formula with `k` blocks.** If `c 0 = 0`, then `n!` times the coefficient
of `Xⁿ` in `(egf c)^k` is `k!` times the sum, over the partitions `P` of `Fin n` into exactly `k`
blocks, of `∏ B ∈ P.parts, c #B`. -/
theorem factorial_mul_coeff_egf_pow (c : ℕ → R) (hc : c 0 = 0) (n k : ℕ) :
    (n ! : R) * coeff n (egf c ^ k) =
      k ! * ∑ P : Finpartition (univ : Finset (Fin n)) with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  have hc' : constantCoeff (egf c) = 0 := by
    rw [constantCoeff_egf, hc]
  simpa only [factorial_mul_coeff_egf] using
    PowerSeries.factorial_mul_coeff_pow_eq_sum_finpartition hc' n k

omit [Algebra ℚ R] in
/-- Relabelling a finite set as `Fin #s` preserves the sum of block products over partitions
with exactly `k` blocks, since each factor depends only on the size of its block. -/
theorem _root_.Finset.sum_finpartition_prod_eq_sum_finpartition_fin {α : Type*} [DecidableEq α]
    (s : Finset α) (c : ℕ → R) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B =
      ∑ P : Finpartition (univ : Finset (Fin #s)) with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  have h := sum_finpartition_eq_of_card_eq (s := s) (t := (univ : Finset (Fin #s))) (by simp)
    fun m => if Multiset.card m = k then (m.map c).prod else 0
  simpa only [Multiset.card_map, card_val, Multiset.map_map, Function.comp_def,
    ← prod_eq_multiset_prod, ← sum_filter] using h

/-- **The exponential formula with `k` blocks, on a finite set.** If `c 0 = 0`, then for every
finite set `s`, `(#s)!` times the coefficient of `X^#s` in `(egf c)^k` is `k!` times the sum,
over the partitions `P` of `s` into exactly `k` blocks, of `∏ B ∈ P.parts, c #B`. -/
theorem _root_.Finset.factorial_card_mul_coeff_egf_pow {α : Type*} [DecidableEq α] (s : Finset α)
    (c : ℕ → R) (hc : c 0 = 0) (k : ℕ) :
    ((#s)! : R) * coeff #s (egf c ^ k) =
      k ! * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  rw [sum_finpartition_prod_eq_sum_finpartition_fin, factorial_mul_coeff_egf_pow c hc]

/-- **Reading off a count from the exponential formula with `k` blocks.** If `c 0 = 0` and the
sequence `a` satisfies `k! egf a = (egf c)^k`, then for every finite set `s` the sum, over the
partitions `P` of `s` into exactly `k` blocks, of `∏ B ∈ P.parts, c #B` is `a #s`. -/
theorem _root_.Finset.sum_finpartition_prod_eq_of_smul_egf_eq_pow {α : Type*} [DecidableEq α]
    (s : Finset α) {a c : ℕ → R} {k : ℕ} (hc : c 0 = 0) (h : (k ! : ℚ) • egf a = egf c ^ k) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B = a #s := by
  have hk : IsUnit (k ! : R) :=
    .of_mul_eq_one _ (Nat.natCast_factorial_mul_algebraMap_one_div (K := ℚ) k)
  refine hk.mul_left_cancel ?_
  rw [← factorial_card_mul_coeff_egf_pow s c hc, ← h, coeff_smul, mul_smul_comm,
    factorial_mul_coeff_egf, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end CommSemiring

/-- The block-product sum of a weight sequence `c`: the sum, over all set partitions `P` of
`Fin n`, of the product over the blocks `B` of `P` of `c #B`. Its value at `n = 0` is `1`, from
the partition of the empty set with no blocks (`TauCeti.blockProductSum_zero`). -/
def blockProductSum [CommSemiring R] (c : ℕ → R) (n : ℕ) : R :=
  ∑ P : Finpartition (univ : Finset (Fin n)), ∏ B ∈ P.parts, c #B

theorem blockProductSum_def [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    blockProductSum c n = ∑ P : Finpartition (univ : Finset (Fin n)), ∏ B ∈ P.parts, c #B :=
  (rfl)

/-- The empty set has exactly one partition, with no blocks. -/
@[simp]
theorem blockProductSum_zero [CommSemiring R] (c : ℕ → R) : blockProductSum c 0 = 1 := by
  -- `Finpartition ⊥` is a `Unique` type whose element is the partition with no blocks.
  rw [blockProductSum, univ_eq_empty, ← bot_eq_empty, Fintype.sum_unique,
    Finpartition.default_eq_empty]
  simp

/-- **Relabelling the block-product sum.** For every finite set `s`, the sum over the partitions
`P` of `s` of `∏ B ∈ P.parts, c #B` is the block-product sum `blockProductSum c #s`. -/
theorem _root_.Finset.sum_finpartition_prod_eq_blockProductSum [CommSemiring R] {α : Type*}
    [DecidableEq α] (s : Finset α) (c : ℕ → R) :
    ∑ P : Finpartition s, ∏ B ∈ P.parts, c #B = blockProductSum c #s := by
  have h := sum_finpartition_eq_of_card_eq (s := s) (t := (univ : Finset (Fin #s))) (by simp)
    fun m => (m.map c).prod
  simp only [Multiset.map_map, Function.comp_def, ← prod_eq_multiset_prod] at h
  rw [h, blockProductSum]

/-- A ring homomorphism maps the block-product sum of a weight sequence to that of the image
sequence. -/
theorem map_blockProductSum [CommSemiring R] {F S : Type*} [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (c : ℕ → R) (n : ℕ) :
    f (blockProductSum c n) = blockProductSum (f ∘ c) n := by
  simp [blockProductSum_def]

/-- A ring homomorphism maps the block-product sums of a weight sequence, as a sequence, to those of
the image sequence. -/
theorem comp_blockProductSum [CommSemiring R] {F S : Type*} [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (c : ℕ → R) :
    f ∘ blockProductSum c = blockProductSum (f ∘ c) :=
  funext (map_blockProductSum f c)

/-- **The compositional formula on a finite set.** If `g 0 = 0`, then for every finite set `s` the
sum, over the partitions `P` of `s`, of `f #P.parts * ∏ B ∈ P.parts, g #B` is `(#s)!` times the
coefficient of `X^#s` in the composite `(egf f)(egf g)`. -/
theorem _root_.Finset.sum_finpartition_mul_prod_eq_factorial_mul_coeff_subst [CommRing R]
    [Algebra ℚ R] {α : Type*} [DecidableEq α] (s : Finset α) (f g : ℕ → R) (hg : g 0 = 0) :
    ∑ P : Finpartition s, f #P.parts * ∏ B ∈ P.parts, g #B =
      (#s)! * coeff #s ((egf f).subst (egf g)) := by
  rw [sum_finpartition_eq_sum_range_card_parts, coeff_subst_eq_sum_range _ (by simp [hg]), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  calc ∑ P : Finpartition s with #P.parts = k, f #P.parts * ∏ B ∈ P.parts, g #B
      = f k * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, g #B := by
        rw [mul_sum]
        exact sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2]
    _ = algebraMap ℚ R (1 / k !) * k ! *
          (f k * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, g #B) := by
        rw [Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]
    _ = algebraMap ℚ R (1 / k !) * f k * ((#s)! * coeff #s (egf g ^ k)) := by
        rw [factorial_card_mul_coeff_egf_pow s g hg]
        ring
    _ = (#s)! * (coeff k (egf f) • coeff #s (egf g ^ k)) := by
        rw [coeff_egf, smul_eq_mul]
        ring

/-- **The compositional formula** (Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 5.1.4). If
`g 0 = 0`, the exponential generating function of the sums, over the set partitions `P` of `Fin n`,
of `f #P.parts * ∏ B ∈ P.parts, g #B` is the composite `(egf f)(egf g)`. -/
theorem egf_sum_finpartition_eq_subst [CommRing R] [Algebra ℚ R] (f g : ℕ → R) (hg : g 0 = 0) :
    egf (fun n => ∑ P : Finpartition (univ : Finset (Fin n)),
      f #P.parts * ∏ B ∈ P.parts, g #B) = (egf f).subst (egf g) := by
  ext n
  rw [coeff_egf, sum_finpartition_mul_prod_eq_factorial_mul_coeff_subst _ f g hg, card_univ,
    Fintype.card_fin, ← mul_assoc, Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]

/-- **The exponential formula** (Flajolet–Sedgewick, Theorem II.1; Wilf, Theorem 3.4.1). If
`c 0 = 0`, the exponential generating function of the block-product sum of `c` is the
exponential of the exponential generating function of `c`. -/
theorem egf_blockProductSum [CommRing R] [Algebra ℚ R] (c : ℕ → R) (hc : c 0 = 0) :
    egf (blockProductSum c) = (exp R).subst (egf c) := by
  rw [← egf_one, ← egf_sum_finpartition_eq_subst 1 c hc]
  simp [funext_iff, blockProductSum_def]

/-- **The derivative form of the exponential formula** (Wilf, Theorem 3.10.1). For every weight
sequence `c` and every `n`, writing `h = blockProductSum c`,
`n h(n) = ∑_{k ≤ n} (n choose k) k c(k) h(n - k)`. No hypothesis on `c 0` is needed, since the
term `k = 0` carries the factor `k`. -/
theorem mul_blockProductSum [CommSemiring R] (c : ℕ → R) (n : ℕ) :
    (n : R) * blockProductSum c n =
      ∑ k ∈ range (n + 1), (n.choose k : R) * k * c k * blockProductSum c (n - k) := by
  -- Weight each block `B` of a partition by `#B`; these weights add up to `n`.
  have hmark : (n : R) * blockProductSum c n = ∑ P : Finpartition (univ : Finset (Fin n)),
      ∑ B ∈ P.parts, (#B : R) * c #B * ∏ B' ∈ P.parts.erase B, c #B' := by
    rw [blockProductSum, mul_sum]
    refine sum_congr rfl fun P _ => ?_
    have hn : (n : R) = ∑ B ∈ P.parts, (#B : R) := by
      rw [← Nat.cast_sum, P.sum_card_parts, card_univ, Fintype.card_fin]
    rw [hn, sum_mul]
    exact sum_congr rfl fun B hB => by rw [mul_assoc, mul_prod_erase _ (fun B' => c #B') hB]
  -- Split off the marked block `B`; the other blocks partition its complement.
  rw [hmark, sum_finpartition_sum_parts univ fun B Q => (#B : R) * c #B * ∏ B' ∈ Q, c #B']
  simp_rw [← mul_sum, sum_finpartition_prod_eq_blockProductSum]
  -- Group the marked blocks by size; an empty block would carry the factor `#∅ = 0`.
  have hsize (B : Finset (Fin n)) :
      (if B.Nonempty then (#B : R) * c #B * blockProductSum c #(univ \ B) else 0) =
        (#B : R) * c #B * blockProductSum c (n - #B) := by
    split_ifs with hB
    · rw [card_univ_sdiff, Fintype.card_fin]
    · simp [not_nonempty_iff_eq_empty.1 hB]
  rw [sum_filter]
  simp_rw [hsize]
  rw [sum_powerset_apply_card (fun k => (k : R) * c k * blockProductSum c (n - k)), card_univ,
    Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_assoc]

/-- The column series of a triangle with the recurrence
`a (n + 1) (k + 1) = a n k + c n a n (k + 1)` and the boundary values `a 0 0 = 1`, `a (n + 1) 0 = 0`
and `a 0 (k + 1) = 0` are the powers `Lᵏ / k!` of the series `L` with `L(0) = 0` and
`(1 - c X) L' = 1`. -/
theorem factorial_smul_egf_eq_pow [CommRing R] [Algebra ℚ R]
    (a : ℕ → ℕ → R) (c : R) (L : R⟦X⟧)
    (hL : constantCoeff L = 0) (hdL : d⁄dX L * (1 - C c * X) = 1) (h00 : a 0 0 = 1)
    (hn0 : ∀ n, a (n + 1) 0 = 0) (h0k : ∀ k, a 0 (k + 1) = 0)
    (hrec : ∀ n k, a (n + 1) (k + 1) = a n k + c * n * a n (k + 1)) (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ a n k) = L ^ k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero =>
    ext n
    cases n <;> simp [h00, hn0, coeff_one]
  | succ k ih =>
    -- The recurrence of the triangle as a differential equation.
    have hcol : d⁄dX (egf fun n ↦ a n (k + 1)) * (1 - C c * X) = egf fun n ↦ a n k := by
      have hX : d⁄dX (egf fun n ↦ a n (k + 1)) * X = egf fun n ↦ n * a n (k + 1) := by
        ext (_ | n)
        · simp
        · rw [coeff_succ_mul_X, coeff_derivative, coeff_egf, coeff_egf]
          push_cast
          ring
      rw [mul_sub, mul_one, mul_left_comm, hX, derivative_egf]
      ext n
      simp only [map_sub, coeff_C_mul, coeff_egf, hrec]
      ring
    -- `(k + 1)! Fₖ₊₁` has the derivative `(k + 1) k! Fₖ₊₁'`.
    have hder : d⁄dX (((k + 1) ! : ℚ) • egf fun n ↦ a n (k + 1)) =
        ((k + 1 : ℕ) : R⟦X⟧) * ((k ! : ℚ) • d⁄dX (egf fun n ↦ a n (k + 1))) := by
      simp [Nat.factorial_succ, Algebra.smul_def]
      ring
    have hunit : IsUnit (1 - C c * X : R⟦X⟧) := .of_mul_eq_one_right _ hdL
    refine derivative.ext (hunit.mul_right_cancel ?_) (by simp [hL, h0k])
    rw [hder, mul_assoc, smul_mul_assoc, hcol, ih, derivative_pow, add_tsub_cancel_right]
    linear_combination (-((k + 1 : ℕ) : R⟦X⟧) * L ^ k) * hdL

/-- **From columns to rows.** Let `L` be a power series without constant term such that
`k! ∑ₙ a(n, k) Xⁿ / n! = Lᵏ` for every `k`. Then `∑ₙ (∑_{k ≤ n} a(n, k) yᵏ) Xⁿ / n! = exp (y L)`
for every `y`. -/
theorem egf_sum_mul_pow_eq_exp [CommRing R] [Algebra ℚ R] (a : ℕ → ℕ → R) (L : R⟦X⟧)
    (hL : constantCoeff L = 0) (h : ∀ k, (k ! : ℚ) • egf (fun n ↦ a n k) = L ^ k) (y : R) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), a n k * y ^ k) = (exp R).subst (y • L) := by
  ext n
  rw [coeff_subst_eq_sum_range (exp R) (g := y • L) (by simp [hL]), coeff_egf, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, ← h k, coeff_smul, coeff_smul, coeff_egf, coeff_exp]
  -- Only scalar bookkeeping is left: write both scalar actions as products in `R`.
  simp only [smul_eq_mul, Algebra.smul_def, map_natCast]
  linear_combination (-(algebraMap ℚ R (1 / n !) * a n k * y ^ k)) *
    Nat.algebraMap_one_div_mul_natCast_factorial (K := ℚ) (A := R) k

end TauCeti
