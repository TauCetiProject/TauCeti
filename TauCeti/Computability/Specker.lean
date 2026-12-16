/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecificLimits.HalfPowSucc
import TauCeti.Computability.Enumeration.Relative.Range

/-!
# Specker sequences and noncomputable real limits

For any enumeration `f : ℕ → ℕ`, the **Specker sequence** has rational partial sums
`speckerSum f n = ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℚ) ^ (f i + 1)`, packaged via exact
dyadic numerator and exponent maps `speckerNum f n / 2 ^ speckerExp f n`. When `f` is
computable (or computable in an oracle `O`), both `speckerNum f` and `speckerExp f` are computable
(in `O`).

When `f` is injective (or more generally whenever `(1 / 2 : ℝ) ^ (f i + 1)` is summable),
the partial sums strictly increase toward the real limit
`speckerLimit f = ∑' i, (1 / 2 : ℝ) ^ (f i + 1)` and remain below `1` on every finitely injective
initial segment. Conversely, for any set `A : Set ℕ`, the binary expansion
`A.dyadicApprox k = A.dyadicNum k / 2 ^ k` is fast-Cauchy and computable in the oracle `A.oracle`,
approximating `∑' j, A.indicator (fun j => (1 / 2 : ℝ) ^ (j + 1)) j` within `2 ^ (-k)`;
specializing to `A = Set.range f` for injective `f` yields a sequence computable in `Set.range f`
converging to `speckerLimit f`.

On the negative side, whenever `f` is `O`-computable and `(1 / 2 : ℝ) ^ (f i + 1)` is summable (for
instance, when `f` is injective and `O`-computable), any `O`-computable sequence of rational
approximations within `2 ^ (-k)` of `speckerLimit f` yields an `O`-computable decision procedure
for `Set.range f`: once a partial sum `speckerSum f N` passes `(q - 2 ^ (-(m + 2)))` for an
approximant within `2 ^ (-(m + 3))` of `speckerLimit f`, the tail `speckerLimit f - speckerSum f N`
is strictly less than `2 ^ (-(m + 1))`, so `m ∈ Set.range f` iff `m` appears among `f 0, …, f N`.
The same decision procedure follows without any injectivity assumption whenever `f` is
`O`-computable and `speckerSum f` converges to an `O`-computable rational sequence with modulus
`1 / p + 2 / 2 ^ m`. Instantiating `f` as an injective `Z`-computable enumeration of `Z.jump` yields
Specker's theorem: `speckerSum f` has no `Z`-computable limit represented by rational approximants
with modulus `1 / p + 2 / 2 ^ m`.

## Main definitions

* `TauCeti.speckerSum`: the rational partial sums `∑ i ≤ n, 2 ^ (-(f i + 1))`.
* `TauCeti.speckerExp`, `TauCeti.speckerNum`: exact dyadic exponent and numerator for `speckerSum`.
* `TauCeti.speckerLimit`: the real limit `∑' i, (1 / 2 : ℝ) ^ (f i + 1)`.
* `Set.dyadicNum`, `Set.dyadicApprox`:
  dyadic prefix sum `∑_{j < k, j ∈ A} 2 ^ (-(j + 1))`.

## Main results

* `TauCeti.speckerNum_div_two_pow_eq_speckerSum`:
  `speckerSum f n = speckerNum f n / 2 ^ speckerExp f n`.
* `ComputableIn.speckerNum`, `ComputableIn.speckerExp`:
  relative computability of the dyadic representation.
* `Summable.tendsto_speckerSum`, `Summable.mem_range_iff_exists_le_of_speckerLimit_sub_lt`: real
  convergence of `speckerSum` and the tail-bound criterion for `m ∈ Set.range f`.
* `Set.computableIn_dyadicNum`, `Set.abs_tsum_indicator_sub_dyadicApprox_le`,
  `Function.Injective.abs_speckerLimit_sub_dyadicApprox_le`: `A.oracle` computes a fast-Cauchy
  dyadic sequence approximating the indicator series, and `Set.range f` computes one converging
  to `speckerLimit f`.
* `Summable.exists_computableIn_bool_mem_range_of_approx`,
  `ComputableIn.exists_computableIn_bool_mem_range_of_distLeInv`: if `f` is `O`-computable (and
  summable in the approximation criterion, in particular injective), any `O`-computable effective
  rational approximation to `speckerLimit f` (or rational sequence with `DistLeInv` modulus from
  `speckerSum f`) decides `Set.range f` in `O`.
* `Set.exists_specker_computableIn_no_computableIn_limit`,
  `TauCeti.exists_specker_computable_no_computable_limit`: relativized and unrelativized Specker
  counterexamples for injective enumerations of `Z.jump`.

## References

* E. Specker, *Nicht konstruktiv beweisbare Sätze der Analysis*, Journal of Symbolic Logic 14
  (1949), 145–158.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, Theorem II.4.7.
-/

public section

open scoped Topology

namespace TauCeti

/-! ### Dyadic Specker partial sums -/

/-- The `n`-th rational partial sum `∑ i ≤ n, (1 / 2 : ℚ) ^ (f i + 1)` of a Specker sequence. -/
def speckerSum (f : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℚ) ^ (f i + 1)

/-- Characteristic equation for `speckerSum`. -/
theorem speckerSum_def (f : ℕ → ℕ) (n : ℕ) :
    speckerSum f n = ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℚ) ^ (f i + 1) := (rfl)

/-- Base case of `speckerSum`: `speckerSum f 0 = (1 / 2 : ℚ) ^ (f 0 + 1)`. -/
@[simp]
theorem speckerSum_zero (f : ℕ → ℕ) : speckerSum f 0 = (1 / 2 : ℚ) ^ (f 0 + 1) := by
  simp [speckerSum]

/-- Recurrence for `speckerSum`: adding the `(n + 1)`-th term `(1 / 2 : ℚ) ^ (f (n + 1) + 1)`. -/
@[simp]
theorem speckerSum_succ (f : ℕ → ℕ) (n : ℕ) :
    speckerSum f (n + 1) = speckerSum f n + (1 / 2 : ℚ) ^ (f (n + 1) + 1) := by
  simp [speckerSum, Finset.sum_range_succ]

/-- Every partial sum of a Specker sequence is strictly positive. -/
theorem speckerSum_pos (f : ℕ → ℕ) (n : ℕ) : 0 < speckerSum f n := by
  induction n with
  | zero => rw [speckerSum_zero]; positivity
  | succ n ih => rw [speckerSum_succ]; positivity

/-- The partial sums `speckerSum f` are strictly increasing. -/
theorem strictMono_speckerSum (f : ℕ → ℕ) : StrictMono (speckerSum f) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [speckerSum_succ]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (f (n + 1) + 1) := by positivity
    linarith

/-- The partial sums `speckerSum f` are monotone increasing. -/
theorem monotone_speckerSum (f : ℕ → ℕ) : Monotone (speckerSum f) :=
  (strictMono_speckerSum f).monotone

end TauCeti

section
open TauCeti

/-- For a function `f : ℕ → ℕ` injective on `{0, …, n}`, the partial sum `speckerSum f n` is
strictly less than `1`. -/
theorem Set.InjOn.speckerSum_lt_one {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f ↑(Finset.range (n + 1))) :
    speckerSum f n < 1 := by
  let M := (Finset.range (n + 1)).sup f + 1
  have hsub : (Finset.range (n + 1)).image f ⊆ Finset.range M := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi))
  have hle : speckerSum f n ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℚ) ^ (k + 1) := by
    rw [speckerSum_def, ← Finset.sum_image (f := fun k => (1 / 2 : ℚ) ^ (k + 1)) hf]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rw [sum_range_half_pow_succ] at hle
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
  linarith

/-- For a function `f : ℕ → ℕ` injective on `{0, …, n}`, the partial sum `speckerSum f n` is
at most `1`. -/
theorem Set.InjOn.speckerSum_le_one {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f ↑(Finset.range (n + 1))) :
    speckerSum f n ≤ 1 :=
  hf.speckerSum_lt_one.le

end

namespace TauCeti

/-- When `n < i`, the term `2 ^ (-(f i + 1))` is bounded by `speckerSum f i - speckerSum f n`. -/
theorem pow_le_speckerSum_sub {f : ℕ → ℕ} {n i : ℕ} (hni : n < i) :
    (1 / 2 : ℚ) ^ (f i + 1) ≤ speckerSum f i - speckerSum f n := by
  have hsub : Finset.range (n + 1) ⊆ Finset.range (i + 1) := Finset.range_mono (by omega)
  have hdiff : speckerSum f i - speckerSum f n =
      ∑ k ∈ Finset.range (i + 1) \ Finset.range (n + 1), (1 / 2 : ℚ) ^ (f k + 1) := by
    rw [speckerSum, speckerSum]
    exact (Finset.sum_sdiff_eq_sub hsub).symm
  rw [hdiff]
  exact Finset.single_le_sum (f := fun k => (1 / 2 : ℚ) ^ (f k + 1)) (fun _ _ => by positivity)
    (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self i),
      fun h => (Nat.lt_succ_iff.1 (Finset.mem_range.1 h)).not_gt hni⟩)

/-- The common dyadic exponent `max_{i ≤ n} (f i + 1)` for the `n`-th Specker partial sum. -/
def speckerExp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 + 1
  | n + 1 => max (speckerExp f n) (f (n + 1) + 1)

/-- The integer numerator `speckerSum f n * 2 ^ speckerExp f n` of the `n`-th Specker partial
sum. -/
def speckerNum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let e := speckerExp f n
    let e' := max e (f (n + 1) + 1)
    speckerNum f n * 2 ^ (e' - e) + 2 ^ (e' - (f (n + 1) + 1))

/-- Base case of `speckerExp`: `speckerExp f 0 = f 0 + 1`. -/
@[simp]
theorem speckerExp_zero (f : ℕ → ℕ) : speckerExp f 0 = f 0 + 1 := by
  rw [speckerExp]

/-- Recurrence for `speckerExp`: `speckerExp f (n + 1)` is the running maximum of `f i + 1`. -/
@[simp]
theorem speckerExp_succ (f : ℕ → ℕ) (n : ℕ) :
    speckerExp f (n + 1) = max (speckerExp f n) (f (n + 1) + 1) := by
  rw [speckerExp]

/-- Base case of `speckerNum`: `speckerNum f 0 = 1`. -/
@[simp]
theorem speckerNum_zero (f : ℕ → ℕ) : speckerNum f 0 = 1 := by
  rw [speckerNum]

/-- Recurrence for `speckerNum`: scales the previous numerator and adds the aligned power of `2`. -/
@[simp]
theorem speckerNum_succ (f : ℕ → ℕ) (n : ℕ) :
    speckerNum f (n + 1) =
      speckerNum f n * 2 ^ (speckerExp f (n + 1) - speckerExp f n) +
        2 ^ (speckerExp f (n + 1) - (f (n + 1) + 1)) := by
  rw [speckerNum, speckerExp_succ]

/-- The dyadic exponent `speckerExp f` is monotone increasing. -/
theorem monotone_speckerExp (f : ℕ → ℕ) : Monotone (speckerExp f) :=
  monotone_nat_of_le_succ fun n => by rw [speckerExp_succ]; exact le_max_left _ _

/-- Every term exponent `f i + 1` for `i ≤ n` is at most `speckerExp f n`. -/
theorem add_one_le_speckerExp (f : ℕ → ℕ) {i n : ℕ} (hin : i ≤ n) :
    f i + 1 ≤ speckerExp f n := by
  refine le_trans ?_ (monotone_speckerExp f hin)
  cases i with
  | zero => exact le_rfl
  | succ i => rw [speckerExp_succ]; exact le_max_right _ _

/-- Every dyadic exponent `speckerExp f n` is strictly positive. -/
theorem speckerExp_pos (f : ℕ → ℕ) (n : ℕ) : 0 < speckerExp f n :=
  Nat.lt_of_lt_of_le (Nat.succ_pos (f 0)) (add_one_le_speckerExp f (Nat.zero_le n))

private theorem mul_two_pow_sub_div_two_pow (x : ℚ) {a b : ℕ} (hab : a ≤ b) :
    x * (2 : ℚ) ^ (b - a) / (2 : ℚ) ^ b = x / (2 : ℚ) ^ a := by
  have hpow : (2 : ℚ) ^ b = (2 : ℚ) ^ a * (2 : ℚ) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' hab]
  rw [hpow, mul_div_mul_right _ _ (by positivity)]

/-- The dyadic fraction `speckerNum f n / 2 ^ speckerExp f n` equals `speckerSum f n`. -/
theorem speckerNum_div_two_pow_eq_speckerSum (f : ℕ → ℕ) (n : ℕ) :
    (speckerNum f n : ℚ) / (2 ^ speckerExp f n : ℚ) = speckerSum f n := by
  induction n with
  | zero =>
    rw [speckerNum_zero, speckerExp_zero, speckerSum_zero, Nat.cast_one, one_div_pow]
  | succ n ih =>
    rw [speckerNum_succ, speckerSum_succ, ← ih]
    push_cast
    rw [add_div,
      mul_two_pow_sub_div_two_pow _ (monotone_speckerExp f (Nat.le_succ n)),
      ← one_mul ((2 : ℚ) ^ (speckerExp f (n + 1) - (f (n + 1) + 1))),
      mul_two_pow_sub_div_two_pow 1 (add_one_le_speckerExp f le_rfl),
      one_div_pow]

end TauCeti

section
open TauCeti

/-- For a function `f : ℕ → ℕ` injective on `{0, …, n}`, `speckerNum f n < 2 ^ speckerExp f n`. -/
theorem Set.InjOn.speckerNum_lt_two_pow_speckerExp {f : ℕ → ℕ} {n : ℕ}
    (hf : Set.InjOn f ↑(Finset.range (n + 1))) :
    speckerNum f n < 2 ^ speckerExp f n := by
  have hq : (speckerNum f n : ℚ) < (2 ^ speckerExp f n : ℚ) := by
    rw [← div_lt_one (by positivity), speckerNum_div_two_pow_eq_speckerSum]
    exact hf.speckerSum_lt_one
  exact_mod_cast hq

end

section
open TauCeti

private theorem computableIn_speckerNum_pair_speckerExp {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ}
    (hf : ComputableIn O f) : ComputableIn O fun n => (speckerNum f n, speckerExp f n) := by
  let g : ℕ → ℕ × ℕ := fun _ => (1, f 0 + 1)
  have hg : ComputableIn O g := ComputableIn.const _
  let h : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ := fun _ p =>
    let e' := max p.2.2 (f (p.1 + 1) + 1)
    (p.2.1 * 2 ^ (e' - p.2.2) + 2 ^ (e' - (f (p.1 + 1) + 1)), e')
  have hf1 : ComputableIn (α := ℕ × ℕ × ℕ) O fun q => f (q.1 + 1) + 1 :=
    (Primrec.succ.computableIn.comp hf).comp
      (Primrec.succ.computableIn.comp ComputableIn.fst)
  have he' : ComputableIn (α := ℕ × ℕ × ℕ) O fun q => max q.2.2 (f (q.1 + 1) + 1) :=
    Primrec.nat_max.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair hf1)
  have hnum : ComputableIn (α := ℕ × ℕ × ℕ) O fun q =>
      q.2.1 * 2 ^ (max q.2.2 (f (q.1 + 1) + 1) - q.2.2) +
        2 ^ (max q.2.2 (f (q.1 + 1) + 1) - (f (q.1 + 1) + 1)) := by
    have hp1 := Primrec.nat_pow.computableIn.comp
      ((ComputableIn.const 2).pair (Primrec.nat_sub.computableIn.comp
        (he'.pair (ComputableIn.snd.comp ComputableIn.snd))))
    have hp2 := Primrec.nat_pow.computableIn.comp
      ((ComputableIn.const 2).pair (Primrec.nat_sub.computableIn.comp (he'.pair hf1)))
    exact Primrec.nat_add.computableIn.comp
      ((Primrec.nat_mul.computableIn.comp ((ComputableIn.fst.comp ComputableIn.snd).pair hp1)).pair
        hp2)
  have hh : ComputableIn₂ O h := (hnum.pair he').comp ComputableIn.snd
  refine (ComputableIn.nat_rec ComputableIn.id hg hh).of_eq fun n => congrArg Part.some ?_
  have hrec : ∀ m, Nat.rec (1, f 0 + 1) (fun k b => h n (k, b)) m =
      (speckerNum f m, speckerExp f m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => simp [h, ihm]
  exact hrec n

/-- If `f` is computable in `O`, then `speckerExp f` is computable in `O`. -/
theorem ComputableIn.speckerExp {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : ComputableIn O f) :
    ComputableIn O (speckerExp f) :=
  ComputableIn.snd.comp (computableIn_speckerNum_pair_speckerExp hf)

/-- If `f` is computable in `O`, then `speckerNum f` is computable in `O`. -/
theorem ComputableIn.speckerNum {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : ComputableIn O f) :
    ComputableIn O (speckerNum f) :=
  ComputableIn.fst.comp (computableIn_speckerNum_pair_speckerExp hf)

/-- If `f` is computable, then `speckerExp f` is computable. -/
theorem Computable.speckerExp {f : ℕ → ℕ} (hf : Computable f) : Computable (speckerExp f) :=
  computableIn_empty_iff.1 hf.computableIn.speckerExp

/-- If `f` is computable, then `speckerNum f` is computable. -/
theorem Computable.speckerNum {f : ℕ → ℕ} (hf : Computable f) : Computable (speckerNum f) :=
  computableIn_empty_iff.1 hf.computableIn.speckerNum

end

/-! ### Real limit and range-decision tail bound -/

namespace TauCeti

/-- The real limit `∑' i, (1 / 2 : ℝ) ^ (f i + 1)` of a Specker sequence. -/
noncomputable def speckerLimit (f : ℕ → ℕ) : ℝ :=
  ∑' i, (1 / 2 : ℝ) ^ (f i + 1)

/-- Characteristic equation for `speckerLimit`. -/
theorem speckerLimit_def (f : ℕ → ℕ) :
    speckerLimit f = ∑' i, (1 / 2 : ℝ) ^ (f i + 1) := (rfl)

end TauCeti

section
open TauCeti

/-- For an injective `f : ℕ → ℕ`, the Specker series `(1 / 2 : ℝ) ^ (f i + 1)` is summable. -/
theorem Function.Injective.summable_speckerTerm {f : ℕ → ℕ} (hf : Function.Injective f) :
    Summable fun i => (1 / 2 : ℝ) ^ (f i + 1) :=
  hasSum_half_pow_succ.summable.comp_injective hf

/-- Whenever the Specker series is summable, it sums to `speckerLimit f`. -/
theorem Summable.hasSum_speckerLimit {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) :
    HasSum (fun i => (1 / 2 : ℝ) ^ (f i + 1)) (speckerLimit f) :=
  hf.hasSum

/-- Whenever the Specker series is summable, the rational partial sums `speckerSum f n` converge
to `speckerLimit f`. -/
theorem Summable.tendsto_speckerSum {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) :
    Filter.Tendsto (fun n => (speckerSum f n : ℝ)) Filter.atTop (𝓝 (speckerLimit f)) := by
  have ht : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (f i + 1))
      Filter.atTop (𝓝 (speckerLimit f)) :=
    hf.hasSum_speckerLimit.tendsto_sum_nat
  have hcast : (fun n => (speckerSum f n : ℝ)) =
      fun n => ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (f i + 1) := by
    funext n
    simp [speckerSum_def]
  rw [hcast]
  exact ht.comp (Filter.tendsto_add_atTop_nat 1)

/-- Whenever the Specker series is summable, every partial sum `speckerSum f n` is strictly less
than `speckerLimit f`. -/
theorem Summable.speckerSum_lt_speckerLimit {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) (n : ℕ) :
    (speckerSum f n : ℝ) < speckerLimit f :=
  (Rat.cast_strictMono.comp (strictMono_speckerSum f)).gt_of_tendsto hf.tendsto_speckerSum n

/-- The Specker limit is strictly positive whenever the Specker series is summable. -/
theorem Summable.speckerLimit_pos {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) : 0 < speckerLimit f :=
  lt_trans (Rat.cast_pos.2 (speckerSum_pos f 0)) (hf.speckerSum_lt_speckerLimit 0)

/-- The Specker limit is at most `1` when `f` is injective. -/
theorem Function.Injective.speckerLimit_le_one {f : ℕ → ℕ} (hf : Function.Injective f) :
    speckerLimit f ≤ 1 :=
  le_of_tendsto hf.summable_speckerTerm.tendsto_speckerSum
    (Filter.Eventually.of_forall fun _ =>
      (Rat.cast_le.2 hf.injOn.speckerSum_le_one).trans_eq Rat.cast_one)

/-- Once the tail `speckerLimit f - speckerSum f n` is strictly below `2 ^ (-(m + 1))`, every
later index `i > n` satisfies `m < f i`. -/
theorem Summable.lt_of_speckerLimit_sub_speckerSum_lt {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) {n m i : ℕ}
    (h : speckerLimit f - (speckerSum f n : ℝ) < (1 / 2 : ℝ) ^ (m + 1)) (hni : n < i) :
    m < f i := by
  have hterm : (1 / 2 : ℝ) ^ (f i + 1) ≤ (speckerSum f i : ℝ) - (speckerSum f n : ℝ) := by
    have hq : (1 / 2 : ℝ) ^ (f i + 1) = (((1 / 2 : ℚ) ^ (f i + 1) : ℚ) : ℝ) := by norm_num
    rw [hq, ← Rat.cast_sub]
    exact Rat.cast_le.2 (pow_le_speckerSum_sub hni)
  have hlt : (1 / 2 : ℝ) ^ (f i + 1) < (1 / 2 : ℝ) ^ (m + 1) := by
    linarith [hf.speckerSum_lt_speckerLimit i]
  by_contra hle
  have hle' : f i + 1 ≤ m + 1 := Nat.succ_le_succ (not_lt.1 hle)
  have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (f i + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hle'
  linarith

/-- **Tail-bound criterion for range membership:** when the Specker series is summable and
`speckerLimit f - speckerSum f n < 2 ^ (-(m + 1))`, `m ∈ Set.range f` iff `m = f i` for some
`i ≤ n`. -/
theorem Summable.mem_range_iff_exists_le_of_speckerLimit_sub_lt {f : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) {n m : ℕ}
    (h : speckerLimit f - (speckerSum f n : ℝ) < (1 / 2 : ℝ) ^ (m + 1)) :
    m ∈ Set.range f ↔ ∃ i ≤ n, f i = m := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hin : i ≤ n
    · exact ⟨i, hin, rfl⟩
    · exact False.elim ((lt_irrefl (f i))
        (hf.lt_of_speckerLimit_sub_speckerSum_lt h (not_le.1 hin)))
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-! ### Dyadic truncation from the range oracle -/

namespace Set

/-- The `k`-bit binary numerator `∑_{j < k, j ∈ A} 2 ^ (k - 1 - j)` representing the first `k`
bits of `A : Set ℕ`. -/
noncomputable def dyadicNum (A : Set ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, A.indicator (fun j => 2 ^ (k - 1 - j)) j

/-- Characteristic equation for `Set.dyadicNum`. -/
theorem dyadicNum_def (A : Set ℕ) (k : ℕ) :
    A.dyadicNum k = ∑ j ∈ Finset.range k, A.indicator (fun j => 2 ^ (k - 1 - j)) j := (rfl)

/-- The `k`-th dyadic rational truncation `A.dyadicNum k / 2 ^ k` of `A : Set ℕ`. -/
noncomputable def dyadicApprox (A : Set ℕ) (k : ℕ) : ℚ :=
  (A.dyadicNum k : ℚ) / (2 ^ k : ℚ)

/-- Characteristic equation for `Set.dyadicApprox`. -/
theorem dyadicApprox_def (A : Set ℕ) (k : ℕ) :
    A.dyadicApprox k = (A.dyadicNum k : ℚ) / (2 ^ k : ℚ) := (rfl)

/-- Base case of `Set.dyadicNum`: the 0-bit dyadic numerator is `0`. -/
@[simp]
theorem dyadicNum_zero (A : Set ℕ) : A.dyadicNum 0 = 0 := by
  simp [dyadicNum]

/-- Recurrence for `Set.dyadicNum`: shifting left by one bit and adding `1` if `k ∈ A`. -/
@[simp]
theorem dyadicNum_succ (A : Set ℕ) (k : ℕ) :
    A.dyadicNum (k + 1) = 2 * A.dyadicNum k + A.indicator 1 k := by
  rw [dyadicNum, Finset.sum_range_succ, dyadicNum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.1 hj
    by_cases hjA : j ∈ A
    · have hexp : k - j = (k - 1 - j) + 1 := by omega
      simp only [Set.indicator_of_mem hjA, Nat.add_sub_cancel]
      rw [hexp, pow_succ']
    · simp [hjA]
  · by_cases hkA : k ∈ A <;> simp [hkA]

/-- Base case of `Set.dyadicApprox`: the 0-th dyadic truncation is `0`. -/
@[simp]
theorem dyadicApprox_zero (A : Set ℕ) : A.dyadicApprox 0 = 0 := by
  simp [dyadicApprox]

/-- `A.dyadicApprox k` equals `∑ j < k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j`. -/
theorem dyadicApprox_eq_sum (A : Set ℕ) (k : ℕ) :
    A.dyadicApprox k = ∑ j ∈ Finset.range k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j := by
  rw [dyadicApprox, dyadicNum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
  by_cases hjA : j ∈ A
  · simp only [Set.indicator_of_mem hjA, Nat.cast_pow, Nat.cast_ofNat]
    rw [show k - 1 - j = k - (j + 1) by omega, ← one_mul ((2 : ℚ) ^ (k - (j + 1))),
      mul_two_pow_sub_div_two_pow 1 hjlt, one_div_pow]
  · simp [hjA]

/-- Every `k`-bit dyadic numerator is strictly less than `2 ^ k`. -/
theorem dyadicNum_lt_two_pow (A : Set ℕ) (k : ℕ) : A.dyadicNum k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dyadicNum_succ, pow_succ']
    have hind : A.indicator 1 k ≤ 1 := by
      by_cases hk : k ∈ A <;> simp [hk]
    omega

/-- The dyadic truncations `A.dyadicApprox` satisfy the fast-Cauchy modulus
`|A.dyadicApprox k - A.dyadicApprox (k + i)| ≤ 2 ^ (-k)`. -/
theorem abs_dyadicApprox_sub_le (A : Set ℕ) (k i : ℕ) :
    |A.dyadicApprox k - A.dyadicApprox (k + i)| ≤ (1 / 2 : ℚ) ^ k := by
  rw [dyadicApprox_eq_sum, dyadicApprox_eq_sum]
  have hsub : Finset.range k ⊆ Finset.range (k + i) := Finset.range_mono (Nat.le_add_right k i)
  have hdiff :
      ∑ j ∈ Finset.range (k + i), A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j -
        ∑ j ∈ Finset.range k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j =
        ∑ j ∈ Finset.range (k + i) \ Finset.range k,
          A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j :=
    (Finset.sum_sdiff_eq_sub hsub).symm
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + i) \ Finset.range k,
      A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j :=
    Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _
  have htail :
      ∑ j ∈ Finset.range (k + i) \ Finset.range k,
          A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j ≤
        ∑ j ∈ Finset.range (k + i) \ Finset.range k, (1 / 2 : ℚ) ^ (j + 1) :=
    Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => by positivity) j
  have hgeom :
      ∑ j ∈ Finset.range (k + i) \ Finset.range k, (1 / 2 : ℚ) ^ (j + 1) =
        (1 / 2 : ℚ) ^ k - (1 / 2 : ℚ) ^ (k + i) := by
    rw [Finset.sum_sdiff_eq_sub hsub, sum_range_half_pow_succ, sum_range_half_pow_succ]
    ring
  have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + i) := by positivity
  rw [abs_sub_comm, abs_of_nonneg (by rwa [hdiff]), hdiff]
  linarith [htail, hgeom, hpos]

/-- `A.dyadicNum` is computable in the oracle `A.oracle`. -/
theorem computableIn_dyadicNum (A : Set ℕ) : ComputableIn {A.oracle} A.dyadicNum := by
  have hind : ComputableIn {A.oracle} (A.indicator (1 : ℕ → ℕ)) :=
    (Set.turingReducible_iff_computableIn_indicator (A := A) (O := A.oracle)).1 .rfl
  let hstep : ℕ → ℕ × ℕ → ℕ := fun _ p => 2 * p.2 + A.indicator 1 p.1
  have hh : ComputableIn₂ {A.oracle} hstep :=
    Primrec.nat_add.computableIn.comp
      ((Primrec.nat_mul.computableIn.comp
        ((ComputableIn.const 2).pair (ComputableIn.snd.comp ComputableIn.snd))).pair
        (hind.comp (ComputableIn.fst.comp ComputableIn.snd)))
  refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hh).of_eq fun k =>
    congrArg Part.some ?_
  have hrec : ∀ m, Nat.rec 0 (fun n b => hstep k (n, b)) m = A.dyadicNum m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => simp [hstep, ihm]
  exact hrec k

/-- For any `A : Set ℕ`, the dyadic truncations `A.dyadicApprox k` approximate the indicator
series `∑' j, A.indicator (fun j => (1 / 2 : ℝ) ^ (j + 1)) j` within `2 ^ (-k)`. -/
theorem abs_tsum_indicator_sub_dyadicApprox_le (A : Set ℕ) (k : ℕ) :
    |(∑' j, A.indicator (fun j => (1 / 2 : ℝ) ^ (j + 1)) j) - (A.dyadicApprox k : ℝ)| ≤
      (1 / 2 : ℝ) ^ k := by
  let g : ℕ → ℝ := A.indicator (fun j => (1 / 2 : ℝ) ^ (j + 1))
  have hgsum : Summable g := hasSum_half_pow_succ.summable.indicator A
  have hcast : (A.dyadicApprox k : ℝ) = ∑ j ∈ Finset.range k, g j := by
    rw [A.dyadicApprox_eq_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A <;> simp [g, hj]
  have hbound : ∀ j, ‖g j‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := fun j => by
    have hnonneg : 0 ≤ g j := Set.indicator_nonneg (fun _ _ => by positivity) j
    rw [Real.norm_of_nonneg hnonneg, ← pow_succ']
    exact Set.indicator_le_self' (fun _ _ => by positivity) j
  have hnorm := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) hbound hgsum.hasSum k
  have hrhs : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) = (1 / 2 : ℝ) ^ k := by ring
  rw [Real.norm_eq_abs, abs_sub_comm, ← hcast, hrhs] at hnorm
  exact hnorm

end Set

/-- For an injective `f : ℕ → ℕ`,
`speckerLimit f = ∑' j, (Set.range f).indicator (fun j => (1 / 2 : ℝ) ^ (j + 1)) j`. -/
theorem Function.Injective.speckerLimit_eq_tsum_indicator {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    speckerLimit f = ∑' j, (Set.range f).indicator (fun j => (1 / 2 : ℝ) ^ (j + 1)) j :=
  (tsum_range (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) hf).symm.trans
    (tsum_subtype (Set.range f) fun j => (1 / 2 : ℝ) ^ (j + 1))

/-- For an injective `f : ℕ → ℕ`, the dyadic truncations `(Set.range f).dyadicApprox k`
approximate `speckerLimit f` within `2 ^ (-k)`. -/
theorem Function.Injective.abs_speckerLimit_sub_dyadicApprox_le {f : ℕ → ℕ}
    (hf : Function.Injective f) (k : ℕ) :
    |speckerLimit f - ((Set.range f).dyadicApprox k : ℝ)| ≤ (1 / 2 : ℝ) ^ k := by
  rw [hf.speckerLimit_eq_tsum_indicator]
  exact (Set.range f).abs_tsum_indicator_sub_dyadicApprox_le k

/-- For an injective `f : ℕ → ℕ`, `speckerSum f` converges to the dyadic approximation sequence
`(Set.range f).dyadicApprox` in the sense of `CodedRealSeq.ConvergesTo`. -/
theorem Function.Injective.forall_exists_speckerSum_sub_dyadicApprox_le {f : ℕ → ℕ}
    (hf : Function.Injective f) {p : ℕ} (hp : 0 < p) :
    ∃ N : ℕ, ∀ i m : ℕ,
      |speckerSum f (N + i) - (Set.range f).dyadicApprox m| ≤
        1 / (p : ℚ) + 2 / (2 : ℚ) ^ m := by
  have hp_pos : (0 : ℝ) < (1 / (p : ℝ)) := by positivity
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.1 hf.summable_speckerTerm.tendsto_speckerSum (1 / (p : ℝ)) hp_pos
  refine ⟨N, fun i m => ?_⟩
  have hNi : |(speckerSum f (N + i) : ℝ) - speckerLimit f| < 1 / (p : ℝ) := by
    simpa [Real.dist_eq] using hN (N + i) (Nat.le_add_right N i)
  have hm := hf.abs_speckerLimit_sub_dyadicApprox_le m
  have hreal : |(speckerSum f (N + i) : ℝ) - ((Set.range f).dyadicApprox m : ℝ)| ≤
      1 / (p : ℝ) + 2 / (2 : ℝ) ^ m := by
    calc |(speckerSum f (N + i) : ℝ) - ((Set.range f).dyadicApprox m : ℝ)|
        ≤ |(speckerSum f (N + i) : ℝ) - speckerLimit f| +
            |speckerLimit f - ((Set.range f).dyadicApprox m : ℝ)| := abs_sub_le _ _ _
      _ ≤ 1 / (p : ℝ) + (1 / 2 : ℝ) ^ m := by linarith
      _ ≤ 1 / (p : ℝ) + 2 / (2 : ℝ) ^ m := by
        rw [one_div_pow]
        gcongr
        norm_num
  have hq : (((|speckerSum f (N + i) - (Set.range f).dyadicApprox m| : ℚ)) : ℝ) ≤
      (((1 / (p : ℚ) + 2 / (2 : ℚ) ^ m : ℚ)) : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using hreal
  exact Rat.cast_le.1 hq

/-! ### Effective rational approximations decide `Set.range f` -/

private abbrev searchPred (f pos neg den : ℕ → ℕ) (m N : ℕ) : Prop :=
  pos (m + 3) * 2 ^ (m + 2 + speckerExp f N) <
    speckerNum f N * den (m + 3) * 2 ^ (m + 2) +
      neg (m + 3) * 2 ^ (m + 2 + speckerExp f N) +
      den (m + 3) * 2 ^ speckerExp f N

private theorem searchPred_iff_lt (f pos neg den : ℕ → ℕ) (m N : ℕ) (hden : 0 < den (m + 3)) :
    searchPred f pos neg den m N ↔
      (((pos (m + 3) : ℝ) - (neg (m + 3) : ℝ)) / (den (m + 3) : ℝ)) -
        (1 / 2 : ℝ) ^ (m + 2) < (speckerSum f N : ℝ) := by
  have hcast : searchPred f pos neg den m N ↔
      (pos (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2 + speckerExp f N) <
        (speckerNum f N : ℝ) * (den (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2) +
          (neg (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2 + speckerExp f N) +
          (den (m + 3) : ℝ) * (2 : ℝ) ^ speckerExp f N := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have hdenR : (0 : ℝ) < (den (m + 3) : ℝ) := Nat.cast_pos.2 hden
  have hsum : (speckerSum f N : ℝ) = (speckerNum f N : ℝ) / (2 : ℝ) ^ speckerExp f N := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) (speckerNum_div_two_pow_eq_speckerSum f N).symm
  rw [hsum, sub_lt_iff_lt_add, div_lt_iff₀ hdenR, sub_lt_iff_lt_add]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (m + 2 + speckerExp f N) := by positivity
  have hpow : (2 : ℝ) ^ (m + 2 + speckerExp f N) =
      (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ speckerExp f N := pow_add _ _ _
  have h12 : (1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2 + speckerExp f N) =
      (2 : ℝ) ^ speckerExp f N := by
    rw [hpow, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hnum : (speckerNum f N : ℝ) / (2 : ℝ) ^ speckerExp f N *
      (2 : ℝ) ^ (m + 2 + speckerExp f N) =
      (speckerNum f N : ℝ) * (2 : ℝ) ^ (m + 2) := by
    rw [hpow]
    field_simp
  have hrhs_eq :
      (((speckerNum f N : ℝ) / (2 : ℝ) ^ speckerExp f N + (1 / 2 : ℝ) ^ (m + 2)) *
          (den (m + 3) : ℝ) + (neg (m + 3) : ℝ)) * (2 : ℝ) ^ (m + 2 + speckerExp f N) =
        (speckerNum f N : ℝ) * (den (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2) +
          (neg (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2 + speckerExp f N) +
          (den (m + 3) : ℝ) * (2 : ℝ) ^ speckerExp f N := by
    calc _ = (den (m + 3) : ℝ) * ((speckerNum f N : ℝ) / (2 : ℝ) ^ speckerExp f N *
            (2 : ℝ) ^ (m + 2 + speckerExp f N)) +
          (den (m + 3) : ℝ) * ((1 / 2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2 + speckerExp f N)) +
          (neg (m + 3) : ℝ) * (2 : ℝ) ^ (m + 2 + speckerExp f N) := by ring
      _ = _ := by rw [hnum, h12]; ring
  conv_rhs => rw [← mul_lt_mul_iff_left₀ hp, hrhs_eq]

private theorem exists_searchPred {f pos neg den : ℕ → ℕ}
    (hf : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) (hden_pos : ∀ k, 0 < den k)
    (happrox : ∀ k, |speckerLimit f - (((pos k : ℝ) - (neg k : ℝ)) / (den k : ℝ))| ≤
      (1 / 2 : ℝ) ^ k) (m : ℕ) : ∃ N, searchPred f pos neg den m N := by
  let qm : ℝ := ((pos (m + 3) : ℝ) - (neg (m + 3) : ℝ)) / (den (m + 3) : ℝ)
  have hqm : qm - (1 / 2 : ℝ) ^ (m + 2) < speckerLimit f := by
    have h1 := (abs_sub_le_iff.1 (happrox (m + 3))).2
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
    have h2 : (1 / 2 : ℝ) ^ (m + 3) < (1 / 2 : ℝ) ^ (m + 2) := by
      rw [pow_succ]; linarith
    linarith
  obtain ⟨N, hN⟩ := (hf.tendsto_speckerSum.eventually_const_lt hqm).exists
  exact ⟨N, (searchPred_iff_lt f pos neg den m N (hden_pos (m + 3))).2 hN⟩

private theorem computableIn₂_searchPred {O : Set (ℕ →. ℕ)} {f pos neg den : ℕ → ℕ}
    (hf : ComputableIn O f) (hpos : ComputableIn O pos) (hneg : ComputableIn O neg)
    (hden : ComputableIn O den) :
    ComputableIn₂ O fun m N => decide (searchPred f pos neg den m N) := by
  have hm3 : ComputableIn (α := ℕ × ℕ) O fun q => q.1 + 3 :=
    Primrec.succ.computableIn.comp (Primrec.succ.computableIn.comp
      (Primrec.succ.computableIn.comp ComputableIn.fst))
  have hm2 : ComputableIn (α := ℕ × ℕ) O fun q => q.1 + 2 :=
    Primrec.succ.computableIn.comp (Primrec.succ.computableIn.comp ComputableIn.fst)
  have hexp : ComputableIn (α := ℕ × ℕ) O fun q => speckerExp f q.2 :=
    hf.speckerExp.comp ComputableIn.snd
  have hnum : ComputableIn (α := ℕ × ℕ) O fun q => speckerNum f q.2 :=
    hf.speckerNum.comp ComputableIn.snd
  have hpowExp : ComputableIn (α := ℕ × ℕ) O fun q => 2 ^ speckerExp f q.2 :=
    Primrec.nat_pow.computableIn.comp ((ComputableIn.const 2).pair hexp)
  have hpowBig : ComputableIn (α := ℕ × ℕ) O fun q => 2 ^ (q.1 + 2 + speckerExp f q.2) :=
    Primrec.nat_pow.computableIn.comp
      ((ComputableIn.const 2).pair (Primrec.nat_add.computableIn.comp (hm2.pair hexp)))
  have hpowM2 : ComputableIn (α := ℕ × ℕ) O fun q => 2 ^ (q.1 + 2) :=
    Primrec.nat_pow.computableIn.comp ((ComputableIn.const 2).pair hm2)
  have hlhs : ComputableIn (α := ℕ × ℕ) O fun q =>
      pos (q.1 + 3) * 2 ^ (q.1 + 2 + speckerExp f q.2) :=
    Primrec.nat_mul.computableIn.comp ((hpos.comp hm3).pair hpowBig)
  have hr1 : ComputableIn (α := ℕ × ℕ) O fun q =>
      speckerNum f q.2 * den (q.1 + 3) * 2 ^ (q.1 + 2) :=
    Primrec.nat_mul.computableIn.comp
      ((Primrec.nat_mul.computableIn.comp (hnum.pair (hden.comp hm3))).pair hpowM2)
  have hr2 : ComputableIn (α := ℕ × ℕ) O fun q =>
      neg (q.1 + 3) * 2 ^ (q.1 + 2 + speckerExp f q.2) :=
    Primrec.nat_mul.computableIn.comp ((hneg.comp hm3).pair hpowBig)
  have hr3 : ComputableIn (α := ℕ × ℕ) O fun q => den (q.1 + 3) * 2 ^ speckerExp f q.2 :=
    Primrec.nat_mul.computableIn.comp ((hden.comp hm3).pair hpowExp)
  have hrhs := Primrec.nat_add.computableIn.comp
    ((Primrec.nat_add.computableIn.comp (hr1.pair hr2)).pair hr3)
  exact (Primrec.nat_lt.decide.computableIn.comp (hlhs.pair hrhs)).of_eq fun q => rfl

private theorem computableIn_decide_exists_le_eq {O : Set (ℕ →. ℕ)} {f bound : ℕ → ℕ}
    (hf : ComputableIn O f) (hbound : ComputableIn O bound) :
    ComputableIn O fun m => decide (∃ i ≤ bound m, f i = m) := by
  have hlist : ComputableIn O fun m => (List.range (bound m + 1)).map f :=
    (ComputableIn₂.list_range_map (f := fun (_ : ℕ) i => f i)
      (hf.comp ComputableIn.snd)).comp
      (ComputableIn.id.pair (Primrec.succ.computableIn.comp hbound))
  exact (Primrec.eq.exists_mem_list.decide.computableIn.comp (hlist.pair ComputableIn.id)).of_eq
    fun m => congrArg Part.some <| decide_eq_decide.2 (by simp)

/-- **Range decision from effective approximation:** if `(1 / 2 : ℝ) ^ (f i + 1)` is summable,
`f : ℕ → ℕ` is `O`-computable, and an `O`-computable rational sequence `(pos k - neg k) / den k`
approximates `speckerLimit f` within `2 ^ (-k)`, then `Set.range f` has an `O`-computable
characteristic Boolean function. -/
theorem Summable.exists_computableIn_bool_mem_range_of_approx {O : Set (ℕ →. ℕ)}
    {f pos neg den : ℕ → ℕ} (hf_sum : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1))
    (hf : ComputableIn O f) (hpos : ComputableIn O pos) (hneg : ComputableIn O neg)
    (hden : ComputableIn O den) (hden_pos : ∀ k, 0 < den k)
    (happrox : ∀ k, |speckerLimit f - (((pos k : ℝ) - (neg k : ℝ)) / (den k : ℝ))| ≤
      (1 / 2 : ℝ) ^ k) :
    ∃ b : ℕ → Bool, ComputableIn O b ∧ ∀ m, b m = true ↔ m ∈ Set.range f := by
  have hex : ∀ m, ∃ N, searchPred f pos neg den m N :=
    exists_searchPred hf_sum hden_pos happrox
  have hfind : ComputableIn O fun m => Nat.find (hex m) :=
    ComputableIn.find (computableIn₂_searchPred hf hpos hneg hden) hex
  refine ⟨fun m => decide (∃ i ≤ Nat.find (hex m), f i = m),
    computableIn_decide_exists_le_eq hf hfind, fun m => ?_⟩
  have hN := (searchPred_iff_lt f pos neg den m _ (hden_pos (m + 3))).1 (Nat.find_spec (hex m))
  have htail : speckerLimit f - (speckerSum f (Nat.find (hex m)) : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 : speckerLimit f - (((pos (m + 3) : ℝ) - (neg (m + 3) : ℝ)) / (den (m + 3) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (m + 3) := (abs_sub_le_iff.1 (happrox (m + 3))).1
    have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hsum_pow : (1 / 2 : ℝ) ^ (m + 3) + (1 / 2 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ (m + 1) := by
      rw [pow_succ _ (m + 2), pow_succ _ (m + 1)]
      linarith
    linarith
  rw [decide_eq_true_eq, ← hf_sum.mem_range_iff_exists_le_of_speckerLimit_sub_lt htail]

/-- Oracle specialization of `Summable.exists_computableIn_bool_mem_range_of_approx`: if
`(1 / 2 : ℝ) ^ (f i + 1)` is summable and both `f` and an effective rational approximation to
`speckerLimit f` are computable in `Z.oracle`, then `Set.range f` is Turing reducible to
`Z.oracle`. -/
theorem Summable.turingReducible_range_of_approx {Z : Set ℕ} {f pos neg den : ℕ → ℕ}
    (hf_sum : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) (hf : ComputableIn {Z.oracle} f)
    (hpos : ComputableIn {Z.oracle} pos) (hneg : ComputableIn {Z.oracle} neg)
    (hden : ComputableIn {Z.oracle} den) (hden_pos : ∀ k, 0 < den k)
    (happrox : ∀ k, |speckerLimit f - (((pos k : ℝ) - (neg k : ℝ)) / (den k : ℝ))| ≤
      (1 / 2 : ℝ) ^ k) :
    TuringReducible (Set.range f).oracle Z.oracle :=
  TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.1 <|
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2 <|
      hf_sum.exists_computableIn_bool_mem_range_of_approx hf hpos hneg hden hden_pos happrox

/-- Unrelativized specialization of `Summable.exists_computableIn_bool_mem_range_of_approx`. -/
theorem Summable.computablePred_mem_range_of_approx {f pos neg den : ℕ → ℕ}
    (hf_sum : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) (hf : Computable f)
    (hpos : Computable pos) (hneg : Computable neg) (hden : Computable den)
    (hden_pos : ∀ k, 0 < den k)
    (happrox : ∀ k, |speckerLimit f - (((pos k : ℝ) - (neg k : ℝ)) / (den k : ℝ))| ≤
      (1 / 2 : ℝ) ^ k) :
    ComputablePred (· ∈ Set.range f) :=
  TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.1 <|
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2 <|
      hf_sum.exists_computableIn_bool_mem_range_of_approx hf.computableIn hpos.computableIn
        hneg.computableIn hden.computableIn hden_pos happrox

/-! ### `DistLeInv` bridge for coded real convergence -/

private theorem summable_speckerTerm_of_distLeInv {f : ℕ → ℕ} {q : ℕ → ℚ}
    (hconv : ∀ p : ℕ, 0 < p →
      ∃ N : ℕ, ∀ i m : ℕ, |speckerSum f (N + i) - q m| ≤ 1 / (p : ℚ) + 2 / (2 : ℚ) ^ m) :
    Summable fun i => (1 / 2 : ℝ) ^ (f i + 1) := by
  obtain ⟨N, hN⟩ := hconv 1 Nat.one_pos
  refine summable_of_sum_range_le (c := (q 0 : ℝ) + 3) (fun _ => by positivity) fun k => ?_
  have hle : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (f i + 1) ≤ (speckerSum f (N + k) : ℝ) := by
    have hcast : (speckerSum f (N + k) : ℝ) =
        ∑ i ∈ Finset.range (N + k + 1), (1 / 2 : ℝ) ^ (f i + 1) := by
      simp [speckerSum_def]
    rw [hcast]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => by positivity
  have hbd : |speckerSum f (N + k) - q 0| ≤ 3 :=
    (hN k 0).trans_eq (by norm_num)
  have hbdR : |(speckerSum f (N + k) : ℝ) - (q 0 : ℝ)| ≤ 3 := by
    exact_mod_cast hbd
  linarith [(abs_sub_le_iff.1 hbdR).1]

end

namespace TauCeti

/-- If `speckerSum f` converges to a rational sequence `q` with error `1 / p + 2 / 2 ^ m`
(the `CodedReal.DistLeInv` modulus), then `|speckerLimit f - q m| ≤ 2 / 2 ^ m` for every `m`. -/
theorem abs_speckerLimit_sub_le_two_div_pow_of_distLeInv {f : ℕ → ℕ} {q : ℕ → ℚ}
    (hconv : ∀ p : ℕ, 0 < p →
      ∃ N : ℕ, ∀ i m : ℕ, |speckerSum f (N + i) - q m| ≤ 1 / (p : ℚ) + 2 / (2 : ℚ) ^ m)
    (m : ℕ) :
    |speckerLimit f - (q m : ℝ)| ≤ 2 / (2 : ℝ) ^ m := by
  have hf_sum := summable_speckerTerm_of_distLeInv hconv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hconv (p + 1) (Nat.succ_pos p)
  have ht : Filter.Tendsto (fun i => |(speckerSum f (N + i) : ℝ) - (q m : ℝ)|)
      Filter.atTop (𝓝 |speckerLimit f - (q m : ℝ)|) := by
    simpa [Function.comp_def, Nat.add_comm N] using
      ((hf_sum.tendsto_speckerSum.comp (Filter.tendsto_add_atTop_nat N)).sub_const
        (q m : ℝ)).abs
  have hbound : ∀ i, |(speckerSum f (N + i) : ℝ) - (q m : ℝ)| ≤
      1 / ((p : ℝ) + 1) + 2 / (2 : ℝ) ^ m := by
    intro i
    simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      Rat.cast_le (K := ℝ).2 (hN i m)
  have hle : |speckerLimit f - (q m : ℝ)| ≤ 1 / ((p : ℝ) + 1) + 2 / (2 : ℝ) ^ m :=
    le_of_tendsto ht (Filter.Eventually.of_forall hbound)
  linarith

end TauCeti

section
open TauCeti

/-- `DistLeInv`-modulus version of `Summable.exists_computableIn_bool_mem_range_of_approx`,
directly matching coded Cauchy convergence in `ω`-models without assuming injectivity of `f`. -/
theorem ComputableIn.exists_computableIn_bool_mem_range_of_distLeInv {O : Set (ℕ →. ℕ)}
    {f pos neg den : ℕ → ℕ} (hf : ComputableIn O f) (hpos : ComputableIn O pos)
    (hneg : ComputableIn O neg) (hden : ComputableIn O den) (hden_pos : ∀ k, 0 < den k)
    (hconv : ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
      |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
        1 / (p : ℚ) + 2 / (2 : ℚ) ^ m) :
    ∃ b : ℕ → Bool, ComputableIn O b ∧ ∀ m, b m = true ↔ m ∈ Set.range f := by
  have hf_sum := summable_speckerTerm_of_distLeInv hconv
  have hshift : ComputableIn O Nat.succ := Primrec.succ.computableIn
  refine hf_sum.exists_computableIn_bool_mem_range_of_approx hf (hpos.comp hshift)
    (hneg.comp hshift) (hden.comp hshift) (fun k => hden_pos (k + 1)) fun k => ?_
  have hdist := abs_speckerLimit_sub_le_two_div_pow_of_distLeInv hconv (k + 1)
  have heq : (2 : ℝ) / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
    rw [pow_succ', one_div, inv_pow, ← one_div]
    ring
  simpa [heq] using hdist

/-- Oracle specialization of `ComputableIn.exists_computableIn_bool_mem_range_of_distLeInv`. -/
theorem ComputableIn.turingReducible_range_of_distLeInv {Z : Set ℕ} {f pos neg den : ℕ → ℕ}
    (hf : ComputableIn {Z.oracle} f) (hpos : ComputableIn {Z.oracle} pos)
    (hneg : ComputableIn {Z.oracle} neg) (hden : ComputableIn {Z.oracle} den)
    (hden_pos : ∀ k, 0 < den k)
    (hconv : ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
      |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
        1 / (p : ℚ) + 2 / (2 : ℚ) ^ m) :
    TuringReducible (Set.range f).oracle Z.oracle :=
  TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.1 <|
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2 <|
      hf.exists_computableIn_bool_mem_range_of_distLeInv hpos hneg hden hden_pos hconv

/-- Unrelativized specialization of
`ComputableIn.exists_computableIn_bool_mem_range_of_distLeInv`. -/
theorem Computable.computablePred_mem_range_of_distLeInv {f pos neg den : ℕ → ℕ}
    (hf : Computable f) (hpos : Computable pos) (hneg : Computable neg) (hden : Computable den)
    (hden_pos : ∀ k, 0 < den k)
    (hconv : ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
      |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
        1 / (p : ℚ) + 2 / (2 : ℚ) ^ m) :
    ComputablePred (· ∈ Set.range f) :=
  TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.1 <|
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2 <|
      hf.computableIn.exists_computableIn_bool_mem_range_of_distLeInv hpos.computableIn
        hneg.computableIn hden.computableIn hden_pos hconv

/-! ### Relativized and unrelativized Specker theorems -/

/-- No `Z`-computable rational sequence approximates `speckerLimit f` within `2 ^ (-k)` when `f`
is a `Z`-computable enumeration of `Z.jump` with summable Specker series. -/
theorem Summable.not_exists_computableIn_approx_of_range_jump {Z : Set ℕ} {f : ℕ → ℕ}
    (hf_sum : Summable fun i => (1 / 2 : ℝ) ^ (f i + 1)) (hf : ComputableIn {Z.oracle} f)
    (hrange : Set.range f = Z.jump) :
    ¬ ∃ pos neg den : ℕ → ℕ,
      ComputableIn {Z.oracle} pos ∧ ComputableIn {Z.oracle} neg ∧ ComputableIn {Z.oracle} den ∧
        (∀ k, 0 < den k) ∧
        ∀ k, |speckerLimit f - (((pos k : ℝ) - (neg k : ℝ)) / (den k : ℝ))| ≤ (1 / 2 : ℝ) ^ k := by
  rintro ⟨pos, neg, den, hpos, hneg, hden, hden_pos, happrox⟩
  have hred := hf_sum.turingReducible_range_of_approx hf hpos hneg hden hden_pos happrox
  rw [hrange] at hred
  exact Z.not_jump_turingReducible hred

/-- `speckerSum f` has no `Z`-computable limit represented by rational
approximants satisfying the modulus `1 / p + 2 / 2 ^ m` when `f` is a
`Z`-computable enumeration of `Z.jump`. -/
theorem ComputableIn.not_exists_computableIn_distLeInv_of_range_jump {Z : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {Z.oracle} f) (hrange : Set.range f = Z.jump) :
    ¬ ∃ pos neg den : ℕ → ℕ,
      ComputableIn {Z.oracle} pos ∧ ComputableIn {Z.oracle} neg ∧ ComputableIn {Z.oracle} den ∧
        (∀ k, 0 < den k) ∧
        ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
          |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
            1 / (p : ℚ) + 2 / (2 : ℚ) ^ m := by
  rintro ⟨pos, neg, den, hpos, hneg, hden, hden_pos, hconv⟩
  have hred := hf.turingReducible_range_of_distLeInv hpos hneg hden hden_pos hconv
  rw [hrange] at hred
  exact Z.not_jump_turingReducible hred

/-- **Relativized Specker theorem:** for any `Z : Set ℕ`, there exists an injective `Z`-computable
enumeration `f : ℕ → ℕ` of `Z.jump` such that `speckerSum f` has no `Z`-computable limit
represented by rational approximants satisfying the modulus `1 / p + 2 / 2 ^ m`. -/
theorem Set.exists_specker_computableIn_no_computableIn_limit (Z : Set ℕ) :
    ∃ f : ℕ → ℕ, ComputableIn {Z.oracle} f ∧ Function.Injective f ∧ Set.range f = Z.jump ∧
      ¬ ∃ pos neg den : ℕ → ℕ,
        ComputableIn {Z.oracle} pos ∧ ComputableIn {Z.oracle} neg ∧
          ComputableIn {Z.oracle} den ∧ (∀ k, 0 < den k) ∧
          ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
            |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
              1 / (p : ℚ) + 2 / (2 : ℚ) ^ m := by
  obtain ⟨f, hf, hf_inj, hrange⟩ := Z.exists_injective_computableIn_range_jump
  exact ⟨f, hf, hf_inj, hrange, hf.not_exists_computableIn_distLeInv_of_range_jump hrange⟩

end

namespace TauCeti

/-- **Specker's theorem:** there exists an injective computable enumeration `f : ℕ → ℕ` of
`(∅ : Set ℕ).jump` such that `speckerSum f` has no computable limit represented by rational
approximants satisfying the modulus `1 / p + 2 / 2 ^ m`. -/
theorem exists_specker_computable_no_computable_limit :
    ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ Set.range f = (∅ : Set ℕ).jump ∧
      ¬ ∃ pos neg den : ℕ → ℕ,
        Computable pos ∧ Computable neg ∧ Computable den ∧ (∀ k, 0 < den k) ∧
          ∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ i m : ℕ,
            |speckerSum f (N + i) - (((pos m : ℚ) - (neg m : ℚ)) / (den m : ℚ))| ≤
              1 / (p : ℚ) + 2 / (2 : ℚ) ^ m := by
  obtain ⟨f, hf, hf_inj, hrange, hno⟩ :=
    (∅ : Set ℕ).exists_specker_computableIn_no_computableIn_limit
  refine ⟨f, computableIn_empty_iff.1 (by simpa using hf), hf_inj, hrange, ?_⟩
  rintro ⟨pos, neg, den, hpos, hneg, hden, hden_pos, hconv⟩
  exact hno ⟨pos, neg, den, Set.oracle_empty ▸ hpos.computableIn,
    Set.oracle_empty ▸ hneg.computableIn, Set.oracle_empty ▸ hden.computableIn, hden_pos, hconv⟩

end TauCeti
