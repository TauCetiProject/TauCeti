/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Analysis.Convex.Majorization.Entropy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Convex.StdSimplex.Dense
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.NumberTheory.ArithmeticFunction.ErdosKataiMate

/-!
# Composite distributions, rational density, and Faddeev's theorem

A finite probability distribution on `ι` is a function `p : ι → ℝ` belonging to the range of the
weight map of `Convexity.StdSimplex ℝ ι`, meaning `0 ≤ p i` for all `i` and `∑ i, p i = 1`
(`TauCeti.Entropy.IsDistribution`). Given outer weights `w : Fin n → ℝ` and inner blocks
`p : (i : Fin n) → Fin (k i) → ℝ`, the composite vector `TauCeti.Entropy.composite w p` on
`Fin (∑ i, k i)` places `w i * p i j` at `finSigmaFinEquiv ⟨i, j⟩`, and the tensor product
`TauCeti.Entropy.tensorDist w p` on `Fin (n * k)` places `w i * p j` at `finProdFinEquiv (i, j)`.

Reusing `TauCeti.entropy` from `TauCeti.Analysis.Convex.Majorization.Entropy` and the rational
simplex density from `TauCeti.Analysis.Convex.StdSimplex.Dense`, this file proves the chain rule
for Shannon entropy, the density of distributions with positive rational entries, and Faddeev's
axiomatic characterization of Shannon entropy in its symmetry-free chain-rule form.

## Main definitions

* `TauCeti.Entropy.IsDistribution`: probability distributions on `ι` as standard-simplex weights.
* `TauCeti.Entropy.composite`: the lexicographic composite `w ∘ (p¹, …, pⁿ)` on `Fin (∑ i, k i)`.
* `TauCeti.Entropy.tensorDist`: the lexicographic tensor product `w ⊗ p` on `Fin (n * k)`.

## Main results

* `TauCeti.Entropy.entropy_composite`: the chain rule
  `entropy (composite w p) = entropy w + ∑ i, w i * entropy (p i)` for arbitrary real weights `w`
  and blocks `p i` summing to `1`.
* `TauCeti.Entropy.entropy_tensorDist`: additivity
  `entropy (tensorDist w p) = entropy w + entropy p` for vectors summing to `1`.
* `TauCeti.Entropy.setOf_isDistribution_subset_closure_rat`: every distribution on a finite type
  lies in the closure of the distributions with positive rational entries.
* `TauCeti.Entropy.entropy_characterization`: **Faddeev's theorem** (chain-rule form without
  symmetry): a sequence `I : (n : ℕ) → (Fin n → ℝ) → ℝ` is continuous on every simplex and obeys
  the composite chain rule if and only if `I n p = c * entropy p` on all distributions for some
  constant `c : ℝ`.

## References

* T. Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021,
  Proposition 2.2.8, Lemma 1.2.4, and Theorem 2.5.1.
* D. K. Faddeev, *On the concept of entropy of a finite probabilistic scheme*, Uspekhi Mat. Nauk
  11 (1956), 227–231.
-/

public section

open Filter Finset Set
open scoped Topology

namespace TauCeti.Entropy

section Distributions

variable {ι : Type*}

/-- A vector `p : ι → ℝ` is a probability distribution if it is the weight vector of a point of
`Convexity.StdSimplex ℝ ι`; for finite `ι`, this means its entries are nonnegative and sum to
`1`. -/
def IsDistribution (p : ι → ℝ) : Prop :=
  p ∈ Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights

/-- On a finite type, `IsDistribution p` holds exactly when every entry is nonnegative and the
entries sum to `1`. -/
theorem isDistribution_iff [Fintype ι] {p : ι → ℝ} :
    IsDistribution p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every entry of a distribution is nonnegative. -/
theorem IsDistribution.nonneg {p : ι → ℝ} (hp : IsDistribution p) (i : ι) : 0 ≤ p i := by
  obtain ⟨s, rfl⟩ := hp
  exact s.nonneg i

/-- A type carrying a distribution is nonempty. -/
theorem IsDistribution.nonempty {p : ι → ℝ} (hp : IsDistribution p) : Nonempty ι := by
  obtain ⟨s, rfl⟩ := hp
  exact s.nonempty

/-- The entries of a distribution on a finite type sum to `1`. -/
theorem IsDistribution.sum_eq_one [Fintype ι] {p : ι → ℝ} (hp : IsDistribution p) :
    ∑ i, p i = 1 :=
  (isDistribution_iff.mp hp).right

/-- Every entry of a distribution is at most `1`. -/
theorem IsDistribution.le_one {p : ι → ℝ} (hp : IsDistribution p) (i : ι) :
    p i ≤ 1 := by
  obtain ⟨s, rfl⟩ := hp
  dsimp only
  by_cases hi : i ∈ s.weights.support
  · exact s.total ▸ single_le_sum (fun j _ ↦ s.nonneg j) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact zero_le_one

/-- The uniform distribution on a finite nonempty type. -/
theorem isDistribution_uniform (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsDistribution (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  refine isDistribution_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  simp

/-- The uniform distribution on `Fin n` for `0 < n`. -/
theorem isDistribution_uniform_fin {n : ℕ} (hn : 0 < n) :
    IsDistribution (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  refine isDistribution_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [mul_inv_cancel₀ hne]

/-- Every point mass `Pi.single i 1` is a distribution. -/
theorem isDistribution_single [DecidableEq ι] (i : ι) :
    IsDistribution (Pi.single i (1 : ℝ)) :=
  Convexity.StdSimplex.pi_single_mem_range_toFun_comp_weights i

/-- Reindexing a distribution along an equivalence yields a distribution. -/
theorem IsDistribution.comp_equiv [Finite ι] {κ : Type*} (e : κ ≃ ι) {p : ι → ℝ}
    (hp : IsDistribution p) : IsDistribution (p ∘ e) := by
  cases nonempty_fintype ι
  have : Finite κ := Finite.of_equiv ι e.symm
  cases nonempty_fintype κ
  exact isDistribution_iff.mpr ⟨fun i ↦ hp.nonneg (e i), (e.sum_comp p).trans hp.sum_eq_one⟩

end Distributions

section Composite

/-- The composite distribution `w ∘ (p¹, …, pⁿ)` on `Fin (∑ i, k i)`, whose entry at the
lexicographic position of `(i, j)` is `w i * p i j`. -/
def composite {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ) :
    Fin (∑ i, k i) → ℝ :=
  fun m ↦ w (finSigmaFinEquiv.symm m).fst *
    p (finSigmaFinEquiv.symm m).fst (finSigmaFinEquiv.symm m).snd

/-- Evaluating `composite w p` at `finSigmaFinEquiv s` gives `w s.fst * p s.fst s.snd`. -/
@[simp] theorem composite_finSigmaFinEquiv {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ)
    (p : (i : Fin n) → Fin (k i) → ℝ) (s : Σ i : Fin n, Fin (k i)) :
    composite w p (finSigmaFinEquiv s) = w s.fst * p s.fst s.snd := by
  dsimp only [composite]
  rw [Equiv.symm_apply_apply]

/-- The tensor product `w ⊗ p` on `Fin (n * k)`, whose entry at the lexicographic position of
`(i, j)` is `w i * p j`. -/
def tensorDist {n k : ℕ} (w : Fin n → ℝ) (p : Fin k → ℝ) : Fin (n * k) → ℝ :=
  fun m ↦ w (finProdFinEquiv.symm m).fst * p (finProdFinEquiv.symm m).snd

/-- Evaluating `tensorDist w p` at `finProdFinEquiv x` gives `w x.fst * p x.snd`. -/
@[simp] theorem tensorDist_finProdFinEquiv {n k : ℕ} (w : Fin n → ℝ) (p : Fin k → ℝ)
    (x : Fin n × Fin k) : tensorDist w p (finProdFinEquiv x) = w x.fst * p x.snd := by
  simp [tensorDist]

/-- The sum of the entries of a composite vector equals `∑ i, w i * ∑ j, p i j`. -/
theorem sum_composite {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ)
    (p : (i : Fin n) → Fin (k i) → ℝ) :
    ∑ m, composite w p m = ∑ i, w i * ∑ j, p i j := by
  rw [← finSigmaFinEquiv.sum_comp]
  simp_rw [composite_finSigmaFinEquiv, Fintype.sum_sigma, ← mul_sum]

/-- The sum of the entries of a tensor product equals `(∑ i, w i) * ∑ j, p j`. -/
theorem sum_tensorDist {n k : ℕ} (w : Fin n → ℝ) (p : Fin k → ℝ) :
    ∑ m, tensorDist w p m = (∑ i, w i) * ∑ j, p j := by
  rw [← finProdFinEquiv.sum_comp]
  simp_rw [tensorDist_finProdFinEquiv, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

/-- The composite of distributions is a distribution. -/
theorem isDistribution_composite {n : ℕ} {k : Fin n → ℕ} {w : Fin n → ℝ}
    {p : (i : Fin n) → Fin (k i) → ℝ} (hw : IsDistribution w)
    (hp : ∀ i, IsDistribution (p i)) : IsDistribution (composite w p) := by
  refine isDistribution_iff.mpr ⟨fun m ↦ mul_nonneg (hw.nonneg _) ((hp _).nonneg _), ?_⟩
  rw [sum_composite]
  simp [fun i ↦ (hp i).sum_eq_one, hw.sum_eq_one]

/-- The tensor product of distributions is a distribution. -/
theorem isDistribution_tensorDist {n k : ℕ} {w : Fin n → ℝ} {p : Fin k → ℝ}
    (hw : IsDistribution w) (hp : IsDistribution p) : IsDistribution (tensorDist w p) := by
  refine isDistribution_iff.mpr ⟨fun m ↦ mul_nonneg (hw.nonneg _) (hp.nonneg _), ?_⟩
  rw [sum_tensorDist, hw.sum_eq_one, hp.sum_eq_one, mul_one]

/-- Composing a normalized integer-weight vector with uniform blocks of matching sizes produces the
uniform vector of total size `∑ i, k i`. -/
theorem composite_natCast_div_sum_uniform {n : ℕ} (k : Fin n → ℕ) :
    composite (fun i ↦ (k i : ℝ) / (∑ l, k l : ℕ)) (fun i _ ↦ (k i : ℝ)⁻¹) =
      fun _ : Fin (∑ i, k i) ↦ ((∑ i, k i : ℕ) : ℝ)⁻¹ := by
  funext m
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  have hki : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j.isLt).ne'
  rw [composite_finSigmaFinEquiv, div_mul_eq_mul_div, mul_inv_cancel₀ hki, one_div]

/-- Composing uniform distributions of sizes `m` and `n` yields the uniform distribution of size
`∑ _ : Fin m, n`. -/
theorem composite_const_uniform (m n : ℕ) :
    composite (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin m ↦ fun _ : Fin n ↦ (n : ℝ)⁻¹) =
      fun _ : Fin (∑ _ : Fin m, n) ↦ ((∑ _ : Fin m, n : ℕ) : ℝ)⁻¹ := by
  funext s
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective s
  rw [composite_finSigmaFinEquiv]
  simp [mul_comm]

end Composite

section ChainRule

/-- **Chain rule for Shannon entropy**: for arbitrary real weights `w` and blocks `p i` summing to
`1`, `entropy (composite w p) = entropy w + ∑ i, w i * entropy (p i)`. -/
theorem entropy_composite {n : ℕ} {k : Fin n → ℕ} (w : Fin n → ℝ)
    (p : (i : Fin n) → Fin (k i) → ℝ) (hp : ∀ i, ∑ j, p i j = 1) :
    entropy (composite w p) = entropy w + ∑ i, w i * entropy (p i) := by
  rw [entropy_def, entropy_def, ← finSigmaFinEquiv.sum_comp]
  simp_rw [composite_finSigmaFinEquiv, Real.negMulLog_mul]
  rw [Fintype.sum_sigma]
  simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum, hp, one_mul, entropy_def]

/-- **Additivity of Shannon entropy under tensor products**: for real vectors `w` and `p` summing
to `1`, `entropy (tensorDist w p) = entropy w + entropy p`. -/
theorem entropy_tensorDist {n k : ℕ} (w : Fin n → ℝ) (p : Fin k → ℝ)
    (hw : ∑ i, w i = 1) (hp : ∑ j, p j = 1) :
    entropy (tensorDist w p) = entropy w + entropy p := by
  rw [entropy_def, entropy_def, entropy_def, ← finProdFinEquiv.sum_comp]
  simp_rw [tensorDist_finProdFinEquiv, Real.negMulLog_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum, hp, one_mul]
  rw [← sum_mul, hw, one_mul]

/-- The Shannon entropy of the uniform vector on `Fin n` is `Real.log n`. -/
theorem entropy_uniform_fin (n : ℕ) :
    entropy (fun _ : Fin n ↦ (n : ℝ)⁻¹) = Real.log n := by
  simpa using entropy_uniform (Fin n)

/-- Shannon entropy is continuous on `ι → ℝ`. -/
theorem continuous_entropy {ι : Type*} [Fintype ι] :
    Continuous (entropy : (ι → ℝ) → ℝ) := by
  have h : (entropy : (ι → ℝ) → ℝ) = fun p ↦ ∑ i, Real.negMulLog (p i) := funext entropy_def
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦ Real.continuous_negMulLog.comp (continuous_apply i)

end ChainRule

section RationalDensity

/-- Normalizing natural-number weights with nonzero total gives a distribution. -/
theorem isDistribution_natCast_div_sum {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∑ j, k j ≠ 0) : IsDistribution (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) := by
  refine isDistribution_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  rw [← sum_div, ← Nat.cast_sum, div_self (Nat.cast_ne_zero.mpr hk)]

/-- Every distribution with positive rational entries has the form `i ↦ (k i : ℝ) / (∑ j, k j : ℕ)`
for positive natural numbers `k i`. -/
theorem exists_nat_pos_div_sum_of_isDistribution_rat {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsDistribution p) (hrat : ∀ i, ∃ r : ℚ, 0 < r ∧ p i = r) :
    ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧ p = fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ) := by
  classical
  choose r hrpos hr using hrat
  have hrsum : ∑ i, r i = 1 := Rat.cast_injective (α := ℝ) (by simp [← hr, hp.sum_eq_one])
  set D : ℕ := ∏ j, (r j).den
  have hDpos : 0 < D := prod_pos fun j _ ↦ (r j).den_pos
  let k : ι → ℕ := fun i ↦ (r i).num.toNat * ∏ j ∈ univ.erase i, (r j).den
  have hkpos (i : ι) : 0 < k i := mul_pos
    (Int.lt_toNat.mpr (Rat.num_pos.mpr (hrpos i))) (prod_pos fun j _ ↦ (r j).den_pos)
  have hkcast (i : ι) : (k i : ℚ) = r i * D := by
    have hnum : (((r i).num.toNat : ℤ) : ℚ) = (r i).num := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.mpr (hrpos i)).le]
    have hD : ((r i).den : ℚ) * (∏ j ∈ univ.erase i, (r j).den : ℕ) = D := by
      exact_mod_cast mul_prod_erase univ (fun j ↦ (r j).den) (mem_univ i)
    calc (k i : ℚ)
      _ = (((r i).num.toNat : ℤ) : ℚ) * (∏ j ∈ univ.erase i, (r j).den : ℕ) := by
        rw [Nat.cast_mul, Int.cast_natCast]
      _ = r i * (r i).den * (∏ j ∈ univ.erase i, (r j).den : ℕ) := by
        rw [hnum, Rat.mul_den_eq_num]
      _ = r i * D := by rw [mul_assoc, hD]
  have hksum : ∑ i, k i = D := Nat.cast_injective (R := ℚ) (by
    rw [Nat.cast_sum]
    simp_rw [hkcast]
    rw [← sum_mul, hrsum, one_mul])
  refine ⟨k, hkpos, funext fun i ↦ ?_⟩
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hkreal : (k i : ℝ) = p i * D := by
    rw [hr i]
    exact_mod_cast hkcast i
  rw [hksum, hkreal, mul_div_cancel_right₀ _ hDne]

/-- Every distribution on a finite type lies in the closure of the distributions with positive
rational entries. -/
theorem setOf_isDistribution_subset_closure_rat (ι : Type*) [Finite ι] :
    {p : ι → ℝ | IsDistribution p} ⊆
      closure {p : ι → ℝ | IsDistribution p ∧ ∀ i, ∃ r : ℚ, 0 < r ∧ p i = r} := by
  cases nonempty_fintype ι
  by_cases hι : Nonempty ι
  · refine (stdSimplex_subset_closure_natCast_div_sum ι).trans (closure_mono ?_)
    rintro p ⟨k, hk, rfl⟩
    have hsum : 0 < ∑ j, k j := sum_pos (fun j _ ↦ hk j) univ_nonempty
    refine ⟨isDistribution_natCast_div_sum hsum.ne', fun i ↦ ?_⟩
    exact ⟨(k i : ℚ) / (∑ j, k j : ℕ), div_pos (Nat.cast_pos.mpr (hk i)) (Nat.cast_pos.mpr hsum),
      by push_cast; rfl⟩
  · intro p hp
    exact (hι hp.nonempty).elim

end RationalDensity

section Faddeev

private theorem uniform_mul_of_chainRule {I : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hchain : ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
      IsDistribution w → (∀ i, IsDistribution (p i)) →
        I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    I (m * n) (fun _ ↦ ((m * n : ℕ) : ℝ)⁻¹) =
      I m (fun _ ↦ (m : ℝ)⁻¹) + I n (fun _ ↦ (n : ℝ)⁻¹) := by
  let a : ℕ → ℝ := fun r ↦ I r (fun _ ↦ (r : ℝ)⁻¹)
  have h := hchain m (fun _ ↦ n) (fun _ ↦ (m : ℝ)⁻¹) (fun _ _ ↦ (n : ℝ)⁻¹)
    (isDistribution_uniform_fin hm) (fun _ ↦ isDistribution_uniform_fin hn)
  rw [composite_const_uniform] at h
  have hcard : (∑ _ : Fin m, n) = m * n := by simp
  have hlhs : a (∑ _ : Fin m, n) = a (m * n) := congrArg a hcard
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrhs : ∑ _ : Fin m, (m : ℝ)⁻¹ * a n = a n := by
    simp [← mul_assoc, mul_inv_cancel₀ hmne]
  change a (∑ _ : Fin m, n) = a m + ∑ _ : Fin m, (m : ℝ)⁻¹ * a n at h
  rw [hlhs, hrhs] at h
  exact h

private theorem composite_single_zero_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let k : Fin 2 → ℕ := Fin.cases a (fun _ ↦ b)
    let p : (i : Fin 2) → Fin (k i) → ℝ :=
      Fin.cases (Pi.single ⟨0, ha⟩ 1) (fun _ ↦ Pi.single ⟨0, hb⟩ 1)
    composite (Pi.single 0 1) p =
      Pi.single ⟨0, by rw [Fin.sum_univ_two]; dsimp [k]; omega⟩ 1 := by
  intro k p
  have h0 : finSigmaFinEquiv (⟨0, ⟨0, ha⟩⟩ : Σ i, Fin (k i)) =
      ⟨0, by rw [Fin.sum_univ_two]; dsimp [k]; omega⟩ := by
    ext; simp [finSigmaFinEquiv_apply]
  funext m
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  rw [composite_finSigmaFinEquiv, ← h0]
  refine Fin.cases (fun j ↦ ?_) (Fin.cases (fun j ↦ ?_) (fun i ↦ i.elim0)) i j
  · rcases eq_or_ne j ⟨0, ha⟩ with rfl | hj
    · dsimp only [p, Fin.cases_zero]
      simp
    · have hne : (⟨0, j⟩ : Σ i, Fin (k i)) ≠ ⟨0, ⟨0, ha⟩⟩ := fun h ↦
        hj (eq_of_heq (Sigma.mk.inj h).right)
      dsimp only [p, Fin.cases_zero]
      rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (finSigmaFinEquiv.injective.ne hne), mul_zero]
  · have hne : (⟨Fin.succ 0, j⟩ : Σ i, Fin (k i)) ≠ ⟨0, ⟨0, ha⟩⟩ := fun h ↦
      Fin.succ_ne_zero 0 (Sigma.mk.inj h).left
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero 0),
      Pi.single_eq_of_ne (finSigmaFinEquiv.injective.ne hne), zero_mul]

private theorem single_zero_two_eq_zero_of_chainRule {I : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hchain : ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
      IsDistribution w → (∀ i, IsDistribution (p i)) →
        I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i)) :
    I 2 (Pi.single 0 1) = 0 := by
  have ha1 : I 1 (Pi.single 0 1) = 0 := by
    have h := uniform_mul_of_chainRule hchain Nat.one_pos Nat.one_pos
    have h1 : (fun _ : Fin 1 ↦ ((1 : ℕ) : ℝ)⁻¹) = Pi.single 0 1 := by
      funext i; fin_cases i; simp
    rw [one_mul, h1] at h
    linarith
  let f : ℕ → ℝ := fun m ↦ if h : 0 < m then I m (Pi.single ⟨0, h⟩ 1) else 0
  have hstep : ∀ {a b : ℕ} (ha : 0 < a), 0 < b →
      f (a + b) = I 2 (Pi.single 0 1) + I a (Pi.single ⟨0, ha⟩ 1) := by
    intro a b ha hb
    let k : Fin 2 → ℕ := Fin.cases a (fun _ ↦ b)
    let p : (i : Fin 2) → Fin (k i) → ℝ :=
      Fin.cases (Pi.single ⟨0, ha⟩ 1) (fun _ ↦ Pi.single ⟨0, hb⟩ 1)
    have hk : ∑ i, k i = a + b := by rw [Fin.sum_univ_two]; rfl
    have hpos : 0 < ∑ i, k i := by omega
    have h := hchain 2 k (Pi.single 0 1) p (isDistribution_single 0) (fun i ↦
      Fin.cases (isDistribution_single _)
        (Fin.cases (isDistribution_single _) (fun i ↦ i.elim0)) i)
    rw [composite_single_zero_two ha hb] at h
    have hrhs : ∑ i, (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i * I (k i) (p i) =
        I a (Pi.single ⟨0, ha⟩ 1) := by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h10, one_mul, zero_mul, add_zero]
      rfl
    rw [hrhs] at h
    have hf : f (∑ i, k i) = f (a + b) := congrArg f hk
    simp only [f, hpos, ↓reduceDIte] at hf
    linarith
  have h1 := hstep (by decide : 0 < 2) Nat.one_pos
  have h2 := hstep Nat.one_pos (by decide : 0 < 2)
  change f 3 = I 2 (Pi.single 0 1) + I 2 (Pi.single 0 1) at h1
  change f 3 = I 2 (Pi.single 0 1) + I 1 (Pi.single 0 1) at h2
  linarith

private theorem sum_range_natCast_add_one (n : ℕ) :
    ∑ m ∈ range n, ((m : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private noncomputable def twoWeights (n : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (n : ℝ) / ((n : ℝ) + 1) else 1 / ((n : ℝ) + 1)

private theorem tendsto_twoWeights_single_zero :
    Tendsto twoWeights atTop (𝓝 (Pi.single 0 1)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0)) i
  · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h1
    refine h0.congr fun n ↦ ?_
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [twoWeights, ↓reduceIte]
    field_simp
    ring
  · have hne : (Fin.succ 0 : Fin 2) ≠ 0 := Fin.succ_ne_zero 0
    simpa [twoWeights, hne] using h1

private theorem isDistribution_twoWeights (n : ℕ) : IsDistribution (twoWeights n) := by
  refine isDistribution_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0)) i
    · simp only [twoWeights, ↓reduceIte]; positivity
    · simp only [twoWeights, Fin.succ_ne_zero, ↓reduceIte]; positivity
  · rw [Fin.sum_univ_two]
    simp only [twoWeights, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    rw [← add_div, div_self (by positivity : ((n : ℝ) + 1) ≠ 0)]

private theorem weighted_diff_eq_twoWeights {I : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hchain : ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
      IsDistribution w → (∀ i, IsDistribution (p i)) →
        I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i))
    {n : ℕ} (hn : 1 ≤ n) :
    I (n + 1) (fun _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) -
        (n : ℝ) / ((n : ℝ) + 1) * I n (fun _ ↦ (n : ℝ)⁻¹) =
      I 2 (twoWeights n) := by
  let a : ℕ → ℝ := fun r ↦ I r (fun _ ↦ (r : ℝ)⁻¹)
  have ha1 : a 1 = 0 := by
    have h := uniform_mul_of_chainRule hchain Nat.one_pos Nat.one_pos
    change a (1 * 1) = a 1 + a 1 at h
    rw [one_mul] at h
    linarith
  let k : Fin 2 → ℕ := Fin.cases n (fun _ ↦ 1)
  let p : (i : Fin 2) → Fin (k i) → ℝ :=
    Fin.cases (fun _ ↦ (n : ℝ)⁻¹) (fun _ _ ↦ ((1 : ℕ) : ℝ)⁻¹)
  have hk : ∑ i, k i = n + 1 := by rw [Fin.sum_univ_two]; rfl
  have hcomp : composite (twoWeights n) p = fun _ ↦ ((∑ i, k i : ℕ) : ℝ)⁻¹ := by
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    funext m
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    rw [composite_finSigmaFinEquiv, hk]
    refine Fin.cases (fun j ↦ ?_) (Fin.cases (fun j ↦ ?_) (fun i ↦ i.elim0)) i j
    · simp only [twoWeights, p, Fin.cases_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hne, one_div]
    · dsimp only [p, Fin.cases_succ]
      simp [twoWeights]
  have h := hchain 2 k (twoWeights n) p (isDistribution_twoWeights n) (fun i ↦
    Fin.cases (isDistribution_uniform_fin hn)
      (Fin.cases (isDistribution_uniform_fin Nat.one_pos) (fun i ↦ i.elim0)) i)
  rw [hcomp] at h
  have hrhs : ∑ i, twoWeights n i * I (k i) (p i) =
      (n : ℝ) / ((n : ℝ) + 1) * a n := by
    rw [Fin.sum_univ_two]
    have hp0 : I (k 0) (p 0) = a n := rfl
    have hp1 : I (k 1) (p 1) = a 1 := rfl
    rw [hp0, hp1, ha1, mul_zero, add_zero]
    simp [twoWeights]
  rw [hrhs] at h
  have hlhs : a (∑ i, k i) = a (n + 1) := congrArg a hk
  change a (∑ i, k i) = I 2 (twoWeights n) + (n : ℝ) / ((n : ℝ) + 1) * a n at h
  linarith

private theorem tendsto_weighted_diff_zero {I : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn (I 2) {p | IsDistribution p})
    (hchain : ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
      IsDistribution w → (∀ i, IsDistribution (p i)) →
        I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i)) :
    Tendsto (fun n : ℕ ↦ I (n + 1) (fun _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) -
      (n : ℝ) / ((n : ℝ) + 1) * I n (fun _ ↦ (n : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hI2 : Tendsto (fun n : ℕ ↦ I 2 (twoWeights n)) atTop (𝓝 0) := by
    rw [← single_zero_two_eq_zero_of_chainRule hchain]
    exact (hcont (Pi.single 0 1) (isDistribution_single 0)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_twoWeights_single_zero (Eventually.of_forall isDistribution_twoWeights))
  refine hI2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (weighted_diff_eq_twoWeights hchain hn).symm

private theorem sum_range_add_one_mul_weighted_diff (a : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, ((m : ℝ) + 1) * (a (m + 1) - (m : ℝ) / ((m : ℝ) + 1) * a m) =
      (n : ℝ) * a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private theorem abs_sum_Ico_add_one_mul_le {b : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {N n : ℕ} (hN : ∀ m, N ≤ m → |b m| < ε / 2) :
    |∑ m ∈ Ico N n, ((m : ℝ) + 1) * b m| ≤ (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1)) := by
  calc |∑ m ∈ Ico N n, ((m : ℝ) + 1) * b m|
    _ ≤ ∑ m ∈ Ico N n, |((m : ℝ) + 1) * b m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ico N n, ((m : ℝ) + 1) * (ε / 2) := by
      refine sum_le_sum fun m hm ↦ ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (hN m (mem_Ico.mp hm).left).le (by positivity)
    _ ≤ ∑ m ∈ range n, ((m : ℝ) + 1) * (ε / 2) :=
      sum_le_sum_of_subset_of_nonneg (fun m hm ↦ mem_range.mpr (mem_Ico.mp hm).right)
        (fun _ _ _ ↦ by positivity)
    _ = (ε / 4) * ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [← sum_mul, sum_range_natCast_add_one]
      ring

private theorem tendsto_div_add_one_zero_of_weighted_diff {a : ℕ → ℝ}
    (hb : Tendsto (fun m : ℕ ↦ a (m + 1) - (m : ℝ) / ((m : ℝ) + 1) * a m) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ a n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun m ↦ a (m + 1) - (m : ℝ) / ((m : ℝ) + 1) * a m
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hb (ε / 2) (half_pos hε)
  set C : ℝ := |∑ m ∈ range N, ((m : ℝ) + 1) * b m|
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max (max N K) 1, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hKn : K ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have h1n : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1n
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := mul_pos hn_pos (by positivity)
  have hC : C < (ε / 2) * ((n : ℝ) * ((n : ℝ) + 1)) := by
    have h1 : C < (ε / 2) * (n : ℝ) :=
      ((div_lt_iff₀ (half_pos hε)).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hKn))).trans_eq
        (mul_comm _ _)
    have h2 : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := le_mul_of_one_le_right hn_pos.le (by linarith)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (half_pos hε).le)
  have htail := abs_sum_Ico_add_one_mul_le (b := b) hε (n := n)
    (fun m hm ↦ by simpa [Real.dist_eq] using hN m hm)
  have hsum : |(n : ℝ) * a n| < ε * ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [← sum_range_add_one_mul_weighted_diff a n, ← sum_range_add_sum_Ico _ hNn]
    have htri : |∑ m ∈ range N, ((m : ℝ) + 1) * b m + ∑ m ∈ Ico N n, ((m : ℝ) + 1) * b m| ≤
        C + |∑ m ∈ Ico N n, ((m : ℝ) + 1) * b m| := abs_add_le _ _
    have hmul : (0 : ℝ) < ε * ((n : ℝ) * ((n : ℝ) + 1)) := mul_pos hε hden
    change |∑ m ∈ range N, ((m : ℝ) + 1) * b m + ∑ m ∈ Ico N n, ((m : ℝ) + 1) * b m| < _
    linarith
  rw [Real.dist_eq, sub_zero]
  have hdiv : a n / ((n : ℝ) + 1) = ((n : ℝ) * a n) / ((n : ℝ) * ((n : ℝ) + 1)) := by field_simp
  rw [hdiv, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  exact hsum

private theorem eq_mul_entropy_of_isDistribution_rat {I : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hchain : ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
      IsDistribution w → (∀ i, IsDistribution (p i)) →
        I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i))
    {c : ℝ} (ha : ∀ m, 0 < m → I m (fun _ ↦ (m : ℝ)⁻¹) = c * Real.log m)
    {n : ℕ} {p : Fin n → ℝ} (hp : IsDistribution p)
    (hrat : ∀ i, ∃ r : ℚ, 0 < r ∧ p i = r) : I n p = c * entropy p := by
  obtain ⟨k, hkpos, hpeq⟩ := exists_nat_pos_div_sum_of_isDistribution_rat hp hrat
  have : Nonempty (Fin n) := hp.nonempty
  have hKpos : 0 < ∑ i, k i := sum_pos (fun i _ ↦ hkpos i) univ_nonempty
  have hcomp : composite p (fun i _ ↦ (k i : ℝ)⁻¹) =
      fun _ : Fin (∑ i, k i) ↦ ((∑ i, k i : ℕ) : ℝ)⁻¹ := by
    rw [hpeq]
    exact composite_natCast_div_sum_uniform k
  have hI := hchain n k p (fun i _ ↦ (k i : ℝ)⁻¹) hp
    (fun i ↦ isDistribution_uniform_fin (hkpos i))
  have hH := entropy_composite p (fun i _ ↦ (k i : ℝ)⁻¹)
    (fun i ↦ (isDistribution_uniform_fin (hkpos i)).sum_eq_one)
  rw [hcomp, ha _ hKpos] at hI
  rw [hcomp, entropy_uniform_fin] at hH
  simp_rw [ha _ (hkpos _)] at hI
  simp_rw [entropy_uniform_fin] at hH
  have hsum : ∑ i, p i * (c * Real.log (k i)) = c * ∑ i, p i * Real.log (k i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hH] at hI
  linarith

/-- **Faddeev's theorem** (chain-rule form without symmetry): a sequence of functionals
`I : (n : ℕ) → (Fin n → ℝ) → ℝ` is continuous on every probability simplex and obeys the composite
chain rule if and only if there is a real constant `c` such that `I n p = c * entropy p` for every
distribution `p`. -/
theorem entropy_characterization (I : (n : ℕ) → (Fin n → ℝ) → ℝ) :
    ((∀ n, ContinuousOn (I n) {p | IsDistribution p}) ∧
      ∀ n (k : Fin n → ℕ) (w : Fin n → ℝ) (p : (i : Fin n) → Fin (k i) → ℝ),
        IsDistribution w → (∀ i, IsDistribution (p i)) →
          I _ (composite w p) = I n w + ∑ i, w i * I (k i) (p i)) ↔
      ∃ c : ℝ, ∀ n (p : Fin n → ℝ), IsDistribution p → I n p = c * entropy p := by
  refine ⟨fun ⟨hcont, hchain⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨fun n ↦ ?_, fun n k w p hw hp ↦ ?_⟩⟩
  · let a : ℕ → ℝ := fun r ↦ I r (fun _ ↦ (r : ℝ)⁻¹)
    have hb : Tendsto (fun m : ℕ ↦ a (m + 1) - (m : ℝ) / ((m : ℝ) + 1) * a m) atTop (𝓝 0) :=
      tendsto_weighted_diff_zero (hcont 2) hchain
    have hdiv : Tendsto (fun m : ℕ ↦ a m / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_div_add_one_zero_of_weighted_diff hb
    have hdiff : Tendsto (fun m : ℕ ↦ a (m + 1) - a m) atTop (𝓝 0) := by
      have hsub := hb.sub hdiv
      rw [sub_zero] at hsub
      refine hsub.congr fun m ↦ ?_
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    obtain ⟨c, hc⟩ := exists_eq_mul_log_of_logarithmic (f := a)
      (fun _ _ hm hn ↦ uniform_mul_of_chainRule hchain hm hn) fun ε hε ↦ by
        filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiff ε hε)] with m hm
        have habs : |a (m + 1) - a m| < ε := by simpa [Real.dist_eq] using hm
        linarith [(abs_lt.mp habs).left]
    refine ⟨c, fun n p hp ↦ ?_⟩
    have heq : EqOn (I n) (fun q ↦ c * entropy q) {q | IsDistribution q} :=
      Set.EqOn.of_subset_closure
        (s := {q : Fin n → ℝ | IsDistribution q ∧ ∀ i, ∃ r : ℚ, 0 < r ∧ q i = r})
        (fun q ⟨hq, hrat⟩ ↦ eq_mul_entropy_of_isDistribution_rat hchain hc hq hrat)
        (hcont n) (continuous_const.mul continuous_entropy).continuousOn
        (fun _ hq ↦ hq.left) (setOf_isDistribution_subset_closure_rat (Fin n))
    exact heq hp
  · exact (continuous_const.mul continuous_entropy).continuousOn.congr fun p hp ↦ hc n p hp
  · rw [hc _ _ (isDistribution_composite hw hp), entropy_composite w p (fun i ↦ (hp i).sum_eq_one),
      mul_add, mul_sum, hc n w hw]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hc (k i) (p i) (hp i)]
    ring

end Faddeev

section Checks

/- Concrete sharpness checks for the kept hypotheses. -/

/-- `Fin 0` carries no probability distribution. -/
example : ¬ IsDistribution (Fin.elim0 : Fin 0 → ℝ) := fun h ↦
  IsEmpty.elim' inferInstance h.nonempty.some

/-- In `entropy_composite`, the block-sum hypothesis `∀ i, ∑ j, p i j = 1` cannot be dropped:
with `w = (1/2, 1/2)`, `p 0 = (1/2)`, and `p 1 = (1)`, the composite is `(1/4, 1/2)` with entropy
`log 2`, while `entropy w + ∑ i, w i * entropy (p i) = (5/4) * log 2`. -/
example :
    let w : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let p : (i : Fin 2) → Fin (k i) → ℝ := fun i _ ↦ if i = 0 then (2 : ℝ)⁻¹ else 1
    entropy (composite w p) ≠ entropy w + ∑ i, w i * entropy (p i) := by
  intro w k p h
  have h2ne : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  have hlhs : entropy (composite w p) = Real.log 2 := by
    rw [entropy_def, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [composite_finSigmaFinEquiv, w, p, k, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_one, mul_one, Real.negMulLog, Real.log_mul h2ne h2ne, Real.log_inv]
    ring
  have hrhs : entropy w + ∑ i, w i * entropy (p i) = (5 / 4 : ℝ) * Real.log 2 := by
    rw [entropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [entropy_def, w, p, k, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_one, Real.negMulLog, Real.log_one, Real.log_inv]
    ring
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlhs, hrhs] at h
  linarith

/-- In `entropy_tensorDist`, the normalization `∑ i, w i = 1` cannot be dropped: taking `w = ![0]`
and `p = (1/2, 1/2)` gives `entropy (tensorDist w p) = 0 ≠ log 2 = entropy w + entropy p`. -/
example :
    entropy (tensorDist (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)) ≠
      entropy (fun _ : Fin 1 ↦ (0 : ℝ)) + entropy (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
  have hlhs :
      entropy (tensorDist (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)) = 0 := by
    simp [entropy_def, tensorDist]
  have hrhs :
      entropy (fun _ : Fin 1 ↦ (0 : ℝ)) + entropy (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) = Real.log 2 := by
    simpa [entropy_def] using entropy_uniform_fin 2
  rw [hlhs, hrhs]
  exact (Real.log_pos (by norm_num)).ne

/-- In `entropy_characterization`, the chain rule cannot be dropped: the constant functional `1` is
continuous on every simplex yet is not a scalar multiple of `entropy`. -/
example :
    (∀ n, ContinuousOn (fun _ : Fin n → ℝ ↦ (1 : ℝ)) {p | IsDistribution p}) ∧
      ¬ ∃ c : ℝ, ∀ n (p : Fin n → ℝ), IsDistribution p → (1 : ℝ) = c * entropy p := by
  refine ⟨fun _ ↦ continuousOn_const, ?_⟩
  rintro ⟨c, hc⟩
  have h := hc 1 (Pi.single 0 1) (isDistribution_single 0)
  simp [entropy_single_one] at h

end Checks

end TauCeti.Entropy
