/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Probability.CurieWeiss.FreeEnergy
public import TauCeti.Probability.Distributions.Gibbs.Basic

import TauCeti.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Data.Fintype.BoolFun
import TauCeti.Data.Set.Pi

/-!
# The Curie–Weiss law

The Curie–Weiss model is the Ising model on `N` spins `σᵢ = spin x i = ±1`, indexed by
configurations `x : Fin N → Bool`, in which every pair of spins interacts with the same strength.
This file defines its finite-`N` objects and proves the identities through which its
probabilities are computed.

* `TauCeti.CurieWeiss.energy N β h` is the Ising energy (`TauCeti.ising`) in which every ordered
  pair of sites, the diagonal included, carries the coupling `-β / (2 N)` and every site the field
  `-h`. In terms of the total spin `M = ∑ᵢ σᵢ` it is `-(β / (2 N)) M² - h M`
  (`TauCeti.CurieWeiss.energy_apply`).
* `TauCeti.CurieWeiss.curieWeiss N β h` is the Gibbs law (`TauCeti.gibbs`) of this energy at
  inverse temperature `1`, so a configuration has probability proportional to
  `exp (β M² / (2 N) + h M)`, normalised by `TauCeti.CurieWeiss.partitionFunction N β h`
  (`TauCeti.CurieWeiss.curieWeiss_real_singleton`).
* `TauCeti.CurieWeiss.magnetization x = M / N` is the magnetisation, in `[-1, 1]`
  (`TauCeti.CurieWeiss.abs_magnetization_le_one`). The weight of
  a configuration is `exp (N (β m² / 2 + h m))` with `m` its magnetisation
  (`TauCeti.CurieWeiss.neg_energy_eq`), the form in which the mean-field free energy of
  `TauCeti.CurieWeiss.freeEnergy` appears in the thermodynamic limit.

## Main results

* `TauCeti.CurieWeiss.partitionFunction_eq_sum_choose` and
  `TauCeti.CurieWeiss.measureReal_magnetization_mem`: the binomial decomposition. The
  configurations with `k` spins `-1` number `C(N, k)` and have magnetisation
  `m_k = (N - 2 k) / N`, so the partition function is
  `∑_{k ≤ N} C(N, k) exp (N (β m_k² / 2 + h m_k))`, and the probability that the magnetisation lies
  in a set `J` is the sum of the terms with `m_k ∈ J`, divided by the partition function;
  `TauCeti.CurieWeiss.measureReal_magnetization_eq` is the case of a single level.
* `TauCeti.CurieWeiss.choose_mul_exp_le_exp` and `TauCeti.CurieWeiss.exp_div_le_choose_mul_exp`:
  by the binomial–entropy bounds `TauCeti.choose_le_exp_mul_binEntropy` and
  `TauCeti.exp_mul_binEntropy_div_le_choose`, the term of level `k` lies between
  `exp (N (h m_k - f_β(m_k))) / (N + 1)` and `exp (N (h m_k - f_β(m_k)))`, where `f_β` is the
  mean-field free energy `TauCeti.CurieWeiss.freeEnergy β`. Hence the configurations with
  magnetisation in a set `J` have total weight at most `(N + 1) exp (N c)` when `c` bounds
  `h m - f_β(m)` on `J ∩ [-1, 1]` (`TauCeti.CurieWeiss.sum_exp_neg_energy_magnetization_mem_le`),
  and at least the bound of any single level in `J`
  (`TauCeti.CurieWeiss.exp_div_le_sum_exp_neg_energy_magnetization_mem`). For `J = ℝ`,
  `Z_N(β, h) ≤ (N + 1) exp (N ψ(β, h))` with `ψ` the pressure
  (`TauCeti.CurieWeiss.partitionFunction_le`), and every level gives a lower bound
  (`TauCeti.CurieWeiss.exp_div_le_partitionFunction`).
* `TauCeti.CurieWeiss.map_not_curieWeiss`: flipping every spin sends the law in the field `h` to
  the law in the field `-h`. At zero field the law is invariant, so the magnetisation has a
  symmetric law (`TauCeti.CurieWeiss.curieWeiss_zero_neg_magnetization_mem`) and mean `0`
  (`TauCeti.CurieWeiss.integral_magnetization_curieWeiss_zero`).
* `TauCeti.CurieWeiss.measureReal_cond_spin_eq_one`: the heat-bath formula. Conditionally on the
  spins off a site `i`, the spin at `i` is `+1` with probability `(1 + tanh (β m'ᵢ + h)) / 2`,
  where `m'ᵢ = (1 / N) ∑_{j ≠ i} σⱼ`. The conditioning event is the one used by the Glauber
  dynamics `MeasureTheory.Measure.glauber`.
* `TauCeti.CurieWeiss.curieWeiss_real_update_false_mul_one_sub_tanh`: detailed balance of the
  heat-bath flip at a site `i`, with flip probabilities `(1 ∓ tanh (β m'ᵢ + h)) / 2`.

The coupling `-β / (2 N)` puts the phase transition at `β = 1`. The diagonal terms `σᵢ² = 1`
contribute the constant `β / 2` to `-energy`, which cancels in the law. Summing instead over
unordered pairs of distinct sites gives `∑_{i < j} σᵢ σⱼ = (M² - N) / 2`, so the Ising law of the
complete graph at inverse temperature `β / N` is the zero-field Curie–Weiss law.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Chapter 2: Definition 2.1 and (2.2) for the
  Hamiltonian (ours is theirs with the dimension parameter `d = 1 / 2`), (2.3) for the spin-flip
  symmetry, (2.9)–(2.10) for the law of the magnetisation, and Section 2.5.2 for the heat-bath
  formula.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real

namespace TauCeti.CurieWeiss

variable {N : ℕ}

/-! ### The energy and the magnetisation -/

/-- The Curie–Weiss energy of `N` spins at inverse temperature `β` in the field `h`: the Ising
energy in which every ordered pair of sites `(i, j)`, the diagonal included, carries the coupling
`-β / (2 N)` and every site the field `-h`. It equals `-(β / (2 N)) M² - h M`, where `M` is the
total spin (`TauCeti.CurieWeiss.energy_apply`). -/
def energy (N : ℕ) (β h : ℝ) : (Fin N → Bool) → ℝ :=
  ising (Matrix.of fun _ _ ↦ -(β / (2 * N))) fun _ ↦ -h

theorem energy_def (N : ℕ) (β h : ℝ) :
    energy N β h = ising (Matrix.of fun _ _ ↦ -(β / (2 * N))) fun _ ↦ -h :=
  (rfl)

/-- The magnetisation `m = M / N` of a configuration of `N` spins, where `M = ∑ᵢ spin x i` is the
total spin. It lies in `[-1, 1]`, and it is `0` when `N = 0`. -/
def magnetization (x : Fin N → Bool) : ℝ :=
  (∑ i, spin x i) / N

theorem magnetization_def (x : Fin N → Bool) : magnetization x = (∑ i, spin x i) / N :=
  (rfl)

/-- The Curie–Weiss energy in terms of the total spin `M`: it is `-(β / (2 N)) M² - h M`. -/
theorem energy_apply (N : ℕ) (β h : ℝ) (x : Fin N → Bool) :
    energy N β h x = -(β / (2 * N) * (∑ i, spin x i) ^ 2) - h * ∑ i, spin x i := by
  simp only [energy_def, ising_def, Matrix.of_apply, ← mul_sum, ← sum_mul]
  ring

/-- The magnetisation of a configuration with `k` spins `-1` is `(N - 2 k) / N`. -/
theorem magnetization_eq (x : Fin N → Bool) :
    magnetization x = (N - 2 * #{i | x i = true}) / N := by
  rw [magnetization_def, sum_spin_eq_card_sub_two_mul_card, Fintype.card_fin]

/-- **The weight of a configuration through its magnetisation**: the Boltzmann weight
`exp (-energy)` of a configuration with magnetisation `m` is `exp (N (β m² / 2 + h m))`. -/
theorem neg_energy_eq (β h : ℝ) (x : Fin N → Bool) :
    -energy N β h x = N * (β * magnetization x ^ 2 / 2 + h * magnetization x) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [energy_apply]
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [energy_apply, magnetization_def]
    field_simp
    ring

/-- The magnetisation lies in `[-1, 1]`. -/
theorem abs_magnetization_le_one (x : Fin N → Bool) : |magnetization x| ≤ 1 := by
  rw [magnetization_def, abs_div, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by positivity)]
    calc |∑ i, spin x i| ≤ ∑ i, |spin x i| := abs_sum_le_sum_abs _ _
      _ = N := by simp [abs_spin]

/-! ### The partition function and the law -/

/-- The partition function `Z_N(β, h) = ∑ₓ exp (-energy N β h x)` of the Curie–Weiss model. -/
def partitionFunction (N : ℕ) (β h : ℝ) : ℝ :=
  ∑ x, exp (-energy N β h x)

theorem partitionFunction_def (N : ℕ) (β h : ℝ) :
    partitionFunction N β h = ∑ x, exp (-energy N β h x) :=
  (rfl)

theorem partitionFunction_pos (N : ℕ) (β h : ℝ) : 0 < partitionFunction N β h :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

/-- The Curie–Weiss law of `N` spins at inverse temperature `β` in the field `h`: the Gibbs law of
`TauCeti.CurieWeiss.energy N β h` at inverse temperature `1`, which gives a configuration the
probability `exp (-energy N β h x) / partitionFunction N β h`
(`TauCeti.CurieWeiss.curieWeiss_real_singleton`). -/
def curieWeiss (N : ℕ) (β h : ℝ) : Measure (Fin N → Bool) :=
  gibbs (energy N β h) 1

theorem curieWeiss_def (N : ℕ) (β h : ℝ) : curieWeiss N β h = gibbs (energy N β h) 1 :=
  (rfl)

instance isProbabilityMeasure_curieWeiss (N : ℕ) (β h : ℝ) :
    IsProbabilityMeasure (curieWeiss N β h) :=
  isProbabilityMeasure_gibbs _ _

/-- The probability of a configuration under the Curie–Weiss law. -/
theorem curieWeiss_real_singleton (N : ℕ) (β h : ℝ) (x : Fin N → Bool) :
    (curieWeiss N β h).real {x} = exp (-energy N β h x) / partitionFunction N β h := by
  simp [curieWeiss_def, gibbs_real_singleton, partitionFunction_def]

/-- The probability of a configuration under the Curie–Weiss law, as an extended real. -/
theorem curieWeiss_singleton (N : ℕ) (β h : ℝ) (x : Fin N → Bool) :
    curieWeiss N β h {x} = ENNReal.ofReal (exp (-energy N β h x) / partitionFunction N β h) := by
  rw [← curieWeiss_real_singleton, ofReal_measureReal]

/-- Every configuration has positive probability under the Curie–Weiss law. -/
theorem curieWeiss_real_singleton_pos (N : ℕ) (β h : ℝ) (x : Fin N → Bool) :
    0 < (curieWeiss N β h).real {x} :=
  gibbs_real_singleton_pos _ _ _

/-! ### The binomial decomposition -/

/-- The Boltzmann weights of the configurations whose magnetisation lies in `J`, summed by the
number `k` of spins `-1`: there are `C(N, k)` such configurations, of magnetisation
`m_k = (N - 2 k) / N`. -/
theorem sum_exp_neg_energy_magnetization_mem (β h : ℝ) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    ∑ x with magnetization x ∈ J, exp (-energy N β h x) =
      ∑ k ∈ range (N + 1) with ((N : ℝ) - 2 * (k : ℕ)) / N ∈ J,
        N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 +
          h * (((N : ℝ) - 2 * k) / N))) := by
  rw [sum_filter, sum_filter]
  simp_rw [neg_energy_eq, magnetization_eq]
  rw [Fintype.sum_apply_card_filter_eq_true
    (fun k ↦ if ((N : ℝ) - 2 * k) / N ∈ J then exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 +
      h * (((N : ℝ) - 2 * k) / N))) else 0), Fintype.card_fin]
  simp [nsmul_eq_mul]

/-- **The binomial decomposition of the partition function**: with `m_k = (N - 2 k) / N`,
`Z_N(β, h) = ∑_{k ≤ N} C(N, k) exp (N (β m_k² / 2 + h m_k))`. -/
theorem partitionFunction_eq_sum_choose (N : ℕ) (β h : ℝ) :
    partitionFunction N β h =
      ∑ k ∈ range (N + 1), N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 +
        h * (((N : ℝ) - 2 * k) / N))) := by
  classical
  rw [partitionFunction_def]
  simpa using sum_exp_neg_energy_magnetization_mem (N := N) β h Set.univ

/-- **The law of the magnetisation**: the probability that the magnetisation lies in a set `J` is
the sum of the terms `C(N, k) exp (N (β m_k² / 2 + h m_k))` of the partition function over the
levels `m_k = (N - 2 k) / N` in `J`, divided by the partition function. -/
theorem measureReal_magnetization_mem (β h : ℝ) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    (curieWeiss N β h).real {x | magnetization x ∈ J} =
      (∑ k ∈ range (N + 1) with ((N : ℝ) - 2 * (k : ℕ)) / N ∈ J,
        N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 +
          h * (((N : ℝ) - 2 * k) / N)))) / partitionFunction N β h := by
  have hset : {x | magnetization x ∈ J} =
      ((univ.filter fun x : Fin N → Bool ↦ magnetization x ∈ J : Finset _) :
        Set (Fin N → Bool)) := by
    ext
    simp
  rw [hset, ← sum_measureReal_singleton, ← sum_exp_neg_energy_magnetization_mem, sum_div]
  simp [curieWeiss_real_singleton]

/-- **The probability of a level of the magnetisation**: for `k ≤ N`, the
magnetisation equals `m_k = (N - 2 k) / N` with probability
`C(N, k) exp (N (β m_k² / 2 + h m_k)) / Z_N(β, h)`. -/
theorem measureReal_magnetization_eq (β h : ℝ) {k : ℕ} (hk : k ≤ N) :
    (curieWeiss N β h).real {x | magnetization x = ((N : ℝ) - 2 * k) / N} =
      N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 +
        h * (((N : ℝ) - 2 * k) / N))) / partitionFunction N β h := by
  classical
  have hfilter : {j ∈ range (N + 1) | ((N : ℝ) - 2 * (j : ℕ)) / N = ((N : ℝ) - 2 * k) / N} =
      {k} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [CharP.cast_eq_zero, div_zero, and_true]
      omega
    · rw [div_left_inj₀ (by positivity), sub_right_inj, mul_eq_mul_left_iff, Nat.cast_inj]
      simp only [two_ne_zero, or_false]
      omega
  have h := measureReal_magnetization_mem (N := N) β h {((N : ℝ) - 2 * k) / N}
  simp only [Set.mem_singleton_iff] at h
  rw [h, hfilter, sum_singleton]

/-! ### Exponential bounds on the levels -/

/-- The levels `m_k = (N - 2 k) / N`, `k ≤ N`, lie in `[-1, 1]`. -/
theorem sub_two_mul_div_mem_Icc {k : ℕ} (hk : k ≤ N) :
    ((N : ℝ) - 2 * k) / N ∈ Set.Icc (-1) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
    rw [Set.mem_Icc, le_div_iff₀ hN', div_le_iff₀ hN']
    constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The exponent `N (h m_k - f_β(m_k))` of the level `m_k = (N - 2 k) / N` is the exponent of its
Boltzmann weight plus the entropy term `N H(k / N)` of the binomial coefficient. -/
private theorem mul_sub_freeEnergy_eq (β h : ℝ) (k : ℕ) :
    N * (h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N)) =
      N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 + h * (((N : ℝ) - 2 * k) / N)) +
        N * binEntropy ((k : ℝ) / N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    have hlevel : (1 + ((N : ℝ) - 2 * k) / N) / 2 = 1 - (k : ℝ) / N := by
      field_simp
      ring
    rw [freeEnergy_def, hlevel, binEntropy_one_sub]
    ring

/-- **Upper bound on a level**: the term `C(N, k) exp (N (β m_k² / 2 + h m_k))` of the partition
function is at most `exp (N (h m_k - f_β(m_k)))`. -/
theorem choose_mul_exp_le_exp (β h : ℝ) (k : ℕ) :
    N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 + h * (((N : ℝ) - 2 * k) / N))) ≤
      exp (N * (h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N))) := by
  rw [mul_sub_freeEnergy_eq β h k, exp_add, mul_comm (exp _)]
  gcongr
  exact choose_le_exp_mul_binEntropy N k

/-- **Lower bound on a level**: the term `C(N, k) exp (N (β m_k² / 2 + h m_k))` of the partition
function is at least `exp (N (h m_k - f_β(m_k))) / (N + 1)`. -/
theorem exp_div_le_choose_mul_exp (β h : ℝ) {k : ℕ} (hk : k ≤ N) :
    exp (N * (h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N))) / (N + 1) ≤
      N.choose k *
        exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2 + h * (((N : ℝ) - 2 * k) / N))) := by
  rw [mul_sub_freeEnergy_eq β h k, exp_add, mul_comm (exp _), mul_div_right_comm]
  gcongr
  exact exp_mul_binEntropy_div_le_choose hk

/-- **Upper bound on the weight of a set of magnetisations**: if `h m - f_β(m) ≤ c` at every
magnetisation `m ∈ J ∩ [-1, 1]`, then the configurations whose magnetisation lies in `J` have total
Boltzmann weight at most `(N + 1) exp (N c)`, one term `exp (N c)` for each of the `N + 1`
levels. -/
theorem sum_exp_neg_energy_magnetization_mem_le (β h : ℝ) {J : Set ℝ} [DecidablePred (· ∈ J)]
    {c : ℝ} (hc : ∀ m ∈ J ∩ Set.Icc (-1) 1, h * m - freeEnergy β m ≤ c) :
    ∑ x with magnetization x ∈ J, exp (-energy N β h x) ≤ (N + 1) * exp (N * c) := by
  rw [sum_exp_neg_energy_magnetization_mem]
  calc _ ≤ ∑ k ∈ range (N + 1) with ((N : ℝ) - 2 * (k : ℕ)) / N ∈ J, exp (N * c) := by
        refine sum_le_sum fun k hk ↦ (choose_mul_exp_le_exp β h k).trans ?_
        rw [mem_filter, mem_range] at hk
        gcongr
        exact hc _ ⟨hk.2, sub_two_mul_div_mem_Icc (Nat.lt_succ_iff.mp hk.1)⟩
    _ ≤ ∑ _k ∈ range (N + 1), exp (N * c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (exp_pos _).le
    _ = (N + 1) * exp (N * c) := by simp

/-- **Each level in a set bounds its weight from below**: if `k ≤ N` and the level
`m_k = (N - 2 k) / N` lies in `J`, then the configurations whose magnetisation lies in `J` have
total Boltzmann weight at least `exp (N (h m_k - f_β(m_k))) / (N + 1)`. -/
theorem exp_div_le_sum_exp_neg_energy_magnetization_mem (β h : ℝ) {J : Set ℝ}
    [DecidablePred (· ∈ J)] {k : ℕ} (hk : k ≤ N) (hkJ : ((N : ℝ) - 2 * k) / N ∈ J) :
    exp (N * (h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N))) / (N + 1) ≤
      ∑ x with magnetization x ∈ J, exp (-energy N β h x) := by
  refine (exp_div_le_choose_mul_exp β h hk).trans ?_
  rw [sum_exp_neg_energy_magnetization_mem]
  exact single_le_sum (f := fun j ↦ (N.choose j : ℝ) * exp (N * (β * (((N : ℝ) - 2 * j) / N) ^ 2 /
    2 + h * (((N : ℝ) - 2 * j) / N)))) (fun _ _ ↦ by positivity)
    (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hk), hkJ⟩)

/-- **The partition function is at most `(N + 1) exp (N ψ)`**, where `ψ = pressure β h` is the
variational pressure: each of the `N + 1` levels contributes at most `exp (N ψ)`. -/
theorem partitionFunction_le (N : ℕ) (β h : ℝ) :
    partitionFunction N β h ≤ (N + 1) * exp (N * pressure β h) := by
  classical
  simpa [partitionFunction_def] using sum_exp_neg_energy_magnetization_mem_le (N := N) β h
    (J := Set.univ) fun m hm ↦ le_pressure β h hm.2

/-- **Each level bounds the partition function from below**: for `k ≤ N`,
`exp (N (h m_k - f_β(m_k))) / (N + 1) ≤ Z_N(β, h)`. -/
theorem exp_div_le_partitionFunction (β h : ℝ) {k : ℕ} (hk : k ≤ N) :
    exp (N * (h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N))) / (N + 1) ≤
      partitionFunction N β h := by
  classical
  simpa [partitionFunction_def] using exp_div_le_sum_exp_neg_energy_magnetization_mem β h
    (J := Set.univ) hk (Set.mem_univ _)

/-! ### Spin-flip symmetry -/

/-- Flipping every spin negates the total spin, so it changes the energy in the field `h` into the
energy in the field `-h`. -/
@[simp]
theorem energy_not (N : ℕ) (β h : ℝ) (x : Fin N → Bool) :
    energy N β h (fun i ↦ !x i) = energy N β (-h) x := by
  simp [energy_apply, sum_neg_distrib]

/-- Flipping every spin negates the magnetisation. -/
@[simp]
theorem magnetization_not (x : Fin N → Bool) :
    magnetization (fun i ↦ !x i) = -magnetization x := by
  simp [magnetization_def, sum_neg_distrib, neg_div]

/-- The partition function is even in the field. -/
@[simp]
theorem partitionFunction_neg_right (N : ℕ) (β h : ℝ) :
    partitionFunction N β (-h) = partitionFunction N β h := by
  rw [partitionFunction_def, partitionFunction_def,
    ← Equiv.sum_comp (involutive_not (ι := Fin N)).toPerm]
  simp

/-- **Spin-flip symmetry**: the image of the Curie–Weiss law in the field `h` under the flip of
every spin is the law in the field `-h`. -/
theorem map_not_curieWeiss (N : ℕ) (β h : ℝ) :
    (curieWeiss N β h).map (fun x i ↦ !x i) = curieWeiss N β (-h) := by
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  have hpre : (fun (x : Fin N → Bool) (i : Fin N) ↦ !x i) ⁻¹' {y} = {fun i ↦ !y i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ (involutive_not x).symm, fun h ↦ h ▸ involutive_not y⟩
  rw [Measure.map_apply .of_discrete (measurableSet_singleton y), hpre, curieWeiss_singleton,
    curieWeiss_singleton, energy_not, partitionFunction_neg_right]

/-- At zero field the magnetisation has a symmetric law: `-m` and `m` lie in any set `s` with the
same probability. -/
theorem curieWeiss_zero_neg_magnetization_mem (N : ℕ) (β : ℝ) (s : Set ℝ) :
    curieWeiss N β 0 {x | -magnetization x ∈ s} = curieWeiss N β 0 {x | magnetization x ∈ s} := by
  have hpre : {x : Fin N → Bool | -magnetization x ∈ s} =
      (fun (x : Fin N → Bool) (i : Fin N) ↦ !x i) ⁻¹' {x | magnetization x ∈ s} := by
    ext x
    simp
  rw [hpre, ← Measure.map_apply .of_discrete (.of_discrete), map_not_curieWeiss, neg_zero]

/-- At zero field the magnetisation has mean `0`. -/
theorem integral_magnetization_curieWeiss_zero (N : ℕ) (β : ℝ) :
    ∫ x, magnetization x ∂curieWeiss N β 0 = 0 := by
  have h := integral_map (μ := curieWeiss N β 0) (f := magnetization)
    (Measurable.of_discrete (f := fun (x : Fin N → Bool) (i : Fin N) ↦ !x i)).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)
  rw [map_not_curieWeiss, neg_zero] at h
  simp only [magnetization_not, integral_neg] at h
  linarith

/-! ### The heat-bath formula -/

/-- **The heat-bath formula**: conditionally on the spins off a site `i` agreeing with those of
`x`, the spin at `i` is `+1` with probability `(1 + tanh (β m'ᵢ + h)) / 2`, where
`m'ᵢ = (1 / N) ∑_{j ≠ i} spin x j`. The diagonal term `σᵢ² = 1` of the energy does not depend on
`σᵢ`, so it cancels. -/
theorem measureReal_cond_spin_eq_one (β h : ℝ) (x : Fin N → Bool) (i : Fin N) :
    ((curieWeiss N β h)[|({i}ᶜ : Set (Fin N)).pi fun j ↦ {x j}]).real {y | spin y i = 1} =
      (1 + tanh (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)) / 2 := by
  set μ := curieWeiss N β h
  set a := ∑ j ∈ univ.erase i, spin x j with ha
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Fin.pos i
    positivity
  have hne : Function.update x i false ≠ Function.update x i true := fun h ↦ by
    simpa using congr_fun h i
  have hinter : (({i}ᶜ : Set (Fin N)).pi fun j ↦ {x j}) ∩ {y | spin y i = 1} =
      {Function.update x i false} := by
    rw [Set.pi_compl_singleton_eq_range_update, Bool.range_eq]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      spin_eq_one_iff]
    constructor
    · rintro ⟨rfl | rfl, hy⟩
      · rfl
      · simp at hy
    · rintro rfl
      simp
  have hpair : μ.real {Function.update x i false, Function.update x i true} =
      μ.real {Function.update x i false} + μ.real {Function.update x i true} := by
    rw [Set.insert_eq, measureReal_union (by simpa using hne) (measurableSet_singleton _)]
  -- the two weights are `A e^t` and `A e^{-t}` with `t = β a / N + h`
  set t := β * (a / N) + h
  set A := exp (β / (2 * N) * (1 + a ^ 2) + h * a)
  have hplus : exp (-energy N β h (Function.update x i false)) = A * exp t := by
    rw [energy_apply, sum_spin_update, spin_of_false rfl, ← ha, ← exp_add]
    congr 1
    simp only [t]
    field_simp
    ring
  have hminus : exp (-energy N β h (Function.update x i true)) = A * exp (-t) := by
    rw [energy_apply, sum_spin_update, spin_of_true rfl, ← ha, ← exp_add]
    congr 1
    simp only [t]
    field_simp
    ring
  rw [measureReal_def, cond_apply (by measurability), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hinter, Set.pi_compl_singleton_eq_range_update,
    Bool.range_eq, hpair, curieWeiss_real_singleton, curieWeiss_real_singleton, hplus, hminus,
    tanh_eq]
  have hZ := (partitionFunction_pos N β h).ne'
  have hA : A ≠ 0 := (exp_pos _).ne'
  have hs : exp t + exp (-t) ≠ 0 := (add_pos (exp_pos t) (exp_pos (-t))).ne'
  field_simp
  ring

/-- **Detailed balance of the heat-bath flip** at a site `i`: with
`t = tanh (β m'ᵢ + h)` and `m'ᵢ = (1 / N) ∑_{j ≠ i} spin x j`, the probability of the
configuration with spin `+1` at `i` times `1 - t` equals the probability of the configuration
with spin `-1` at `i` times `1 + t`. -/
theorem curieWeiss_real_update_false_mul_one_sub_tanh (β h : ℝ) (x : Fin N → Bool) (i : Fin N) :
    (curieWeiss N β h).real {Function.update x i false} *
        (1 - tanh (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)) =
      (curieWeiss N β h).real {Function.update x i true} *
        (1 + tanh (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)) := by
  set u := β * ((∑ j ∈ univ.erase i, spin x j) / N) + h with hu
  -- setting the spin at `i` to `+1` instead of `-1` adds `2 u` to `-energy`
  have henergy : -energy N β h (Function.update x i false) =
      -energy N β h (Function.update x i true) + 2 * u := by
    rw [energy_apply, energy_apply, sum_spin_update, sum_spin_update, spin_of_false rfl,
      spin_of_true rfl, hu]
    ring
  rw [curieWeiss_real_singleton, curieWeiss_real_singleton, henergy, tanh_eq,
    exp_add (-energy N β h _) (2 * u), two_mul, exp_add u u, Real.exp_neg u]
  have hZ := partitionFunction_pos N β h
  field_simp
  ring

end TauCeti.CurieWeiss
