/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Integer frequencies in slightly dilated dyadic shells

The half-open cubic shells `[-2 ^ (k + 1), 2 ^ (k + 1))ᵈ \ [-2 ^ k, 2 ^ k)ᵈ` are not symmetric:
the integer frequency `2 ^ k` lies in the shell of scale `k`, while `-2 ^ k` lies in the shell
of scale `k - 1`, and every integer frequency with a coordinate `±2 ^ k`, `k ≥ 0`, lies on a face.
Dilating the frequency by a factor `t > 1` close to `1` repairs both defects at once. If
`(t - 1) |a| < 1`, then `t a` lies strictly between `a` and `a + sign a`, so for every
`k : ℤ`

* `-2 ^ k ≤ t a < 2 ^ k` exactly when `|a| < 2 ^ k`
  (`TauCeti.neg_two_zpow_le_mul_intCast_iff`, `TauCeti.mul_intCast_lt_two_zpow_iff`), and
* `|t a| ≠ 2 ^ k` (`TauCeti.abs_mul_intCast_ne_two_zpow`).

Consequently an integer vector `k` with `(t - 1) |kᵢ| < 1` for all `i` has `t k` in the
shell of scale `n` exactly when `2 ^ n ≤ ‖k‖∞ < 2 ^ (n + 1)`, the symmetric condition of the
periodic dyadic shells, and in the central cube of scale `n ≤ 0` exactly when `k = 0`; and `t k`
lies on the frontier of no central cube and no shell
(`TauCeti.smul_intCast_mem_dyadicFrequencyShell_iff`,
`TauCeti.smul_intCast_notMem_frontier_dyadicFrequencyShell`, and their versions for lattice
points of `EuclideanSpace ℝ ι`). For finitely many integer frequencies every `t` close enough to
`1` qualifies (`TauCeti.eventually_forall_sub_one_mul_abs_intCast_lt_one`).

Since dilations preserve Fourier multiplier norms, this lets Euclidean frequency projections
onto the shells, which are Lebesgue-continuous at every point off their frontier, be restricted
to a trigonometric polynomial on the torus with prescribed symmetric dyadic blocks.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proofs of Theorems 5.7.10 and 5.7.12.
-/

public section

open Set Filter Topology

namespace TauCeti

section Line

variable {t : ℝ} {a : ℤ}

/-- No dyadic power lies in `(|a|, t |a|]` when `(t - 1) |a| < 1`: this interval lies in
`(|a|, |a| + 1)`, which contains no integer, and is empty when `a = 0`. -/
theorem two_zpow_notMem_Ioc_abs_intCast (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    (2 : ℝ) ^ k ∉ Ioc |(a : ℝ)| (t * |(a : ℝ)|) := by
  rintro ⟨hlo, hhi⟩
  have hup : (2 : ℝ) ^ k < |(a : ℝ)| + 1 := by linarith
  rcases lt_or_ge k 0 with hk | hk
  · have hlt : |(a : ℝ)| < 1 := hlo.trans (zpow_lt_one_of_neg₀ (by norm_num) hk)
    rw [← Int.cast_abs] at hlt
    have ha : |a| < 1 := by exact_mod_cast hlt
    obtain rfl : a = 0 := by grind
    simp only [Int.cast_zero, abs_zero, mul_zero] at hhi
    exact (zpow_pos two_pos k).not_ge hhi
  · lift k to ℕ using hk
    rw [zpow_natCast, ← Int.cast_abs] at hlo hup
    have h₁ : |a| < 2 ^ k := by exact_mod_cast hlo
    have h₂ : (2 : ℤ) ^ k < |a| + 1 := by exact_mod_cast hup
    omega

/-- For `1 ≤ t` with `(t - 1) |a| < 1`, the dilate `t a` of an integer `a` lies below a dyadic
power exactly when `a` does. -/
theorem mul_intCast_lt_two_zpow_iff (ht : 1 ≤ t) (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    t * a < (2 : ℝ) ^ k ↔ (a : ℝ) < (2 : ℝ) ^ k := by
  have hk := zpow_pos (two_pos : (0 : ℝ) < 2) k
  rcases le_or_gt a 0 with ha | ha
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    exact iff_of_true (by nlinarith) (by linarith)
  · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hmem := two_zpow_notMem_Ioc_abs_intCast hta k
    rw [abs_of_pos ha'] at hmem
    refine ⟨fun h ↦ by nlinarith, fun h ↦ ?_⟩
    by_contra hge
    exact hmem ⟨h, not_lt.mp hge⟩

/-- For `1 ≤ t` with `(t - 1) |a| < 1`, the dilate `t a` of an integer `a` is at least a dyadic
power exactly when `a` is. -/
theorem two_zpow_le_mul_intCast_iff (ht : 1 ≤ t) (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    (2 : ℝ) ^ k ≤ t * a ↔ (2 : ℝ) ^ k ≤ a := by
  simpa only [not_lt] using (mul_intCast_lt_two_zpow_iff ht hta k).not

/-- For `1 < t` with `(t - 1) |a| < 1`, the dilate `t a` of an integer `a` is at least
`-2 ^ k` exactly when `a` is strictly greater than `-2 ^ k`. -/
theorem neg_two_zpow_le_mul_intCast_iff (ht : 1 < t) (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    -(2 : ℝ) ^ k ≤ t * a ↔ -(2 : ℝ) ^ k < a := by
  have hk := zpow_pos (two_pos : (0 : ℝ) < 2) k
  rcases le_or_gt 0 a with ha | ha
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    exact iff_of_true (by nlinarith) (by linarith)
  · have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    have hmem := two_zpow_notMem_Ioc_abs_intCast hta k
    rw [abs_of_neg ha'] at hmem
    refine ⟨fun h ↦ by nlinarith, fun h ↦ ?_⟩
    by_contra hlt
    exact hmem ⟨by linarith, by linarith [not_le.mp hlt]⟩

/-- For `1 < t` with `(t - 1) |a| < 1`, the dilate `t a` of an integer `a` lies strictly below
`-2 ^ k` exactly when `a ≤ -2 ^ k`. -/
theorem mul_intCast_lt_neg_two_zpow_iff (ht : 1 < t) (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    t * a < -(2 : ℝ) ^ k ↔ (a : ℝ) ≤ -(2 : ℝ) ^ k := by
  simpa only [not_le, not_lt] using (neg_two_zpow_le_mul_intCast_iff ht hta k).not

/-- For `1 < t` with `(t - 1) |a| < 1`, the dilate `t a` of an integer `a` is never `±2 ^ k`:
it lies on no face of a dyadic central cube or shell. -/
theorem abs_mul_intCast_ne_two_zpow (ht : 1 < t) (hta : (t - 1) * |(a : ℝ)| < 1) (k : ℤ) :
    |t * a| ≠ (2 : ℝ) ^ k := by
  intro h
  rw [abs_mul, abs_of_pos (zero_lt_one.trans ht)] at h
  have hpos : 0 < |(a : ℝ)| := by
    refine (abs_nonneg _).lt_of_ne fun h0 ↦ ?_
    rw [← h0, mul_zero] at h
    exact (zpow_pos (two_pos : (0 : ℝ) < 2) k).ne h
  exact two_zpow_notMem_Ioc_abs_intCast hta k ⟨h ▸ lt_mul_of_one_lt_left hpos ht, h.ge⟩

end Line

section Cube

variable {ι : Type*} {t : ℝ} {k : ι → ℤ}

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilate `t k` of an integer vector lies
in the central half-open cube of radius `2 ^ n` exactly when `|kᵢ| < 2 ^ n` for all `i`. -/
theorem smul_intCast_mem_dyadicFrequencyCube_iff (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    (t • fun i ↦ (k i : ℝ)) ∈ dyadicFrequencyCube n ↔ ∀ i, |(k i : ℝ)| < (2 : ℝ) ^ n := by
  simp only [mem_dyadicFrequencyCube, Pi.smul_apply, smul_eq_mul,
    neg_two_zpow_le_mul_intCast_iff ht (hk _), mul_intCast_lt_two_zpow_iff ht.le (hk _),
    abs_lt]

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilate `t k` of an integer vector lies
in the central cube of a scale `n ≤ 0` only for `k = 0`: this cube isolates the zero frequency. -/
theorem smul_intCast_mem_dyadicFrequencyCube_iff_eq_zero (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) {n : ℤ} (hn : n ≤ 0) :
    (t • fun i ↦ (k i : ℝ)) ∈ dyadicFrequencyCube n ↔ k = 0 := by
  rw [smul_intCast_mem_dyadicFrequencyCube_iff ht hk, funext_iff]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : |(k i : ℝ)| < 1 := h.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) hn)
    rw [← Int.cast_abs] at hlt
    have hki : |k i| < 1 := by exact_mod_cast hlt
    simp only [Pi.zero_apply]
    grind
  · simpa [h] using zpow_pos (two_pos : (0 : ℝ) < 2) n

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilate `t k` of an integer vector lies
in the cubic shell of scale `n` exactly when `|kᵢ| < 2 ^ (n + 1)` for all `i` and
`2 ^ n ≤ |kᵢ|` for some `i`. -/
theorem smul_intCast_mem_dyadicFrequencyShell_iff (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    (t • fun i ↦ (k i : ℝ)) ∈ dyadicFrequencyShell n ↔
      (∀ i, |(k i : ℝ)| < (2 : ℝ) ^ (n + 1)) ∧ ∃ i, (2 : ℝ) ^ n ≤ |(k i : ℝ)| := by
  rw [dyadicFrequencyShell_eq_sdiff, Set.mem_sdiff, smul_intCast_mem_dyadicFrequencyCube_iff ht hk,
    smul_intCast_mem_dyadicFrequencyCube_iff ht hk]
  simp only [not_forall, not_lt]

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilate `t k` of an integer vector is
not on the frontier of any central dyadic cube. -/
theorem smul_intCast_notMem_frontier_dyadicFrequencyCube [Finite ι] (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    (t • fun i ↦ (k i : ℝ)) ∉ frontier (dyadicFrequencyCube n) :=
  notMem_frontier_dyadicFrequencyCube fun i ↦ abs_mul_intCast_ne_two_zpow ht (hk i) n

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilate `t k` of an integer vector is
not on the frontier of any dyadic cubic shell. -/
theorem smul_intCast_notMem_frontier_dyadicFrequencyShell [Finite ι] (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    (t • fun i ↦ (k i : ℝ)) ∉ frontier (dyadicFrequencyShell n) :=
  notMem_frontier_dyadicFrequencyShell fun i ↦
    ⟨abs_mul_intCast_ne_two_zpow ht (hk i) n, abs_mul_intCast_ne_two_zpow ht (hk i) (n + 1)⟩

/-- Every dilation factor close enough to `1` satisfies `(t - 1) |kᵢ| < 1` for all coordinates
of finitely many integer vectors. -/
theorem eventually_forall_sub_one_mul_abs_intCast_lt_one [Finite ι] (s : Finset (ι → ℤ)) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∀ k ∈ s, ∀ i, (t - 1) * |(k i : ℝ)| < 1 := by
  refine s.eventually_all.2 fun k _ ↦ eventually_all.2 fun i ↦ ?_
  have hc : Continuous fun t : ℝ ↦ (t - 1) * |(k i : ℝ)| := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by simp)

end Cube

section Euclidean

variable {ι : Type*} {t : ℝ} {k : ι → ℤ}

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilated lattice point `t k` of
`EuclideanSpace ℝ ι` lies in the cubic shell of scale `n` exactly when `|kᵢ| < 2 ^ (n + 1)` for
all `i` and `2 ^ n ≤ |kᵢ|` for some `i`. -/
theorem smul_latticePoint_mem_dyadicFrequencyShell_iff (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    t • latticePoint k ∈ WithLp.ofLp ⁻¹' dyadicFrequencyShell n ↔
      (∀ i, |(k i : ℝ)| < (2 : ℝ) ^ (n + 1)) ∧ ∃ i, (2 : ℝ) ^ n ≤ |(k i : ℝ)| := by
  rw [mem_preimage, WithLp.ofLp_smul, ofLp_latticePoint,
    smul_intCast_mem_dyadicFrequencyShell_iff ht hk]

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilated lattice point `t k` of
`EuclideanSpace ℝ ι` lies in the central cube of scale `n` exactly when `|kᵢ| < 2 ^ n` for
all `i`. -/
theorem smul_latticePoint_mem_dyadicFrequencyCube_iff (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    t • latticePoint k ∈ WithLp.ofLp ⁻¹' dyadicFrequencyCube n ↔
      ∀ i, |(k i : ℝ)| < (2 : ℝ) ^ n := by
  rw [mem_preimage, WithLp.ofLp_smul, ofLp_latticePoint,
    smul_intCast_mem_dyadicFrequencyCube_iff ht hk]

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilated lattice point `t k` of
`EuclideanSpace ℝ ι` is not on the frontier of any dyadic cubic shell. -/
theorem smul_latticePoint_notMem_frontier_dyadicFrequencyShell [Finite ι] (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    t • latticePoint k ∉ frontier (WithLp.ofLp ⁻¹' dyadicFrequencyShell n) := by
  rw [PiLp.frontier_preimage_ofLp, mem_preimage, WithLp.ofLp_smul, ofLp_latticePoint]
  exact smul_intCast_notMem_frontier_dyadicFrequencyShell ht hk n

/-- For `1 < t` with `(t - 1) |kᵢ| < 1` for all `i`, the dilated lattice point `t k` of
`EuclideanSpace ℝ ι` is not on the frontier of any central dyadic cube. -/
theorem smul_latticePoint_notMem_frontier_dyadicFrequencyCube [Finite ι] (ht : 1 < t)
    (hk : ∀ i, (t - 1) * |(k i : ℝ)| < 1) (n : ℤ) :
    t • latticePoint k ∉ frontier (WithLp.ofLp ⁻¹' dyadicFrequencyCube n) := by
  rw [PiLp.frontier_preimage_ofLp, mem_preimage, WithLp.ofLp_smul, ofLp_latticePoint]
  exact smul_intCast_notMem_frontier_dyadicFrequencyCube ht hk n

end Euclidean

end TauCeti
