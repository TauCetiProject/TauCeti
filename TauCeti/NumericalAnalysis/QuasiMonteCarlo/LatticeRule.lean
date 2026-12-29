/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.ShiftAveragedError

/-!
# Randomly shifted rank-one lattice rules

The rank-one lattice rule with generating vector `z ∈ ℕ^s` is the equal-weight rule on the points
`{k z / n}`, `0 ≤ k < n`, of the unit cube. In the unanchored weighted Sobolev space, whose kernel
is `K(x, y) = ∑_u γ_u ∏_{j ∈ u} η(xⱼ, yⱼ)`, its squared shift-averaged worst-case error is
`∑_{u ≠ ∅} γ_u n⁻¹ ∑_{k < n} ∏_{j ∈ u} B₂({k zⱼ / n})`, where `B₂` is the second Bernoulli
polynomial. This quantity is a finite sum of `n` terms for each set `u` of coordinates, and good
generating vectors are found by making it small.

## Main definitions

* `TauCeti.latticePoints n z`: the points `{k z / n}` of the rank-one lattice.
* `TauCeti.latticeCriterion n γ z`: the criterion
  `∑_{u ≠ ∅} γ_u n⁻¹ ∑_{k < n} ∏_{j ∈ u} B₂({k zⱼ / n})`.

## Main results

* `TauCeti.shiftAveragedError_latticePoints_sq`: the criterion is the squared shift-averaged error
  of the lattice rule in the unanchored space.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Lemma 5.5, (5.12) with `β = 0`, p. 198, and p. 201.
-/

public section

open Finset

namespace TauCeti

variable {s n : ℕ}

/-- The points `{k z / n}`, `0 ≤ k < n`, of the rank-one lattice with generating vector `z`. -/
noncomputable def latticePoints (n : ℕ) (z : Fin s → ℕ) : Fin n → Cube s :=
  fun k j ↦ ⟨Int.fract ((k : ℝ) * z j / n), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The coordinates of the lattice points. -/
@[simp]
theorem coe_latticePoints_apply (n : ℕ) (z : Fin s → ℕ) (k : Fin n) (j : Fin s) :
    (latticePoints n z k j : ℝ) = Int.fract ((k : ℝ) * z j / n) := (rfl)

/-- The lattice criterion `∑_{u ≠ ∅} γ_u n⁻¹ ∑_{k < n} ∏_{j ∈ u} B₂({k zⱼ / n})` of the generating
vector `z`, for general weights `γ_u`. -/
noncomputable def latticeCriterion (n : ℕ) (γ : Finset (Fin s) → ℝ) (z : Fin s → ℕ) : ℝ :=
  ∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅,
    γ u * ((∑ k ∈ range n, ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n))) / n)

/-- The defining formula of `latticeCriterion`. -/
theorem latticeCriterion_def (n : ℕ) (γ : Finset (Fin s) → ℝ) (z : Fin s → ℕ) :
    latticeCriterion n γ z = ∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅,
      γ u * ((∑ k ∈ range n, ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n))) / n) :=
  (rfl)

/-- The differences of the points of a rank-one lattice are again points of it: modulo `1`,
`{i z / n} - {l z / n}` is `(i - l) z / n`, with `i - l` taken modulo `n`. -/
theorem fract_latticePoints_sub (z : Fin s → ℕ) (i l : Fin n) (j : Fin s) :
    Int.fract ((latticePoints n z i j : ℝ) - latticePoints n z l j) =
      latticePoints n z (i - l) j := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  obtain ⟨q, hq⟩ : ∃ q : ℕ, ((i - l : Fin n) : ℕ) + n * q = n - l + i :=
    ⟨(n - l + i) / n, by rw [Fin.val_sub, Nat.mod_add_div]⟩
  have hmod : ((i - l : Fin n) : ℝ) + n * q = n - l + i := by
    rw [← Nat.cast_sub l.isLt.le]
    exact_mod_cast hq
  simp only [coe_latticePoints_apply, Int.fract_fract_sub_fract]
  refine Int.fract_eq_fract.2 ⟨(q - 1) * z j, ?_⟩
  push_cast
  field_simp
  linear_combination -(z j : ℝ) * hmod

/-- **The shift-averaged error of a lattice rule in the unanchored space.** For any weights `γ_u`
and `n ≥ 1`, the squared shift-averaged worst-case error of the rank-one lattice rule with
generating vector `z` is `latticeCriterion n γ z`. -/
theorem shiftAveragedError_latticePoints_sq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ] (γ : Finset (Fin s) → ℝ)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator (unanchoredKernel s γ)) (hn : 0 < n)
    (z : Fin s → ℕ) :
    shiftAveragedError H (latticePoints n z) ^ 2 =
      ENNReal.ofReal (latticeCriterion n γ z) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [shiftAveragedError_sq_eq_of_unanchoredKernel H γ hK hn, latticeCriterion_def]
  congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  have hsum : ∑ i, ∑ l, ∏ j ∈ u,
      bernoulliTwo (Int.fract ((latticePoints n z i j : ℝ) - latticePoints n z l j)) =
      n * ∑ k ∈ range n, ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n)) := by
    simp_rw [fract_latticePoints_sub]
    rw [sum_comm]
    have h (l : Fin n) : ∑ i, ∏ j ∈ u, bernoulliTwo (latticePoints n z (i - l) j) =
        ∑ k ∈ range n, ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n)) := by
      refine ((Equiv.subRight l).sum_comp
        fun i ↦ ∏ j ∈ u, bernoulliTwo (latticePoints n z i j)).trans ?_
      simp only [coe_latticePoints_apply]
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n))) n
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  field_simp

end TauCeti
