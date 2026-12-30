/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.DiophantineApproximation.ApproximationLattice.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The approximation lattice of a `p`-adic linear form

Let `p` be a prime, `β ∈ ℤ_p` and `θ₀, …, θ_(n-1) ∈ ℤ_p`. The normalized `p`-adic linear form in
`n + 1` integer variables is `Λ'(b) = bₙ - β - ∑ i < n, bᵢ θᵢ`; it is homogeneous when `β = 0`. To
show that `p ^ m` does not divide `Λ'(b)` for the integer vectors `b` in a box, one replaces `β` and
each `θᵢ` by the representative `appr · m ∈ [0, p ^ m)` of its residue modulo `p ^ m`. Given
integer weights `W₀, …, Wₙ`, the approximation lattice `Γₘ` is the lattice of all vectors
`(W₀ z₀, …, W_(n-1) z_(n-1), ∑ i, zᵢ φᵢ)` with `z ∈ ℤ ^ (n + 1)`, where
`φ = Wₙ (appr θ₀ m, …, appr θ_(n-1) m, p ^ m)`. With the target `yₘ = (0, …, 0, -Wₙ appr β m)`,
the power `p ^ m` divides `Λ'(b)` exactly when the vector `(Wᵢ bᵢ)ᵢ + yₘ` lies in `Γₘ`, at least
when all weights are nonzero, and the distance from this lattice vector to `yₘ` is the length of
`(Wᵢ bᵢ)ᵢ`. Hence, if every vector of `Γₘ` has squared distance greater than `∑ i, Wᵢ² Xᵢ²` from
`yₘ`, then `p ^ m` divides `Λ'(b)` for no `b` with `|bᵢ| ≤ Xᵢ` for all `i`. Applying
`Padic.le_div_of_not_pow_dvd` to this conclusion, with `z = Λ'(b)`, bounds an exponent `t`: if
moreover `Λ = ξ Λ'` has valuation at least `c₁ + c₂ t` with `c₂ > 0`, then
`t ≤ (m - 1 + v_p(ξ) - c₁) / c₂`. This is how the bounds for the exponents in a Thue–Mahler or
`S`-unit equation supplied by the theory of linear forms in `p`-adic logarithms are reduced. The
hypothesis on the lattice is verified with a reduced basis or by an enumeration of short vectors.

In the references the variables are numbered from `1`: their `β₀` is `β` here, their `βⱼ` is
`θ_(j-1)`, and their `bⱼ` is `b_(j-1)`. The target `yₘ` has the sign that makes the
characterization true: de Weger's Lemma 3.15 prints it with the opposite sign, with which the
lattice detects `p ^ m ∣ bₙ + β - ∑ i < n, bᵢ θᵢ` instead. The lattice and its matrix are
`TauCeti.approximationLattice` and `TauCeti.approximationMatrix` for the weights `W₀, …, W_(n-1)`
and the last row `φ`, so the identities proved for them apply. All bounds are stated for squared
lengths.

## Main definitions

* `TauCeti.padicApproximationRow m W θ`: the last row `φ` of the matrix of `Γₘ`, which is
  `TauCeti.approximationMatrix (Fin.init W) (padicApproximationRow m W θ)`.
* `TauCeti.padicApproximationTarget m W β`: the target `yₘ = (0, …, 0, -Wₙ appr β m)`.
* `TauCeti.padicLinearForm β θ b`: the normalized `p`-adic linear form `Λ'(b)`.

## Main results

* `TauCeti.det_approximationMatrix_padicApproximationRow`: the determinant is `p ^ m ∏ i, Wᵢ`.
* `TauCeti.antitone_approximationLattice_padicApproximationRow`: `Γₘ'` is contained in `Γₘ` for
  `m ≤ m'`.
* `TauCeti.pow_dvd_padicLinearForm_iff_dvd`: `p ^ m` divides `Λ'(b)` in `ℤ_p` exactly when it
  divides `bₙ - appr β m - ∑ i < n, bᵢ appr θᵢ m` in `ℤ`.
* `TauCeti.pow_dvd_padicLinearForm_iff_mem_approximationLattice`: for nonzero weights, `p ^ m`
  divides `Λ'(b)` exactly when `(Wᵢ bᵢ)ᵢ + yₘ ∈ Γₘ`; the implication from left to right
  (`TauCeti.mul_add_padicApproximationTarget_mem_approximationLattice`) needs no condition on the
  weights.
* `TauCeti.not_pow_dvd_padicLinearForm_of_approximationLattice_sub`: the reduction of an
  inhomogeneous form.
* `TauCeti.not_pow_dvd_padicLinearForm_of_approximationLattice`: the reduction of a form whose
  target vanishes, that is, with `appr β m = 0`.

The residues `appr θᵢ m` and `appr β m` can be read from enclosures by
`TauCeti.PadicEnclosure.appr_eq_val_num_mul_inv_den`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §3.11,
  Lemmas 3.13 and 3.14, printed p. 64, and §3.12, Lemmas 3.15 and 3.16, from printed p. 65.
* N. Tzanakis, B. M. M. de Weger, *How to explicitly solve a Thue–Mahler equation*, Compositio
  Math. 84 (1992), 223–288, §15, Lemma 14, printed p. 260, and Proposition 15, printed p. 262.
-/

public section

open Matrix WithLp

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

/-- The last row `Wₙ (appr θ₀ m, …, appr θ_(n-1) m, p ^ m)` of the matrix of the approximation
lattice of a `p`-adic linear form with coefficients `θ`. The matrix is
`TauCeti.approximationMatrix (Fin.init W) (padicApproximationRow m W θ)`. -/
noncomputable def padicApproximationRow (m : ℕ) (W : Fin (n + 1) → ℤ) (θ : Fin n → ℤ_[p]) :
    Fin (n + 1) → ℤ :=
  W (Fin.last n) • Fin.snoc (fun i ↦ ((θ i).appr m : ℤ)) ((p : ℤ) ^ m)

/-- The target `(0, …, 0, -Wₙ appr β m)` of the approximation lattice of a `p`-adic linear form
with constant term `-β`. -/
noncomputable def padicApproximationTarget (m : ℕ) (W : Fin (n + 1) → ℤ) (β : ℤ_[p]) :
    Fin (n + 1) → ℤ :=
  Pi.single (Fin.last n) (-(W (Fin.last n) * (β.appr m : ℤ)))

/-- The normalized `p`-adic linear form `Λ'(b) = bₙ - β - ∑ i < n, bᵢ θᵢ` at an integer vector
`b`. -/
noncomputable def padicLinearForm (β : ℤ_[p]) (θ : Fin n → ℤ_[p]) (b : Fin (n + 1) → ℤ) : ℤ_[p] :=
  b (Fin.last n) - β - ∑ i, b i.castSucc * θ i

variable {W : Fin (n + 1) → ℤ} {β : ℤ_[p]} {θ : Fin n → ℤ_[p]} {b : Fin (n + 1) → ℤ}

theorem padicApproximationRow_def : padicApproximationRow m W θ =
    W (Fin.last n) • Fin.snoc (fun i ↦ ((θ i).appr m : ℤ)) ((p : ℤ) ^ m) := (rfl)

theorem padicApproximationTarget_def : padicApproximationTarget m W β =
    Pi.single (Fin.last n) (-(W (Fin.last n) * (β.appr m : ℤ))) := (rfl)

theorem padicLinearForm_def :
    padicLinearForm β θ b = b (Fin.last n) - β - ∑ i, b i.castSucc * θ i := (rfl)

@[simp]
theorem padicApproximationRow_castSucc (i : Fin n) :
    padicApproximationRow m W θ i.castSucc = W (Fin.last n) * (θ i).appr m := by
  simp [padicApproximationRow]

@[simp]
theorem padicApproximationRow_last :
    padicApproximationRow m W θ (Fin.last n) = W (Fin.last n) * p ^ m := by
  simp [padicApproximationRow]

@[simp]
theorem padicApproximationTarget_castSucc (i : Fin n) :
    padicApproximationTarget m W β i.castSucc = 0 := by
  simp [padicApproximationTarget, Fin.castSucc_ne_last]

@[simp]
theorem padicApproximationTarget_last :
    padicApproximationTarget m W β (Fin.last n) = -(W (Fin.last n) * β.appr m) := by
  simp [padicApproximationTarget]

/-- The target vanishes when `appr β m = 0`, in particular when `β = 0`. -/
theorem padicApproximationTarget_eq_zero (h : β.appr m = 0) :
    padicApproximationTarget m W β = 0 := by
  simp [padicApproximationTarget, h]

variable (m W θ) in
/-- **The determinant of the matrix of the approximation lattice of a `p`-adic linear form** is
`p ^ m ∏ i, Wᵢ`. -/
theorem det_approximationMatrix_padicApproximationRow :
    (approximationMatrix (Fin.init W) (padicApproximationRow m W θ)).det = p ^ m * ∏ i, W i := by
  rw [det_approximationMatrix, padicApproximationRow_last, Fin.prod_univ_castSucc]
  simp only [Fin.init]
  ring

variable (W θ) in
/-- **The approximation lattices of a `p`-adic linear form decrease with the precision**: for
`m ≤ m'`, the lattice for `m'` is contained in the lattice for `m`. -/
theorem antitone_approximationLattice_padicApproximationRow :
    Antitone fun m ↦ approximationLattice (Fin.init W) (padicApproximationRow m W θ) := by
  intro m m' h
  refine approximationLattice_le_of_dvd_sub fun i ↦ ?_
  rw [padicApproximationRow_last]
  induction i using Fin.lastCases with
  | last =>
    rw [padicApproximationRow_last, padicApproximationRow_last, ← mul_sub]
    exact mul_dvd_mul_left _ (dvd_sub (pow_dvd_pow _ h) dvd_rfl)
  | cast i =>
    rw [padicApproximationRow_castSucc, padicApproximationRow_castSucc, ← mul_sub]
    exact mul_dvd_mul_left _ (by exact_mod_cast (PadicInt.appr_modEq (θ i) h).symm.dvd)

/-- **Divisibility of a `p`-adic linear form by `p ^ m` as a congruence of integers**: `p ^ m`
divides `Λ'(b)` in `ℤ_p` exactly when it divides `bₙ - appr β m - ∑ i < n, bᵢ appr θᵢ m` in
`ℤ`. -/
theorem pow_dvd_padicLinearForm_iff_dvd :
    (p : ℤ_[p]) ^ m ∣ padicLinearForm β θ b ↔
      (p : ℤ) ^ m ∣ b (Fin.last n) - β.appr m - ∑ i, b i.castSucc * (θ i).appr m := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  refine dvd_iff_dvd_of_dvd_sub ?_
  have h : padicLinearForm β θ b -
      ((b (Fin.last n) - β.appr m - ∑ i, b i.castSucc * (θ i).appr m : ℤ) : ℤ_[p]) =
      -(β - β.appr m) - ∑ i, (b i.castSucc : ℤ_[p]) * (θ i - (θ i).appr m) := by
    push_cast
    simp only [padicLinearForm, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h]
  exact dvd_sub (dvd_neg.mpr (PadicInt.dvd_sub_appr β m))
    (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (PadicInt.dvd_sub_appr _ m) _)

/-- The common weight `Wₙ` of the first `n` entries of the last row factors out of
`∑ i < n, bᵢ φᵢ`. -/
private theorem sum_mul_padicApproximationRow_castSucc :
    ∑ i : Fin n, b i.castSucc * padicApproximationRow m W θ i.castSucc =
      W (Fin.last n) * ∑ i : Fin n, b i.castSucc * (θ i).appr m := by
  simp only [padicApproximationRow_castSucc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `p ^ m` divides `Λ'(b)`, then `(Wᵢ bᵢ)ᵢ + yₘ` lies in the approximation lattice. This needs
no condition on the weights. -/
theorem mul_add_padicApproximationTarget_mem_approximationLattice
    (h : (p : ℤ_[p]) ^ m ∣ padicLinearForm β θ b) :
    W * b + padicApproximationTarget m W β ∈
      approximationLattice (Fin.init W) (padicApproximationRow m W θ) := by
  obtain ⟨k, hk⟩ := pow_dvd_padicLinearForm_iff_dvd.mp h
  refine mem_approximationLattice.mpr ⟨Fin.snoc (fun i ↦ b i.castSucc) k, funext fun i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [approximationMatrix_mulVec_last, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, padicApproximationRow_last, Pi.add_apply,
      Pi.mul_apply, padicApproximationTarget_last]
    linear_combination -W (Fin.last n) * hk + sum_mul_padicApproximationRow_castSucc (θ := θ)
  | cast i => simp [Fin.init]

/-- **The approximation lattice of a `p`-adic linear form.** If all weights are nonzero, then
`p ^ m` divides `Λ'(b) = bₙ - β - ∑ i < n, bᵢ θᵢ` exactly when the vector `(Wᵢ bᵢ)ᵢ + yₘ`, with
`yₘ = (0, …, 0, -Wₙ appr β m)`, lies in the approximation lattice. -/
theorem pow_dvd_padicLinearForm_iff_mem_approximationLattice (hW : ∀ i, W i ≠ 0) :
    (p : ℤ_[p]) ^ m ∣ padicLinearForm β θ b ↔
      W * b + padicApproximationTarget m W β ∈
        approximationLattice (Fin.init W) (padicApproximationRow m W θ) := by
  refine ⟨mul_add_padicApproximationTarget_mem_approximationLattice, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_approximationLattice.mp h
  have hzb (i : Fin n) : z i.castSucc = b i.castSucc := by
    have := congrFun hz i.castSucc
    simp only [approximationMatrix_mulVec_castSucc, Fin.init, Pi.add_apply, Pi.mul_apply,
      padicApproximationTarget_castSucc, add_zero] at this
    exact mul_left_cancel₀ (hW _) this
  have hl := congrFun hz (Fin.last n)
  simp only [approximationMatrix_mulVec_last, Fin.sum_univ_castSucc, hzb,
    padicApproximationRow_last, Pi.add_apply, Pi.mul_apply, padicApproximationTarget_last] at hl
  refine pow_dvd_padicLinearForm_iff_dvd.mpr ⟨z (Fin.last n), mul_left_cancel₀ (hW (Fin.last n)) ?_⟩
  linear_combination -hl + sum_mul_padicApproximationRow_castSucc (θ := θ)

variable {X : Fin (n + 1) → ℝ} {B : ℝ}

/-- If `|bᵢ| ≤ Xᵢ` for all `i` and `∑ i, Wᵢ² Xᵢ² < B`, then `(Wᵢ bᵢ)ᵢ` has squared length less
than `B`. -/
private theorem norm_sq_mul_lt (hB : ∑ i, (W i : ℝ) ^ 2 * X i ^ 2 < B)
    (hb : ∀ i, |(b i : ℝ)| ≤ X i) : ‖toLp 2 (fun i ↦ ((W * b) i : ℝ))‖ ^ 2 < B := by
  refine lt_of_le_of_lt ?_ hB
  rw [EuclideanSpace.real_norm_sq_eq]
  gcongr with i
  rw [WithLp.ofLp_toLp, Pi.mul_apply, Int.cast_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb i).trans (le_abs_self _))) (sq_nonneg _)

/-- **Reduction of an inhomogeneous `p`-adic linear form.** If every vector of the approximation
lattice has squared distance at least `B > ∑ i, Wᵢ² Xᵢ²` from the target
`yₘ = (0, …, 0, -Wₙ appr β m)`, then `p ^ m` does not divide `Λ'(b)` for any integer vector `b`
with `|bᵢ| ≤ Xᵢ` for all `i`, that is, `v_p(Λ'(b)) ≤ m - 1`. -/
theorem not_pow_dvd_padicLinearForm_of_approximationLattice_sub
    (hB : ∑ i, (W i : ℝ) ^ 2 * X i ^ 2 < B)
    (hΓ : ∀ v ∈ approximationLattice (Fin.init W) (padicApproximationRow m W θ),
      B ≤ ‖toLp 2 (fun i ↦ ((v - padicApproximationTarget m W β) i : ℝ))‖ ^ 2)
    (hb : ∀ i, |(b i : ℝ)| ≤ X i) :
    ¬(p : ℤ_[p]) ^ m ∣ padicLinearForm β θ b := fun h ↦ by
  have := hΓ _ (mul_add_padicApproximationTarget_mem_approximationLattice h)
  rw [add_sub_cancel_right] at this
  exact (norm_sq_mul_lt hB hb).not_ge this

/-- **Reduction of a `p`-adic linear form with vanishing target.** Suppose that the weights are
nonzero and that `appr β m = 0`, for instance `β = 0`. If every nonzero vector of the
approximation lattice has squared length at least `B > ∑ i, Wᵢ² Xᵢ²`, then `p ^ m` does not divide
`Λ'(b)` for any nonzero integer vector `b` with `|bᵢ| ≤ Xᵢ` for all `i`. -/
theorem not_pow_dvd_padicLinearForm_of_approximationLattice (hW : ∀ i, W i ≠ 0)
    (hβ : β.appr m = 0) (hB : ∑ i, (W i : ℝ) ^ 2 * X i ^ 2 < B)
    (hΓ : ∀ v ∈ approximationLattice (Fin.init W) (padicApproximationRow m W θ), v ≠ 0 →
      B ≤ ‖toLp 2 (fun i ↦ (v i : ℝ))‖ ^ 2)
    (hb₀ : b ≠ 0) (hb : ∀ i, |(b i : ℝ)| ≤ X i) :
    ¬(p : ℤ_[p]) ^ m ∣ padicLinearForm β θ b := fun h ↦ by
  have hmem := mul_add_padicApproximationTarget_mem_approximationLattice (W := W) h
  rw [padicApproximationTarget_eq_zero hβ, add_zero] at hmem
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb₀
  have hWb : W * b ≠ 0 := fun h0 ↦ mul_ne_zero (hW i) hi (congrFun h0 i)
  exact (norm_sq_mul_lt hB hb).not_ge (hΓ _ hmem hWb)

end TauCeti
